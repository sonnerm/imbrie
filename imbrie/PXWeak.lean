import imbrie.PXShellTransfer
import imbrie.AHMultiplier

/-! # PX · the weak pass W1–W12 as a function of the state (spec §3)

Input: a state `X` (no invariant is needed to *define* the pass; the theorems assume
`WellFormed`, `GradedFinite`, `NoPending`). Output (`Weak.out`): the intermediate state `𝔖^w`
(same clock, partition and gates; new `U`, atoms, ledger, pending stock, registers), the seed set
`𝒮` (as pending indices) and, for each ordinary record of `𝒢^w`, the pending record that seeded it
(`wordSeed`; for (S6)). The physical generator of 3.2 is `Weak.gen`.

* W1 `sel` (a `Finset`: the selected set is finite on graded-finite states, `GradedFinite`;
  otherwise the pass selects nothing — never used by a theorem).
* W2 `IsLongPhys` (physical length). W2ᶜ `Crowded`, `reset` (the paid grade `P_g`). W3 `gd`,
  `goff`. W4 `Ag` (`AHMultiplier.schur` with `f_δ`, at the original grade).
* W5ᶜ `ShellIx` (PV's shell kinds with their indices), `shells` (the admissible indices: the
  shells that are not identically zero by construction), `A` (pull of the PV shell of the lifted
  `g^off`, antisymmetrized); grade `P_g + Σ p_C`, weight `K_sh δ_aux^{n-P_g} α_g ∏ α_C`,
  booking, anchor of a shell; majorants `tM`, `tS`.
* W6ᶜ `Accepted` (screen at the paid grade), `acc`. W7ᶜ `Admitted`; W4′ᶜ `IsLong` (= refused:
  physically long, or crowded and not admitted), `short`, `long`; `cap` (`1` on crowded
  principals), `Ahat`, `Aghat`, `Ahat_tot`. W8 `R`, `Rweight`, `base`.
* W9 `seeds`. W10 `Word`, its data and operator. W11 promotion. W12 none.

Crowding amendment (`PX_spec_crowding.md` §2): with `P.kc = ⊤` no principal is crowded and every
definition is the spec's (`*_of_top` lemmas at the end of the file). -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset NormedSpace

namespace PX

open MBL Matrix ImbrieModel

/-- The `ℚ`-algebra structure used for `exp` on `Op L`. -/
local instance instQAlg {L : ℕ} : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)

/-! ### The rule's `f_δ` (W4ʰ, decision T) -/

/-- **The rule's `f_δ`** (W4ʰ): `χ(x/δ)/x` (`Cutoff.fδ`) for `δ ≠ 0`, and `f_0(x) = 1/x`
(`x⁻¹`; `0` at `x = 0`, where W4ʰ specifies nothing). `Cutoff.fδ 0 = 0` is not the rule's. -/
def fW (χ : Birth.Stage.Cutoff) (δ x : ℝ) : ℝ := if δ = 0 then x⁻¹ else χ.fδ δ x

theorem fW_of_ne (χ : Birth.Stage.Cutoff) {δ : ℝ} (h : δ ≠ 0) : fW χ δ = χ.fδ δ := by
  funext x; simp [fW, h]

theorem fW_zero (χ : Birth.Stage.Cutoff) (x : ℝ) : fW χ 0 x = x⁻¹ := by simp [fW]

theorem fW_apply_zero (χ : Birth.Stage.Cutoff) (δ : ℝ) : fW χ δ 0 = 0 := by
  unfold fW Birth.Stage.Cutoff.fδ; split_ifs <;> simp

theorem fW_neg (χ : Birth.Stage.Cutoff) (δ x : ℝ) : fW χ δ (-x) = - fW χ δ x := by
  unfold fW Birth.Stage.Cutoff.fδ
  split_ifs
  · rw [inv_neg]
  · rw [neg_div, χ.even, div_neg]

/-- PV's shell kinds with their indices: base; one-end left `(l, j)`, right `(r, j)`; mixed with
one connector `(l, r, j)`; mixed with two ordered connectors, `b·c` and `b·e` branches. -/
inductive ShellIx (ι : Type) where
  | base
  | oneL (l : ℕ) (j : ι)
  | oneR (r : ℕ) (j : ι)
  | mixD (l r : ℕ) (j : ι)
  | mixBC (l r : ℕ) (j k : ι)
  | mixBE (l r : ℕ) (j k : ι)
  deriving DecidableEq

namespace ShellIx
variable {ι : Type}

/-- The connectors (positive atoms) indexing a shell: zero, one or two. -/
def conns : ShellIx ι → List ι
  | base => []
  | oneL _ j => [j]
  | oneR _ j => [j]
  | mixD _ _ j => [j]
  | mixBC _ _ j k => [j, k]
  | mixBE _ _ j k => [j, k]

/-- The PV shell matrix of an index. -/
def pv {n : ℕ} {σ : Type*} [Fintype ι] (F : PV.Frame n σ ι) (f : ℝ → ℝ) (W : PV.Mat n σ) :
    ShellIx ι → PV.Mat n σ
  | base => F.base f W
  | oneL l j => F.oneL f W l j
  | oneR r j => F.oneR f W r j
  | mixD l r j => F.mixD f W l r j
  | mixBC l r j k => F.mixBC f W l r j k
  | mixBE l r j k => F.mixBE f W l r j k

/-- Admissible indices (spec W5, T2(e)): a connector of a left (right) increment at depth `l`
(`r`) reads the new cell `p-l-1` (`q+r+1`); every other shell is identically zero. The window
runs to the box: `l < p`, `r < n-1-q`. -/
def admissible {n : ℕ} {σ : Type*} [Fintype ι] (F : PV.Frame n σ ι) (conn : Finset ι) :
    Finset (ShellIx ι) :=
  let Lm := F.p
  let Rm := n - 1 - F.q
  let rL : ι → ℕ → Prop := fun j l => ∃ i ∈ (F.atom j).sup, i.val + l + 1 = F.p
  let rR : ι → ℕ → Prop := fun j r => ∃ i ∈ (F.atom j).sup, i.val = F.q + r + 1
  {base} ∪
  ((range Lm ×ˢ conn).filter (fun x => rL x.2 x.1)).image (fun x => oneL x.1 x.2) ∪
  ((range Rm ×ˢ conn).filter (fun x => rR x.2 x.1)).image (fun x => oneR x.1 x.2) ∪
  ((range Lm ×ˢ range Rm ×ˢ conn).filter (fun x => rL x.2.2 x.1 ∧ rR x.2.2 x.2.1)).image
    (fun x => mixD x.1 x.2.1 x.2.2) ∪
  ((range Lm ×ˢ range Rm ×ˢ conn ×ˢ conn).filter
    (fun x => rR x.2.2.1 x.2.1 ∧ rL x.2.2.2 x.1)).image
    (fun x => mixBC x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
  ((range Lm ×ˢ range Rm ×ˢ conn ×ˢ conn).filter
    (fun x => rR x.2.2.1 x.2.1 ∧ rL x.2.2.2 x.1)).image
    (fun x => mixBE x.1 x.2.1 x.2.2.1 x.2.2.2)

end ShellIx

/-- `(X - X*)/2` (spec W5(iii), decision D5). -/
def antisym {L : ℕ} (A : Op L) : Op L := (1 / 2 : ℂ) • (A - Aᴴ)

theorem antisym_skew {L : ℕ} (A : Op L) : star (antisym A) = - antisym A := by
  simp only [antisym, star_smul, star_sub, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [show star (1/2 : ℂ) = 1/2 by simp, ← smul_neg, neg_sub]

theorem real_smul_skew {L : ℕ} (c : ℝ) {A : Op L} (h : star A = -A) :
    star (((c : ℝ) : ℂ) • A) = -(((c : ℝ) : ℂ) • A) := by
  rw [star_smul, h, Complex.star_def, Complex.conj_ofReal, smul_neg]

theorem sum_skew {L : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Op L)
    (h : ∀ i ∈ s, star (A i) = - A i) : star (∑ i ∈ s, A i) = - ∑ i ∈ s, A i := by
  rw [star_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl h

theorem conj_skew {L : ℕ} (S A : Op L) (h : star A = -A) :
    star (star S * A * S) = -(star S * A * S) := by
  rw [star_mul, star_mul, star_star, h]; noncomm_ring

/-- The commutator `[X, Y] = XY - YX` (the convention of `PV.Frame.comm_apply`). -/
def comm {L : ℕ} (A B : Op L) : Op L := A * B - B * A

/-- Pinching. -/
def pinch {L : ℕ} (A : Op L) : Op L := diagonal fun s => A s s

namespace Weak
variable {L : ℕ} (P : Params) (X : State L)

/-! ### W1–W4 -/

/-- W1, as a set: grade in `[a_k, b_k)`. -/
def selSet : Set X.ord.idx := {i | P.a X.k ≤ (X.ord.entry i).grade ∧ (X.ord.entry i).grade < P.b X.k}

/-- W1. The selected records (empty if the selected set is infinite; on graded-finite states it
is finite). -/
def sel : Finset X.ord.idx := if h : (selSet P X).Finite then h.toFinset else ∅

/-- W2. `g` is physically long iff `|I(Σ_g)| > C_ph p_g` (original grade). -/
def IsLongPhys (i : X.ord.idx) : Prop :=
  P.Cph * (X.ord.entry i).grade < ((X.part.phys (X.ord.entry i).book).card : ℝ)

/-- W2ᶜ (amendment 2.2). `g` is crowded iff `k ≥ k_c` and `|Σ_g| ≤ s ⌊β n⌋` (cells of the frozen
partition, `n` the grade). Defined for every record; used on selected ones. -/
def Crowded (i : X.ord.idx) : Prop :=
  P.kc ≤ (X.k : ℕ∞) ∧ (X.ord.entry i).book.card ≤ P.s * ⌊P.β * (X.ord.entry i).grade⌋₊

/-- W2ᶜ (amendment 2.2). The paid grade `P_g = max(⌈|Σ_g|/s⌉, ⌊β a_k⌋)` of a crowded `g`
(`⌊β a_k⌋ = a′_k` since `k ≥ k_c`; `ashell_of_le`), `P_g = n` otherwise. -/
def reset (i : X.ord.idx) : ℕ :=
  if Crowded P X i then max (((X.ord.entry i).book.card + P.s - 1) / P.s) (P.ashell X.k)
  else (X.ord.entry i).grade

/-- W3. `g^d` and `g^off`. -/
def gd (i : X.ord.idx) : Op L := pinch (X.ord.entry i).op
def goff (i : X.ord.idx) : Op L := (X.ord.entry i).op - gd X i

/-- The energies of the reference, `e s = Re D s s`. -/
def eref : Config L → ℝ := fun s => (X.D s s).re

/-- **The window of W4ʰ** (decision T): `δ_g = rq · ε^{κ p_g}`, `rq = P.rq` at the volume,
partition, booking and clock of `g` (`= δ_{p_g}` with the default `rq = 1`). -/
def win (i : X.ord.idx) : ℝ :=
  P.rq L X.part (X.ord.entry i).book X.k * P.δ (X.ord.entry i).grade

/-- `f_δ` at the window of `g` (the rule's `fW`; `Cutoff.fδ` of the window when it is nonzero). -/
def fd (i : X.ord.idx) : ℝ → ℝ := fW P.χ (win P X i)

theorem fd_of_ne {i : X.ord.idx} (h : win P X i ≠ 0) : fd P X i = P.χ.fδ (win P X i) :=
  fW_of_ne _ h

theorem fd_zero (i : X.ord.idx) : fd P X i 0 = 0 := fW_apply_zero _ _

/-- **The scale of the low-frequency part**: the window when it is nonzero; at a zero window
(`f_0(x) = 1/x`), half the least nonzero gap of the reference energies (`1` if there is none),
so that `(1 − χ(·/scale))` is the indicator of a zero gap on the gaps of `e`. -/
def gapScale : ℝ :=
  if h : ((univ ×ˢ univ).image (fun p : Config L × Config L => |eref X p.1 - eref X p.2|)
      |>.filter (· ≠ 0)).Nonempty then
    ((univ ×ˢ univ).image (fun p : Config L × Config L => |eref X p.1 - eref X p.2|)
      |>.filter (· ≠ 0)).min' h / 2
  else 1

theorem gapScale_pos : 0 < gapScale X := by
  unfold gapScale
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    rw [Finset.mem_filter, Finset.mem_image] at hm
    obtain ⟨⟨p, -, hp⟩, hne⟩ := hm
    have h0 : (0 : ℝ) ≤ |eref X p.1 - eref X p.2| := abs_nonneg _
    rw [hp] at h0
    have hpos := lt_of_le_of_ne h0 (Ne.symm hne)
    linarith
  · norm_num

theorem two_gapScale_le {s t : Config L} (h : eref X s ≠ eref X t) :
    2 * gapScale X ≤ |eref X s - eref X t| := by
  have hmem : |eref X s - eref X t| ∈ ((univ ×ˢ univ).image
      (fun p : Config L × Config L => |eref X p.1 - eref X p.2|) |>.filter (· ≠ 0)) := by
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(s, t), by simp, rfl⟩, abs_ne_zero.2 (sub_ne_zero.2 h)⟩
  unfold gapScale
  split_ifs with h
  · have := Finset.min'_le _ _ hmem
    linarith
  · exact absurd ⟨_, hmem⟩ h

/-- The scale of the low-frequency part of `g` (`win` if nonzero, else `gapScale`). -/
def loScale (i : X.ord.idx) : ℝ := if win P X i = 0 then gapScale X else win P X i

theorem loScale_of_ne {i : X.ord.idx} (h : win P X i ≠ 0) : loScale P X i = win P X i := by
  simp [loScale, h]

/-- **`x f(x) = χ(x/scale)`** on every gap `x = e_s − e_t` of the reference, at every window
(at a zero window both sides are the indicator of `x ≠ 0`). -/
theorem mul_fd (i : X.ord.idx) (s t : Config L) :
    (eref X s - eref X t) * fd P X i (eref X s - eref X t) =
      P.χ.χ ((eref X s - eref X t) / loScale P X i) := by
  by_cases hw : win P X i = 0
  · have hl : loScale P X i = gapScale X := by simp [loScale, hw]
    rw [hl, fd, hw, fW_zero]
    by_cases hx : eref X s = eref X t
    · rw [hx, sub_self, zero_mul, zero_div, P.χ.zero 0 (by simp)]
    · rw [mul_inv_cancel₀ (sub_ne_zero.2 hx)]
      symm
      apply P.χ.one
      have hg := gapScale_pos X
      rw [abs_div, abs_of_pos hg, le_div_iff₀ hg]
      linarith [two_gapScale_le X hx]
  · rw [loScale_of_ne P X hw, fd_of_ne P X hw]
    unfold Birth.Stage.Cutoff.fδ
    by_cases hx : eref X s - eref X t = 0
    · rw [hx]; simp [P.χ.zero 0 (by simp)]
    · field_simp

/-- W4. `A_g = f_δ(ad D) g^off`. -/
def Ag (i : X.ord.idx) : Op L := AHMultiplier.schur (fun x => (fd P X i x : ℂ)) (eref X) (goff X i)

/-! ### W5 shells -/

/-- The PV frame of the principal `g`. -/
def frame (i : X.ord.idx) : PV.Frame X.part.n (Config L) X.aIdx := X.pvFrame (X.ord.entry i).book

/-- The connectors of `g`: positive atoms meeting `Σ_g`. -/
def conn (i : X.ord.idx) : Finset X.aIdx := (frame X i).conn X.posSet

/-- W5. The shell index set `𝒯(g)`. -/
def shells (i : X.ord.idx) : Finset (ShellIx X.aIdx) := ShellIx.admissible (frame X i) (conn X i)

/-- W5. The shell `A_t` in `Op L`: pull of PV's shell of `lift g^off`, antisymmetrized. -/
def A (i : X.ord.idx) (t : ShellIx X.aIdx) : Op L :=
  antisym (Transfer.pull X.part (t.pv (frame X i) (fd P X i) (Transfer.lift X.part (goff X i))))

/-- Shell data (W5ᶜ, amendment 2.3): `p_t = P_g + Σ p_C`, `α_t = K_sh δ_aux^{n-P_g} α_g ∏ α_C`,
`Σ_t = Σ_g ∪ ⋃ Σ_C`, `x_t = x_g`. For a noncrowded `g`, `P_g = n` and this is W5. -/
def tGrade (i : X.ord.idx) (t : ShellIx X.aIdx) : ℕ :=
  reset P X i + (t.conns.map fun j => (X.atom j).grade).sum
def tWeight (i : X.ord.idx) (t : ShellIx X.aIdx) : ℝ :=
  P.Ksh * P.δaux ^ ((X.ord.entry i).grade - reset P X i) * (X.ord.entry i).weight *
    (t.conns.map fun j => (X.atom j).weight).prod
def tBook (i : X.ord.idx) (t : ShellIx X.aIdx) : Finset (Fin X.part.n) :=
  (X.ord.entry i).book ∪ (t.conns.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅
/-- The majorant `M_t = α_t Γ^{p_t}`. -/
def tM (i : X.ord.idx) (t : ShellIx X.aIdx) : ℝ := P.M (tWeight P X i t) (tGrade P X i t)
/-- The strong majorant `S_t = α_t γ^{p_t}` (amendment 2.3). -/
def tS (i : X.ord.idx) (t : ShellIx X.aIdx) : ℝ := P.S (tWeight P X i t) (tGrade P X i t)

/-! ### W6–W7 -/

/-- W6ᶜ. Length screen, at the paid grade. -/
def Accepted (i : X.ord.idx) (t : ShellIx X.aIdx) : Prop :=
  ((X.part.phys (tBook X i t)).card : ℝ) ≤ P.Cph * tGrade P X i t

def acc (i : X.ord.idx) : Finset (ShellIx X.aIdx) := (shells X i).filter (Accepted P X i)

/-- W7ᶜ (amendment 2.5). A crowded `g` is admitted iff every shell of `𝒯(g)` passes the length
screen and `‖A_t‖ ≤ S_t`. (Meaningful for crowded `g` only; not void: see `PYCrowdExample`.) -/
def Admitted (i : X.ord.idx) : Prop :=
  ∀ t ∈ shells X i, Accepted P X i t ∧ ‖A P X i t‖ ≤ tS P X i t

/-- W4′ᶜ (amendment 2.7). `g` is **refused** (the Lean name `IsLong` is kept): physically long
(W2), or crowded and not admitted (W7ᶜ). Every later clause reads "long" as "refused". -/
def IsLong (i : X.ord.idx) : Prop := IsLongPhys P X i ∨ (Crowded P X i ∧ ¬ Admitted P X i)

def short : Finset X.ord.idx := (sel P X).filter fun i => ¬ IsLong P X i
def long : Finset X.ord.idx := (sel P X).filter fun i => IsLong P X i

/-- W7 / W7ᶜ. The cap multiplier: `1` for a crowded `g` (no cap; only admitted ones are used),
else `min(1, M_t/‖A_t‖)`, `1` at `A_t = 0`. -/
def cap (i : X.ord.idx) (t : ShellIx X.aIdx) : ℝ :=
  if Crowded P X i then 1 else
  if ‖A P X i t‖ = 0 then 1 else min 1 (tM P X i t / ‖A P X i t‖)

def Ahat (i : X.ord.idx) (t : ShellIx X.aIdx) : Op L := ((cap P X i t : ℝ) : ℂ) • A P X i t

/-- `Â_g`. -/
def Aghat (i : X.ord.idx) : Op L := ∑ t ∈ acc P X i, Ahat P X i t

/-- `Â = Σ_{g short} Â_g`. -/
def Ahat_tot : Op L := ∑ i ∈ short P X, Aghat P X i

/-- W7 sanity: the cap multiplier lies in `[0, 1]` (for `M_t ≥ 0`). -/
theorem cap_mem (i : X.ord.idx) (t : ShellIx X.aIdx) (hM : 0 ≤ tM P X i t) :
    0 ≤ cap P X i t ∧ cap P X i t ≤ 1 := by
  unfold cap
  split_ifs with hc h
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (div_nonneg hM (norm_nonneg _)), min_le_left _ _⟩

/-- W7 sanity, noncrowded principals: the capped shell has norm at most `M_t`. -/
theorem norm_Ahat_le_of_not_crowded (i : X.ord.idx) (t : ShellIx X.aIdx) (hM : 0 ≤ tM P X i t)
    (hc : ¬ Crowded P X i) : ‖Ahat P X i t‖ ≤ tM P X i t := by
  unfold Ahat
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cap_mem P X i t hM).1]
  unfold cap
  simp only [hc, ↓reduceIte]
  split_ifs with h
  · rw [h, mul_zero]; exact hM
  · have hp : 0 < ‖A P X i t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    calc min 1 (tM P X i t / ‖A P X i t‖) * ‖A P X i t‖
        ≤ (tM P X i t / ‖A P X i t‖) * ‖A P X i t‖ := by gcongr; exact min_le_right _ _
      _ = tM P X i t := div_mul_cancel₀ _ hp.ne'

/-- (G) of amendment 2.10, crowded part: a shell of an admitted crowded principal is not capped
and has norm at most `S_t`. -/
theorem norm_Ahat_le_S {i : X.ord.idx} (hi : i ∈ short P X) (hc : Crowded P X i)
    {t : ShellIx X.aIdx} (ht : t ∈ shells X i) : ‖Ahat P X i t‖ ≤ tS P X i t := by
  have hadm : Admitted P X i := by
    by_contra h
    exact (Finset.mem_filter.1 hi).2 (Or.inr ⟨hc, h⟩)
  unfold Ahat cap
  simp only [hc, ↓reduceIte, Complex.ofReal_one, one_smul]
  exact (hadm t ht).2

/-- W7 sanity (restated for the amendment): every shell of a short principal has norm at most
`M_t` after the cap (noncrowded: the cap; crowded: admission, `S_t ≤ M_t`). -/
theorem norm_Ahat_le (hP : P.Valid) {i : X.ord.idx} (hi : i ∈ short P X)
    {t : ShellIx X.aIdx} (ht : t ∈ shells X i) (hM : 0 ≤ tM P X i t) :
    ‖Ahat P X i t‖ ≤ tM P X i t := by
  by_cases hc : Crowded P X i
  · refine (norm_Ahat_le_S P X hi hc ht).trans ?_
    have hγΓ : P.γ ≤ P.Γ := Real.rpow_le_rpow_of_exponent_ge hP.ε_pos hP.ε_lt_one.le (by linarith)
    have hγ : 0 ≤ P.γ := Real.rpow_nonneg hP.ε_pos.le _
    have hΓ : 0 < P.Γ := Real.rpow_pos_of_pos hP.ε_pos _
    have hw : 0 ≤ tWeight P X i t := by
      unfold tM Params.M at hM
      exact nonneg_of_mul_nonneg_left hM (pow_pos hΓ _)
    unfold tS tM Params.S Params.M
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ hγΓ _) hw
  · exact norm_Ahat_le_of_not_crowded P X i t hM hc

/-! ### W8–W9 -/

/-- One layer around a set of cells: the cells of the positive atoms meeting it. -/
def layer (K : Finset (Fin X.part.n)) : Finset (Fin X.part.n) :=
  K ∪ (univ.filter fun j => (X.atom j).IsPos ∧ ((X.atom j).book ∩ K).Nonempty).biUnion
    fun j => (X.atom j).book

/-- W8. The base `B_g` (two layers, `𝒜` frozen). -/
def base (i : X.ord.idx) : Finset (Fin X.part.n) := layer X (layer X (X.ord.entry i).book)

/-- W8 / W4′. The residual: `g^off + [Â_g, D]` for short `g`, the whole `F_g` for long `g`. -/
def R (i : X.ord.idx) : Op L :=
  if IsLong P X i then (X.ord.entry i).op else goff X i + comm (Aghat P X i) X.D

def Rweight (i : X.ord.idx) : ℝ :=
  if IsLong P X i then (X.ord.entry i).weight
  else P.Cres * (1 + (X.ord.entry i).grade) ^ 5 * (X.ord.entry i).weight

/-- W9. Seeds: selected records with a nonzero residual. -/
def seeds : Finset X.ord.idx := (sel P X).filter fun i => R P X i ≠ 0

/-! ### W10 words -/

/-- The accepted shells of the pass, `(g, t)` with `g` short. -/
def accSet : Finset (X.ord.idx × ShellIx X.aIdx) :=
  (short P X).biUnion fun i => (acc P X i).image fun t => (i, t)

abbrev AccIx := {x // x ∈ accSet P X}

/-- The seeds of words (spec W10): unselected `W`, `g^d`, `g^off`, `R_g`, long `g`. -/
inductive SeedKind where
  | unsel | diag | off | res | long
  deriving DecidableEq

def ValidSeed (s : X.ord.idx × SeedKind) : Prop :=
  match s.2 with
  | .unsel => s.1 ∉ sel P X
  | .diag => s.1 ∈ short P X
  | .off => s.1 ∈ short P X
  | .res => s.1 ∈ short P X ∧ s.1 ∈ seeds P X
  | .long => s.1 ∈ long P X ∧ s.1 ∈ seeds P X

abbrev Seed := {s : X.ord.idx × SeedKind // ValidSeed P X s}

/-- Seed operator. -/
def sOp (s : Seed P X) : Op L :=
  match s.1.2 with
  | .unsel => (X.ord.entry s.1.1).op
  | .diag => gd X s.1.1
  | .off => goff X s.1.1
  | .res => R P X s.1.1
  | .long => (X.ord.entry s.1.1).op

/-- Seed weight: `α`, `α`, `2α`, `C_res(1+p)^5 α`, `α`. -/
def sWeight (s : Seed P X) : ℝ :=
  match s.1.2 with
  | .off => 2 * (X.ord.entry s.1.1).weight
  | .res => Rweight P X s.1.1
  | _ => (X.ord.entry s.1.1).weight

/-- Seed booking: the base for pending seeds. -/
def sBook (s : Seed P X) : Finset (Fin X.part.n) :=
  match s.1.2 with
  | .res => base X s.1.1
  | .long => base X s.1.1
  | _ => (X.ord.entry s.1.1).book

/-- The coefficient of `ad_Â^m F_0`: `1/m!`, except `m/(m+1)!` for `g^off` and `1/(m+1)!` for `R`. -/
def coef (s : Seed P X) (m : ℕ) : ℝ :=
  match s.1.2 with
  | .off => m / (m + 1).factorial
  | .res => 1 / (m + 1).factorial
  | _ => 1 / m.factorial

/-- The bracket rule of W10: each shell shares a cell with the partial word before it. -/
def Retained (s : Seed P X) {m : ℕ} (w : Fin m → AccIx P X) : Prop :=
  ∀ i : Fin m, (tBook X (w i).1.1 (w i).1.2 ∩
    (sBook P X s ∪ (univ.filter fun j : Fin m => j < i).biUnion
      fun j => tBook X (w j).1.1 (w j).1.2)).Nonempty

/-- A word: a seed and `m ≥ 1` accepted shells, retained by the bracket rule. -/
abbrev Word := Σ m : ℕ, {w : Seed P X × (Fin m → AccIx P X) // 1 ≤ m ∧ Retained P X w.1 w.2}

/-- The nested commutator `ad_{Â_{t_m}} ⋯ ad_{Â_{t_1}} F_0`. -/
def nest {m : ℕ} (F₀ : Op L) (w : Fin m → AccIx P X) : Op L :=
  (List.ofFn w).foldl (fun Y t => comm (Ahat P X t.1.1 t.1.2) Y) F₀

def wOp (w : Word P X) : Op L := ((coef P X w.2.1.1 w.1 : ℝ) : ℂ) • nest P X (sOp P X w.2.1.1) w.2.1.2

def wGrade (w : Word P X) : ℕ :=
  (X.ord.entry w.2.1.1.1.1).grade + ∑ i, tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

/-- `α = c_m α_0 ∏ α_t`, `c_m = 2^m/m!`. -/
def wWeight (w : Word P X) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * sWeight P X w.2.1.1 *
    ∏ i, tWeight P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

def wBook (w : Word P X) : Finset (Fin X.part.n) :=
  sBook P X w.2.1.1 ∪ univ.biUnion fun i => tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2

/-! ### Output (spec 3.1, 3.2) -/

/-- 3.2. The physical generator `G_k = S* Â S`. -/
def gen : Op L := star (X.S : Op L) * Ahat_tot P X * (X.S : Op L)

/-- Each `Â_t` is skew. -/
theorem Ahat_skew (i : X.ord.idx) (t : ShellIx X.aIdx) : star (Ahat P X i t) = - Ahat P X i t :=
  real_smul_skew _ (antisym_skew _)

theorem Ahat_tot_skew : star (Ahat_tot P X) = - Ahat_tot P X :=
  sum_skew _ _ fun i _ => sum_skew _ _ fun t _ => Ahat_skew P X i t

/-- The generator is skew (each `Â_t` is a real multiple of an antisymmetrized operator). -/
theorem gen_skew : star (gen P X) = - gen P X := conj_skew _ _ (Ahat_tot_skew P X)

/-- `U ← e^{G} U`. -/
def newU : unitaryGroup (Config L) ℂ :=
  ⟨exp (gen P X) * (X.U : Op L),
    Submonoid.mul_mem _ (exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (gen_skew P X))) X.U.2⟩

/-- The new ordinary ledger `𝒢^w = W ∪ words`. -/
def ordW : Ledger L X.part.n where
  idx := {i // i ∉ sel P X} ⊕ Word P X
  entry
    | .inl i => X.ord.entry i.1
    | .inr w => ⟨wOp P X w, wGrade P X w, (X.ord.entry w.2.1.1.1.1).anchor, wWeight P X w,
        wBook P X w⟩

/-- The new pending stock `𝒬^w = 𝒬 ∪ {R_g ≠ 0}`. Old pending records (absent for forced births)
are conjugated whole by `e^Â` (decision D4). -/
def pendW : PLedger L X.part.n where
  idx := X.pend.idx ⊕ {i // i ∈ seeds P X}
  entry
    | .inl q => { X.pend.entry q with
        op := exp (Ahat_tot P X) * (X.pend.entry q).op * exp (-Ahat_tot P X) }
    | .inr i => ⟨⟨R P X i.1, (X.ord.entry i.1).grade, (X.ord.entry i.1).anchor, Rweight P X i.1,
        (X.ord.entry i.1).book⟩, base X i.1⟩

/-- W11. The promoted positive atom of a short `g`: `g^d` with `I⁰ = I(Σ_g)`. -/
def promote (i : X.ord.idx) : Atom L X.part.n :=
  ⟨gd X i, .pos (X.ord.entry i).grade (X.ord.entry i).anchor (X.ord.entry i).weight
    (X.part.phys (X.ord.entry i).book), (X.ord.entry i).book⟩

/-- **The intermediate state `𝔖^w`** (spec 3.1). -/
def interState : State L where
  k := X.k
  part := X.part
  isPart := X.isPart
  gate := X.gate
  U := newU P X
  plus := X.plus
  aIdx := X.aIdx ⊕ {i // i ∈ short P X}
  aFin := inferInstance
  atom
    | .inl j => X.atom j
    | .inr i => promote X i.1
  ord := ordW P X
  pend := pendW P X
  Npos := fun y p => X.Npos y p + ∑ i ∈ (short P X).filter
      (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), (X.ord.entry i).weight
  Nres := fun y p => X.Nres y p + ∑ i ∈ (seeds P X).filter
      (fun i => (X.ord.entry i).anchor = y ∧ (X.ord.entry i).grade = p), Rweight P X i

end Weak

/-- An intermediate state with its seed set and the seed of each word (input of a strong step,
Definition 4.1). -/
structure Inter (L : ℕ) where
  st : State L
  /-- `𝒮`, as pending indices. -/
  seeds : Set st.pend.idx
  /-- the pending record that seeded an ordinary record of `𝒢^w`, if any (for (S6)). -/
  wordSeed : st.ord.idx → Option st.pend.idx

namespace Weak
variable {L : ℕ} (P : Params) (X : State L)

/-- **The weak pass** (spec §3): the intermediate state, the seed set, the seeds of words. -/
def out : Inter L where
  st := interState P X
  seeds := Set.range fun i : {i // i ∈ seeds P X} => (Sum.inr i : (pendW P X).idx)
  wordSeed
    | .inl _ => none
    | .inr w =>
      match h : w.2.1.1.1.2 with
      | .res => some (Sum.inr ⟨w.2.1.1.1.1, by
          have hv := w.2.1.1.2; simp only [ValidSeed, h] at hv; exact hv.2⟩)
      | .long => some (Sum.inr ⟨w.2.1.1.1.1, by
          have hv := w.2.1.1.2; simp only [ValidSeed, h] at hv; exact hv.2⟩)
      | _ => none

end Weak


/-! ### Crowding amendment: 2.2.1 and the reduction to the spec at `k_c = ⊤` -/

namespace Weak
variable {L : ℕ} (P : Params) (X : State L)

theorem not_crowded_of_top (h : P.kc = ⊤) (i : X.ord.idx) : ¬ Crowded P X i := by
  rintro ⟨hk, -⟩; rw [h] at hk; simp at hk

theorem reset_of_not_crowded {i : X.ord.idx} (h : ¬ Crowded P X i) :
    reset P X i = (X.ord.entry i).grade := by
  unfold reset; simp only [h, ↓reduceIte]

theorem reset_of_crowded {i : X.ord.idx} (h : Crowded P X i) :
    reset P X i = max (((X.ord.entry i).book.card + P.s - 1) / P.s) (P.ashell X.k) := by
  unfold reset; simp only [h, ↓reduceIte]

/-- **Reduction (`k_c = ⊤`)**: `P_g = n`. -/
theorem reset_of_top (h : P.kc = ⊤) (i : X.ord.idx) : reset P X i = (X.ord.entry i).grade :=
  reset_of_not_crowded P X (not_crowded_of_top P X h i)

/-- **Reduction (`k_c = ⊤`)**: the shell grade of W5. -/
theorem tGrade_of_top (h : P.kc = ⊤) (i : X.ord.idx) (t : ShellIx X.aIdx) :
    tGrade P X i t = (X.ord.entry i).grade + (t.conns.map fun j => (X.atom j).grade).sum := by
  unfold tGrade; rw [reset_of_top P X h]

/-- **Reduction (`k_c = ⊤`)**: refused = physically long (W2, W4′). -/
theorem isLong_of_top (h : P.kc = ⊤) (i : X.ord.idx) :
    IsLong P X i ↔
      P.Cph * (X.ord.entry i).grade < ((X.part.phys (X.ord.entry i).book).card : ℝ) := by
  unfold IsLong IsLongPhys
  have := not_crowded_of_top P X h i
  tauto

/-- `⌈c/s⌉ ≤ m ↔ c ≤ s m` in the form used by 2.2.1. -/
theorem ceilDiv_le_iff {c s m : ℕ} (hs : 0 < s) : (c + s - 1) / s ≤ m ↔ c ≤ s * m := by
  rw [Nat.div_le_iff_le_mul_add_pred hs]
  have := Nat.mul_comm m s
  constructor <;> intro h <;> omega

theorem le_ceilDiv {c s : ℕ} (hs : 0 < s) : c ≤ s * ((c + s - 1) / s) :=
  (ceilDiv_le_iff hs).1 le_rfl

/-- **2.2.1** for crowded `g` of grade `n ≥ a_k`: `P_g ≤ ⌊β n⌋`. -/
theorem reset_le_floor (hP : P.Valid) {i : X.ord.idx} (hc : Crowded P X i)
    (hn : P.a X.k ≤ (X.ord.entry i).grade) :
    reset P X i ≤ ⌊P.β * (X.ord.entry i).grade⌋₊ := by
  rw [reset_of_crowded P X hc]
  refine max_le ((ceilDiv_le_iff (by have := hP.three_le_s; omega)).2 hc.2) ?_
  rw [P.ashell_of_le hc.1]
  apply Nat.floor_le_floor
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hP.β_pos.le

/-- **2.2.1** `P_g ≤ n` (for a record of grade `n ≥ a_k`, e.g. a selected one). -/
theorem reset_le_grade (hP : P.Valid) {i : X.ord.idx} (hn : P.a X.k ≤ (X.ord.entry i).grade) :
    reset P X i ≤ (X.ord.entry i).grade := by
  by_cases hc : Crowded P X i
  · refine (reset_le_floor P X hP hc hn).trans (Nat.floor_le_of_le ?_)
    have : (0 : ℝ) ≤ (X.ord.entry i).grade := Nat.cast_nonneg _
    nlinarith [hP.β_lt_one]
  · rw [reset_of_not_crowded P X hc]

/-- **2.2.1** for crowded `g`: `a′_k = ⌊β a_k⌋ ≤ P_g`. -/
theorem ashell_le_reset {i : X.ord.idx} (hc : Crowded P X i) : P.ashell X.k ≤ reset P X i := by
  rw [reset_of_crowded P X hc]; exact le_max_right _ _

/-- **2.2.1** + (Sch): `a′_k ≤ P_g` for every record of grade `n ≥ a_k` (noncrowded: `a′_k ≤ a_k ≤ n`). -/
theorem ashell_le_reset' (hP : P.Valid) {i : X.ord.idx} (hn : P.a X.k ≤ (X.ord.entry i).grade) :
    P.ashell X.k ≤ reset P X i := by
  by_cases hc : Crowded P X i
  · exact ashell_le_reset P X hc
  · rw [reset_of_not_crowded P X hc]; exact (Params.ashell_le_a hP X.k).trans hn

theorem reset_le_tGrade (i : X.ord.idx) (t : ShellIx X.aIdx) : reset P X i ≤ tGrade P X i t :=
  Nat.le_add_right _ _

/-- **2.2.1** `|Σ_g| ≤ s P_g` (noncrowded: from (J3), `hJ3`). -/
theorem card_book_le_reset (i : X.ord.idx)
    (hJ3 : (X.ord.entry i).book.card ≤ P.s * (X.ord.entry i).grade) :
    (X.ord.entry i).book.card ≤ P.s * reset P X i := by
  by_cases hc : Crowded P X i
  · rw [reset_of_crowded P X hc]
    rcases Nat.eq_zero_or_pos P.s with hs | hs
    · have := hc.2; rw [hs] at this ⊢; simpa using this
    exact (le_ceilDiv hs).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  · rwa [reset_of_not_crowded P X hc]

end Weak

end PX
