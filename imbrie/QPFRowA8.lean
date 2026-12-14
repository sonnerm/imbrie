import imbrie.QPFRowII
import imbrie.QUBxRowsRef
import imbrie.QUO2bAlign
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QUO2aRun
import imbrie.I1Gate

/-! # QPFRowA8 · A8 (gate ⇒ gap) at the generic formal row and at `rowII`

Round of 2026-12-08 (log `QP_FROWA8_log.md`). The Type II-only obligation A8 of `QPFRow`: on our rows the tested
births (the births of `c.piv`) have gate `= 1` on `D_c` (`QPFRow.domGated_rowII`), and the endpoint bound needs a
gap at tested births (`QPFRow.TestGapG ρ c`).

**What the gate is** (`I1WRun.birthGate`, stored by `I1WRun.setGates` in `wStepC`): `χ_B = ϑ(𝖲_B)`,
`𝖲_B = Σ_y Σ_{a ≠ a'} f_{p_B}((λ^y_a − λ^y_{a'})/g_B)` over the slices `y` of the birth matrix
`RS.birthOp P Z C B` at the state `Z = zG ρ x k` after the completed pass of the birth's clock `k`, with
`g_B = r_{Q_B}(x) ε^{κ_B a_{k+1}} / 2` (`I1WRun.gB`; the PX clock of `Z` is `k + 1` at `rowII`). The run
parameters fix only `ϑ = 0` on `[1/2, ∞)` and `ϑ = 1` on `(−∞, 1/4]` (`I1FRun.Params.ϑ_zero`, `ϑ_one`).

**Results.**
* §1 (gate algebra): `χ = 1` ⇒ every gap `> g` (`gap_of_gate_one`), sharper `((Δ/g))^{2p} > 3`
  (`three_lt_of_gate_one`), and `g ≠ 0` when the block has two levels (`gate_ne_one_of_g_zero`). Sharpness:
  `gate_one_not_two` — an admissible `ϑ`, `p = p_B = 2`, one block, two levels, gap `3g/2`, gate `1`: the
  gate does NOT deliver factor `2` (Type I's `GapOK`).
* §2 (the stored gate): `gt_runG_succ` — the gate stored at `B` after the clock is the gate of the birth,
  provided no other birth of that clock has the same quantum interval (`UniqB`; `setGates` is a `foldl` of
  `Function.update` keyed by `B`, the last birth with interval `B` wins).
* §3 (A8 at a generic row): `gapC_one_of_gate` (pointwise: at every input `x` the gate of `x`'s run gives the
  gap of `x`'s run), `gB_pos_of_gate` (`0 < g_B` from the gate when `ε ≥ 0` and `clip B ≠ ∅`), `a8G_one`
  (`QPFRow.A8G ρ 1` under `UniqB` and `0 < g_B`), and the domain-parametrised forms `A8D`, `TestGapD`.
* §4 (`rowII`): `testGap_rowII_one`, `testGapD_rowII_one` (any `D ⊆ D_c`).
* §5 (the normalised gap): `gap_norm_rowII` — every gap `> (1/2) ε^{κ_B a_{k+1}} |x_k|` for every coordinate
  `k` on a site of the birth box (`QUBxRowsRef.bbox`), i.e. `cg = 1/2` per unit of the block's sup norm;
  NOT `cg ≥ 1`.
* §6 (persistence): `gap_persist` (Weyl): gaps `≥ δ` of `A` give gaps `≥ δ − 2‖A' − A‖` of `A'`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QUO2aRun QPFRow

namespace QPFRowA8

/-! ## 1. Gate algebra -/

section Gate
open I1Gate
variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-- The two terms of a pair `a ≠ a'` of one block are bounded by `𝖲`. -/
theorem pair_le_gateSum (p : ℕ) (g : ℝ) (lam : ι → d → ℝ) (y : ι) {a a' : d} (haa : a ≠ a') :
    fp p ((lam y a - lam y a') / g) + fp p ((lam y a' - lam y a) / g) ≤ gateSum p g lam := by
  have hF : ∀ y a a', 0 ≤ fp p ((lam y a - lam y a') / g) := fun _ _ _ => fp_nonneg _ _
  have hin : ∀ y a, 0 ≤ ∑ b ∈ Finset.univ.erase a, fp p ((lam y a - lam y b) / g) :=
    fun y a => Finset.sum_nonneg fun b _ => hF y a b
  have h3 : fp p ((lam y a - lam y a') / g) ≤
      ∑ b ∈ Finset.univ.erase a, fp p ((lam y a - lam y b) / g) :=
    Finset.single_le_sum (f := fun b => fp p ((lam y a - lam y b) / g)) (fun b _ => hF y a b)
      (Finset.mem_erase.2 ⟨haa.symm, Finset.mem_univ _⟩)
  have h4 : fp p ((lam y a' - lam y a) / g) ≤
      ∑ b ∈ Finset.univ.erase a', fp p ((lam y a' - lam y b) / g) :=
    Finset.single_le_sum (f := fun b => fp p ((lam y a' - lam y b) / g)) (fun b _ => hF y a' b)
      (Finset.mem_erase.2 ⟨haa, Finset.mem_univ _⟩)
  have h5 : (∑ b ∈ Finset.univ.erase a, fp p ((lam y a - lam y b) / g)) +
      ∑ b ∈ Finset.univ.erase a', fp p ((lam y a' - lam y b) / g) ≤
      ∑ c, ∑ b ∈ Finset.univ.erase c, fp p ((lam y c - lam y b) / g) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun c => ∑ b ∈ Finset.univ.erase c, fp p ((lam y c - lam y b) / g))
      (Finset.subset_univ {a, a'}) (fun c _ _ => hin y c)
    rwa [Finset.sum_pair haa] at h
  have h6 : ∑ c, ∑ b ∈ Finset.univ.erase c, fp p ((lam y c - lam y b) / g) ≤ gateSum p g lam :=
    Finset.single_le_sum
      (f := fun y => ∑ c, ∑ b ∈ Finset.univ.erase c, fp p ((lam y c - lam y b) / g))
      (fun y _ => Finset.sum_nonneg fun c _ => hin y c) (Finset.mem_univ y)
  linarith

/-- `𝖲 < 1/2` when `ϑ(𝖲) = 1` and `ϑ = 0` on `[1/2, ∞)`. -/
theorem gateSum_lt_half_of_gate_one {ϑ : ℝ → ℝ} (hϑ : ∀ s, 1 / 2 ≤ s → ϑ s = 0) {s : ℝ}
    (h1 : ϑ s = 1) : s < 1 / 2 := by
  by_contra hc
  rw [hϑ s (not_lt.1 hc)] at h1
  exact zero_ne_one h1

/-- **(G) at gate one**: `ϑ(𝖲) = 1` and `g > 0` give every gap `> g`. -/
theorem gap_of_gate_one {ϑ : ℝ → ℝ} (hϑ : ∀ s, 1 / 2 ≤ s → ϑ s = 0) (p : ℕ) {g : ℝ} (hg : 0 < g)
    (lam : ι → d → ℝ) (h1 : ϑ (gateSum p g lam) = 1) :
    ∀ y a a', a ≠ a' → g < |lam y a - lam y a'| :=
  gap_of_gate_pos p hg lam ϑ hϑ (by rw [h1]; exact one_pos)

/-- **The sharp form**: `ϑ(𝖲) = 1` gives `(Δ/g)^{2p} > 3` for every gap `Δ`, i.e. `|Δ| > 3^{1/(2p)} g`. Nothing
better holds for every admissible `ϑ` (`gate_one_not_two`). -/
theorem three_lt_of_gate_one {ϑ : ℝ → ℝ} (hϑ : ∀ s, 1 / 2 ≤ s → ϑ s = 0) (p : ℕ) (g : ℝ)
    (lam : ι → d → ℝ) (h1 : ϑ (gateSum p g lam) = 1) :
    ∀ y a a', a ≠ a' → 3 < ((lam y a - lam y a') / g) ^ (2 * p) := by
  intro y a a' haa
  have hs := gateSum_lt_half_of_gate_one hϑ h1
  have hp := pair_le_gateSum p g lam y haa
  have hsym : fp p ((lam y a' - lam y a) / g) = fp p ((lam y a - lam y a') / g) := by
    unfold fp
    rw [show (lam y a' - lam y a) / g = -((lam y a - lam y a') / g) by ring, pow_mul, pow_mul, neg_sq]
  rw [hsym] at hp
  have hlt : fp p ((lam y a - lam y a') / g) < 1 / 4 := by linarith
  unfold fp at hlt
  have hd := den_pos p ((lam y a - lam y a') / g)
  rw [div_lt_div_iff₀ hd (by norm_num)] at hlt
  linarith

/-- With `g = 0` every term of `𝖲` is `f_p(0)`, so `𝖲` is the sum of the constant spectrum at `g = 1`. -/
theorem gateSum_zero_g (p : ℕ) (lam : ι → d → ℝ) :
    gateSum p 0 lam = gateSum p 1 (fun (_ : ι) (_ : d) => (0 : ℝ)) := by
  simp only [gateSum, div_zero, sub_self, zero_div]

/-- **The gate is closed at `g = 0`** as soon as one block has two levels. -/
theorem gate_ne_one_of_g_zero {ϑ : ℝ → ℝ} (hϑ : ∀ s, 1 / 2 ≤ s → ϑ s = 0) (p : ℕ) (lam : ι → d → ℝ)
    (y : ι) {a a' : d} (haa : a ≠ a') : ϑ (gateSum p 0 lam) ≠ 1 := by
  rw [gateSum_zero_g]
  have h := one_le_gateSum p one_pos (fun (_ : ι) (_ : d) => (0 : ℝ)) (y := y) haa (by simp)
  rw [hϑ _ (by linarith)]
  exact zero_ne_one

/-- `p_B = 2` for one block and two levels (`I1Gate`'s `example`, as a theorem). -/
theorem pB_one_two : pB 1 2 = 2 := by
  have h8 : Real.log ((4 * (1 * (2 * (2 - 1))) : ℕ) : ℝ) = 3 * Real.log 2 := by
    rw [show (((4 * (1 * (2 * (2 - 1))) : ℕ) : ℝ)) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h32 : 3 * Real.log 2 / (2 * Real.log 2) = 3 / 2 := by
    field_simp
  have hc : ⌈(3 / 2 : ℝ)⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  unfold pB
  rw [h8, h32, hc]
  rfl

/-- An admissible gate function: `1` below `1/2`, `0` from `1/2` on. -/
def ϑhalf (s : ℝ) : ℝ := if s < 1 / 2 then 1 else 0

theorem ϑhalf_zero : ∀ s, 1 / 2 ≤ s → ϑhalf s = 0 := fun s hs => by
  unfold ϑhalf
  split_ifs with h'
  · exact absurd h' (not_lt.2 hs)
  · rfl

theorem ϑhalf_one : ∀ s, s ≤ 1 / 4 → ϑhalf s = 1 := fun s hs => by
  have : s < 1 / 2 := by linarith
  unfold ϑhalf
  split_ifs with h'
  · rfl
  · exact absurd this h'

/-- **Sharpness: the gate does not deliver factor `2`.** For the admissible `ϑhalf` (`ϑ = 0` on `[1/2, ∞)`,
`ϑ = 1` on `(−∞, 1/4]`), one block of two levels `0, 3/2`, `g = 1` and `p = p_B(1, 2)`, the gate is `1` while
the gap `3/2` is `< 2 g`. -/
theorem gate_one_not_two :
    ϑhalf (gateSum (pB (Fintype.card (Fin 1)) (Fintype.card (Fin 2))) 1
        (fun (_ : Fin 1) => ![(0 : ℝ), 3 / 2])) = 1 ∧
      |(![(0 : ℝ), 3 / 2] 0) - ![(0 : ℝ), 3 / 2] 1| < 2 * 1 := by
  simp only [Fintype.card_fin]
  rw [pB_one_two, gateSum_one_two]
  refine ⟨?_, by norm_num⟩
  have h : fp 2 (((![(0 : ℝ), 3 / 2] 0) - ![(0 : ℝ), 3 / 2] 1) / 1) +
      fp 2 (((![(0 : ℝ), 3 / 2] 1) - ![(0 : ℝ), 3 / 2] 0) / 1) < 1 / 2 := by
    simp only [fp, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  simp only [ϑhalf, h, ↓reduceIte]

end Gate

/-! ## 2. The stored gate is the gate of the birth -/

section Store

theorem foldl_update_of_ne {α β δ : Type*} [DecidableEq α] (key : δ → α) (f : δ → β) (k : α) :
    ∀ (bs : List δ) (g0 : α → β), (∀ q ∈ bs, key q ≠ k) →
      (bs.foldl (fun g q => Function.update g (key q) (f q)) g0) k = g0 k
  | [], _, _ => rfl
  | a :: t, g0, h => by
    rw [List.foldl_cons, foldl_update_of_ne key f k t _ (fun q hq => h q (List.mem_cons_of_mem a hq)),
      Function.update_of_ne (h a List.mem_cons_self).symm]

theorem foldl_update_of_mem {α β δ : Type*} [DecidableEq α] (key : δ → α) (f : δ → β) (q : δ) :
    ∀ (bs : List δ) (g0 : α → β), q ∈ bs → (∀ q' ∈ bs, key q' = key q → q' = q) →
      (bs.foldl (fun g q => Function.update g (key q) (f q)) g0) (key q) = f q
  | [], _, hq, _ => absurd hq List.not_mem_nil
  | a :: t, g0, hq, hu => by
    rw [List.foldl_cons]
    by_cases ht : q ∈ t
    · exact foldl_update_of_mem key f q t _ ht (fun q' hq' => hu q' (List.mem_cons_of_mem a hq'))
    · have hqa : q = a := by
        rcases List.mem_cons.1 hq with h | h
        · exact h
        · exact absurd h ht
      rw [foldl_update_of_ne key f (key q) t _ (fun q' hq' he => ht (hu q' (List.mem_cons_of_mem a hq') he ▸ hq')),
        hqa, Function.update_self]

variable (ρ : FormalRow)

/-- **No other birth of the clock has the birth's quantum interval** (the gate table is keyed by `B`). -/
def UniqB (b : Bix) : Prop := ∀ q ∈ I1OpRun.birthsAt ρ.hist b.1, q.2.1 = b.2.2.1 → q = b.2

/-- **The gate read by `GateG` is the gate of the birth** at the state `zG ρ x b.1`. -/
theorem gt_runG_succ (x : ρ.κ → ℝ) (b : Bix) (hb : b.2 ∈ I1OpRun.birthsAt ρ.hist b.1)
    (hU : UniqB ρ b) :
    (runG ρ (ownG ρ x) (fun _ _ => false) x (b.1 + 1)).gt b.2.2.1 =
      I1WRun.birthGate (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 := by
  unfold zG
  rw [runG_own, runG_own]
  show I1WRun.setGates (W ρ x) (ρ.emb x) 0 _ _ (I1OpRun.birthsAt ρ.hist b.1) b.2.2.1 = _
  unfold I1WRun.setGates
  exact foldl_update_of_mem (fun q : PP.Iv × PP.Iv × PP.Iv => q.2.1) _ b.2 _ _ hb hU

end Store

/-! ## 3. A8 at a generic row -/

section Generic
variable (ρ : FormalRow)

/-- `g_B` of the birth `b` at the input `x` (the scale of `GapC`). -/
abbrev gBG (x : ρ.κ → ℝ) (b : Bix) : ℝ :=
  I1WRun.gB (W ρ x) (ρ.emb x) 0 ρ.L (zG ρ x b.1).st.k b.2.2.2

/-- The gate value of `GateG` is `ϑ(𝖲_B)` at `g_B`. -/
theorem gate_eq (x : ρ.κ → ℝ) (b : Bix) (hb : b.2 ∈ I1OpRun.birthsAt ρ.hist b.1) (hU : UniqB ρ b) :
    ((runG ρ (ownG ρ x) (fun _ _ => false) x (b.1 + 1)).gt b.2.2.1).1 =
      ρ.par'.ϑ (I1Gate.gateSum (I1FRun.pGate (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2 \ clip ρ.L b.2.2.1))
        (gBG ρ x b) (I1WRun.lam (birthOp (W ρ x).P (zG ρ x b.1) b.2.1 b.2.2.1) (clip ρ.L b.2.2.1)
          (clip ρ.L b.2.2.2))) := by
  rw [gt_runG_succ ρ x b hb hU]
  rfl

/-- **A8, pointwise**: at every input `x`, gate `1` of the birth `b` in `x`'s run and `g_B > 0` give every
slice gap of `b`'s birth matrix in `x`'s run `> g_B`, hence `GapC … 1`. -/
theorem gapC_one_of_gate (x : ρ.κ → ℝ) (b : Bix) (hb : b ∈ bixG ρ) (hU : UniqB ρ b)
    (hpos : 0 < gBG ρ x b) (hG : GateG ρ x b) :
    GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 1 := by
  have hb2 := ((mem_bixG ρ).1 hb).2
  unfold GateG at hG
  rw [gate_eq ρ x b hb2 hU] at hG
  refine ⟨hpos, fun y a a' haa => ?_⟩
  have h := gap_of_gate_one ρ.par'.ϑ_zero _ hpos _ hG y a a' haa
  rw [one_mul]
  exact h.le

/-- **The sharp pointwise form**: `(Δ/g_B)^{2 p_B} > 3` for every slice gap `Δ`. -/
theorem three_lt_of_gate (x : ρ.κ → ℝ) (b : Bix) (hb : b ∈ bixG ρ) (hU : UniqB ρ b) (hG : GateG ρ x b) :
    ∀ y a a', a ≠ a' → 3 <
      ((I1WRun.lam (birthOp (W ρ x).P (zG ρ x b.1) b.2.1 b.2.2.1) (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y a -
        I1WRun.lam (birthOp (W ρ x).P (zG ρ x b.1) b.2.1 b.2.2.1) (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y a') /
          gBG ρ x b) ^ (2 * I1FRun.pGate (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2 \ clip ρ.L b.2.2.1)) := by
  unfold GateG at hG
  rw [gate_eq ρ x b ((mem_bixG ρ).1 hb).2 hU] at hG
  exact three_lt_of_gate_one ρ.par'.ϑ_zero _ _ _ hG

/-- `g_B ≥ 0` when `ε ≥ 0` (`r_Q` is a square root). -/
theorem gBG_nonneg (x : ρ.κ → ℝ) (b : Bix) (hε : 0 ≤ (ρ.F.P ρ.γ).ε) : 0 ≤ gBG ρ x b := by
  unfold gBG I1WRun.gB
  have hr : 0 ≤ rad (ρ.emb x) (I1WRun.boxS (W ρ x).bp (W ρ x).P 0 ρ.L (zG ρ x b.1).st.k b.2.2.2) :=
    Real.sqrt_nonneg _
  have he : 0 ≤ (W ρ x).P.ε ^ ((W ρ x).bp.κB * ((W ρ x).P.a (zG ρ x b.1).st.k : ℝ)) :=
    Real.rpow_nonneg hε _
  positivity

/-- **`g_B > 0` from the gate**: with `ε ≥ 0` and `B ∩ Λ ≠ ∅`, gate `1` forces `g_B ≠ 0` (at `g = 0` every
term of `𝖲` is `f_p(0) = 1`, `𝖲 ≥ 1`, `ϑ(𝖲) = 0`). So the gate also certifies `r_{Q_B}(x) > 0`. -/
theorem gB_pos_of_gate (x : ρ.κ → ℝ) (b : Bix) (hb : b ∈ bixG ρ) (hU : UniqB ρ b)
    (hε : 0 ≤ (ρ.F.P ρ.γ).ε) (hB : (clip ρ.L b.2.2.1).Nonempty) (hG : GateG ρ x b) : 0 < gBG ρ x b := by
  rcases (gBG_nonneg ρ x b hε).lt_or_eq with h | h
  · exact h
  · exfalso
    unfold GateG at hG
    rw [gate_eq ρ x b ((mem_bixG ρ).1 hb).2 hU, ← h] at hG
    obtain ⟨i, hi⟩ := hB
    have hne : (fun _ => 0 : BHFibers.Inside (clip ρ.L b.2.2.1)) ≠ fun _ => 1 := by
      intro he
      have := congrFun he ⟨i, hi⟩
      exact absurd this (by decide)
    exact gate_ne_one_of_g_zero ρ.par'.ϑ_zero _ _ (fun _ => 0) hne hG

/-- **The positivity hypothesis of A8** (`GapC` asks `g_B > 0`; the gate gives it when `B ∩ Λ ≠ ∅` and `ε ≥ 0`,
`posG_of_eps`). -/
def PosG (D : Set (ρ.κ → ℝ)) : Prop := ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → 0 < gBG ρ x b

/-- Every tested birth has a unique quantum interval at its clock. -/
def UniqT : Prop := ∀ b ∈ bixG ρ, ρ.tst b → UniqB ρ b

/-- **A8 on a domain `D`** (the domain-parametrised `A8G`: `A8G ρ c ↔ A8D ρ ρ.dom c`). -/
def A8D (D : Set (ρ.κ → ℝ)) (c : ℝ) : Prop :=
  ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GateG ρ x b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 c

/-- **The gap test on a domain `D`** (`TestGapG ρ c ↔ TestGapD ρ ρ.dom c`). -/
def TestGapD (D : Set (ρ.κ → ℝ)) (c : ℝ) : Prop :=
  ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 c

theorem a8G_iff (c : ℝ) : A8G ρ c ↔ A8D ρ ρ.dom c := Iff.rfl

theorem testGapG_iff (c : ℝ) : TestGapG ρ c ↔ TestGapD ρ ρ.dom c := Iff.rfl

theorem posG_of_eps (D : Set (ρ.κ → ℝ)) (hU : UniqT ρ) (hε : 0 ≤ (ρ.F.P ρ.γ).ε)
    (hB : ∀ b ∈ bixG ρ, ρ.tst b → (clip ρ.L b.2.2.1).Nonempty)
    (hG : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GateG ρ x b) : PosG ρ D :=
  fun x hx b hb ht => gB_pos_of_gate ρ x b hb (hU b hb ht) hε (hB b hb ht) (hG x hx b hb ht)

/-- **A8 at factor `1` on any domain**, from `UniqT` and `PosG`. -/
theorem a8D_one (D : Set (ρ.κ → ℝ)) (hU : UniqT ρ) (hP : PosG ρ D) : A8D ρ D 1 :=
  fun x hx b hb ht hG => gapC_one_of_gate ρ x b hb (hU b hb ht) (hP x hx b hb ht) hG

/-- **`QPFRow.A8G ρ 1`** (the generic statement as written), from `UniqT` and `PosG` on `dom`. -/
theorem a8G_one (hU : UniqT ρ) (hP : PosG ρ ρ.dom) : A8G ρ 1 := a8D_one ρ ρ.dom hU hP

/-- The gate-checked domains give the gap test on `D` at factor `1`. -/
theorem testGapD_one (D : Set (ρ.κ → ℝ)) (hU : UniqT ρ) (hε : 0 ≤ (ρ.F.P ρ.γ).ε)
    (hB : ∀ b ∈ bixG ρ, ρ.tst b → (clip ρ.L b.2.2.1).Nonempty)
    (hG : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GateG ρ x b) : TestGapD ρ D 1 :=
  fun x hx b hb ht => a8D_one ρ D hU (posG_of_eps ρ D hU hε hB hG) x hx b hb ht (hG x hx b hb ht)

end Generic

/-! ## 4. At `rowII` -/

section RowII
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

/-- **`TestGapG (rowII …) 1`** (A8 at factor `1` on `D_c`), from `UniqT` and `0 ≤ ε`, `B ∩ Λ ≠ ∅` at the tested
births. -/
theorem testGap_rowII_one (hϑ : T.ϑ = T.fp.ϑ) (h : KRow) (hU : UniqT (rowII T F γ L e c h))
    (hε : 0 ≤ (F.P γ).ε)
    (hB : ∀ b ∈ bixG (rowII T F γ L e c h), bixRec b ∈ c.piv → (clip L b.2.2.1).Nonempty) :
    TestGapG (rowII T F γ L e c h) 1 :=
  testGap_rowII_of_A8 hϑ h (a8G_one _ hU (posG_of_eps _ _ hU hε hB
    (fun x hx b hb ht => domGated_rowII hϑ h x hx b hb ht)))

/-- **The gap test on any `D ⊆ D_c`** at factor `1` (the domain-parametrised form for a restricted domain). -/
theorem testGapD_rowII_one (hϑ : T.ϑ = T.fp.ϑ) (h : KRow) (D : Set (crd (QuC e) → ℝ))
    (hD : D ⊆ QPBXTCCertP.domR T F γ L e c) (hU : UniqT (rowII T F γ L e c h)) (hε : 0 ≤ (F.P γ).ε)
    (hB : ∀ b ∈ bixG (rowII T F γ L e c h), bixRec b ∈ c.piv → (clip L b.2.2.1).Nonempty) :
    TestGapD (rowII T F γ L e c h) D 1 :=
  testGapD_one _ D hU hε hB (fun x hx b hb ht => domGated_rowII hϑ h x (hD hx) b hb ht)

end RowII

/-! ## 5. The normalised gap at `rowII`: `cg = 1/2` per unit of the sup norm -/

section Norm

/-- Every coordinate of a site of `Q` is bounded by the coordinate radius `r_Q`. -/
theorem abs_rd_le_radius (Q : Birth.Geometry.Ival) (ω : Disorder) {z : ℤ} (hz : z ∈ Q.sites)
    (a : Fin 3) : |QPT2Moment.rd ω (z, a)| ≤ Birth.Records.radius Q ω := by
  unfold Birth.Records.radius
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hs : ∀ x ∈ Q.sites, 0 ≤ field ω x ^ 2 + transverse ω x ^ 2 := fun _ _ => by positivity
  have hb : ∀ k ∈ Finset.Icc (Q.lo - 1) Q.hi, 0 ≤ bond ω k ^ 2 := fun _ _ => by positivity
  have hS := Finset.single_le_sum hs hz
  have hB0 : 0 ≤ ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2 := Finset.sum_nonneg hb
  have hS0 : 0 ≤ ∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) := Finset.sum_nonneg hs
  have hzI : z ∈ Finset.Icc (Q.lo - 1) Q.hi := by
    have := Finset.mem_Icc.1 hz
    exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
  have hB1 := Finset.single_le_sum hb hzI
  unfold QPT2Moment.rd
  simp only
  split_ifs
  · nlinarith [sq_nonneg (transverse ω z)]
  · nlinarith [sq_nonneg (field ω z)]
  · linarith

/-- The left boundary bond `(−1, 2)` is bounded by `r_Q` when `Q` contains site `0`: the radius reads the bonds
`Q.lo − 1 … Q.hi`. -/
theorem abs_rd_edge_le_radius (Q : Birth.Geometry.Ival) (ω : Disorder) (h0 : (0 : ℤ) ∈ Q.sites) :
    |QPT2Moment.rd ω ((-1 : ℤ), 2)| ≤ Birth.Records.radius Q ω := by
  unfold Birth.Records.radius
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hs : ∀ x ∈ Q.sites, 0 ≤ field ω x ^ 2 + transverse ω x ^ 2 := fun _ _ => by positivity
  have hb : ∀ k ∈ Finset.Icc (Q.lo - 1) Q.hi, 0 ≤ bond ω k ^ 2 := fun _ _ => by positivity
  have hS0 : 0 ≤ ∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) := Finset.sum_nonneg hs
  have hzI : (-1 : ℤ) ∈ Finset.Icc (Q.lo - 1) Q.hi := by
    have := Finset.mem_Icc.1 h0
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hB1 := Finset.single_le_sum hb hzI
  unfold QPT2Moment.rd
  simp only [show ((2 : Fin 3) = 0) = False from by decide, show ((2 : Fin 3) = 1) = False from by decide,
    ite_false]
  linarith

/-- **The own core block after repair R1** (`QR_M11W_log.md`): a coordinate on a site of `Q`, or the left
boundary bond `(−1, 2)` when `Q` contains site `0`, is bounded by `r_Q`. -/
theorem abs_rd_le_radius_R1 (Q : Birth.Geometry.Ival) (ω : Disorder) (p : ℤ × Fin 3)
    (hp : p.1 ∈ Q.sites ∨ (p = ((-1 : ℤ), 2) ∧ (0 : ℤ) ∈ Q.sites)) :
    |QPT2Moment.rd ω p| ≤ Birth.Records.radius Q ω := by
  rcases hp with h | ⟨rfl, h0⟩
  · exact abs_rd_le_radius Q ω h p.2
  · exact abs_rd_edge_le_radius Q ω h0

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

/-- At `rowII` the post-pass state of clock `j` has PX clock `j + 1`. -/
theorem zG_k_rowII (h : KRow) (x : crd (QuC e) → ℝ) (j : ℕ) :
    (zG (rowII T F γ L e c h) x j).st.k = j + 1 := by
  show (runG (rowII T F γ L e c h) (ownG _ x) (fun _ _ => false) x j).Y.st.k = j + 1
  rw [runG_own, QPRLBox.clock_wRunC]
  have h1 : (start (rowII T F γ L e c h) x).st.k = 1 := rfl
  omega

/-- **The normalised gap delivered by the gate at `rowII`**: for every coordinate `k` of the sample on a site of
the birth box `bbox F γ L b.1 S` (the pivot block of a core own block, `CoreOwnAtP`), every slice gap of the
birth matrix exceeds `(1/2) ε^{κ_B a_{b.1+1}} |x_k|` (`κ_B = F.bp.κB`). So per unit of the block's sup norm the
gate gives `cg = 1/2` (sharper: `3^{1/(2 p_B)}/2 < 1`, `three_lt_of_gate`, `gate_one_not_two`), not `cg ≥ 1`. -/
theorem gap_norm_rowII (h : KRow) (x : crd (QuC e) → ℝ) (b : Bix) (hb : b ∈ bixG (rowII T F γ L e c h))
    (hU : UniqB (rowII T F γ L e c h) b) (hε : 0 ≤ (F.P γ).ε)
    (hpos : 0 < gBG (rowII T F γ L e c h) x b) (hG : GateG (rowII T F γ L e c h) x b)
    (k : crd (QuC e)) (hk : k.1.1 ∈ QUBxRowsRef.bbox F γ L b.1 b.2.2.2 ∨
      (k.1 = ((-1 : ℤ), 2) ∧ (0 : ℤ) ∈ QUBxRowsRef.bbox F γ L b.1 b.2.2.2)) :
    ∀ y a a', a ≠ a' → 1 / 2 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) * |x k| <
      |I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.1) b.2.1 b.2.2.1)
          (clip L b.2.2.1) (clip L b.2.2.2) y a -
        I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.1) b.2.1 b.2.2.1)
          (clip L b.2.2.1) (clip L b.2.2.2) y a'| := by
  intro y a a' haa
  have hlt := gap_of_gate_one (rowII T F γ L e c h).par'.ϑ_zero _ hpos _
    (by unfold GateG at hG; rwa [gate_eq _ x b ((mem_bixG _).1 hb).2 hU] at hG) y a a' haa
  refine lt_of_le_of_lt ?_ hlt
  have hk' : (zG (rowII T F γ L e c h) x b.1).st.k = b.1 + 1 := zG_k_rowII h x b.1
  unfold gBG I1WRun.gB
  rw [hk']
  have hr : |x k| ≤ rad (ofSample (QuC e) x)
      (I1WRun.boxS F.bp (F.Pr γ (ofSample (QuC e) x)) 0 L (b.1 + 1) b.2.2.2) := by
    rw [← QPBXTCCertP.rd_ofSample (QuC e) x k]
    exact abs_rd_le_radius_R1 _ _ k.1 hk
  have he : 0 ≤ (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) := Real.rpow_nonneg hε _
  show 1 / 2 * (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) * |x k| ≤
    rad (ofSample (QuC e) x) (I1WRun.boxS F.bp (F.Pr γ (ofSample (QuC e) x)) 0 L (b.1 + 1) b.2.2.2) *
      (F.P γ).ε ^ (F.bp.κB * ((F.P γ).a (b.1 + 1) : ℝ)) / 2
  nlinarith

/-! ## 6. Persistence (Weyl) -/

/-- **Gaps persist under perturbation** (Weyl at Mathlib's labels, `QUO2b.weyl`): if every gap of `A` is `≥ δ`
then every gap of `A'` is `≥ δ − 2‖A' − A‖`. -/
theorem gap_persist {ι : Type} [Fintype ι] [DecidableEq ι] {A A' : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) {δ : ℝ} (hgap : ∀ a b, a ≠ b → δ ≤ |hA.eigenvalues a - hA.eigenvalues b|) :
    ∀ a b, a ≠ b → δ - 2 * ‖A' - A‖ ≤ |hA'.eigenvalues a - hA'.eigenvalues b| := by
  intro a b hab
  have h1 := QUO2b.weyl hA hA' a
  have h2 := QUO2b.weyl hA hA' b
  have h3 := hgap a b hab
  have h4 : |hA.eigenvalues a - hA.eigenvalues b| ≤ |hA'.eigenvalues a - hA'.eigenvalues b| +
      |hA'.eigenvalues a - hA.eigenvalues a| + |hA'.eigenvalues b - hA.eigenvalues b| := by
    calc |hA.eigenvalues a - hA.eigenvalues b|
        = |(hA'.eigenvalues a - hA'.eigenvalues b) - (hA'.eigenvalues a - hA.eigenvalues a) +
            (hA'.eigenvalues b - hA.eigenvalues b)| := by ring_nf
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact (abs_sub _ _)
  linarith

end Norm

end QPFRowA8
