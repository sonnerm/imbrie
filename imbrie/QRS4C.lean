import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QPD8bRad
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRRR
import imbrie.QUCoreRest
import imbrie.QUCoreStep
import imbrie.QUO2aRun

/-! # QRS4C · S4, core rows: `FrozenHP` and `FrozenTR` from item-level two-sample read bounds

Round of 2026-12-09, leaf S4 (core rows). Log: `imbrie/QR_S4C_log.md`; work order `imbrie/QRS4C_workorder.md`.
New file; nothing upstream edited.

**One quantity.** With every birth frozen at a frame tuple `p`, the two D8 reads add up to the all-frozen core
remainder `FeR − lamD` (the lemma `psiHP_add_psiTR`, unused, is in `imbrie_attic/_removed_decls/QRS4C.lean`). So `FrozenHP` and `FrozenTR` are the high-positive and the
"rest" halves of one two-sample statement about the all-frozen run `z ↦ runR (frzProv p) cn z` at the fixed
frames `p = π x x`. The same quantity is the `Ψ = Φ − Λ` of `QCRem.FrozenCorePsiStmt` once route A's ring births
are frozen too (S5); see the log, §3.

**The read layer** (all proved here; no analysis):
* `FeR` of any run is the sum of the atom reads `dd` (**`eref_sub_eq_sum`**, `State.D = Σ_j atom_j`);
* a selection of atoms, matched by an index bijection, moves by at most the sum of the per-atom read moves
  (**`sum_sel_sub_le`**), and per-coordinate weights turn this into the radial form `ρ_S(β)` (**`rad_swap`**).

**The two leaves** (Props, hypotheses of the roots; proofs are the work order):
* **`SampHP`**: between the all-frozen row states at `x` and at `y = dil S u x` (frames `π x x`), an index
  bijection that preserves `HighPos m`, per-atom READ moves `|Δ dd_j| ≤ Σ_{c∈S} ua_c(j) |x_c| |u − 1|` on the
  high positive atoms, and the sector `Σ_{j high pos} ua_c(j) ≤ βF c`.
* **`SampTR`**: the same bijection data on the other atoms, a core table `j₀` (not high positive) whose read is
  `lamD` at both points, and the sector over the atoms that are neither high positive nor `j₀` at rate `βFT`.

Roots: **`frozenHP_of_samp`** (`SampHP ⇒ QRD8.FrozenHP` at the constant floor `m`), **`frozenTR_of_samp`**
(`SampTR ⇒ QRRR.FrozenTR` at the constant floor `m`). (`coreRowRad_F3_S4`, `QRRR.coreRowRad_F3''` with `FrozenHP`,
`FrozenTR` replaced by `SampHP`, `SampTR`, was unused and is in `imbrie_attic/_removed_decls/QRS4C.lean`.)

**The floor is a constant.** `FrozenHP` reads `m₁ y` at `y` and `m₁ x` at `x`; with a floor that varies along
the dilation the set of high positive atoms jumps and the radial bound fails. The consumer
(`coreRowRad_F3''`) is generic in `m₁`, so the roots fix `m₁ = fun _ => m`.

The leaves are stated with READ moves `|Δ dd|`, not operator norms: atoms blind to the labels (bare atoms of
`S` off the core's block, far atoms) move by `O(|Δx_c|)` in norm but not in read, and a norm form would
put an `O(1)` term into the rate. Blindness at both points is part of what the leaf's proof must show
(work order W2).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QRS4C
open QPT1Price QPRLT1 QPRLK ImbrieModel.SLPolar QUO2aRun I1OpStep I1OpRun QUCore QPD8b QRD8

/-! ## 1. The read layer -/

section Read
variable {L : ℕ}

/-- **The row value is the sum of the atom reads**: `E_ref(u) − E_ref(v) = Σ_j dd(atom_j)(u, v)`. -/
theorem eref_sub_eq_sum (X : State L) (u v : Config L) :
    Weak.eref X u - Weak.eref X v = ∑ j, dd (X.atom j).op u v := by
  unfold Weak.eref dd State.D
  rw [Finset.sum_sub_distrib]
  simp only [Matrix.sum_apply, Complex.re_sum]

/-- Splitting a selected sum at a selected index `j₀`. -/
theorem sum_filter_split {ι : Type*} [Fintype ι] [DecidableEq ι] (sel : ι → Prop) [DecidablePred sel]
    (f : ι → ℝ) (j₀ : ι) (h₀ : sel j₀) :
    ∑ j ∈ Finset.univ.filter sel, f j =
      f j₀ + ∑ j ∈ Finset.univ.filter (fun j => sel j ∧ j ≠ j₀), f j := by
  have hm : j₀ ∈ Finset.univ.filter sel := by simp [h₀]
  rw [← Finset.add_sum_erase _ _ hm]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- **A matched selection moves by at most the sum of its per-atom read moves.** -/
theorem sum_sel_sub_le {Y Y' : State L} (ea : Y.aIdx ≃ Y'.aIdx) (sel : Y.aIdx → Prop)
    (sel' : Y'.aIdx → Prop) (hsel : ∀ j, sel' (ea j) ↔ sel j) (u v : Config L) (η : Y.aIdx → ℝ)
    (h : ∀ j, sel j → |dd (Y'.atom (ea j)).op u v - dd (Y.atom j).op u v| ≤ η j) :
    |∑ j ∈ Finset.univ.filter sel', dd (Y'.atom j).op u v -
        ∑ j ∈ Finset.univ.filter sel, dd (Y.atom j).op u v| ≤
      ∑ j ∈ Finset.univ.filter sel, η j := by
  have h1 : ∑ j ∈ Finset.univ.filter sel', dd (Y'.atom j).op u v =
      ∑ j ∈ Finset.univ.filter sel, dd (Y'.atom (ea j)).op u v := by
    refine (Finset.sum_equiv ea (fun j => ?_) (fun _ _ => rfl)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hsel j).symm
  rw [h1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  exact h j (Finset.mem_filter.1 hj).2

/-- **Per-coordinate weights give the radial form**: `Σ_{j∈A} Σ_{c∈S} ua_c(j) |x_c| |u−1| ≤ ρ_S(β)` when
`Σ_{j∈A} ua_c(j) ≤ β_c` on `S`. -/
theorem rad_swap {ι κ : Type*} (A : Finset ι) (S : Finset κ) (ua : κ → ι → ℝ) (β : κ → ℝ)
    (xa : κ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hsec : ∀ c ∈ S, ∑ j ∈ A, ua c j ≤ β c) :
    ∑ j ∈ A, ∑ c ∈ S, ua c j * (|xa c| * t) ≤ (∑ c ∈ S, β c * |xa c|) * t := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [← Finset.sum_mul, mul_comm (β c), mul_assoc]
  calc (∑ j ∈ A, ua c j) * (|xa c| * t) ≤ β c * (|xa c| * t) :=
        mul_le_mul_of_nonneg_right (hsec c hc) (mul_nonneg (abs_nonneg _) ht)
    _ = |xa c| * (β c * t) := by ring

end Read

/-! ## 2. The all-frozen row state and the one quantity -/

section One
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **The all-frozen row state** at the input `z`: every birth frozen at `p`, table modes `cn`, at the row's
clock. -/
abbrev stF (cn : TabMode) (z : coords e → ℝ) (p : Bix → unitaryGroup (Config L) ℂ) : State L :=
  (runR F par' γ L e r (frzProv p) cn z (jOf F.par e)).Y.st

/-- `psiHP` at a constant floor is the `highPos` read of the all-frozen row state. -/
theorem psiHP_eq (cn : TabMode) (m : ℕ) (z : coords e → ℝ) (p : Bix → unitaryGroup (Config L) ℂ) :
    psiHP F par' γ L e r cn (fun _ => m) z p =
      highPos (stF F par' γ L e r cn z p) m (labL r.2.2.1) (labL r.2.2.2) := rfl

/-- **`psiTR` at a constant floor is the read of the atoms that are not high positive, minus `lamD`.** -/
theorem psiTR_eq (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (z : coords e → ℝ) (p : Bix → unitaryGroup (Config L) ℂ) :
    QRRR.psiTR F par' γ L e r cn τ₀ (fun _ => m) z p =
      ∑ j ∈ Finset.univ.filter (fun j => ¬ HighPos (stF F par' γ L e r cn z p) m j),
          dd ((stF F par' γ L e r cn z p).atom j).op (labL r.2.2.1) (labL r.2.2.2) -
        QUCore.lamD F par' γ L e r (frzProv p) cn z k τ₀ := by
  unfold QRRR.psiTR QRD8.remR FeR
  rw [eref_sub_eq_sum]
  unfold highPos
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => HighPos (stF F par' γ L e r cn z p) m j)]
  ring

end One

/-! ## 3. The leaves and the roots -/

section Roots
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}

variable (F par' γ L e r) in
/-- **LEAF `SampHP` (S4, high positive half).** For `x ∈ D`, `u > 0`, `y = dil S u x ∈ D`, between the
all-frozen row states at `x` and at `y` (both with every birth frozen at `π x x`): an index bijection `ea`
preserving `HighPos m`, nonnegative per-coordinate weights `ua`, the per-atom READ move
`|dd(atom_{ea j})(y) − dd(atom_j)(x)| ≤ Σ_{c∈S} ua_c(j) |x_c| |u − 1|` on the high positive atoms, and the
sector `Σ_{j high pos} ua_c(j) ≤ βF c` on `S`. -/
def SampHP (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∃ (ea : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx ≃
        (stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).aIdx)
      (ua : coords e → (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx → ℝ),
      (∀ j, HighPos (stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)) m (ea j) ↔
        HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j) ∧
      (∀ c j, 0 ≤ ua c j) ∧
      (∀ j, HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j →
        |dd ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (ea j)).op
            (labL r.2.2.1) (labL r.2.2.2) -
          dd ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).op
            (labL r.2.2.1) (labL r.2.2.2)| ≤
          ∑ c ∈ S, ua c j * (|x c| * |u - 1|)) ∧
      (∀ c ∈ S, ∑ j ∈ Finset.univ.filter
          (fun j => HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j), ua c j ≤ βF c)

/-- **ROOT: `FrozenHP` at a constant floor from `SampHP`.** -/
theorem frozenHP_of_samp (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ)
    (h : SampHP F par' γ L e r T D S Rx cn m βF) :
    FrozenHP F par' γ L e r T D S Rx cn (fun _ => m) βF := by
  intro x hx u hu hux
  obtain ⟨ea, ua, hpos, hua, hmove, hsec⟩ := h x hx u hu hux
  rw [psiHP_eq, psiHP_eq]
  unfold highPos
  refine (sum_sel_sub_le ea _ _ hpos _ _ _ hmove).trans ?_
  exact rad_swap _ S ua βF x |u - 1| (abs_nonneg _) hsec

variable (F par' γ L e r) in
/-- **LEAF `SampTR` (S4, table half).** For `x ∈ D`, `u > 0`, `y = dil S u x ∈ D`, between the all-frozen row
states at `x` and `y` (frames `π x x`): an index bijection `ea` preserving `HighPos m`; a core table `j₀`
(not high positive) whose read is the all-frozen `lamD` at `x`, and whose image reads the all-frozen `lamD` at
`y`; nonnegative weights `ua`; the per-atom READ move on every atom that is neither high positive nor `j₀`;
and the sector over those atoms at rate `βFT`. -/
def SampTR (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (βFT : coords e → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∃ (ea : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx ≃
        (stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).aIdx)
      (j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx)
      (ua : coords e → (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx → ℝ),
      (∀ j, HighPos (stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)) m (ea j) ↔
        HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j) ∧
      ¬ HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j₀ ∧
      dd ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀).op
          (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x k τ₀ ∧
      dd ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (ea j₀)).op
          (labL r.2.2.1) (labL r.2.2.2) =
        QUCore.lamD F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) k τ₀ ∧
      (∀ c j, 0 ≤ ua c j) ∧
      (∀ j, ¬ HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j → j ≠ j₀ →
        |dd ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (ea j)).op
            (labL r.2.2.1) (labL r.2.2.2) -
          dd ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).op
            (labL r.2.2.1) (labL r.2.2.2)| ≤
          ∑ c ∈ S, ua c j * (|x c| * |u - 1|)) ∧
      (∀ c ∈ S, ∑ j ∈ Finset.univ.filter
          (fun j => ¬ HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j ∧ j ≠ j₀),
          ua c j ≤ βFT c)

/-- **ROOT: `FrozenTR` at a constant floor from `SampTR`.** -/
theorem frozenTR_of_samp (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) (m : ℕ)
    (βFT : coords e → ℝ) (h : SampTR F par' γ L e r T D S Rx cn τ₀ m βFT) :
    QRRR.FrozenTR F par' γ L e r T D S Rx cn τ₀ (fun _ => m) βFT := by
  intro x hx u hu hux
  obtain ⟨ea, j₀, ua, hpos, hj₀, hx₀, hy₀, -, hmove, hsec⟩ := h x hx u hu hux
  rw [psiTR_eq, psiTR_eq]
  have hY₀ := fun h' => hj₀ ((hpos j₀).1 h')
  rw [sum_filter_split _ _ j₀ hj₀, sum_filter_split _ _ (ea j₀) hY₀, ← hx₀, ← hy₀]
  have hb := sum_sel_sub_le ea
    (fun j => ¬ HighPos (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m j ∧ j ≠ j₀)
    (fun j => ¬ HighPos (stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)) m j ∧
      j ≠ ea j₀)
    (fun j => by rw [hpos j, ea.injective.ne_iff])
    (labL r.2.2.1) (labL r.2.2.2) (fun j => ∑ c ∈ S, ua c j * (|x c| * |u - 1|))
    (fun j hj => hmove j hj.1 hj.2)
  have hr := rad_swap _ S ua βFT x |u - 1| (abs_nonneg _) hsec
  have hr' := le_trans hb (le_of_eq_of_le (by congr 1; ext; simp) hr)
  refine le_of_eq_of_le ?_ hr'
  rw [add_sub_cancel_left, add_sub_cancel_left]
  congr 2 <;> exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

end Roots

end QRS4C
