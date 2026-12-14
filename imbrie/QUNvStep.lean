import imbrie.QUNearStep
import imbrie.QUP5Alg
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1OpStep
import imbrie.QUNearDef

/-! # QUNvStep · near values through one strong step of the run copy, per item (B2)

Round of 2026-12-08 00:25, worker `QUNv` (`UP_BRIEF2.md`). Log: `QU_NVAL_log.md`.

Two post-pass states `Z`, `Z'` with the same names in the whole volume, the step data
`QUO2aRun.stepDataT` of the same births and register with ANY two tuples of rotations `t`, `t'`, equal
table modes. `T`, `T'`: the two products of the cell rotations (`Tall`).

* **`canonTab_sub_le`** (the plan's C2): for Hermitian slices, `‖canonTab Q A' − canonTab Q A‖ ≤ ‖A' − A‖`
  (Weyl, slice by slice; no site outside the block is needed);
* `atab_sub_le`: the assigned sum of a birth moves by the bounds of its ASSIGNED atoms and pending records;
* `conj_item`, `conj_item_fix`: a carried record moves by its own move plus `2 ‖F‖ ‖T' − T‖`; a record
  fixed by `T` whose partner is fixed by `T'` moves by its own move only;
* **`step_item`**: `NearVal (QUNear.stepIsoU …)` with per-item bounds: an unassigned atom keeps its bound
  (EXCESS `0`); a new table gets `tabB τ` = the sum of the bounds of its assigned atoms and pending records,
  plus `2 ‖A_τ‖ ‖T' − T‖` if it is written in the run's mode (nothing if canonical); a carried ordinary
  record `κo`, a released or staying pending record `κp` (any bounds of the conjugated operators);
* **`step_item_J6`**: the same with `κo i = ηo i + 2 M_i ‖T' − T‖` and
  `κp q = ηp q + (0 if q is fixed on both sides, else 2 M_q ‖T' − T‖)`, `M = weight · Γ^grade` the
  majorant of the run's norm invariant (J6) at the first state. A pending record needs NO smallness: its
  bound is its own move plus at most twice its majorant times the rotation distance; a fixed (isolated)
  record gets no injection at all.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QUNv

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1RLDefs I1QNat I1OpStep QUNear

variable {L : ℕ}

/-! ## 1. Canonical tables -/

/-- **A canonical table moves by at most its assigned sum** (Hermitian slices; Weyl slice by slice). -/
theorem canonTab_sub_le {Q : Finset (Fin L)} {A A' : Op L}
    (hA : ∀ e, (BHFibers.slice Q A e).IsHermitian) (hA' : ∀ e, (BHFibers.slice Q A' e).IsHermitian) :
    ‖QUO2aRun.canonTab Q A' - QUO2aRun.canonTab Q A‖ ≤ ‖A' - A‖ := by
  have hcan : QUO2aRun.canonTab Q A' - QUO2aRun.canonTab Q A =
      BHFibers.join Q (fun e => diagonal fun a =>
        (((QUGaugeBorel.eig (BHFibers.slice Q A' e) a - QUGaugeBorel.eig (BHFibers.slice Q A e) a :
          ℝ)) : ℂ)) := by
    unfold QUO2aRun.canonTab
    ext x y
    simp only [Matrix.sub_apply, BHFibers.entry]
    split_ifs with h
    · simp only [diagonal_apply]
      split_ifs with h'
      · simp
      · simp
    · simp
  rw [hcan]
  refine QUP4Mat.norm_join_le Q _ (norm_nonneg _) fun e => ?_
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, QUGaugeBorel.eig_of (hA' e), QUGaugeBorel.eig_of (hA e)]
  have hw := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le (hA' e) (hA e) 0 a
  have hs : BHFibers.slice Q A' e - BHFibers.slice Q A e - ((0 : ℝ) : ℂ) • (1 : BHFibers.Block Q) =
      BHFibers.slice Q (A' - A) e := by
    ext i j
    simp [BHFibers.slice]
  rw [hs, sub_zero] at hw
  exact hw.trans (QUP4Mat.norm_slice_le Q _ e)

/-! ## 2. Conjugation -/

/-- A conjugated operator moves by its own move plus `2 ‖F‖ ‖T' − T‖`. -/
theorem conj_item {T T' : Op L} (hT : T ∈ unitaryGroup (Config L) ℂ)
    (hT' : T' ∈ unitaryGroup (Config L) ℂ) (F F' : Op L) :
    ‖T' * F' * star T' - T * F * star T‖ ≤ ‖F' - F‖ + 2 * ‖F‖ * ‖T' - T‖ := by
  have h := QUP5.norm_conj_sub_le' F F' (QUP5.norm_le_one_of_unitary hT)
    (QUP5.norm_le_one_of_unitary hT')
  rw [norm_sub_rev, norm_sub_rev F F', norm_sub_rev T T'] at h
  exact h

/-- An operator fixed by `T` whose partner is fixed by `T'` moves by its own move only. -/
theorem conj_item_fix {T T' F F' : Op L} (h : T * F * star T = F) (h' : T' * F' * star T' = F') :
    ‖T' * F' * star T' - T * F * star T‖ = ‖F' - F‖ := by
  rw [h, h']

/-! ## 3. The step -/

section Step
variable {Z Z' : GState L} {P P' : Params} (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
  (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
  (bs : List QUO2aRun.Trip) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool)

/-- The bound of the assigned sum of a birth: the bounds of its assigned atoms and pending records. -/
def asgB (P : Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (ηa : Z.st.aIdx → ℝ) (ηp : Z.st.pend.idx → ℝ)
    (S : TIx L bs → Finset Z.st.pend.idx) (τ : TIx L bs) : ℝ :=
  ∑ j, (if (QUO2aRun.stepDataT P Z R' bs t).asgA j = some τ then ηa j else 0) + ∑ q ∈ S τ, ηp q

include hm in
/-- **The assigned sum of a birth moves by the bounds of its assigned items.** -/
theorem atab_sub_le {ηa : Z.st.aIdx → ℝ} {ηp : Z.st.pend.idx → ℝ}
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ηa j)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤ ηp q)
    (S : TIx L bs → Finset Z.st.pend.idx)
    (hS : ∀ τ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ → q ∈ S τ) (τ : TIx L bs) :
    ‖(QUO2aRun.stepDataT P' Z' R' bs t').Atab τ - (QUO2aRun.stepDataT P Z R' bs t).Atab τ‖ ≤
      asgB P Z R' bs t ηa ηp S τ := by
  have h1 : (QUO2aRun.stepDataT P' Z' R' bs t').Atab τ =
      QUP4Mat.asum (QUO2aRun.stepDataT P Z R' bs t).asgA (fun j => (Z'.st.atom (eaU e j)).op)
        (QUP4Step.pendSum (QUO2aRun.stepDataT P' Z' R' bs t')) τ :=
    (QUP4Step.atab_eq (QUO2aRun.stepDataT P' Z' R' bs t') τ).trans
      (QUP4Step.asum_equiv (eaU e) (Equiv.refl (QUO2aRun.stepDataT P Z R' bs t).tIdx)
        (QUO2aRun.stepDataT P Z R' bs t).asgA (QUO2aRun.stepDataT P' Z' R' bs t').asgA
        (fun j => by
          refine (asgA_eq (P := P) (P' := P') e R' bs t t' j).trans ?_
          cases (QUO2aRun.stepDataT P Z R' bs t).asgA j <;> rfl)
        (fun j' => (Z'.st.atom j').op) (QUP4Step.pendSum (QUO2aRun.stepDataT P' Z' R' bs t')) τ)
  have h2 : (QUO2aRun.stepDataT P Z R' bs t).Atab τ =
      QUP4Mat.asum (QUO2aRun.stepDataT P Z R' bs t).asgA (fun j => (Z.st.atom j).op)
        (QUP4Step.pendSum (QUO2aRun.stepDataT P Z R' bs t)) τ := rfl
  rw [h1, h2]
  unfold QUP4Mat.asum asgB
  have e3 : ∀ X X' pp pp' : Op L, (X' + pp') - (X + pp) = (X' - X) + (pp' - pp) :=
    fun _ _ _ _ => by abel
  rw [e3, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : (QUO2aRun.stepDataT P Z R' bs t).asgA j = some τ
    · rw [QUNear.ite_pos' hj]
      exact (le_of_eq (QUNear.ite_pos' hj)).trans (hA j)
    · rw [QUNear.ite_neg' hj]
      exact le_of_eq (QUNear.ite_neg' hj)
  · exact (pendSum_sub_le hm e hne hne' R' bs t t' τ (S τ) (hS τ)).trans
      (Finset.sum_le_sum fun q _ => hP q)

/-- The operator of a new table written canonically. -/
theorem op_outAtom_canon {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx)
    (h : cn τ = true) :
    (QUO2aRun.outAtom g cn (Sum.inr τ)).op = QUO2aRun.canonTab (g.tCore τ) (g.Atab τ) := by
  simp only [QUO2aRun.outAtom, h]
  rfl

/-- The operator of a new table written in the run's mode. -/
theorem op_outAtom_run {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx)
    (h : cn τ = false) :
    (QUO2aRun.outAtom g cn (Sum.inr τ)).op =
      (g.Tall : Op L) * g.Atab τ * star (g.Tall : Op L) := by
  simp only [QUO2aRun.outAtom, h]
  rfl

/-- The bound of a new table. -/
def tabB (P : Params) (Z : GState L) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool) (ηa : Z.st.aIdx → ℝ)
    (ηp : Z.st.pend.idx → ℝ) (S : TIx L bs → Finset Z.st.pend.idx) (δT : ℝ) (τ : TIx L bs) : ℝ :=
  asgB P Z R' bs t ηa ηp S τ +
    (if cn τ = true then 0 else 2 * ‖(QUO2aRun.stepDataT P Z R' bs t).Atab τ‖ * δT)

/-- **Near values through one strong step of the run copy, per item.** -/
theorem step_item {ηa : Z.st.aIdx → ℝ} {ηp : Z.st.pend.idx → ℝ}
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ηa j)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤ ηp q)
    (hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
      ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian)
    (hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
      ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) c).IsHermitian)
    (S : TIx L bs → Finset Z.st.pend.idx)
    (hS : ∀ τ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ → q ∈ S τ)
    {δT : ℝ} (hδT : ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤ δT)
    {κo : Z.st.ord.idx → ℝ}
    (hκo : ∀ i, ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) * (Z'.st.ord.entry (eoU e i)).op *
        star ((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) * (Z.st.ord.entry i).op *
        star ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤ κo i)
    {κp : Z.st.pend.idx → ℝ}
    (hκp : ∀ q, ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) *
        (Z'.st.pend.entry (epU e hne hne' q)).op *
        star ((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) * (Z.st.pend.entry q).op *
        star ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤ κp q) :
    NearVal (stepIsoU hm e hne hne' R' bs t t' cn) (fun _ => 0)
      (fun x => Sum.elim (fun j => ηa j.1) (fun τ => tabB P Z R' bs t cn ηa ηp S δT τ) x.1)
      (fun x => Sum.elim (fun i => κo i) (fun q => κp q.1) x.1)
      (fun s => κp s.1.1) where
  atom := by
    rintro ⟨j | τ, hx⟩
    · show ‖(Z'.st.atom (eaU e j.1)).op - (Z.st.atom j.1).op - 0‖ ≤ ηa j.1
      rw [sub_zero]
      exact hA j.1
    · show ‖(QUO2aRun.outAtom (QUO2aRun.stepDataT P' Z' R' bs t') cn (Sum.inr τ)).op -
          (QUO2aRun.outAtom (QUO2aRun.stepDataT P Z R' bs t) cn (Sum.inr τ)).op - 0‖ ≤
        tabB P Z R' bs t cn ηa ηp S δT τ
      rw [sub_zero]
      have hat := atab_sub_le hm e hne hne' R' bs t t' hA hP S hS τ
      unfold tabB
      by_cases hc : cn τ = true
      · have e1 := op_outAtom_canon (QUO2aRun.stepDataT P' Z' R' bs t') cn τ hc
        have e2 := op_outAtom_canon (QUO2aRun.stepDataT P Z R' bs t) cn τ hc
        rw [QUNear.ite_pos' hc, add_zero]
        exact (le_of_eq (congrArg norm (congrArg₂ (fun a b : Op L => a - b) e1 e2))).trans
          ((canonTab_sub_le (hH τ hc) (hH' τ hc)).trans hat)
      · have hc' : cn τ = false := by simpa using hc
        have e1 := op_outAtom_run (QUO2aRun.stepDataT P' Z' R' bs t') cn τ hc'
        have e2 := op_outAtom_run (QUO2aRun.stepDataT P Z R' bs t) cn τ hc'
        rw [QUNear.ite_neg' hc]
        refine (le_of_eq (congrArg norm (congrArg₂ (fun a b : Op L => a - b) e1 e2))).trans ?_
        refine (conj_item (Subtype.prop _) (Subtype.prop _) _ _).trans (add_le_add hat ?_)
        exact mul_le_mul_of_nonneg_left hδT (mul_nonneg zero_le_two (norm_nonneg _))
  ord := by
    rintro ⟨i | q, hx⟩
    · exact hκo i
    · exact hκp q.1
  pend := fun s => hκp s.1.1

/-- **The same with the majorants of (J6)**: a carried ordinary record `i` moves by
`ηo i + 2 M_i ‖T' − T‖`; a released or staying pending record `q` by `ηp q`, plus `2 M_q ‖T' − T‖`
unless it is fixed on both sides (`Fx`). -/
theorem step_item_J6 {ηa : Z.st.aIdx → ℝ} {ηo : Z.st.ord.idx → ℝ} {ηp : Z.st.pend.idx → ℝ}
    (hJ : PX.J6 P Z.st)
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ηa j)
    (hO : ∀ i, ‖(Z'.st.ord.entry (eoU e i)).op - (Z.st.ord.entry i).op‖ ≤ ηo i)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤ ηp q)
    (hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
      ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian)
    (hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
      ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) c).IsHermitian)
    (S : TIx L bs → Finset Z.st.pend.idx)
    (hS : ∀ τ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ → q ∈ S τ)
    {δT : ℝ} (hδT : ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤ δT)
    (Fx : Z.st.pend.idx → Prop)
    (hFx : ∀ q, Fx q →
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) * (Z.st.pend.entry q).op *
          star ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) = (Z.st.pend.entry q).op ∧
        ((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) *
          (Z'.st.pend.entry (epU e hne hne' q)).op *
          star ((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) =
            (Z'.st.pend.entry (epU e hne hne' q)).op) :
    NearVal (stepIsoU hm e hne hne' R' bs t t' cn) (fun _ => 0)
      (fun x => Sum.elim (fun j => ηa j.1) (fun τ => tabB P Z R' bs t cn ηa ηp S δT τ) x.1)
      (fun x => Sum.elim
        (fun i => ηo i + 2 * ((Z.st.ord.entry i).weight * P.Γ ^ (Z.st.ord.entry i).grade) * δT)
        (fun q => ηp q.1 + (if Fx q.1 then 0 else
          2 * ((Z.st.pend.entry q.1).weight * P.Γ ^ (Z.st.pend.entry q.1).grade) * δT)) x.1)
      (fun s => ηp s.1.1 + (if Fx s.1.1 then 0 else
        2 * ((Z.st.pend.entry s.1.1).weight * P.Γ ^ (Z.st.pend.entry s.1.1).grade) * δT)) := by
  have hδ0 : 0 ≤ δT := (norm_nonneg _).trans hδT
  refine step_item hm e hne hne' R' bs t t' cn hA hP hH hH' S hS hδT
    (κo := fun i => ηo i + 2 * ((Z.st.ord.entry i).weight * P.Γ ^ (Z.st.ord.entry i).grade) * δT)
    (fun i => ?_)
    (κp := fun q => ηp q + (if Fx q then 0 else
      2 * ((Z.st.pend.entry q).weight * P.Γ ^ (Z.st.pend.entry q).grade) * δT))
    (fun q => ?_)
  · refine (conj_item (Subtype.prop _) (Subtype.prop _) _ _).trans (add_le_add (hO i) ?_)
    have h := hJ.ord i
    unfold Params.M at h
    exact mul_le_mul (mul_le_mul_of_nonneg_left h zero_le_two) hδT (norm_nonneg _)
      (mul_nonneg zero_le_two ((norm_nonneg _).trans h))
  · by_cases hq : Fx q
    · rw [QUNear.ite_pos' hq, add_zero, conj_item_fix (hFx q hq).1 (hFx q hq).2]
      exact hP q
    · rw [QUNear.ite_neg' hq]
      refine (conj_item (Subtype.prop _) (Subtype.prop _) _ _).trans (add_le_add (hP q) ?_)
      have h := hJ.pend q
      unfold Params.M at h
      exact mul_le_mul (mul_le_mul_of_nonneg_left h zero_le_two) hδT (norm_nonneg _)
        (mul_nonneg zero_le_two ((norm_nonneg _).trans h))

end Step

end QUNv
