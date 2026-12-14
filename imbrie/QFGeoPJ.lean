import imbrie.I1OpStep
import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.QFGeoS2TDef
import imbrie.QPS2IStep
import imbrie.QPS2Inv
import imbrie.QPS2JStep
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvRun
import imbrie.QUNvStep

/-! # QFGeoPJ · S2 repair, operator chain: the series forms of `pendSum_sub_le`, `atab_sub_le`, `step_item`

QA workflow, geo, round 2, worker `geo-r2-pj`. Log: `imbrie/QF_GEO_PJ_log.md`. New file; no existing file edited.

Translation rule (T) of `QFGeoS2TDef`: delete the finite cover `S`, `hS`; add `hs`, `hs'` (summable pending
norms of the two copies) where operators of the two copies are compared; where a series of bound
coefficients is formed add its summability; `asgB → asgBT`, `tabB → tabBT`, `tabLB → tabLBT`, `stA → stAT`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QFGeoPJ

open MBL Matrix ImbrieModel PX PX.PW I1RLDefs I1QNat I1OpStep QUNear QUNv QPS2
  QFGeoS2TDef

variable {L : ℕ}

/-! ## 1. `pendSum_sub_le_T` -/

section Pend
variable {Z Z' : GState L} {P P' : Params}

/-- **The family of the motions of the assigned pending records is summable.** -/
theorem pendSum_sub_summable_T (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
    (bs : List QUO2aRun.Trip) (t : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖) :
    Summable fun q => if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
      then ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ else 0 := by
  have h1 : Summable fun q => ‖(Z'.st.pend.entry (epU e hne hne' q)).op‖ :=
    Equiv.summable_iff (f := fun q' : Z'.st.pend.idx => ‖(Z'.st.pend.entry q').op‖)
      (epU e hne hne') |>.2 hs'
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (h1.add hs)
  · split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  · split_ifs
    · exact norm_sub_le _ _
    · exact add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **The assigned pending sums move by the motion of the assigned pending records, series form**
(`QUNear.pendSum_sub_le` without the finite cover `S`; `hs`, `hs'` instead). -/
theorem pendSum_sub_le_T (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
    (bs : List QUO2aRun.Trip) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖) :
    ‖QUP4Step.pendSum (QUO2aRun.stepDataT P' Z' R' bs t') τ -
        QUP4Step.pendSum (QUO2aRun.stepDataT P Z R' bs t) τ‖ ≤
      ∑' q, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
        then ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ else 0 := by
  have h1 : Summable fun q => ‖(Z'.st.pend.entry (epU e hne hne' q)).op‖ :=
    Equiv.summable_iff (f := fun q' : Z'.st.pend.idx => ‖(Z'.st.pend.entry q').op‖)
      (epU e hne hne') |>.2 hs'
  have hA : Summable fun q => if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
      then (Z'.st.pend.entry (epU e hne hne' q)).op else 0 :=
    PX.summable_ite_op h1 _
  have hB : Summable fun q => if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
      then (Z.st.pend.entry q).op else 0 :=
    PX.summable_ite_op hs _
  have h2 : QUP4Step.pendSum (QUO2aRun.stepDataT P Z R' bs t) τ =
      ∑' q, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
        then (Z.st.pend.entry q).op else 0 := by
    unfold QUP4Step.pendSum
    refine tsum_congr fun q => ?_
    by_cases hq : (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
    · exact (QUNear.ite_pos' hq).trans (QUNear.ite_pos' hq).symm
    · exact (QUNear.ite_neg' hq).trans (QUNear.ite_neg' hq).symm
  rw [pendSum_eq hm e hne hne' R' bs t t' τ, h2, ← hA.tsum_sub hB]
  refine tsum_of_norm_bounded (pendSum_sub_summable_T (P := P) e hne hne' R' bs t τ hs hs').hasSum
    fun q => ?_
  by_cases hq : (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
  · rw [QUNear.ite_pos' hq, QUNear.ite_pos' hq, QUNear.ite_pos' hq]
  · rw [QUNear.ite_neg' hq, QUNear.ite_neg' hq, QUNear.ite_neg' hq, sub_self, norm_zero]

end Pend

/-! ## 2. `atab_sub_le_T`, `step_item_T` -/

section Step
variable {Z Z' : GState L} {P P' : Params} (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
  (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
  (bs : List QUO2aRun.Trip) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool)

include hm in
/-- **The assigned sum of a birth moves by the bounds of its assigned items, series form**
(`QUNv.atab_sub_le`; `hη` is the summability of the pending bound coefficients on the assigned records). -/
theorem atab_sub_le_T {ηa : Z.st.aIdx → ℝ} {ηp : Z.st.pend.idx → ℝ}
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ηa j)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤ ηp q)
    (hη : ∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then ηp q else 0)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖) (τ : TIx L bs) :
    ‖(QUO2aRun.stepDataT P' Z' R' bs t').Atab τ - (QUO2aRun.stepDataT P Z R' bs t).Atab τ‖ ≤
      asgBT P Z R' bs t ηa ηp τ := by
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
  unfold QUP4Mat.asum asgBT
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
  · refine (pendSum_sub_le_T hm e hne hne' R' bs t t' τ hs hs').trans
      (Summable.tsum_le_tsum (fun q => ?_)
        (pendSum_sub_summable_T (P := P) e hne hne' R' bs t τ hs hs') (hη τ))
    by_cases hq : (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
    · rw [QUNear.ite_pos' hq, QUNear.ite_pos' hq]
      exact hP q
    · rw [QUNear.ite_neg' hq, QUNear.ite_neg' hq]

/-- **Near values through one strong step of the run copy, per item, series form** (`QUNv.step_item`
with `tabBT`). -/
theorem step_item_T {ηa : Z.st.aIdx → ℝ} {ηp : Z.st.pend.idx → ℝ}
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ηa j)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤ ηp q)
    (hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
      ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian)
    (hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ)
      ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) c).IsHermitian)
    (hη : ∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then ηp q else 0)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖)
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
      (fun x => Sum.elim (fun j => ηa j.1) (fun τ => tabBT P Z R' bs t cn ηa ηp δT τ) x.1)
      (fun x => Sum.elim (fun i => κo i) (fun q => κp q.1) x.1)
      (fun s => κp s.1.1) where
  atom := by
    rintro ⟨j | τ, hx⟩
    · show ‖(Z'.st.atom (eaU e j.1)).op - (Z.st.atom j.1).op - 0‖ ≤ ηa j.1
      rw [sub_zero]
      exact hA j.1
    · show ‖(QUO2aRun.outAtom (QUO2aRun.stepDataT P' Z' R' bs t') cn (Sum.inr τ)).op -
          (QUO2aRun.outAtom (QUO2aRun.stepDataT P Z R' bs t) cn (Sum.inr τ)).op - 0‖ ≤
        tabBT P Z R' bs t cn ηa ηp δT τ
      rw [sub_zero]
      have hat := atab_sub_le_T hm e hne hne' R' bs t t' hA hP hη hs hs' τ
      unfold tabBT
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

end Step

/-! ## 3. The column form: `step_cols_T`, `step_colsL_T` -/

section Cols
variable {Z Z' : GState L} {P P' : Params} (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
  (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
  (bs : List QUO2aRun.Trip) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool)

/-- Pointwise: a guarded column combination is the combination of the guarded columns. -/
theorem ite_sum_lin {ι : Type*} (cols : Finset ι) (d : ι → ℝ) (c : Prop) [Decidable c]
    (f : ι → ℝ) :
    (if c then ∑ b ∈ cols, f b * d b else 0) = ∑ b ∈ cols, (if c then f b else 0) * d b := by
  by_cases h : c
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, zero_mul, Finset.sum_const_zero]

/-- **The summability of the combined pending bound coefficients on the assigned records** from the
summability of each column's. -/
theorem sum_cols_summable_T {ι : Type*} (cols : Finset ι) (d : ι → ℝ)
    (up : ι → Z.st.pend.idx → ℝ)
    (hup : ∀ b ∈ cols, ∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then up b q else 0) (τ : TIx L bs) :
    Summable fun q => if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
      then ∑ b ∈ cols, up b q * d b else 0 := by
  have : (fun q => if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
      then ∑ b ∈ cols, up b q * d b else 0) =
      fun q => ∑ b ∈ cols, (if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
        then up b q else 0) * d b := funext fun q => ite_sum_lin cols d _ (fun b => up b q)
  rw [this]
  exact summable_sum fun b hb => (hup b hb τ).mul_right _

/-- The assigned-sum bound is nonnegative. -/
theorem asgBT_nonneg {ua : Z.st.aIdx → ℝ} {up : Z.st.pend.idx → ℝ} (hua : ∀ j, 0 ≤ ua j)
    (hup : ∀ q, 0 ≤ up q) (τ : TIx L bs) : 0 ≤ asgBT P Z R' bs t ua up τ := by
  unfold asgBT
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (tsum_nonneg fun q => ?_)
  · split_ifs
    · exact hua j
    · exact le_rfl
  · split_ifs
    · exact hup q
    · exact le_rfl

/-- **The assigned-sum bound is linear in the atom and pending inputs, series form** (`QPS2.asgB_lin`;
needs the summability of each column's coefficients on the assigned records). -/
theorem asgBT_lin {ι : Type*} (cols : Finset ι) (d : ι → ℝ) (ua : ι → Z.st.aIdx → ℝ)
    (up : ι → Z.st.pend.idx → ℝ)
    (hup : ∀ b ∈ cols, ∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then up b q else 0) (τ : TIx L bs) :
    asgBT P Z R' bs t (fun j => ∑ b ∈ cols, ua b j * d b) (fun q => ∑ b ∈ cols, up b q * d b) τ =
      ∑ b ∈ cols, asgBT P Z R' bs t (ua b) (up b) τ * d b := by
  unfold asgBT
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · simp only [ite_sum_lin cols d]
    rw [Summable.tsum_finsetSum fun b hb => (hup b hb τ).mul_right (d b)]
    exact Finset.sum_congr rfl fun b hb => (hup b hb τ).tsum_mul_right (d b)

/-- The table bound is linear in the atom and pending inputs and in the rotation distance, series form
(`QPS2.tabB_lin`). -/
theorem tabBT_lin {ι : Type*} (cols : Finset ι) (d : ι → ℝ) (ua : ι → Z.st.aIdx → ℝ)
    (up : ι → Z.st.pend.idx → ℝ) (δ : ι → ℝ)
    (hup : ∀ b ∈ cols, ∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then up b q else 0) (τ : TIx L bs) :
    tabBT P Z R' bs t cn (fun j => ∑ b ∈ cols, ua b j * d b) (fun q => ∑ b ∈ cols, up b q * d b)
        (∑ b ∈ cols, δ b * d b) τ =
      ∑ b ∈ cols, tabBT P Z R' bs t cn (ua b) (up b) (δ b) τ * d b := by
  unfold tabBT
  rw [asgBT_lin R' bs t cols d ua up hup τ]
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  by_cases hc : cn τ = true
  · simp only [hc, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · simp only [hc, ↓reduceIte, Bool.false_eq_true]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- **The step in column form, series form** (`QPS2.step_cols`). Rule (T): `S`, `hS` deleted; `hupS` is the
summability of each column's pending coefficients on the assigned records; `hs`, `hs'` the summable
pending norms of the two copies. -/
theorem step_cols_T {ι : Type*} (cols : Finset ι) (d : ι → ℝ)
    (ua : ι → Z.st.aIdx → ℝ) (uo : ι → Z.st.ord.idx → ℝ) (upU : ι → Z.st.pend.idx → ℝ)
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ∑ b ∈ cols, ua b j * d b)
    (hO : ∀ i, ‖(Z'.st.ord.entry (eoU e i)).op - (Z.st.ord.entry i).op‖ ≤ ∑ b ∈ cols, uo b i * d b)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤
      ∑ b ∈ cols, upU b q * d b)
    (ρ : ι → Fin bs.length → ℝ)
    (hrot : ∀ k, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, ρ b k * d b)
    (Mo : Z.st.ord.idx → ℝ) (hMo : ∀ i, 0 ≤ Mo i) (Bo : Z.st.ord.idx → Finset (Fin bs.length))
    (hLo : ∀ i, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.ord.entry i).op
      (Z'.st.ord.entry (eoU e i)).op (Mo i) (Bo i))
    (Mp : Z.st.pend.idx → ℝ) (hMp : ∀ q, 0 ≤ Mp q) (Bp : Z.st.pend.idx → Finset (Fin bs.length))
    (hLp : ∀ q, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.pend.entry q).op
      (Z'.st.pend.entry (epU e hne hne' q)).op (Mp q) (Bp q))
    (hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian)
    (hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) c).IsHermitian)
    (hupS : ∀ b ∈ cols, ∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then upU b q else 0)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖) :
    NearVal (stepIsoU hm e hne hne' R' bs t t' cn) (fun _ => 0)
      (fun x => Sum.elim (fun j => ∑ b ∈ cols, ua b j.1 * d b)
        (fun τ => ∑ b ∈ cols, tabBT P Z R' bs t cn (ua b) (upU b) (∑ k, ρ b k) τ * d b) x.1)
      (fun x => Sum.elim (fun i => ∑ b ∈ cols, (uo b i + 2 * Mo i * ∑ k ∈ Bo i, ρ b k) * d b)
        (fun q => ∑ b ∈ cols, (upU b q.1 + 2 * Mp q.1 * ∑ k ∈ Bp q.1, ρ b k) * d b) x.1)
      (fun s => ∑ b ∈ cols, (upU b s.1.1 + 2 * Mp s.1.1 * ∑ k ∈ Bp s.1.1, ρ b k) * d b) := by
  -- the rotation part of a localized record bound
  have hloc : ∀ (B : Finset (Fin bs.length)) (M : ℝ), 0 ≤ M →
      2 * M * ∑ k ∈ B, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, (2 * M * ∑ k ∈ B, ρ b k) * d b := by
    intro B M hM
    have h1 : ∑ k ∈ B, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, (∑ k ∈ B, ρ b k) * d b := by
      refine (Finset.sum_le_sum fun k _ => hrot k).trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
    calc 2 * M * ∑ k ∈ B, ‖(t' k : Op L) - (t k : Op L)‖
        ≤ 2 * M * ∑ b ∈ cols, (∑ k ∈ B, ρ b k) * d b := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have hδT : ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤ ∑ b ∈ cols, (∑ k, ρ b k) * d b := by
    refine (tall_sub_le2 R' bs t t').trans ?_
    refine (Finset.sum_le_sum fun k _ => hrot k).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
  have hκo : ∀ i, ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) * (Z'.st.ord.entry (eoU e i)).op *
        star ((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) * (Z.st.ord.entry i).op *
        star ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤
      ∑ b ∈ cols, (uo b i + 2 * Mo i * ∑ k ∈ Bo i, ρ b k) * d b := by
    intro i
    refine (hLo i).trans ((add_le_add (hO i) (hloc (Bo i) (Mo i) (hMo i))).trans (le_of_eq ?_))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hκp : ∀ q, ‖((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) *
        (Z'.st.pend.entry (epU e hne hne' q)).op *
        star ((QUO2aRun.stepDataT P' Z' R' bs t').Tall : Op L) -
      ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L) * (Z.st.pend.entry q).op *
        star ((QUO2aRun.stepDataT P Z R' bs t).Tall : Op L)‖ ≤
      ∑ b ∈ cols, (upU b q + 2 * Mp q * ∑ k ∈ Bp q, ρ b k) * d b := by
    intro q
    refine (hLp q).trans ((add_le_add (hP q) (hloc (Bp q) (Mp q) (hMp q))).trans (le_of_eq ?_))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hη := sum_cols_summable_T (P := P) R' bs t cols d upU hupS
  have h := step_item_T hm e hne hne' R' bs t t' cn hA hP hH hH' hη hs hs' hδT
    hκo hκp
  refine ⟨fun x => ?_, h.ord, h.pend⟩
  rcases x with ⟨j | τ, hx⟩
  · exact h.atom ⟨Sum.inl j, hx⟩
  · exact (h.atom ⟨Sum.inr τ, hx⟩).trans
      (le_of_eq (tabBT_lin R' bs t cn cols d ua upU (fun b => ∑ k, ρ b k) hupS τ))

/-- **The step in column form with localized run-mode tables, series form** (`QPS2.step_colsL`). -/
theorem step_colsL_T {ι : Type*} (cols : Finset ι) (d : ι → ℝ)
    (ua : ι → Z.st.aIdx → ℝ) (uo : ι → Z.st.ord.idx → ℝ) (upU : ι → Z.st.pend.idx → ℝ)
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ∑ b ∈ cols, ua b j * d b)
    (hO : ∀ i, ‖(Z'.st.ord.entry (eoU e i)).op - (Z.st.ord.entry i).op‖ ≤ ∑ b ∈ cols, uo b i * d b)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤
      ∑ b ∈ cols, upU b q * d b)
    (ρ : ι → Fin bs.length → ℝ)
    (hrot : ∀ k, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, ρ b k * d b)
    (Mo : Z.st.ord.idx → ℝ) (hMo : ∀ i, 0 ≤ Mo i) (Bo : Z.st.ord.idx → Finset (Fin bs.length))
    (hLo : ∀ i, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.ord.entry i).op
      (Z'.st.ord.entry (eoU e i)).op (Mo i) (Bo i))
    (Mp : Z.st.pend.idx → ℝ) (hMp : ∀ q, 0 ≤ Mp q) (Bp : Z.st.pend.idx → Finset (Fin bs.length))
    (hLp : ∀ q, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.pend.entry q).op
      (Z'.st.pend.entry (epU e hne hne' q)).op (Mp q) (Bp q))
    (Mt : TIx L bs → ℝ) (hMt : ∀ τ, 0 ≤ Mt τ) (Bt : TIx L bs → Finset (Fin bs.length))
    (hLt : ∀ τ, cn τ = false → LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t'
      ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) (Mt τ) (Bt τ))
    (hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian)
    (hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) c).IsHermitian)
    (hupS : ∀ b ∈ cols, ∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then upU b q else 0)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖) :
    NearVal (stepIsoU hm e hne hne' R' bs t t' cn) (fun _ => 0)
      (fun x => Sum.elim (fun j => ∑ b ∈ cols, ua b j.1 * d b)
        (fun τ => ∑ b ∈ cols, tabLBT P Z R' bs t cn (ua b) (upU b) Mt Bt (ρ b) τ * d b) x.1)
      (fun x => Sum.elim (fun i => ∑ b ∈ cols, (uo b i + 2 * Mo i * ∑ k ∈ Bo i, ρ b k) * d b)
        (fun q => ∑ b ∈ cols, (upU b q.1 + 2 * Mp q.1 * ∑ k ∈ Bp q.1, ρ b k) * d b) x.1)
      (fun s => ∑ b ∈ cols, (upU b s.1.1 + 2 * Mp s.1.1 * ∑ k ∈ Bp s.1.1, ρ b k) * d b) := by
  have h := step_cols_T hm e hne hne' R' bs t t' cn cols d ua uo upU hA hO hP ρ hrot Mo hMo Bo hLo Mp hMp
    Bp hLp hH hH' hupS hs hs'
  have hη := sum_cols_summable_T (P := P) R' bs t cols d upU hupS
  refine ⟨fun x => ?_, h.ord, h.pend⟩
  rcases x with ⟨j | τ, hx⟩
  · exact h.atom ⟨Sum.inl j, hx⟩
  · show ‖(QUO2aRun.outAtom (QUO2aRun.stepDataT P' Z' R' bs t') cn (Sum.inr τ)).op -
        (QUO2aRun.outAtom (QUO2aRun.stepDataT P Z R' bs t) cn (Sum.inr τ)).op - 0‖ ≤
      ∑ b ∈ cols, tabLBT P Z R' bs t cn (ua b) (upU b) Mt Bt (ρ b) τ * d b
    rw [sub_zero]
    have hat := atab_sub_le_T hm e hne hne' R' bs t t' hA hP hη hs hs' τ
    replace hat := hat.trans (le_of_eq (asgBT_lin (P := P) R' bs t cols d ua upU hupS τ))
    by_cases hc : cn τ = true
    · have e1 := op_outAtom_canon (QUO2aRun.stepDataT P' Z' R' bs t') cn τ hc
      have e2 := op_outAtom_canon (QUO2aRun.stepDataT P Z R' bs t) cn τ hc
      have hT : ∀ b, tabLBT P Z R' bs t cn (ua b) (upU b) Mt Bt (ρ b) τ =
          asgBT P Z R' bs t (ua b) (upU b) τ := fun b => by
        unfold tabLBT; rw [QUNear.ite_pos' hc, add_zero]
      simp only [hT]
      exact (le_of_eq (congrArg norm (congrArg₂ (fun a b : Op L => a - b) e1 e2))).trans
        ((canonTab_sub_le (hH τ hc) (hH' τ hc)).trans hat)
    · have hc' : cn τ = false := by simpa using hc
      have e1 := op_outAtom_run (QUO2aRun.stepDataT P' Z' R' bs t') cn τ hc'
      have e2 := op_outAtom_run (QUO2aRun.stepDataT P Z R' bs t) cn τ hc'
      refine (le_of_eq (congrArg norm (congrArg₂ (fun a b : Op L => a - b) e1 e2))).trans ?_
      refine (hLt τ hc').trans ?_
      have h1 : ∑ k ∈ Bt τ, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, (∑ k ∈ Bt τ, ρ b k) * d b := by
        refine (Finset.sum_le_sum fun k _ => hrot k).trans (le_of_eq ?_)
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
      have h2 : 2 * Mt τ * ∑ k ∈ Bt τ, ‖(t' k : Op L) - (t k : Op L)‖ ≤
          ∑ b ∈ cols, (2 * Mt τ * ∑ k ∈ Bt τ, ρ b k) * d b := by
        calc 2 * Mt τ * ∑ k ∈ Bt τ, ‖(t' k : Op L) - (t k : Op L)‖
            ≤ 2 * Mt τ * ∑ b ∈ cols, (∑ k ∈ Bt τ, ρ b k) * d b :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two (hMt τ))
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      refine (add_le_add hat h2).trans (le_of_eq ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold tabLBT
      rw [QUNear.ite_neg' hc]
      ring

end Cols

/-! ## 4. `ItemInv` after the step, series form: `itemInv_step_T` -/

section ItemInvStep
variable {Z Z' : GState L} {P P' : Params} (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
  (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
  (bs : List QUO2aRun.Trip) (t t' : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool)

theorem tabLBT_nonneg {ua : Z.st.aIdx → ℝ} {up : Z.st.pend.idx → ℝ} (hua : ∀ j, 0 ≤ ua j)
    (hup : ∀ q, 0 ≤ up q) {Mt : TIx L bs → ℝ}
    (hMt : ∀ τ, 0 ≤ Mt τ) (Bt : TIx L bs → Finset (Fin bs.length)) {ρ : Fin bs.length → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) (τ : TIx L bs) : 0 ≤ tabLBT P Z R' bs t cn ua up Mt Bt ρ τ := by
  unfold tabLBT
  refine add_nonneg (asgBT_nonneg R' bs t hua hup τ) ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg zero_le_two (hMt τ)) (Finset.sum_nonneg fun k _ => hρ k)

variable {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ} {cols : Finset QUO2aRun.Bix}
  {d : QUO2aRun.Bix → ℝ}

include hm in
/-- **`ItemInv` after the step, series form** (`QPS2.itemInv_step`, rule (T)): the finite cover `S`, `hS` is
deleted, `hs`, `hs'` and `hupS` are added, and `stA` is replaced by `stAT`. -/
theorem itemInv_step_T {W' ε u : ℝ}
    (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ) (uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ)
    (upU : QUO2aRun.Bix → Z.st.pend.idx → ℝ)
    (hua : ∀ b j, 0 ≤ ua b j) (huo : ∀ b i, 0 ≤ uo b i) (hup : ∀ b q, 0 ≤ upU b q)
    (hA : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤ ∑ b ∈ cols, ua b j * d b)
    (hO : ∀ i, ‖(Z'.st.ord.entry (eoU e i)).op - (Z.st.ord.entry i).op‖ ≤ ∑ b ∈ cols, uo b i * d b)
    (hP : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤
      ∑ b ∈ cols, upU b q * d b)
    (ρ : QUO2aRun.Bix → Fin bs.length → ℝ) (hρ : ∀ b k, 0 ≤ ρ b k)
    (hrot : ∀ k, ‖(t' k : Op L) - (t k : Op L)‖ ≤ ∑ b ∈ cols, ρ b k * d b)
    (Mo : Z.st.ord.idx → ℝ) (hMo : ∀ i, 0 ≤ Mo i) (Bo : Z.st.ord.idx → Finset (Fin bs.length))
    (hLo : ∀ i, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.ord.entry i).op
      (Z'.st.ord.entry (eoU e i)).op (Mo i) (Bo i))
    (Mp : Z.st.pend.idx → ℝ) (hMp : ∀ q, 0 ≤ Mp q) (Bp : Z.st.pend.idx → Finset (Fin bs.length))
    (hLp : ∀ q, LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t' (Z.st.pend.entry q).op
      (Z'.st.pend.entry (epU e hne hne' q)).op (Mp q) (Bp q))
    (Mt : TIx L bs → ℝ) (hMt : ∀ τ, 0 ≤ Mt τ) (Bt : TIx L bs → Finset (Fin bs.length))
    (hLt : ∀ τ, cn τ = false → LocConjB (P := P) (P' := P') (Z := Z) (Z' := Z') R' bs t t'
      ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) (Mt τ) (Bt τ))
    (hH : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian)
    (hH' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P' Z' R' bs t').Atab τ) c).IsHermitian)
    (hs : Summable fun q => ‖(Z.st.pend.entry q).op‖)
    (hs' : Summable fun q => ‖(Z'.st.pend.entry q).op‖)
    (hupS : ∀ b ∈ cols, ∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then upU b q else 0)
    (hEA : ∀ b ∈ cols, ∀ j, stAT P Z R' bs t cn ua upU Mt Bt ρ b j ≤
      env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).weight
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).grade (Pf b)
        (aPhi φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j)))
    (hEO : ∀ b ∈ cols, ∀ i, stO (P := P) R' bs t cn uo upU Mo Bo Mp Bp ρ b i ≤
      env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).weight
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).grade (Pf b)
        (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).anchor))
    (hEP : ∀ b ∈ cols, ∀ q, stP (P := P) R' bs t cn upU Mp Bp ρ b q ≤
      env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).weight
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).grade (Pf b)
        (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).anchor))
    (hSA : ∀ b ∈ cols, ∑ j, stAT P Z R' bs t cn ua upU Mt Bt ρ b j ≤ W' * ε ^ (u * (Pf b : ℝ)))
    (hSO : ∀ b ∈ cols, ∀ s : Finset (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.idx,
      ∑ i ∈ s, stO (P := P) R' bs t cn uo upU Mo Bo Mp Bp ρ b i ≤ W' * ε ^ (u * (Pf b : ℝ)))
    (hSP : ∀ b ∈ cols, ∀ s : Finset (PSub (UL L) (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)),
      ∑ q ∈ s, stP (P := P) R' bs t cn upU Mp Bp ρ b q ≤ W' * ε ^ (u * (Pf b : ℝ))) :
    ItemInv W' ε u Pf φ cols d (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)
      (QUO2aRun.outR (QUO2aRun.stepDataT P' Z' R' bs t') cn) := by
  have h := step_colsL_T hm e hne hne' R' bs t t' cn cols d ua uo upU hA hO hP ρ hrot Mo hMo Bo hLo Mp hMp
    Bp hLp Mt hMt Bt hLt hH hH' hupS hs hs'
  have hinj : ∀ (M : ℝ) (B : Finset (Fin bs.length)) (b : QUO2aRun.Bix), 0 ≤ M →
      0 ≤ 2 * M * ∑ k ∈ B, ρ b k := fun M B b hM =>
    mul_nonneg (mul_nonneg zero_le_two hM) (Finset.sum_nonneg fun k _ => hρ b k)
  refine ⟨stepIsoU hm e hne hne' R' bs t t' cn, stAT P Z R' bs t cn ua upU Mt Bt ρ,
    stO (P := P) R' bs t cn uo upU Mo Bo Mp Bp ρ, stP (P := P) R' bs t cn upU Mp Bp ρ, fun b x => ?_, fun b x => ?_,
    fun b q => add_nonneg (hup b _) (hinj _ _ b (hMp _)), fun x => ?_, fun x => ?_, fun q => ?_,
    hEA, hEO, hEP, hSA, hSO, hSP⟩
  · rcases x with j | τ
    · exact hua b j.1
    · exact tabLBT_nonneg R' bs t cn (hua b) (hup b) hMt Bt (hρ b) τ
  · rcases x with i | q
    · exact add_nonneg (huo b i) (hinj _ _ b (hMo i))
    · exact add_nonneg (hup b q.1) (hinj _ _ b (hMp q.1))
  · have := h.atom ⟨x, Finset.subset_univ _⟩
    rw [sub_zero] at this
    refine this.trans (le_of_eq ?_)
    rcases x with j | τ <;> rfl
  · have := h.ord ⟨x, Finset.subset_univ _⟩
    refine this.trans (le_of_eq ?_)
    rcases x with i | q
    · show ∑ b ∈ cols, (uo b i + 2 * Mo i * ∑ k ∈ Bo i, ρ b k) * d b = _
      rfl
    · rfl
  · exact h.pend q

end ItemInvStep

end QFGeoPJ
