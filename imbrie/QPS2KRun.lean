import imbrie.QPS2KStep
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.QUNearDef
import imbrie.QPS2IStep

/-! S2 step integration which keeps the chosen zero extension.  The new
residual contains primitive local, floor, reach and transfer data, and contains
none of the six desired output inequalities. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset
namespace QPS2K
open MBL Matrix ImbrieModel PX PX.PW I1RLDefs I1OpStep QUNear QPS2

variable {L : ℕ}

section Step
variable (P : Params) (Z Z' : GState L) (hne : ∀ q, (Z.ori q).I.Nonempty)
  (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
  (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
  (W W' ε u Γ : ℝ) (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin L → ℝ)
  (old cols : Finset QUO2aRun.Bix) (d : QUO2aRun.Bix → ℝ) (e : LocIso (UL L) Z Z')

/-- Primitive witnesses for one localized step.  `rotation` is obtained from
the existing `rot_mix_cols` in the frozen run; `response` is its quantitative
column inventory.  No envelope/sector of `stA`, `stO` or `stP` is assumed. -/
structure StepWitness where
  data : Data Z bs
  weights : Fin bs.length → ℝ
  rate : QUO2aRun.Bix → ℝ
  R : ℝ
  Rt : ℝ
  Ro : ℝ
  Rp : ℝ
  η : ℝ
  θ : ℝ
  θA : ℝ
  θO : ℝ
  rates : Rates W R Rt Ro Rp η θ θA θO
  loss : W * (1 + θ + 2 * R * η) ≤ W'
  nonneg : data.Nonneg
  rotation : ∀ i, ‖(t' i : Op L) - (t i : Op L)‖ ≤ ∑ b ∈ cols, data.rho b i * d b
  ordLocal : ∀ i, LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs t t'
    (Z.st.ord.entry i).op (Z'.st.ord.entry (eoU e i)).op (data.Mo i) (data.Bo i)
  pendLocal : ∀ q, LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs t t'
    (Z.st.pend.entry q).op (Z'.st.pend.entry (epU e hne hne' q)).op (data.Mp q) (data.Bp q)
  tableLocal : ∀ τ, cn τ = false → LocConjB (P := P) (P' := P) (Z := Z) (Z' := Z') R' bs t t'
    ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) ((QUO2aRun.stepDataT P Z' R' bs t').Atab τ)
    (data.Mt τ) (data.Bt τ)
  hermitian : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P Z R' bs t).Atab τ) c).IsHermitian
  hermitian' : ∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT P Z R' bs t).tCore τ) ((QUO2aRun.stepDataT P Z' R' bs t').Atab τ) c).IsHermitian
  assignment : ∀ τ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ → q ∈ data.S τ
  floor : ∀ b ∈ cols, Floors (P := P) R' t data Γ Pf φ old b
  reach : Reach (P := P) R' t cn data weights Rt Ro Rp
  transfer : ∀ b ∈ cols, b ∈ old → Transfer (P := P) R' t data ε u Pf φ b θA θO
  response : ∀ b ∈ cols, data.Response old ε u Pf b weights (rate b)
  oldRate : ∀ b ∈ cols, b ∈ old → rate b ≤ η * W
  freshRate : ∀ b ∈ cols, b ∉ old → rate b ≤ 1

/-- The repaired residual quantifies over input coefficients on the OLD
columns.  The proof, rather than the residual, supplies their zero extension. -/
def StepResZero : Prop :=
  ∀ (e : LocIso (UL L) Z Z') ua uo up,
    ItemInvB W ε u Pf φ old d e ua uo up →
      Nonempty (StepWitness P Z Z' hne hne' R' bs t t' cn W W' ε u Γ Pf φ old cols d e)

end Step

/-- The actual step invariant, with its six scalar clauses discharged.  This
uses the unchanged `QPS2.itemInv_step`; the chosen source coefficients are the
explicit zero extension of the old invariant witness. -/
theorem itemInv_step_of_witness {P : Params} {Z Z' : GState L}
    {hne : ∀ q, (Z.ori q).I.Nonempty} {hne' : ∀ q, (Z'.ori q).I.Nonempty}
    {R' : PP.Reg} {bs : List QUO2aRun.Trip}
    {t t' : Fin bs.length → unitaryGroup (Config L) ℂ} {cn : TIx L bs → Bool}
    {W W' ε u Γ : ℝ} {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ}
    {old cols : Finset QUO2aRun.Bix} {d : QUO2aRun.Bix → ℝ} {e : LocIso (UL L) Z Z'}
    {ua : QUO2aRun.Bix → Z.st.aIdx → ℝ} {uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ}
    {up : QUO2aRun.Bix → PSub (UL L) Z → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u)
    (hsub : old ⊆ cols) (hB : ItemInvB W ε u Pf φ old d e ua uo up)
    (s : StepWitness P Z Z' hne hne' R' bs t t' cn W W' ε u Γ Pf φ old cols d e) :
    ItemInv W' ε u Pf φ cols d (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)
      (QUO2aRun.outR (QUO2aRun.stepDataT P Z' R' bs t') cn) := by
  let raw : QUO2aRun.Bix → Z.st.pend.idx → ℝ :=
    fun b q => up b ⟨q, Finset.subset_univ _, hne q⟩
  let a := zeroExtend old ua
  let o := zeroExtend old uo
  let p := zeroExtend old raw
  have hW : 0 ≤ W := by linarith [s.rates.initial, s.rates.reachOne]
  have hc : ∀ b, ColBounds Z (colWeight old W b) ε u Pf φ b (a b) (o b) (p b) :=
    fun b => colBounds_zeroExtend hne hB b
  have ho : ∀ b ∈ cols,
      OutputBounds (P := P) R' t cn s.data W' ε u Pf φ b a o p := by
    intro b hb
    have hbudget := budget_cols (s.response b hb).nonneg s.rates (s.oldRate b hb) (s.freshRate b hb)
    have hbudget' : Budget (colWeight old W b) W' s.Rt s.Ro s.Rp s.θA s.θO (s.rate b) :=
      ⟨hbudget.point.trans s.loss, hbudget.atom.trans s.loss,
        hbudget.ord.trans s.loss, hbudget.pend.trans s.loss⟩
    have ht : colWeight old W b = 0 ∨
        Transfer (P := P) R' t s.data ε u Pf φ b s.θA s.θO := by
      by_cases hbOld : b ∈ old
      · exact Or.inr (s.transfer b hb hbOld)
      · exact Or.inl (by simp [colWeight, hbOld])
    exact step_bounds R' t cn s.data (colWeight_nonneg old hW b) hε hε1 hu hΓ0 hΓ s.nonneg
      s.rates.tableNonneg s.rates.ordNonneg s.rates.pendNonneg (hc b) (s.floor b hb) s.reach
      ht (s.response b hb) hbudget'
  obtain ⟨ha0, ho0, hp0, ha1, ho1, hp1, _⟩ := hB
  have ha : ∀ j, ‖(Z'.st.atom (eaU e j)).op - (Z.st.atom j).op‖ ≤
      ∑ b ∈ cols, a b j * d b := fun j =>
    (ha1 j).trans (le_of_eq (zeroExtend_sum hsub ua d j).symm)
  have hordinary : ∀ i, ‖(Z'.st.ord.entry (eoU e i)).op - (Z.st.ord.entry i).op‖ ≤
      ∑ b ∈ cols, o b i * d b := fun i =>
    (ho1 i).trans (le_of_eq (zeroExtend_sum hsub uo d i).symm)
  have hp : ∀ q, ‖(Z'.st.pend.entry (epU e hne hne' q)).op - (Z.st.pend.entry q).op‖ ≤
      ∑ b ∈ cols, p b q * d b := by
    intro q
    have hh := hp1 ⟨q, Finset.subset_univ _, hne q⟩
    rw [epU_apply]
    exact hh.trans (le_of_eq (zeroExtend_sum hsub raw d q).symm)
  exact itemInv_step (I1QNat.SameMeta.refl P) e hne hne' R' bs t t' cn a o p
    (zeroExtend_nonneg old ha0) (zeroExtend_nonneg old ho0)
    (zeroExtend_nonneg old (fun b q => hp0 b _)) ha hordinary hp s.data.rho s.nonneg.2.2.2 s.rotation
    s.data.Mo s.nonneg.1 s.data.Bo s.ordLocal s.data.Mp s.nonneg.2.1 s.data.Bp s.pendLocal
    s.data.Mt s.nonneg.2.2.1 s.data.Bt s.tableLocal s.hermitian s.hermitian' s.data.S s.assignment
    (fun b hb => (ho b hb).aEnv) (fun b hb => (ho b hb).oEnv) (fun b hb => (ho b hb).pEnv)
    (fun b hb => (ho b hb).aSector) (fun b hb => (ho b hb).oSector) (fun b hb => (ho b hb).pSector)

theorem itemInv_stepResZero {P : Params} {Z Z' : GState L}
    {hne : ∀ q, (Z.ori q).I.Nonempty} {hne' : ∀ q, (Z'.ori q).I.Nonempty}
    {R' : PP.Reg} {bs : List QUO2aRun.Trip}
    {t t' : Fin bs.length → unitaryGroup (Config L) ℂ} {cn : TIx L bs → Bool}
    {W W' ε u Γ : ℝ} {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ}
    {old cols : Finset QUO2aRun.Bix} {d : QUO2aRun.Bix → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u)
    (hsub : old ⊆ cols)
    (hres : StepResZero P Z Z' hne hne' R' bs t t' cn W W' ε u Γ Pf φ old cols d)
    (h : ItemInv W ε u Pf φ old d Z Z') :
    ItemInv W' ε u Pf φ cols d (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)
      (QUO2aRun.outR (QUO2aRun.stepDataT P Z' R' bs t') cn) := by
  obtain ⟨e, ua, uo, up, hB⟩ := h
  obtain ⟨s⟩ := hres e ua uo up hB
  exact itemInv_step_of_witness hε hε1 hu hΓ0 hΓ hsub hB s

end QPS2K
