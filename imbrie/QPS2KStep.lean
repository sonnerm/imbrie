import imbrie.QPS2KSector
import imbrie.QPS2KEnvelope
import imbrie.QPS2KCols
import imbrie.QPS2KBudget
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.QUNearDef
import imbrie.QPS2Inv

/-! Closure of the six scalar clauses of the S2 step from source bounds,
injection floors, pointed reach, transfer inventories and scalar rates. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset
namespace QPS2K
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1RLDefs I1OpStep QUNear QPS2

variable {L : ℕ} {Z : GState L} {P : Params} {bs : List QUO2aRun.Trip}
  (R' : PP.Reg) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool) (D : Data Z bs)

/-- Exactly the six scalar output clauses used by `QPS2.itemInv_step`, for
one source column.  This is a conclusion of `step_bounds`, not an input. -/
structure OutputBounds (W' ε u : ℝ) (Pf : QUO2aRun.Bix → ℕ)
    (φ : QUO2aRun.Bix → Fin L → ℝ) (b : QUO2aRun.Bix)
    (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ) (uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ)
    (up : QUO2aRun.Bix → Z.st.pend.idx → ℝ) : Prop where
  aEnv : ∀ j, D.outA P R' t cn ua up b j ≤
    env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).weight
      ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).grade (Pf b)
      (aPhi φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j))
  oEnv : ∀ i, D.outO P R' t cn uo up b i ≤
    env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).weight
      ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).grade (Pf b)
      (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).anchor)
  pEnv : ∀ q, D.outP P R' t cn up b q ≤
    env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).weight
      ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).grade (Pf b)
      (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).anchor)
  aSector : ∑ j, D.outA P R' t cn ua up b j ≤ W' * ε ^ (u * (Pf b : ℝ))
  oSector : ∀ s : Finset (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.idx,
    ∑ i ∈ s, D.outO P R' t cn uo up b i ≤ W' * ε ^ (u * (Pf b : ℝ))
  pSector : ∀ s : Finset (PSub (UL L) (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)),
    ∑ q ∈ s, D.outP P R' t cn up b q ≤ W' * ε ^ (u * (Pf b : ℝ))

/-- All six output clauses from the input invariant's scalar bounds, reached
record floors, per-birth reach, and weighted kind-transfer inventories. -/
theorem step_bounds {V W' ε u Γ Rt Ro Rp θA θO m : ℝ}
    {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ} {b : QUO2aRun.Bix}
    {old : Finset QUO2aRun.Bix} {weights : Fin bs.length → ℝ}
    {ua : QUO2aRun.Bix → Z.st.aIdx → ℝ} {uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ}
    {up : QUO2aRun.Bix → Z.st.pend.idx → ℝ}
    (hV : 0 ≤ V) (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u)
    (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u) (hD : D.Nonneg)
    (hRt : 0 ≤ Rt) (hRo : 0 ≤ Ro) (hRp : 0 ≤ Rp)
    (hC : ColBounds Z V ε u Pf φ b (ua b) (uo b) (up b))
    (hF : Floors (P := P) R' t D Γ Pf φ old b)
    (hR : Reach (P := P) R' t cn D weights Rt Ro Rp)
    (hT : V = 0 ∨ Transfer (P := P) R' t D ε u Pf φ b θA θO)
    (hResp : D.Response old ε u Pf b weights m)
    (hB : Budget V W' Rt Ro Rp θA θO m) :
    OutputBounds (P := P) R' t cn D W' ε u Pf φ b ua uo up := by
  have hE : 0 ≤ ε ^ (u * (Pf b : ℝ)) := Real.rpow_nonneg hε.le _
  have hnorm : ∀ r a, 0 ≤ r →
      V * (1 + a) * ε ^ (u * (Pf b : ℝ)) + 2 * r * D.weightedMass weights b ≤
        (V * (1 + a) + 2 * r * m) * ε ^ (u * (Pf b : ℝ)) := by
    intro r a hr
    have := mul_le_mul_of_nonneg_left hResp.weighted (mul_nonneg zero_le_two hr)
    nlinarith
  have hSA := ((atom_sector R' t cn D ua uo up hV hε.le hD hC hR hT).trans
    (hnorm Rt θA hRt)).trans (mul_le_mul_of_nonneg_right hB.atom hE)
  have hSO := fun s => ((ord_sector R' t cn D ua uo up hV hε.le hD hC hR hT s).trans
    (hnorm (Ro + Rp) θO (add_nonneg hRo hRp))).trans
      (mul_le_mul_of_nonneg_right hB.ord hE)
  have hSP := fun s => ((pend_sector R' t cn D ua uo up hV hε.le hD hC hR hT s).trans
    (by simpa using hnorm Rp 0 hRp)).trans (mul_le_mul_of_nonneg_right hB.pend hE)
  exact ⟨atom_envelope R' t cn D hε hD hResp hB.point hC hSA,
    ord_envelope R' t cn D hε hε1 hu hΓ0 hΓ hD hResp hB.point hC hF,
    pend_envelope R' t cn D hε hε1 hu hΓ0 hΓ hD hResp hB.point hC hF,
    hSA, hSO, hSP⟩

/-- Scalar comparisons for one clock.  The run theorem prescribes its output
constant `W'`; a witness must fit that prescribed loss.  Constructing uniform
primitive inventory estimates along the run remains a separate obligation. -/
structure Rates (W R Rt Ro Rp η θ θA θO : ℝ) : Prop where
  initial : 2 * R ≤ W
  reachOne : 1 ≤ R
  tableNonneg : 0 ≤ Rt
  ordNonneg : 0 ≤ Ro
  pendNonneg : 0 ≤ Rp
  table : Rt ≤ R
  records : Ro + Rp ≤ R
  responseNonneg : 0 ≤ η
  transferNonneg : 0 ≤ θ
  assigned : θA ≤ θ
  released : θO ≤ θ

/-- The old/fresh split turns rate bounds into the four scalar comparisons. -/
theorem budget_cols {old : Finset QUO2aRun.Bix} {W R Rt Ro Rp η θ θA θO : ℝ}
    {b : QUO2aRun.Bix} {m : ℝ} (hm : 0 ≤ m) (h : Rates W R Rt Ro Rp η θ θA θO)
    (ho : b ∈ old → m ≤ η * W) (hn : b ∉ old → m ≤ 1) :
    Budget (colWeight old W b) (W * (1 + θ + 2 * R * η)) Rt Ro Rp θA θO m := by
  by_cases hb : b ∈ old
  · simp only [colWeight, hb, ↓reduceIte]
    exact budget_old h.initial h.reachOne h.ordNonneg h.table h.records h.responseNonneg
      h.transferNonneg h.assigned h.released hm (ho hb)
  · simp only [colWeight, hb, ↓reduceIte]
    exact budget_fresh h.initial h.reachOne h.ordNonneg h.table h.records h.responseNonneg
      h.transferNonneg hm (hn hb)

end QPS2K
