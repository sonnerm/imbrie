import imbrie.QAEncoderProtectedEnvelope
import imbrie.QAGaugeWindowStep

/-! # A monitor of an aligned run bounds the ordinary and pending entries of the actual pair -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX.PW QAGauge

namespace QAProtected
namespace Prices

variable {L : ℕ} {ε : ℝ} {Y : GState L} {V : Finset (Fin L)}
variable {κ : Type} {S : Finset κ} {site : κ → ℤ} {dv : κ → ℝ}
    {Y' : GState L} {p : QPGauge.Phase (Config L)}

private def unmapM {m : Op L → Op L}
    {gs : Fin Y'.st.part.n → Matrix.unitaryGroup (Config L) ℂ}
    {U : Matrix.unitaryGroup (Config L) ℂ}
    (e : I1RLDefs.LocIso (QUNear.UL L) Y (QUP3.mapG m Y' gs U)) :
    I1RLDefs.LocIso (QUNear.UL L) Y Y' :=
  ⟨e.k_eq,e.cells,e.plus,e.ea,e.ea_kind,e.ea_book,e.eo,e.eo_grade,e.eo_anchor,
    e.eo_weight,e.eo_book,e.ep,e.ep_grade,e.ep_anchor,e.ep_weight,e.ep_book,e.ep_base,
    e.eg,e.eg_I,e.eg_n,e.eg_live,e.ep_orig⟩

def unmap {gs : Fin Y'.st.part.n → Matrix.unitaryGroup (Config L) ℂ}
    {U : Matrix.unitaryGroup (Config L) ℂ}
    (e : I1RLDefs.LocIso (QUNear.UL L) Y (QUP3.cjG p Y' gs U)) :
    I1RLDefs.LocIso (QUNear.UL L) Y Y' := unmapM e

structure Tracked (V : Finset (Fin L)) (p : QPGauge.Phase (Config L))
    (ε : ℝ) (φ : Fin L → ℝ) {Y Y' : GState L} (e : I1RLDefs.LocIso (QUNear.UL L) Y Y') : Prop where
  ord : ∀ i, I1RLDefs.oSupp Y i ⊆ V → 1 ≤ (Y.st.ord.entry i).grade →
    let a := Y.st.ord.entry i
    ‖QPGauge.cj p.U (Y'.st.ord.entry (QUNear.eoU e i)).op - a.op‖ ≤
      fee (ε^5) φ a.grade a.anchor a.weight
  pend : ∀ q : I1RLDefs.PSub (QUNear.UL L) Y, I1RLDefs.pSupp Y q.1 ⊆ V →
    1 ≤ (Y.st.pend.entry q.1).grade →
    let a := Y.st.pend.entry q.1
    ‖QPGauge.cj p.U (Y'.st.pend.entry (e.ep q).1).op - a.op‖ ≤
      fee (ε^5) φ a.grade a.anchor a.weight

def Aligned (V : Finset (Fin L)) (p : QPGauge.Phase (Config L))
    (ε : ℝ) (S : Finset κ) (site : κ → ℤ) (dv : κ → ℝ) (Y Y' : GState L) : Prop :=
  ∃ (Z : GState L) (W u : ℝ) (ψ : κ → Fin L → ℝ) (tb : κ → Y.st.aIdx → ℝ),
    QUP3.PRel p Y' Z ∧ 93 ≤ u ∧ W ≤ ε ^ (93-u) ∧ (∀ c z, lengthAt (site c) z ≤ ψ c z) ∧
      ∃ e : I1RLDefs.LocIso (QUNear.UL L) Y Z, Monitor V W ε u S ψ dv tb e

theorem aligned_to_actual (hε : 0 < ε) (h1 : ε ≤ 1/2) (hd : ∀ c, 0 ≤ dv c)
    (h : Aligned V p ε S site dv Y Y') :
    ∃ e : I1RLDefs.LocIso (QUNear.UL L) Y Y', Tracked V p ε (charge ε S site dv) e := by
  obtain ⟨Z,W,u,ψ,tb,⟨gs,U,rfl,_⟩,hu,hW,hψ,e,hm⟩ := h
  refine ⟨unmap e,?_,?_⟩
  · intro i hi hg
    exact (hm.ord i hi).trans (envelope hε h1 hu hW hd hψ _ hg _)
  · intro q hq hg
    exact (hm.pend q hq).trans (envelope hε h1 hu hW hd hψ _ hg _)

end Prices
end QAProtected
