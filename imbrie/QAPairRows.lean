import imbrie.QAPairProfile
import imbrie.QASelect
import imbrie.QACollar
import imbrie.QFEtAuditR6

/-! # The physical prefix at the actual core and free choices -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS

namespace QAPair
variable {L : ℕ}

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {x : QPT1Price.coords e → ℝ} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e

theorem selected_together (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀)
    {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)} (h : QAChoose.Selected J₀ r k τ) :
    Together (QARadial.columns e (I1WRun.boxS (F₀).bp ((F₀).P γ) 0 L (k+1) (QFEtM4.qOf r τ).2.2)) := by
  intro h0
  obtain ⟨y, hy, hyB⟩ := h.meets
  have hl := QFEtAuditR6.locRun_dStar hs hγ hr x hx
  have hBS : clip L (I1OpStep.tB τ) ⊆ clip L (QFEtM4.qOf r τ).2.2 :=
    clip_mono ((hl.clock k h.lt).reg.BS _ (List.get_mem _ τ.1))
  have hm := QACollar.margin (QFTyIRootInert.clockStmt_F3g P QUConst.qStar γ)
    hr hx.1 hl h.lt τ (Finset.mem_filter.mp hy).2 (hBS hyB) h0
  exact together_of_closed (QARadial.closed_of_margin _ _ hm) h0

end QAPair
