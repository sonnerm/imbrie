import imbrie.QALocalCancel
import imbrie.QALocalRegion
import imbrie.QAExteriorFinish
import imbrie.QALastBirth

/-! # Localized bill for the error after removing the selected gap -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel

namespace QAProtected.Local
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ} {x y : QPT1Price.coords e → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "H₀" => QUGCbStmt.chg (L := L) (Prod.fst r)
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "V₀" => windows Crec P L e

omit [QRPC.Adm Crec] in
theorem labels (r : QPRLK.RowKey'') (z : Fin L) (hz : z ∉ QUGCbStmt.chg r.1) :
    (QPRLT1.labL r.1.2.2.1 : Config L) z = QPRLT1.labL r.1.2.2.2 z := by
  by_contra hn
  exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)

theorem difference (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀) (hy : y ∈ D₀)
    {τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)} (h : QAChoose.Selected J₀ r k τ)
    (ho : ∀ c, c ∉ QARadial.columns e (I1WRun.boxS (F₀).bp ((F₀).P γ) 0 L (k+1) (QFEtM4.qOf r τ).2.2) → x c = y c)
    {b : ℝ} (hc : Cost T₀ H₀ J₀ V₀ (k+1) (b / 2)) :
    |(QPRLK.Fr'' F₀ p₀ γ L e n r y - QACoreM4.lead F₀ p₀ γ e r τ y) -
      (QPRLK.Fr'' F₀ p₀ γ L e n r x - QACoreM4.lead F₀ p₀ γ e r τ x)| ≤ b := by
  have hl := QFTyIDr.locRunOfOp (Crec := Crec) P (QFTyIDr.opOnDr (Crec := Crec) P hs)
  have hf (z : QPT1Price.coords e → ℝ) (hz : z ∈ D₀) : QPRLK.Fr'' F₀ p₀ γ L e n r z =
      QUO2aRun.FeR F₀ p₀ γ L e r.1 (QUO2aRun.ownAt F₀ γ L e z) (fun _ _ => false) z :=
    (QFTyIR3b.extC_of_locRun hl γ hγ L e n r hr z hz.1).trans (QUO2aRun.FeR_own _ _ _ _ _ _ _).symm
  have hin (z : QPT1Price.coords e → ℝ) (hz : z ∈ D₀) :=
    QALastBirth.atInside F₀ p₀ γ e r z rfl (QFEtAuditR6.locRun_dStar hs hγ hr z hz) h.lt τ
      (QAMultiCore.middle r τ) (fun i hi => ite_eq_left hi) (fun i hi => (ite_eq_right hi).symm)
  rw [hf y hy, hf x hx, ← hin y hy, ← hin x hx]
  obtain ⟨D,hD⟩ := clean_start hs hγ hr hx hy h ho
  have hp := QFEtAuditR6.locRun_dStar hs hγ hr
  exact cancel (QAExcess.ok_of_domain hγ hr hx hy) ((safe hs hγ hr hx hy h).maximal _ _)
    (region hs hγ hr hx) (physical_run F₀ p₀ γ e r.1 x (hp x hx))
    (physical_run F₀ p₀ γ e r.1 y (hp y hy)) h.lt hD hc (QPRLT1.labL r.1.2.2.1) _ _ (labels r) stable_eq

end QAProtected.Local
