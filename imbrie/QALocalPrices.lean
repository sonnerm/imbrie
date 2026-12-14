import imbrie.QALocalFree
import imbrie.QAEncoderProtectedLater
import imbrie.QALastRadial
import imbrie.QARemainder

/-! # Type I prices on the restricted records, with no low pending contribution after a selected birth -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected.Local
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}
local notation "p₀" => QUConst.qStar.par1

def FieldPrice (C : QRPC.ConstRec) (P : DisorderLaw) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) (r : QPRLK.RowKey'') (c : QPT1Price.coords e) : Prop :=
  let F := QXFinal3.F3g C P QUConst.qStar
  let V := windows C P L e
  let D := QCDom.DStar F p₀ γ L e n r
  let J := QPT1Price.jOf F.par e
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {c} u x ∈ D →
    RunBudget (QARoster.pair F p₀ γ L e r.1 x (SLPolar.dil {c} u x)) V
      (need (QUGCbStmt.chg r.1) J V) 0 J
      (QPConstEx.epsOf γ) |SLPolar.dil {c} u x c - x c|

def BirthPrice (C : QRPC.ConstRec) (P : DisorderLaw) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) (r : QPRLK.RowKey'') (k : ℕ)
    (τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k)) : Prop :=
  let F := QXFinal3.F3g C P QUConst.qStar
  let V := windows C P L e
  let D := QCDom.DStar F p₀ γ L e n r
  let J := QPT1Price.jOf F.par e
  let S := QARadial.columns e (I1WRun.boxS F.bp (F.P γ) 0 L (k+1) (I1VCompose.tS τ))
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil S u x ∈ D →
    HighBudget (QARoster.pair F p₀ γ L e r.1 x (SLPolar.dil S u x)) V
      (need (QUGCbStmt.chg r.1) J V) (k+1) J
      (insideBuffer (L := L) (I1OpStep.tB τ) k) (QPConstEx.epsOf γ)
      (∑ j ∈ S, |x j - SLPolar.dil S u x j|)

def Costs (C : QRPC.ConstRec) (P : DisorderLaw) : Prop :=
  let F := QXFinal3.F3g C P QUConst.qStar
  ∀ γ, F.InRange γ → ∀ L e n (r : QPRLK.RowKey''),
    ∀ hr : (QPD4.rowBaseC'' F p₀ γ L e n r).Nonempty, QPT1Price.jOf F.par e ≠ 0 →
    (QCDom.DStar F p₀ γ L e n r).Nonempty → ¬ QALastRadial.Last F L e r →
    ((∃ d : Fin L, QAChoose.Free (QPT1Price.jOf F.par e) r d) →
      ∃ d : Fin L, ∃ h : QAChoose.Free (QPT1Price.jOf F.par e) r d,
      FieldPrice C P γ L e n r (QUT1Zero.kOf e d (QARadial.changed_pivot hr (Finset.mem_filter.mp h.1).2).1)) ∧
    ((∃ k, ∃ τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k),
        QAChoose.Selected (QPT1Price.jOf F.par e) r k τ) →
      ∃ k, ∃ τ : I1OpStep.TIx L (I1OpRun.birthsAt (QPRLT1.decH r.1.1) k),
        QAChoose.Selected (QPT1Price.jOf F.par e) r k τ ∧
        BirthPrice C P γ L e n r k τ)

theorem other (hs : QFTyIR3.StripNeedC Crec P) (hc : Costs Crec P) :
    QALastRadial.Other Crec P := by
  intro γ hγ L e n r hr hj hd hl
  obtain ⟨hf, hb⟩ := hc γ hγ L e n r hr hj hd hl
  obtain ⟨x, hx⟩ := hd
  have h := QFEtAuditR6.locRun_dStar hs hγ hr x hx
  rcases QAChoose.select hr (QAChoose.chain (r := r) h) with h1 | h2
  · obtain ⟨d, hfree, hcost⟩ := hf h1
    refine Or.inl (free hs hγ hr hfree ?_)
    intro c z hz u hu hzu
    exact free_of_reserves hγ hr hz hzu c (hcost z hz u hu hzu)
  · obtain ⟨k, τ, hsel, hcost⟩ := hb h2
    obtain ⟨y, hy, hyB⟩ := hsel.meets
    let β := fun _ : QPT1Price.coords e => 8 * rate (QPConstEx.epsOf γ) (k+1)
    refine Or.inr (QARemainder.radial_of hs hγ hr ⟨x, hx⟩ hsel.lt τ (Finset.mem_filter.mp hy).2 hyB
      (fun z => QPRLK.Fr'' (QXFinal3.F3g Crec P QUConst.qStar) p₀ γ L e n r z -
        QACoreM4.lead (QXFinal3.F3g Crec P QUConst.qStar) p₀ γ e r τ z)
      (fun _ _ => rfl) β ?_)
    refine ⟨?_,core_columns_bill (τ := τ) hγ hr,?_⟩
    · intro c _
      have hFT : (QPConstEx.FT P.densityBound).InRange γ := QPConstEx.inRange_of_c hγ
      exact mul_nonneg (by norm_num) (rate_nonneg (QPConstEx.eps_of_inRange hFT).1.le _)
    · intro z hz u hu hzu
      let F := QXFinal3.F3g Crec P QUConst.qStar
      let S := QARadial.columns e (I1WRun.boxS F.bp (F.P γ) 0 L (k+1) (I1VCompose.tS τ))
      have ho : ∀ c, c ∉ S → z c = SLPolar.dil S u z c := fun _ hn => (ite_eq_right hn).symm
      exact difference hs hγ hr hz hzu hsel ho
        (later_charges hs hγ hr hz hzu hsel (exterior hs hγ hr hz hzu hsel ho)
          (hcost z hz u hu hzu))

end QAProtected.Local
