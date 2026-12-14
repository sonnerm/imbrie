import imbrie.QAEncoderProtectedShift

/-! # The least profile at a localized Type I shell -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "T₀" => QARoster.pair F₀ p₀ γ L e (Prod.fst r) x y
local notation "TG" => shifted F₀ p₀ γ L e n r x y

theorem register_before (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hj : j < J₀) :
    PP.WFReg QPConstEx.parT j ((TG).rA j).F ∧ PX.PW.RegBound (TG).W.P ((TG).rA j).Y ∧
    QRS5P.RunMR (TG).par (TG).W (TG).R (TG).cn (TG).ω (TG).o (TG).Y0 (TG).F0 (TG).H j := by
  let T := TG
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hR := hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)
  have ha := QRS5P.provMR (QRS5P.rowReg hL hR hx.1) T.R T.cn j hj.le
  obtain ⟨ω,N,hW,_,_⟩ := QFTyIDr.wit_of_rowBaseC hr
  have he : J₀ = N := QPT1Price.jOf_eq hW.2.2.2.2.1
  subst N
  have ht := Nat.le_succ_of_le hj.le
  refine ⟨?_,?_,ha⟩
  · have hF : (T.rA j).F = I1Geom.fReg (F₀).par (QPRLT1.decH r.1.1) j := ha.F
    rw [hF,QUGCdReg.fReg_decH hW ht]
    exact QUSw.wfReg_restrict (QUGSep.admG_wit hW) (QPT1Price.Qiv e) j
  · change PX.PW.RegBound ((F₀).Pr γ (QPRLT1.ofBox e x)) ((T₀).rA j).Y
    rw [Local.own]
    exact (QPExt.regBound_loc hL hW ((F₀).D L) x j ht).1

end Prices
end QAProtected
