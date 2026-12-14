import imbrie.QAEncoderWidthRun
import imbrie.QAEncoderProtectedReady

/-! # The localized radius charge for Type I rows -/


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
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "d₀" => (fun c : QPT1Price.coords e => |x c - y c|)

variable {S : Finset (QPT1Price.coords e)}
local notation "φ₀" => (QAPair.dist 1000000 (L := L) (Q := CD.box e))

theorem same_part0 {F : QPRun.RuleFam} {p : I1FRun.Params} :
    (shifted F p γ L e n r x y).Y0'.st.part = (shifted F p γ L e n r x y).Y0.st.part :=
  (rfl : _ = PX.Partition.single L).trans rfl

theorem width_I (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀)
    (h : ∀ c, c ∉ S → x c = y c)
    (E : I1RLDefs.LocIso (QUNear.UL L) ((TG).rA j).Y ((TG).rB j).Y) :
    QAShell.WidthsOn TG j E (V₀ j) P.densityBound ε₀ S φ₀ d₀ := by
  let T := TG
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hR := hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)
  have ha := QRS5P.provMR (QRS5P.rowReg hL hR hx.1) T.R T.cn j hj.le
  have hb := QRS5P.provMR (QRS5P.rowReg hL hR hy.1) T.R1 T.cn j hj.le
  have hf : (T.rB j).F = (T.rA j).F := hb.F.trans ha.F.symm
  have hw : PP.WFReg QPConstEx.parT j (T.rA j).F := by
    obtain ⟨ω,N,hW,_,_⟩ := QFTyIDr.wit_of_rowBaseC hr
    have he : J₀ = N := QPT1Price.jOf_eq hW.2.2.2.2.1
    subst N
    have ht := Nat.le_succ_of_le hj.le
    have hF : (T.rA j).F = I1Geom.fReg (F₀).par (QPRLT1.decH r.1.1) j := ha.F
    rw [hF,QUGCdReg.fReg_decH hW ht]
    exact QUSw.wfReg_restrict (QUGSep.admG_wit hW) (QPT1Price.Qiv e) j
  exact QAShell.widths_on (T := T) (Q := CD.box e) hγ h (by norm_num : (100000:ℝ) ≤ 1000000)
    rfl rfl (same_part0 (F := F₀) (p := p₀) (γ := γ) (n := n) (r := r) (L := L) (x := x) (y := y)) hf hw ha (normal_grades hγ hr hx hy hj)
    (local_rq (R := T.R) (cn := T.cn) hγ hx hj)
    (local_rq (R := T.R1) (cn := T.cn) hγ hy hj) E

end Prices
end QAProtected
