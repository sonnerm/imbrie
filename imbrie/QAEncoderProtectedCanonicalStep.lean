import imbrie.QAEncoderProtectedCommit
import imbrie.QAEncoderProtectedCanonical
import imbrie.QAEncoderProtectedZone

/-! # The actual canonical step realizes the strong inputs -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}

local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀

theorem before_after_herm {F : QPRun.RuleFam} {p : I1FRun.Params} {R : QUO2aRun.Prov L}
    {cn : QUO2aRun.TabMode} :
    let t := QUO2aRun.runR F p γ L e r.1 R cn x j
    I1WHerm.HermSt t.Y.st ∧ I1WHerm.HermSt (FC.wPassC p (QPT1Def.WT F p γ (QPRLT1.ofBox e x)) t).st :=
  QRRA.hermSt_wRunR_any (par := p) (W := QPT1Def.WT F p γ (QPRLT1.ofBox e x)) (R := R) (cn := cn)
    (ω := QPRLT1.ofBox e x) (o := 0) (F0 := I1Geom.reg0) (H := QPRLT1.decH r.1.1)
    (QPS3.herm_start (QPFRow.rowI F p γ L e 0 r) x) j

theorem step_inputs (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀)
    (hR : QUP3.regAt (TG).W' ((TG).bs j) ((TG).rB j) = (TG).reg j) :
    StrongInputs TG j (Z₀ (j+1)) (V₀ j) := by
  let T := TG
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hX := QRS5P.rowReg hL (hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) hx.1
  refine ⟨rfl,zone_next hj,shapes (y := y) hs hγ hr hx hj,zone_watch hs hγ hr hx hy hj,
    (before_after_herm (F := F₀) (p := p₀) (γ := γ) (L := L) (e := e) (r := r)
      (x := x) (R := T.R) (cn := T.cn) (j := j)).2,
    (before_after_herm (F := F₀) (p := p₀) (γ := γ) (L := L) (e := e) (r := r)
      (x := y) (R := T.R1) (cn := T.cn) (j := j)).2,
    fun ν => own_canonical hs hγ hr hx hj ν rfl,?_,
    QAExcess.pair_finite (par' := p₀) (r := r.1) hL x y j,
    zone_assigned (y := y) hs hγ hr hx hj,
    (QRS5P.provMR hX T.R T.cn j hj.le).rosterZ.p2,?_⟩
  · intro ν
    have h := tableB hs hγ hr hx hy hj ν
    rw [hR] at h
    exact h
  · have h := QRS5P.prov_bb (F := F₀) (par' := p₀) (γ := γ) (L := L) (e := e)
      (r := r.1) (y := x) T.R T.cn j
    exact QULe.pendBB_cpassC T.W.P (T.rA j).Y (T.πA j)
      (I1JPass.IsLongF T.W.P (T.rA j).Y.st) h

end Prices
end QAProtected
