import imbrie.QAEncoderProtectedShift
import imbrie.QAGaugeGateCost

/-! # The local history supplies an absolute radius floor and a rotation estimate -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX PX.RS PX.RP

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "TG" => shifted F₀ p₀ γ L e n r x y

variable {q : QUO2aRun.Trip}

omit [QRPC.Adm Crec] in
theorem tested_floor (hγ : (F₀).InRange γ) (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (ht : QUO2a.Tst F₀ γ L e r.1 (j,q)) :
    QPConstEx.τT P.densityBound * ε₀ ^ (QPConstEx.κBT * (QPConstEx.aT (j+1) : ℝ)) / 2 ≤ QUGCaGate.gL F₀ p₀ γ L e r.1 j q x := by
  obtain ⟨ω,N,hW,_⟩ := QFTyIDr.wit_of_rowBaseC hr
  have hq : q ∈ I1OpRun.birthsAt (QPRLT1.decH r.1.1) j := ht.1
  rw [QPRLT1.decH_of_rowWit hW] at hq
  obtain ⟨b,hb,hbj,hbq⟩ := I1TAdm.mem_birthsAt.mp hq
  have hh := (hW.2.1.recs b (QPRLVGate.mem_of_before_restrict hb)).hard
  have hk : 1+b.k = j+1 := by omega
  simp only [FH.hardRule,decide_eq_true_eq,hk] at hh
  have he : q.2.2 = b.S := by rw [hbq]
  have hh' : ∃ z ∈ (I1WRun.boxS (F₀).bp ((F₀).P γ) 0 L (j+1) q.2.2).sites,
      QPConstEx.τT P.densityBound ≤ |transverse ω z| := by rw [he]; exact hh
  obtain ⟨z,hz,hzh⟩ := hh'
  have hz' := ht.2.2 hz
  have hm : z ∈ r.1.2.1 := by
    rw [← hW.2.2.2.2.2.2]
    exact Finset.mem_filter.mpr ⟨hz',decide_eq_true hzh⟩
  have hτ : QPConstEx.τT P.densityBound ≤ QUDRBirth.birthRad F₀ p₀ γ L e r.1 j q x := by
    rw [QARadial.birthRad_eq]
    exact radius_ge_of_hard (QPConstEx.τT_pos _).le hz ((hx.1.1.2.1 z hz').1 hm)
  have hε := (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).1
  have hg := QUGCaGate.gL_eq F₀ p₀ γ L e r.1 j q x
  change 2 * _ = _ * ε₀ ^ (QPConstEx.κBT * (QPConstEx.aT (j+1):ℝ)) at hg
  have hh := mul_le_mul_of_nonneg_right hτ (Real.rpow_nonneg hε.le (QPConstEx.κBT * (QPConstEx.aT (j+1):ℝ)))
  linarith only [hg,hh]

theorem tested_bound (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (ν : I1OpStep.TIx L (QUP3.bsj r j))
    (ht : QUO2a.Tst F₀ γ L e r.1 (j,(QUP3.bsj r j).get ν.1)) :
    let b := (QUP3.bsj r j).get ν.1
    ‖((TG).tB j ν.1).val - ((TG).tA j ν.1).val‖ ≤
      4 / 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L (I1OpStep.tB ν)))) *
        QAGauge.Triangle.birthDelta TG j b / QUGCaGate.gL F₀ p₀ γ L e r.1 j b x := by
  intro b
  let Y := (TG).zB j
  let M := birthOp ((F₀).Pr γ (QPRLT1.ofBox e y)) Y b.1 b.2.1
  have hM : I1WHerm.HermSt Y.st :=
    (QRRA.hermSt_wRunR_any (par := (TG).par') (W := (TG).W') (R := (TG).R1) (cn := (TG).cn)
      (ω := (TG).ω') (o := (TG).o') (Y0 := (TG).Y0') (F0 := (TG).F0) (H := (TG).H)
      (QPS3.herm_start (QPFRow.rowI F₀ p₀ γ L e n r) y) j).2
  have hbox := QFEtM4.box_of_tested (F := F₀) (par' := p₀) (r := r.1) (x := x) (k := j) (q := b)
    ((QUO2a.tst_iff F₀ γ L e r.1 x (j,b)).mp ht)
  have h := QUO2b.endpoint_tested' (F := F₀) (par' := p₀) (r := r.1) (k := j) (q := b) (x := x)
    hx.1.1 ht.1 hbox (QPDFull.Dfull_canon L)
    (slices (F := F₀) (p := p₀) (b := b) (j := j) (inside_guard hs hγ hr hx ht.2.1 ν))
    (QPS3.herm_start (QPFRow.rowI F₀ p₀ γ L e n r) x)
    M (I1VFrame.birthOp_herm ((F₀).Pr γ (QPRLT1.ofBox e y)) Y hM b.1 b.2.1)
  have ha : (TG).tA j ν.1 = QUO2b.refB F₀ p₀ γ L e r.1 j b x := by
    change QUO2aRun.ownAt F₀ γ L e x j b (QUP3.ZAy F₀ p₀ γ L e r x j) = _
    rw [QUP3.ZAy_eq]
    rfl
  have hb : (TG).tB j ν.1 =
      QUO2b.rotAc (clip L b.2.1) (QUO2b.refB F₀ p₀ γ L e r.1 j b x) M := by
    have hbo : ∀ (F : QPRun.RuleFam) (ω₁ ω₂ : Disorder) (Z : PX.PW.GState L),
        birthOp (F.Pr γ ω₁) Z b.1 b.2.1 = birthOp (F.Pr γ ω₂) Z b.1 b.2.1 := fun _ _ _ _ => rfl
    change QUO2aRun.mixProv (QUO2a.Tst F₀ γ L e r.1) (QUO2b.pvA F₀ p₀ γ L e n r x) (QUO2aRun.ownAt F₀ γ L e y)
      j b Y = _
    unfold QUO2aRun.mixProv QUO2b.pvA
    rw [ite_eq_left ht, hbo F₀]
  have hd : QAGauge.Triangle.birthDelta TG j b = ‖M - QUO2b.Kb F₀ p₀ γ L e r.1 j b x‖ := by
    change ‖M - birthOp ((F₀).Pr γ (QPRLT1.ofBox e x)) (QUP3.ZAy F₀ p₀ γ L e r x j) b.1 b.2.1‖ = _
    rw [QUP3.ZAy_eq]
  rw [ha,hb,hd,show (4:ℝ) / 2 = 2 by norm_num]
  exact h

end Prices
end QAProtected

