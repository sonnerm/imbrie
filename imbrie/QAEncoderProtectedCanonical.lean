import imbrie.QAEncoderProtectedShift
import imbrie.QPGaugeAlg
import imbrie.QUP3Gauge
import imbrie.QUP3Step

/-! # Aligned rotations write the same canonical table as the own rotations -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPGauge QUP3

namespace QAProtected


namespace Prices

section Tables
variable {L : ℕ} {P : Params} {Za Zg : GState L} {R : PP.Reg} {B : List QUO2aRun.Trip}
  {Ψ Φ : Phase (Config L)} {ta tg : Fin B.length → Matrix.unitaryGroup (Config L) ℂ}

theorem tab_lift (h : PRel Ψ Za Zg)
    (ht : (QUO2aRun.stepDataT P Zg R B tg).Tall.val = Φ.U.val * (QUO2aRun.stepDataT P Za R B ta).Tall.val * star Ψ.U.val)
    {ν : I1OpStep.TIx L B} (ha : QRRA.TabIsCanon P Za R B ta ν) : QRRA.TabIsCanon P Zg R B tg ν := by
  obtain ⟨gs,U,rfl,-⟩ := h
  have hm : ∀ M : Op L, cj Ψ.U M = cj Ψ.U M := fun _ => rfl
  have hat := atab_m P R B Za gs U Ψ hm ta tg ν
  have hft := ftab_m P R B Za gs U Ψ hm ta tg (Ψ' := Φ) ht ν
  unfold QRRA.TabIsCanon at *
  rw [hft,hat,ha,canonTab_cj,cj_of_isDiag Φ (canonTab_isDiag _ _)]

end Tables

section Align

variable {F : QPRun.RuleFam} {p : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : QPRLK.RowKey''} {j : ℕ} {x y : QPT1Price.coords e → ℝ} {Ψ Φ : Phase (Config L)}

theorem shift_canonical (hD : F.D L = QPDFull.Dfull L)
    (h : QPD7.ClockLoc F p γ L e r x y (fun _ _ => false) j)
    (hr : QPD7.GRelF Ψ (runAy F p γ L e r y j) (runGy F p γ L e n r x y (fun _ _ => false) j))
    (ha : TabCanon F p γ L e r y (fun _ _ => true) j)
    (ν : I1OpStep.TIx L (bsj r j)) :
    QRRA.TabIsCanon (Wy F p γ e y).P
      (ZGy F p γ L e n r x y (fun _ _ => false) j)
      (regAt (Wy F p γ e y) (bsj r j) (runGy F p γ L e n r x y (fun _ _ => false) j))
      (bsj r j)
      (fun i => provG F p γ L e n r x y j ((bsj r j).get i) (ZGy F p γ L e n r x y (fun _ _ => false) j)) ν := by
  have hs := QPD7.stepHypF_row F p γ L e n r x y (fun _ _ => false) hD j h
  have hp := pass_rel p (Wy F p γ e y) hr.1
  obtain ⟨Φ,_,ht,-⟩ := hs.gauge Ψ hp hr.2.1 hr.2.2
  have he : regAt (Wy F p γ e y) (bsj r j) (runGy F p γ L e n r x y (fun _ _ => false) j) =
      QPD7.Rj F p γ L e r y j := by
    obtain ⟨⟨_,_,hY,-⟩,hF,_⟩ := hr.1
    unfold QPD7.Rj regAt
    rw [hF,hY]
    rfl
  rw [he]
  exact tab_lift hp ht (ha ν rfl)

end Align

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {x y : QPT1Price.coords e → ℝ} {j : ℕ}

theorem own_canonical (hs : QFTyIR3.StripNeedC Crec P)
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hj : j < QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e) :
    TabCanon (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r x (fun _ _ => true) j :=
  QRRA.tabCanon_of_locRun (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r x rfl _
    (QPS3.herm_start (QPFRow.rowI (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) x)
    (QFEtAuditR6.locRun_dStar hs hγ hr x hx) hj

theorem tableB (hs : QFTyIR3.StripNeedC Crec P)
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hy : y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hj : j < QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
    (ν : I1OpStep.TIx L ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).bs j)) :
    QRRA.TabIsCanon (shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).W'.P
      ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).zB j)
      (regAt (shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).W'
        ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).bs j)
        ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).rB j))
      ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).bs j)
      ((shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y).tB j) ν := by
  obtain ⟨Ψ,hΨ⟩ := gauges hs hγ hr hx hy hj
  exact shift_canonical rfl
    (QPD7.clockLoc_of_own (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r y _ x j
      (clock hs hγ hr hx hj) (clock hs hγ hr hy hj)) hΨ (own_canonical hs hγ hr hy hj) ν

end Prices
end QAProtected
