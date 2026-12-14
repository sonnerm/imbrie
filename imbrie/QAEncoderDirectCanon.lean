import imbrie.QAEncoderProtectedCanonical
import imbrie.QAGaugeAlignedRel
import imbrie.QPFRow
import imbrie.QRD7Row
import imbrie.QAGaugeGates
import imbrie.QFInrRegDef

set_option autoImplicit false
noncomputable section
open scoped Classical
open QPFRow QRD7
namespace QAAligned

variable {ρ : FormalRow} {x y : ρ.κ → ℝ} {j : ℕ}
local notation "T" => pair ρ x y
local notation "rt" => QPFRowGen.routeARTG ρ


theorem shift_clock (lx : LocRunHypG ρ x) (ly : LocRunHypG ρ y)
    (hs : SimpleG ρ ρ.tst y j) (hj : j < ρ.clock) :
    ClockLocG ρ (rt).T (rt).cn (refOwn ρ) x y j :=
  clockLocG_of_loc ρ _ _ (refOwn ρ) x y ly hj hs
    (refLocG_of_BL ρ _ x y j (own_supp_loc_gen ρ x lx hj).2.2.1)
    (fun _ hc => absurd hc (by simp [QPFRowGen.routeARTG]))

theorem rotationB (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (lx : LocRunHypG ρ x) (ly : LocRunHypG ρ y)
    (hs : ∀ i < ρ.clock, SimpleG ρ ρ.tst y i) (hj : j < ρ.clock)
    (τ : I1OpStep.TIx ρ.L ((T).bs j)) :
    MFI.SupportedOn ((I1OpStep.sPart ρ.L (RgG ρ y j)).cell (I1OpStep.sCell (RgG ρ y j) (bsG ρ j) τ))
      ((T).tB j τ.1).val := by
  have h := shift_clock lx ly (hs j hj) hj
  obtain ⟨Ψ,hr⟩ := rel hD lx ly hs j hj.le
  obtain ⟨gs,U,hZ,-⟩ := QUP3.pass_rel ρ.par' (W ρ y) hr.1
  have hev := provG_eval_gen ρ hD (QPFRowGen.routeARTG ρ) (refOwn ρ) (fun _ => rfl) x y j Ψ gs U hZ
  let b := (bsG ρ j).get τ.1
  obtain ⟨hcl,hKs⟩ := h.birthLoc τ
  have hKg := QPD7.cj_supp_of_factorised h.coarsen hr.2.1 _ hKs
  change MFI.SupportedOn _ (gaugeProvG ρ (rt).T (rt).pv x y j b (ZGG ρ (rt) x y j)).val
  rw [hev b]
  split
  · exact QPD7.rotAc_supp hcl (h.refLoc τ (by assumption)) hKg
  · exact I1VFrame.sRot_supp _ _ _ hcl (by rw [QUP3.birthOp_cjG]; exact hKg)

theorem canonicalB (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (lx : LocRunHypG ρ x) (ly : LocRunHypG ρ y)
    (hs : ∀ i < ρ.clock, SimpleG ρ ρ.tst y i) (hj : j < ρ.clock)
    (τ : I1OpStep.TIx ρ.L ((T).bs j)) :
    QRRA.TabIsCanon (T).W'.P ((T).zB j) ((T).reg j) ((T).bs j) ((T).tB j) τ := by
  have h := shift_clock lx ly (hs j hj) hj
  obtain ⟨Ψ,hr⟩ := rel hD lx ly hs j hj.le
  have hc := stepHypF_gen ρ hD (QPFRowGen.routeARTG ρ) (refOwn ρ) (fun _ => rfl) x y j h
  have hp := QUP3.pass_rel ρ.par' (W ρ y) hr.1
  obtain ⟨Φ,_,ht,-⟩ := hc.gauge Ψ hp hr.2.1 hr.2.2
  have he : (T).reg j = RgG ρ y j :=
    QAGauge.run_reg_indep ρ (ownG ρ x) (fun _ _ => false) y x j
  rw [he]
  exact QAProtected.Prices.tab_lift hp ht (QRRA.tabCanonG_of_loc ρ hD (fun _ _ => true) y ly hj τ rfl)

theorem finiteA (hR : QFInrRegDef.RowRegII ρ x ρ.clock) (j : ℕ) :
    QFEcFrz.AsgFin (T).W.P ((T).zA j) ((T).reg j) ((T).bs j) ((T).tA j) :=
  QFEcFrzAsg.asgFin_of_pendGF _ j
    (ImbrieClosure.LowGradePending.pendGF_provider_pass (W := W ρ x) (ρ.F.D ρ.L) ρ.par' (ownG ρ x) (fun _ _ => false) (ρ.emb x) 0
      (Y0 := start ρ x) I1Geom.reg0 (H := ρ.hist) hR.start.k hR.hs hR.valid hR.start.roster.st.pendGF j)

end QAAligned
