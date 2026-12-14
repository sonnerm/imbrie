import imbrie.QAGaugeZonePass
import imbrie.QAGaugeBufferStep
import imbrie.QAGaugeFrozenND
import imbrie.I1OpStep
import imbrie.QUO2aRun
import imbrie.QPFRow
import imbrie.QAGaugeGates
import imbrie.QAGaugeRosterND

/-! # The relative support induction for a pair of frozen runs

It suffices that assignments respect the stated zones. Ring births
need only keep any stray sites outside the zone.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS QUO2aRun I1OpStep
namespace QAGauge
open QPFRow

section Step
variable {L : ℕ} {Z : GState L} {F R : PP.Reg} {V : Finset (Fin L)}
  {P : Params} {bs : List Trip} {c : PP.StepCfg} {rot : Trip → unitaryGroup (Config L) ℂ}

theorem rotSupp_of_cell
    (hcell : ∀ τ : TIx L bs, (sPart L R).cell (sCell R bs τ) = clip L (I1VCompose.tS τ))
    (hs : ∀ τ : TIx L bs, MFI.SupportedOn ((sPart L R).cell (sCell R bs τ)) (rot (bs.get τ.1)).val)
    (V : Finset (Fin L)) : QUGCfStep.RotSupp rot bs V := by
  have h : ∀ q ∈ bs, (clip L q.2.1).Nonempty → MFI.SupportedOn (clip L q.2.2) (rot q).val := by
    intro q hq hn
    obtain ⟨i,rfl⟩ := List.mem_iff_get.1 hq
    have he := hs ⟨i,hn⟩
    rw [hcell] at he
    exact he
  exact ⟨fun q hq hn => (h q hq hn).mono Finset.subset_union_left,fun q hq hn _ => h q hq hn⟩

theorem ZoneND.step (D : Diag L) (hL : 0 < L) (h : ZoneND V Z F)
    (hf : I1VFrame.FA Z.st) (hg : StepGeo P Z F bs (cc (commitBs c F bs)))
    (ha : QULh.AsgMR P Z bs V)
    (hc : ControlledAt bs (fun i => rot (bs.get i)))
    (hs : ∀ τ : TIx L bs, MFI.SupportedOn ((sPart L (cc (commitBs c F bs))).cell
      (sCell (cc (commitBs c F bs)) bs τ)) (rot (bs.get τ.1)).val)
    (cn : TIx L bs → Bool) :
    ZoneND (QUSv.zoneStep V bs)
      (outR (stepDataT P Z (cc (commitBs c F bs)) bs (fun i => rot (bs.get i))) cn)
      (cc (commitBs c F bs)) := by
  let R := cc (commitBs c F bs)
  have ht := QRS5.zinv_stepT P Z R bs D h.inv (Finset.Subset.refl _) (QUSv.GuardSepZ.of_asgMR ha hg.reg)
    hg.cell rot (rotSupp_of_cell hg.cell hs V) cn
  exact ⟨ht,(h.tabs.anti (QUSv.zoneStep_sub V bs)).step D hg.reg hg.refines hg.cell cn ht,
    h.frame.step D hf hg.reg (buffer_gates D hL h.frame.buf hg.pend hc R)
      (QPD7.T_suppT P Z R bs (fun i => rot (bs.get i)) hs) hg.refines cn⟩

end Step

section Row
variable {ρ : FormalRow} {x y : ρ.κ → ℝ} {cn : TabMode}
  {K V : ℕ → Finset (Fin ρ.L)}

structure ZoneGeometry (ρ : FormalRow) (y : ρ.κ → ℝ) (p : Bix → QUO2a.Frm ρ.L) (cn : TabMode)
    (K V : ℕ → Finset (Fin ρ.L)) : Prop where
  pass : ∀ j < ρ.clock, PassMargin (K j) (V j) (runG ρ (frzProv p) cn y j).Y.st
  asg : ∀ j < ρ.clock, QULh.AsgMR (W ρ y).P
    (FC.wPassC ρ.par' (W ρ y) (runG ρ (frzProv p) cn y j)) (I1OpRun.birthsAt ρ.hist j) (V j)
  step : ∀ j < ρ.clock, K (j+1) ⊆ QUSv.zoneStep (V j) (I1OpRun.birthsAt ρ.hist j)

theorem frozen_zone_pass (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (hx : QRD7.LocRunHypG ρ x) (hy : QRD7.LocRunHypG ρ y)
    (hR : QFInrRegDef.RowRegII ρ y ρ.clock)
    (hz : ZoneGeometry ρ y (QFEgNeed.baseFr (QRRA.routeAC ρ) x) cn K V) {j : ℕ} (hj : j < ρ.clock)
    (h : ZoneND (K j) (frozenAt ρ x y cn j).Y (frozenAt ρ x y cn j).F) :
    ZoneND (V j) (FC.wPassC ρ.par' (W ρ y) (frozenAt ρ x y cn j)) (frozenAt ρ x y cn j).F := by
  let R := frzProv (QFEgNeed.baseFr (QRRA.routeAC ρ) x)
  have hg := row_stepGeo hR hy R cn hj
  have hm := QRS5P.runMR_of_reg (par := ρ.par') (W := W ρ y) (R := R) (cn := cn)
    (ω := ρ.emb y) (o := 0) (ρ.F.D ρ.L) hR.valid hR.start hR.hs hR.hA ρ.clock hR.hfd hR.hck j hj.le
  exact h.pass ρ.par' (W ρ y) (hz.pass j hj) hm.roster.st (frozen_fa hD hx cn y hj.le)
    (QRRA.hermSt_wRunR_any (QPS3.herm_start ρ y) j).1 hg.gcell hg.reg.K3

theorem frozen_zone (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L)
    (hx : QRD7.LocRunHypG ρ x) (hy : QRD7.LocRunHypG ρ y)
    (hR : QFInrRegDef.RowRegII ρ y ρ.clock)
    (hz : ZoneGeometry ρ y (QFEgNeed.baseFr (QRRA.routeAC ρ) x) cn K V) {k : ℕ} (hk : k ≤ ρ.clock) :
    ZoneND (K k) (frozenAt ρ x y cn k).Y (frozenAt ρ x y cn k).F := by
  induction k with
  | zero => exact ZoneND.start _ _ _ _ _ _
  | succ k ih =>
    let a := frozenAt ρ x y cn k
    let p := QFEgNeed.baseFr (QRRA.routeAC ρ) x
    let bs := I1OpRun.birthsAt ρ.hist k
    let R := QUP3.regAt (W ρ y) bs a
    let rot := fun q => p (k,q)
    have hp := frozen_zone_pass hD hx hy hR hz hk (ih (Nat.le_of_succ_le hk))
    have hg := row_stepGeo hR hy (frzProv p) cn hk
    have hs : ∀ τ : TIx ρ.L bs, MFI.SupportedOn ((sPart ρ.L R).cell (sCell R bs τ))
        (rot (bs.get τ.1)).val := by
      have hr : R = QRD7.RgG ρ x k := run_reg_indep ρ _ _ _ _ k
      rw [hr]
      exact base_rot_supp hD hx hk
    exact (hp.step (rot := rot) (ρ.F.D ρ.L) hR.hL (frozen_fa hD hx cn y (Nat.le_of_succ_le hk))
      hg (hz.asg k hk) (base_controlled hD hx hk) hs (fun τ => cn k (bs.get τ.1))).anti (hz.step k hk)

end Row
end QAGauge
