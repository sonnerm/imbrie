import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QFGeoDX
import imbrie.QFGeoHA
import imbrie.QFGeoLK
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPFRowII
import imbrie.QPFRowRad
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRM11L
import imbrie.QRM12N
import imbrie.QRM12N3
import imbrie.QUO2aRun

/-! # QFGeoAuditR3 · geo round 3, lead's audit: the junction of the round's homogeneity pieces

QA workflow, geo, round 3, Fable lead (audit call). Log: `imbrie/QF_GEO_log_r3F.md` part B. New file; no existing
file edited.

**What the audit found.** `QFGeoDX` proves the dilation half of the cross case only in the CLOCKED form
`HomOwnDilXC` (births born before the clock of `w`); the unclocked `QFGeoHA.HomOwnDilX` is not available at
`w ≠ v`. But round 2's reduction of the gauge half (`QFGeoHA.homGaugeCross_of_facts`) and the context `GaugeCtx`
of its eight named gauge-side facts take the UNCLOCKED `HomOwnDilX` as a premise, so at `w ≠ v` nothing could be
fed to them. The proof reads the premise only at births of clocks `≤ kb.1 < t_w`. This file re-freezes the
context with the clocked premise and re-runs the reduction, with `LocStepStmtK` discharged by `QFGeoLK.locStepK`.

* `GaugeCtxC`, `GBody`, `GaugeFactsC` (FROZEN; they replace `QFGeoHA.GaugeCtx`, the eight `G…Stmt` and
  `GaugeFacts` as the open gauge-side leaf): the same eight bodies, in the context with `QFGeoDX.HomOwnDilXC`.
* `homGaugeCrossC_of_facts`: the gauge half `QFGeoHA.HomGaugeCrossAt` from `HLFFactsQ`, `GaugeFactsC` and the
  CLOCKED dilation half; no `LocStepStmtK` hypothesis.
* `homCrossC_of_factsC`: the frozen cross leaf `QFGeoAuditR2.HomCrossStmtC … P v w bw` at EVERY `w`.
* `allRec_homAt_grpC_F3g`: at every record class of `F3g`, `HomAt` at the clocked group set `HomGrpC` (what W5
  reads), from the `t2s` field and `GaugeFactsC` alone.
* `allRec_homGaugeStmtQ_F3g_K`: round 2's headline with `LocStepStmtK` discharged.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RS PX.RP QPRun QPT1Def QUO2aRun

namespace QFGeoAuditR3
open QPFRow QPFRowGen QPFRowRad QPBXTCCertP QPBXTCCert QPT2Cat QPBXTCStop QRM11L QRM12N I1OpRun I1WRun
  QFGeoHA

/-! ## 1. The gauge-side facts in the clocked context -/

section Ctx
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ)
  (e : CD.Key) (n : ℕ) (c : T2Class)

/-- **The context of the gauge facts, clocked (FROZEN)**: `QFGeoHA.GaugeCtx` with the dilation premise asked only
at the births born before the clock of `w` (`QFGeoDX.HomOwnDilXC`). -/
def GaugeCtxC (Q : ∀ (_ : Fin c.rows.length) (_ _ : crd (QuC e) → ℝ) (_ : PX.FH.BirthRec), Prop) : Prop :=
  QPGauge.Canon (F.D L) → DScale (F.D L) → ∀ P : Plan T F γ L e n c C dstar, AdmP G P →
    ∀ (v w : Fin c.rows.length) (bw : PX.FH.BirthRec), P.d.group w = P.d.group v → CoreOwnAtP G P w bw →
      (∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
        QRD7.TabCanonG (rowv T F γ sp L e c v) (modeOf (rowv T F γ sp L e c v).tst) x j) →
      QFGeoDX.HomOwnDilXC T F γ sp P v w bw →
      ∀ x y, JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y →
        ∀ kb ∈ IxG (QRRA.routeAC (rowv T F γ sp L e c v)), HomOwn F γ L e (.core bw) (bixRec kb) →
          kb.1 < (c.rows.get w).t → Q v x y (bixRec kb)

/-- **The eight gauge-side facts at one birth** (the bodies of `QFGeoHA.GZoneStmt`, `GClosStmt`, `GNearStmt`,
`GInterStmt`, `GGuardStmt`, `GSplitStmt`, `GRotStmt`, `GAsgEmptyStmt`, verbatim). -/
structure GBody (v : Fin c.rows.length) (x y : crd (QuC e) → ℝ) (b : PX.FH.BirthRec) : Prop where
  zone : ∃ Zr Zq : ℕ → Finset (Fin L), ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    QUSv.ZInv (Zr j) (gRun T F γ sp L e c v x y j).Y.st ∧ QRLE.KmR F γ L b j ⊆ Zr j ∧
    (∀ cl, MFI.SupportedOn ((gRun T F γ sp L e c v x y j).Y.st.part.cell cl ∪ (Zr j)ᶜ)
      ((gRun T F γ sp L e c v x y j).Y.st.gate cl : Op L)) ∧
    (∀ cl, (gRun T F γ sp L e c v x y j).Y.st.part.cell cl ⊆ Zr j →
      MFI.SupportedOn ((gRun T F γ sp L e c v x y j).Y.st.part.cell cl)
        ((gRun T F γ sp L e c v x y j).Y.st.gate cl : Op L)) ∧
    (∀ cl, ((gRun T F γ sp L e c v x y j).Y.st.part.cell cl ∩ QRLE.KR F γ L b j).Nonempty →
      (gRun T F γ sp L e c v x y j).Y.st.part.cell cl ⊆ Zr j) ∧
    QUSv.ZInv (Zq j) (gZst T F γ sp L e c v x y j).st ∧ QRLE.KmR F γ L b j ⊆ Zq j
  clos : ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    QLShell.AllClos (QRLE.KmR F γ L b j) (QRLE.KR F γ L b j) (gRun T F γ sp L e c v x y j).Y
  near : ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    I1RPPass.NearOK (WT F T.fp γ (ofSample (QuC e) y)).P (QRLE.KmR F γ L b j) (QRLE.KR F γ L b j)
      (gRun T F γ sp L e c v x y j).Y
  inter : ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j → I1RLRun.InterOK (gZst T F γ sp L e c v x y j)
  guard : ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    QUSv.GuardSepZ (WT F T.fp γ (ofSample (QuC e) y)).P (gZst T F γ sp L e c v x y j)
      (birthsAt c.hist j) (QRLE.KmR F γ L b j)
  split : ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    ∀ i, (gRun T F γ sp L e c v x y j).Y.st.part.phys
        ((gRun T F γ sp L e c v x y j).Y.st.ord.entry i).book ⊆ QRLE.KmR F γ L b j →
      QRLE.splitRd (gRun T F γ sp L e c v x y j) ((gRun T F γ sp L e c v x y j).Y.st.part.phys
        ((gRun T F γ sp L e c v x y j).Y.st.ord.entry i).book) ⊆ QRLE.KR F γ L b j
  rot : ∀ j ≤ b.k, InvUpTo T F γ sp L e c v x y b j →
    QUGCfStep.RotSupp (fun q => (gSide T F γ sp L e c v x y).R j q (gZst T F γ sp L e c v x y j))
      (birthsAt c.hist j) (QRLE.KmR F γ L b j)
  asgE : InvUpTo T F γ sp L e c v x y b b.k → clip L b.B = ∅ →
    QPGLoc.AsgIn (WT F T.fp γ (ofSample (QuC e) y)).P (QRLE.KmR F γ L b b.k)
      (gZst T F γ sp L e c v x y b.k) b.C b.B

/-- **The gauge-side facts, clocked (FROZEN, OPEN; replaces `QFGeoHA.GaugeFacts` as geo's gauge-side leaf).** -/
def GaugeFactsC : Prop :=
  GaugeCtxC T F γ sp G C dstar L e n c (GBody T F γ sp L e c)

end Ctx

section Main
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {sp : ℕ → ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ}
  {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **The gauge half in cross form from the CLOCKED dilation half** (`QFGeoHA.homGaugeCross_of_facts` re-run: the
dilation premise is read only at births of clocks `≤ kb.1 < t_w`), with `LocStepStmtK` discharged by
`QFGeoLK.locStepK`. -/
theorem homGaugeCrossC_of_facts
    (hF : QFGeoZQ.HLFFactsQ T F γ G C dstar L e n c)
    (hlen : QRLE.HLFGuardLenAllStmt T F γ G C dstar L e n c) (hS0 : ∀ r ∈ c.hist, 0 ≤ r.S.hi)
    (hnt : ∀ (b : PX.FH.BirthRec) (j : ℕ), j + 1 ≤ b.k →
      QRLE.padB F γ (j + 1) + QUGSep.gk F.par j ≤ QRLE.padB F γ (b.k + 1))
    (hD : QFGeoFrz.GapQDomStmt T F γ)
    (hG : GaugeFactsC T F γ sp G C dstar L e n c)
    (hCan : QPGauge.Canon (F.D L)) (hDs : DScale (F.D L)) (P : Plan T F γ L e n c C dstar) (hP : AdmP G P)
    (v w : Fin c.rows.length) (bw : PX.FH.BirthRec) (hgrp : P.d.group w = P.d.group v)
    (hbw : CoreOwnAtP G P w bw)
    (htc : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
      QRD7.TabCanonG (rowv T F γ sp L e c v) (modeOf (rowv T F γ sp L e c v).tst) x j)
    (hdil : QFGeoDX.HomOwnDilXC T F γ sp P v w bw) :
    HomGaugeCrossAt T F γ sp P v w bw := by
  intro x y hxy kb hkb hH hkw
  have hxy' := hxy
  obtain ⟨hx, hy, u, hu, hyu⟩ := hxy
  have hmem := (mem_bixG _).1 (Finset.mem_filter.1 hkb).1
  have hbmem : bixRec kb ∈ c.hist := by
    obtain ⟨j, q⟩ := kb
    exact QRGLHom.mem_hist_of_birthsAt hmem.2
  have hbtv : (bixRec kb).k < (c.rows.get v).t := hmem.1
  have hbt : (bixRec kb).k < (c.rows.get w).t := hkw
  have hbb := hH.1
  have hgω : QFGeoFrz.GapQ T F γ L e c (ofSample (QuC e) y) := hD L e c y hy
  -- the own run (round 1)
  obtain ⟨Zr, Zq, hz⟩ := hF.zone P hP w bw hbw _ hbmem hbt hbb (ofSample (QuC e) y) hgω
  have hcl := hF.clos P hP w bw hbw _ hbmem hbt hbb
  have hne := hF.near P hP w bw hbw _ hbmem hbt hbb
  have hin := hF.inter P hP w bw hbw _ hbmem hbt hbb
  have hgu := hF.guard P hP w bw hbw _ hbmem hbt hbb
  have hre := hF.reg P hP w bw hbw _ hbmem hbt hbb
  have hhe := hF.herm P hP w bw hbw _ hbmem hbt hbb
  have hsp := hF.split P hP w bw hbw _ hbmem hbt hbb
  have hro := hF.rot P hP w bw hbw _ hbmem hbt hbb
  have hbo := hF.box P hP w bw hbw _ hbmem hbt hbb
  have ha0 := hF.a0 P hP w bw hbw _ hbmem hbt hbb
  -- the gauge run (named facts)
  have hGb := hG hCan hDs P hP v w bw hgrp hbw htc hdil x y hxy' kb hkb hH hkw
  obtain ⟨Zr', Zq', hz'⟩ := hGb.zone
  have hclG := hGb.clos
  have hneG := hGb.near
  have hinG := hGb.inter
  have hguG := hGb.guard
  have hspG := hGb.split
  have hroG := hGb.rot
  have haE := hGb.asgE
  -- the homogeneity of the tested births near the next box
  have hhom : ∀ j ≤ (bixRec kb).k, ∀ q ∈ birthsAt c.hist j,
      I1RLStepAux.NearK (QRLE.KR F γ L (bixRec kb) (j + 1)) q → (rowv T F γ sp L e c v).tst (j, q) →
      ∃ u' : ℝ, 0 < u' ∧
        KbG (rowv T F γ sp L e c v) y (j, q) = (u' : ℂ) • KbG (rowv T F γ sp L e c v) x (j, q) := by
    intro j hjk q hq hnear hT
    have hjb : j + 1 ≤ (bixRec kb).k := succ_le_of_near hnear
    have hlenq := hlen P hP w bw hbw _ hbmem hbt hbb j hjk q hq
    have hnest := bbox_sub_of_near (hnt _ j hjb) hlenq (hS0 _ hbmem) hnear
    have hHom : HomOwn F γ L e (.core bw) (bixRec (j, q)) := ⟨hnest.trans hbb, hnest.trans hH.2⟩
    have hjc : j < (rowv T F γ sp L e c v).clock := lt_of_le_of_lt hjk hbtv
    have hix : (j, q) ∈ IxG (QRRA.routeAC (rowv T F γ sp L e c v)) :=
      Finset.mem_filter.2 ⟨(mem_bixG _).2 ⟨hjc, hq⟩, hT⟩
    have := hdil u hu x hx (by rw [← hyu]; exact hy) (j, q) hix hHom (lt_of_le_of_lt hjk hbt)
    exact ⟨u w, hu w, by rw [hyu]; exact this⟩
  have hx0 : I1WHerm.HermSt (start (rowv T F γ sp L e c v) x).st := QPS3.herm_start (rowv T F γ sp L e c v) x
  -- the engine run
  have hstart : QRLE.LocInv (QRLE.KR F γ L (bixRec kb) 0)
      (QRLE.run T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) 0)
      (QRLE.run T.fp 0 c.hist (gaugeS (rowv T F γ sp L e c v) x y) 0) := by
    have h0 : ∀ s : QRLE.Side L, QRLE.run T.fp 0 c.hist s 0 = wStart s.Y0 I1Geom.reg0 := fun s => rfl
    rw [h0, h0]
    exact QRLE.locInv_refl _ _
  have hrun : LocRunA T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) (gaugeS (rowv T F γ sp L e c v) x y)
      (QRLE.KR F γ L (bixRec kb)) (QRLE.KmR F γ L (bixRec kb)) Zr Zr' Zq Zq' ((bixRec kb).k + 1) := by
    refine ⟨QRLE.WRel.refl _, QRLE.fltLoc_id, ha0, QRLE.kmR_sub_kR _, QRLE.kR_succ_sub _, hstart,
      fun j hj hinv => ?_⟩
    have hjk : j ≤ (bixRec kb).k := Nat.lt_succ_iff.1 hj
    obtain ⟨z1, k1, g1, g2, g3, z2, k2⟩ := hz j hjk
    obtain ⟨z1', k1', g1', g2', g3', z2', k2'⟩ := hz' j hjk hinv
    refine
      { vz := ⟨QLShell.SameVal.refl _, z1, z1', k1, k1', hcl (ofSample (QuC e) y) j hjk, hclG j hjk hinv,
          fun el g _ => rq_row (rowv T F γ sp L e c v) x y j el g⟩
        near := hne (ofSample (QuC e) y) j hjk
        near' := hneG j hjk hinv
        prim := ⟨g1, g2, g3, hhe (ofSample (QuC e) y) j hjk, (hre (ofSample (QuC e) y) j hjk).1,
          hsp (ofSample (QuC e) y) j hjk⟩
        prim' := ⟨g1', g2', g3', fun a _ => (herm_gauge (rowv T F γ sp L e c v) x y j).atom a, ?_,
          hspG j hjk hinv⟩
        inter := hin (ofSample (QuC e) y) j hjk
        inter' := hinG j hjk hinv
        step := ⟨z2, z2', k2, k2', hgu (ofSample (QuC e) y) j hjk, hguG j hjk hinv,
          (hre (ofSample (QuC e) y) j hjk).2, (hre (ofSample (QuC e) y) j hjk).2, hbo j hjk⟩
        rot := hro (ofSample (QuC e) y) hgω j hjk
        rot' := hroG j hjk hinv
        orc := ?_
        mode := ?_
        radius := ?_ }
    · obtain ⟨hF', -, -⟩ := run_indep T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y)
        (gaugeS (rowv T F γ sp L e c v) x y) rfl rfl rfl rfl j
      show I1TCover.RegDisj (QRLE.run T.fp 0 c.hist (gaugeS (rowv T F γ sp L e c v) x y) j).F
      rw [hF']
      exact (hre (ofSample (QuC e) y) j hjk).1
    · intro hYm q hq hBn hnear
      obtain ⟨W0, hW0⟩ := hbo j hjk
      have hSv : clip L q.2.2 ⊆ QRLE.KmR F γ L (bixRec kb) j := (hW0.inW q hq hnear).trans hW0.wv
      exact orc_row (rowv T F γ sp L e c v) hCan hDs hx0 hYm
        (QPRLV2.AsgIn.mono ((hgu (ofSample (QuC e) y) j hjk).asg q hq hBn hSv) hSv)
        (QPRLV2.AsgIn.mono ((hguG j hjk hinv).asg q hq hBn hSv) hSv) (hhom j hjk q hq hnear)
    · intro τ _
      exact mode_row (rowv T F γ sp L e c v) (htc y hy j (lt_of_le_of_lt hjk hbtv)) τ
    · intro q hq hB
      obtain ⟨-, hk, -⟩ := run_indep T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y)
        (gaugeS (rowv T F γ sp L e c v) x y) rfl rfl rfl rfl j
      have hzk : (QRLE.zst T.fp 0 c.hist (gaugeS (rowv T F γ sp L e c v) x y) j).st.k =
          (QRLE.zst T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) j).st.k := by
        rw [zst_id _ _ _ _ rfl, zst_id _ _ _ _ rfl, pass_k, pass_k, hk]
      show rad _ (boxS _ _ 0 L (QRLE.zst T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) j).st.k q.2.2) =
        rad _ (boxS _ _ 0 L (QRLE.zst T.fp 0 c.hist (gaugeS (rowv T F γ sp L e c v) x y) j).st.k q.2.2)
      rw [hzk]
      rfl
  -- values-locality at the birth
  have hYb := locZ_of_opsA (QRLE.locOps T.fp) QFGeoLK.locStepK hrun (Nat.lt_succ_self (bixRec kb).k)
  obtain ⟨el, hv⟩ := hYb.1
  have hAo : QPGLoc.AsgIn (W (rowv T F γ sp L e c v) y).P (QRLE.KmR F γ L (bixRec kb) (bixRec kb).k)
      (QRLE.zst T.fp 0 c.hist (ownS (rowv T F γ sp L e c v) y) (bixRec kb).k) (bixRec kb).C (bixRec kb).B := by
    have := QRLE.asgIn_of_guard (T := T) (F := F) (γ := γ) (e := e) (c := c) (ω := ofSample (QuC e) y)
      hbmem (ha0 _ hbmem).1 (QRLE.clip_sub_kmR _) (hgu (ofSample (QuC e) y) (bixRec kb).k le_rfl)
    rwa [← QRLE.zst_mSide] at this
  have hinvb : InvUpTo T F γ sp L e c v x y (bixRec kb) (bixRec kb).k :=
    fun m hm => locInv_all_opsA (QRLE.locOps T.fp) QFGeoLK.locStepK hrun _ (Nat.le_succ _) m hm
  have hSV : clip L (bixRec kb).S ⊆ QRLE.KmR F γ L (bixRec kb) (bixRec kb).k := QRLE.clip_sub_kmR (bixRec kb)
  have hgsb := hguG (bixRec kb).k le_rfl hinvb
  have hAg : QPGLoc.AsgIn (W (rowv T F γ sp L e c v) y).P (QRLE.KmR F γ L (bixRec kb) (bixRec kb).k)
      (QRLE.zst T.fp 0 c.hist (gaugeS (rowv T F γ sp L e c v) x y) (bixRec kb).k) (bixRec kb).C (bixRec kb).B := by
    by_cases hBn : (clip L (bixRec kb).B).Nonempty
    · have h1 := hgsb.asg ((bixRec kb).C, (bixRec kb).B, (bixRec kb).S) (QRLE.mem_birthsAt_self hbmem) hBn hSV
      exact QPRLV2.AsgIn.mono h1 hSV
    · exact haE hinvb (Finset.not_nonempty_iff_eq_empty.1 hBn)
  exact kgCG_eq_of_loc (rowv T F γ sp L e c v) x y kb el hv hAo hAg

/-- **The frozen cross leaf at every `w`**: `QFGeoAuditR2.HomCrossStmtC … P v w bw` from round 1's facts of the
own run, round 1's locality leaf, the scaling inputs and the clocked gauge-side facts. -/
theorem homCrossC_of_factsC
    (hF : QFGeoZQ.HLFFactsQ T F γ G C dstar L e n c)
    (hlen : QRLE.HLFGuardLenAllStmt T F γ G C dstar L e n c) (hS0 : ∀ r ∈ c.hist, 0 ≤ r.S.hi)
    (hnt : ∀ (b : PX.FH.BirthRec) (j : ℕ), j + 1 ≤ b.k →
      QRLE.padB F γ (j + 1) + QUGSep.gk F.par j ≤ QRLE.padB F γ (b.k + 1))
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hSc : QFGeoFrz.GapQSclStmt T F γ)
    (hG : GaugeFactsC T F γ sp G C dstar L e n c)
    (hL : QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c) (hR : ∀ L e c, RunScl T F γ L e c)
    (hCan : QPGauge.Canon (F.D L)) (hDs : DScale (F.D L)) (P : Plan T F γ L e n c C dstar) (hP : AdmP G P)
    (v : Fin c.rows.length)
    (htc : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
      QRD7.TabCanonG (rowv T F γ sp L e c v) (modeOf (rowv T F γ sp L e c v).tst) x j)
    (w : Fin c.rows.length) (bw : PX.FH.BirthRec) :
    QFGeoAuditR2.HomCrossStmtC T F γ sp G P v w bw :=
  QFGeoDX.homCrossC_of_halvesC v w bw
    (fun hg hc => homGaugeCrossC_of_facts hF hlen hS0 hnt hD hG hCan hDs P hP v w bw hg hc htc
      (QFGeoDX.homOwnDilXC_of hL hR hD hSc hP hg hc))
    (fun hg hc => QFGeoDX.homOwnDilXC_of hL hR hD hSc hP hg hc)

end Main

/-! ## 2. At every record class of `F3g` -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`HomAt` at the clocked group set at every record class of `F3g`**, from the `t2s` field and the clocked
gauge-side facts alone (under the consumer's side hypotheses `Canon`, `DScale`, `AdmP`, (TC) on `D_c^{gap}`). -/
theorem allRec_homAt_grpC_F3g (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (sp : ℕ → ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000)
    (hG : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => GaugeFactsC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut fun L e n c =>
      ∀ (_ : QPGauge.Canon ((QXFinal3.F3g Crec P q).D L)) (_ : DScale ((QXFinal3.F3g Crec P q).D L))
        (Pl : Plan (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e n c C dstar) (_ : AdmP G Pl)
        (v : Fin c.rows.length)
        (_ : ∀ x ∈ QPGateL.domRGap (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e c,
          ∀ j < (c.rows.get v).t,
            QRD7.TabCanonG (rowC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp L e c (c.rows.get v))
              (modeOf (rowC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp L e c (c.rows.get v)).tst) x j),
        HomAt (rowC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp L e c (c.rows.get v))
          (JointP (QPGateL.domRGap (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ L e c)
            (Pl.d.pivot (Pl.d.group v)))
          (QFGeoAuditR2.HomGrpC (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ G Pl v) := by
  intro L ω j i t hcap pv τ hτ hne keep hCan hDs Pl hP v htc
  exact QFGeoAuditR2.homAt_grpC_of_cross Pl v fun w bw =>
    homCrossC_of_factsC
      (allRec_hlfFactsQ_F3g_of_t2s G C dstar P q hγ cut hl L ω j i t hcap pv τ hτ hne keep)
      (QRLE.allRec_hlfGuardLenAll (QXFinal3.T3g Crec P q) G C dstar cut (QXFinal.legal_X P.densityBound hγ)
        L ω j i t hcap pv τ hτ hne keep)
      (QFGeoGOneTop.allRec_histNonneg (QXFinal3.F3g Crec P q) γ cut L ω j i t hcap pv τ hτ hne keep)
      (hnt_F3g P q γ) (QFGeoConsLink.gapQDom_F3g P q γ) (QFGeoConsLink.gapQScl_F3g P q γ)
      (hG L ω j i t hcap pv τ hτ hne keep)
      (QFGeoAuditR1.allRec_birthLocHomRQ_F3g_of_t2s G C dstar P q hγ cut hl L ω j i t hcap pv τ hτ hne keep)
      (QRGLScl.runScl_F3g' P q γ) hCan hDs Pl hP v htc w bw

/-- **Round 2's headline with `LocStepStmtK` discharged**: `HomGaugeStmtQ` at every record class of `F3g` from
the `t2s` field and round 2's gauge-side facts. -/
theorem allRec_homGaugeStmtQ_F3g_K (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (sp : ℕ → ℝ) (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000)
    (hG : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => GaugeFacts (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HomGaugeStmtQ (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp G C dstar L e n c :=
  allRec_homGaugeStmtQ_F3g G C dstar P q sp hγ cut hl QFGeoLK.locStepK hG

end F3g

end QFGeoAuditR3
