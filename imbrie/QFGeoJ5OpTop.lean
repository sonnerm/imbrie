import imbrie.QFGeoFrz
import imbrie.QRLEFactsTopZ
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover

/-! # QFGeoJ5OpTop · the operator half of the HomLocFacts ZONE leaf at gap-tested disorders, at every record
class of `F3g` (QA workflow round 1, geo, task `geo-r1-j5op`; log `imbrie/QF_GEO_J5OP_log.md`)

Headline: `allRec_hlfZoneJ5PassGD_F3g` (statement of `QFGeoFrz.HLFZoneJ5PassGDStmt` at every record class
of `F3g`), from the gate half `QFGeoFrz.HLFGateOneQStmt` (`hG`) and `QRLE.HLFGuardAsgStmt` (`ha`).

Route Z. The whole zone bundle `QUZ.ZC` is carried along the class run `rS = FC.wRunC`:
* `zcRun_zone` (generic in the run): `ZC (K k) (x k)` before the pass of clock `k ≤ N` and `ZC (M k)` after the
  completed pass, from the start, per-clock register/metadata facts (as in `QRLE.zj_clock`), gate one at the
  records booked in `M k`, and the step hypotheses at the value box `V k ⊆ M k`;
  its pass is `QUZ.zc_pass_box`, its step `QUZ.zc_wStepC`;
* `hlfZoneJ5PassGD_of` (class level): `zcRun_zone` at `K = zoneR b`, `M = zoneM b`, `V = KmR b`, with the
  inputs of `QRLE.hlfZone_of` (ZONEMETA, ZONEARITH, GUARD, GUARDLEFT, GUARDLENALL) and `QUZ.RegF` of the run;
* `regF_class`: `QUZ.RegF` along the class run `rS` of a restriction of an admissible history
  (`QUZi.regF_run` with the `QPD3` register facts);
* `allRec_hlfZoneJ5PassGD_F3g`: the assembly at every record class of `F3g`.

The premises `ZJ`, `DiagZ`, `GateOne` of the frozen statement are not used: `ZC` at the start is exact and the
induction re-derives everything from the run (gate one comes from `hG`, at every clock). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QFGeoJ5OpTop
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTC QPBXTCStop I1OpRun I1OpStep I1WRun

/-! ## 1. `RegF` along the class run -/

section Reg

/-- **`QUZ.RegF` along the unfiltered class run** (restriction of an admissible history; any sample, mask,
clock): `QUZi.regF_run` with `QPD3.reg_res`, `cells_res`, `gcell_res`. -/
theorem regF_RC {T : T2Par} {F : RuleFam} {γ : ℝ} {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool}
    {H : PX.FH.Hist} (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (L : ℕ)
    (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv) (k : ℕ) :
    QUZ.RegF (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) k) := by
  have h0 := QUSup.startS_fstartY_any (QPT2Cat.wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)
  refine QUZi.regF_run T.fp (QPT2Cat.wpar T F γ ω') (F.D L) ω' 0
    (FC.fstartY (QPT2Cat.wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0
    (PX.FH.Hist.restrict Q H) (k + 1) h0.herm (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) rfl rfl
    h0.notab (fun k' _ => ?_) (fun k' _ => ?_) (fun k' _ => ?_) k (Nat.lt_succ_self k)
  · exact QPD3.reg_res T F γ L ω' μ' Q hA k'
  · show (QPD3.RC T F γ L ω' μ' (PX.FH.Hist.restrict Q H) (k' + 1)).F.cells.Pairwise
      (fun c c' => ¬ c.Meets c')
    rw [(QPD3.kF_res T F γ L ω' μ' Q hA (k' + 1)).2]
    exact QPD3.cells_res hA Q (k' + 1)
  · exact QPD3.gcell_res T F γ L ω' μ' Q hA k'

/-- **`QUZ.RegF` along the run `rS` of a record class**: its history is the restriction of an admissible one. -/
theorem regF_class {T : T2Par} {F : RuleFam} {γ : ℝ} {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool}
    {H : PX.FH.Hist} (hfp : T.fp.ϑ = T.ϑ)
    (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (L : ℕ) (e : CD.Key) (c : T2Class)
    (Q : PP.Iv) (hh : c.hist = PX.FH.Hist.restrict Q H) (ω : Disorder) (k : ℕ) :
    QUZ.RegF (QRLE.rS T F γ L e c ω k) := by
  have hW := QRLE.WT_eq_wpar T F γ ω hfp
  have eD : QRM11L.runD T F γ L e c ω k = QPD3.RC T F γ L ω (maskFn (Qu e) c) c.hist k := by
    unfold QRM11L.runD QRM11L.startD
    rw [hW]
  have eR : QRLE.rS T F γ L e c ω k = QPD3.RC T F γ L ω (maskFn (Qu e) c) c.hist k := by
    rw [show QRLE.rS T F γ L e c ω k = QRM11L.runD T F γ L e c ω k from QRLE.run_mSide T F γ L e c ω k, eD]
  rw [eR, hh]
  exact regF_RC hA L ω (maskFn (Qu e) c) Q k

end Reg

/-! ## 2. The zone bundle along a completed run, generic -/

section Run
variable {L : ℕ}

/-- `PassMeta` from the register facts, the bookings of the ZONEMETA clauses and `BareF`. -/
theorem passMeta_of_meta {x : WSt L} (hr : QUZ.RegF x)
    (hbk : ∀ i, x.Y.st.part.IsBooking (x.Y.st.ord.entry i).book) (hpos : I1MSupp.PosIval x.Y.st)
    (htab : ∀ a, (x.Y.st.atom a).IsTable → ∃ cl, (x.Y.st.atom a).book = {cl})
    (hb : QUZ.BareF x.Y.st) (Z : Finset (Fin L)) : QUZ.PassMeta (QUZ.cellInt Z x.Y.st) x where
  reg := hr
  union := QUZ.cellInt_idem Z x.Y.st
  bk := hbk
  pos := hpos
  bare := fun j src hk => ⟨(hb j src hk).2.1, (hb j src hk).2.2⟩
  table := fun j hj => by
    obtain ⟨cl, hcl⟩ := htab j hj
    exact ⟨cl, ((congrArg x.Y.st.part.phys hcl).trans (x.Y.st.part.phys_singleton cl)).subset⟩

/-- **The zone bundle along a completed run.** `ZC (K k)` at the state before the pass of every clock
`k ≤ N`, and `ZC (M k)` at the state after the completed pass (`M k` inside the zone swept by the pass from
`K k`; the cellular interior of `K k` is what the pass is taken at). The step is taken at the value box
`V k ⊆ M k`, as in `QRLE.zj_clock`. -/
theorem zcRun_zone (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) (hϑ : par.ϑ = W.ϑ)
    (hH0 : I1WHerm.HermSt Y0.st) (hb0 : QUZ.BareF Y0.st)
    (x : ℕ → WSt L) (z : ℕ → GState L) (rg : ℕ → PP.Reg)
    (hx : x = FC.wRunC par W D ω o Y0 F0 H)
    (hz : ∀ k, z k = FC.wPassC par W (x k))
    (hrg : rg = QUExt.regC par W D ω o Y0 F0 H)
    (K M V : ℕ → Finset (Fin L)) (Da Cw Dr : ℕ → ℕ) (N : ℕ)
    (h0 : QUZ.ZC (K 0) (x 0))
    (hVM : ∀ k, V k ⊆ M k)
    (hreg : ∀ k ≤ N, QUZ.RegF (x k))
    (hbk : ∀ k ≤ N, ∀ i, (x k).Y.st.part.IsBooking ((x k).Y.st.ord.entry i).book)
    (hpos : ∀ k ≤ N, I1MSupp.PosIval (x k).Y.st)
    (htab : ∀ k ≤ N, ∀ a, ((x k).Y.st.atom a).IsTable → ∃ cl, ((x k).Y.st.atom a).book = {cl})
    (hd : ∀ k ≤ N, QLPass.AllDiam (Da k) (x k).Y)
    (hcw : ∀ k ≤ N, ∀ cl, ∀ y ∈ (x k).Y.st.part.cell cl, ∀ w ∈ (x k).Y.st.part.cell cl,
      w.val ≤ y.val + Cw k)
    (hrec : ∀ k ≤ N, ∀ i ∈ Weak.sel W.P (x k).Y.st,
      ∀ y ∈ (x k).Y.st.part.phys ((x k).Y.st.ord.entry i).book,
      ∀ w ∈ (x k).Y.st.part.phys ((x k).Y.st.ord.entry i).book, w.val ≤ y.val + Dr k)
    (hreach : ∀ k ≤ N, ∀ y ∈ M k, ∀ w : Fin L, w.val ≤ y.val + 2 * (Da k + Cw k + Dr k + 2) →
      y.val ≤ w.val + 2 * (Da k + Cw k + Dr k + 2) → w ∈ K k)
    (hgate : ∀ k ≤ N, QUZ.GateOne (M k) (x k))
    (hnext : ∀ k < N, K (k + 1) ⊆ QUSv.zoneStep (V k) (birthsAt H k))
    (hclock : ∀ k < N, I1TStep.ClockH (x k).F (birthsAt H k))
    (hgs : ∀ k < N, QUSv.GuardSepZ W.P (z k) (birthsAt H k) (V k))
    (hcell : ∀ k < N, ∀ τ : TIx L (birthsAt H k),
      (sPart L (rg k)).cell (sCell (rg k) (birthsAt H k) τ) = clip L (I1VCompose.tS τ))
    (hg4 : ∀ k < N, ∀ τ : TIx L (birthsAt H k), clip L (I1VCompose.tS τ) ⊆ V k →
      ∀ q, AsgPend W.P (z k) (tC τ) q → (z k).st.part.phys ((z k).st.pend.entry q).base ⊆ clip L (tB τ)) :
    ∀ k ≤ N, QUZ.ZC (K k) (x k) ∧ QUZ.ZC (M k) ⟨z k, (x k).F, (x k).gt⟩ := by
  subst hx
  have hz' : z = fun k => FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k) := funext hz
  subst hz'
  subst hrg
  have hbare := QUZ.bareF_wRunC par W D ω o Y0 F0 H hb0
  have hpass : ∀ k ≤ N, QUZ.ZC (K k) (FC.wRunC par W D ω o Y0 F0 H k) →
      QUZ.ZC (M k) ⟨FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H k),
        (FC.wRunC par W D ω o Y0 F0 H k).F, (FC.wRunC par W D ω o Y0 F0 H k).gt⟩ := by
    intro k hk h
    exact QUZ.zc_pass_box par W h
      (passMeta_of_meta (hreg k hk) (hbk k hk) (hpos k hk) (htab k hk) (hbare k).1 (K k))
      (hbare k).1 (hd k hk) (hcw k hk) (hrec k hk) (by omega) (by omega) (hreach k hk) (hgate k hk)
  have hrun : ∀ k ≤ N, QUZ.ZC (K k) (FC.wRunC par W D ω o Y0 F0 H k) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hlt : k < N := by omega
      have hp := hpass k (by omega) (ih (by omega))
      exact (QUZ.zc_wStepC par W hϑ D ω o (bs := birthsAt H k) (hp.anti (hVM k))
        ⟨hclock k hlt, hgs k hlt, hcell k hlt,
          (QUDRBirth.hermSt_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) (F0 := F0) (H := H)
            hH0 k).2, (hbare k).2, hg4 k hlt⟩).anti (hnext k hlt)
  exact fun k hk => ⟨hrun k hk, hpass k hk (hrun k hk)⟩

end Run

/-! ## 3. The operator half at a record class -/

section Class
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key)
  (n : ℕ) (c : T2Class)

/-- **The `QUZ.ZC` induction along the class run** (exported for the lead): at a gap-tested disorder, at every
clock `j ≤ b.k`, the zone bundle holds at `zoneR b j` before the pass and at `zoneM b j` after the completed
pass (`zS ω j`, register and gates of `rS ω j`). -/
theorem zc_zone_class (Da Cw Dr : ℕ → ℕ) (ha : QRLE.ZoneArith F γ Da Cw Dr)
    (hm : QRLE.HLFZoneMetaStmt T F γ G C dstar L e n c Da Cw Dr)
    (hg : QRLE.HLFGuardStmt T F γ G C dstar L e n c)
    (hleft : QRLE.HLFGuardLeftStmt T F γ G C dstar L e n c)
    (hlen : QRLE.HLFGuardLenAllStmt T F γ G C dstar L e n c)
    (hreg : ∀ (ω : Disorder) (k : ℕ), QUZ.RegF (QRLE.rS T F γ L e c ω k))
    (hG : QFGeoFrz.HLFGateOneQStmt T F γ G C dstar L e n c) :
    QRLE.HLFCtx T F γ G C dstar L e n c fun b => ∀ ω : Disorder, QFGeoFrz.GapQ T F γ L e c ω →
      ∀ j ≤ b.k, QUZ.ZC (QRLE.zoneR F γ L b j) (QRLE.rS T F γ L e c ω j) ∧
        QUZ.ZC (QRLE.zoneM F γ L b j)
          ⟨QRLE.zS T F γ L e c ω j, (QRLE.rS T F γ L e c ω j).F, (QRLE.rS T F γ L e c ω j).gt⟩ := by
  intro P hP v bv hcore b hb hlt hsub ω hω
  have hm' := hm P hP v bv hcore b hb hlt hsub ω
  have hg' := hg P hP v bv hcore b hb hlt hsub ω
  have hh : 0 ≤ b.S.hi := hleft P hP v bv hcore b hb hlt hsub
  have hl := hlen P hP v bv hcore b hb hlt hsub
  have hgate := hG P hP v bv hcore b hb hlt hsub ω hω
  have hS : PX.GF.StartS (QRM11L.startD T F γ L e c ω) := QUSup.startS_fstartY_any _ _ _ _ _ _ _
  have hrS : ∀ k, QRLE.rS T F γ L e c ω k = FC.wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0
      (QRM11L.startD T F γ L e c ω) I1Geom.reg0 c.hist k := fun k => QRLE.run_mSide T F γ L e c ω k
  have h0 : QUZ.ZC (QRLE.zoneR F γ L b 0) (QRLE.rS T F γ L e c ω 0) := by
    rw [hrS 0]
    exact (QUZ.F.zc_regF_canonical T.fp (WT F T.fp γ ω) (F.D L) (F.n γ) (maskFn (Qu e) c) ω 0
      (F.plus L) c.hist (QRLE.zoneR F γ L b 0)).1
  exact zcRun_zone T.fp (WT F T.fp γ ω) (F.D L) ω 0 (QRM11L.startD T F γ L e c ω) I1Geom.reg0 c.hist rfl
    hS.herm (QRLE.bareF_of_startS hS)
    (QRLE.rS T F γ L e c ω) (QRLE.zS T F γ L e c ω) (QRLE.regN T.fp 0 c.hist (QRLE.mSide T F γ L e c ω))
    (funext hrS) (fun k => rfl)
    (funext fun k => by
      show QRLE.regN T.fp 0 c.hist (QRLE.mSide T F γ L e c ω) k = _
      unfold QRLE.regN
      rw [QRLE.run_mSide]
      rfl)
    (QRLE.zoneR F γ L b) (QRLE.zoneM F γ L b) (QRLE.KmR F γ L b) Da Cw Dr b.k h0
    (fun k => QRLE.kmR_sub_zoneM b k)
    (fun k _ => hreg ω k)
    (fun k hk => (hm' k hk).1)
    (fun k hk => (hm' k hk).2.1)
    (fun k hk => (hm' k hk).2.2.1)
    (fun k hk => (hm' k hk).2.2.2.1)
    (fun k hk => (hm' k hk).2.2.2.2.1)
    (fun k hk => (hm' k hk).2.2.2.2.2.1)
    (fun k hk => QRLE.zone_reach ha hh hk)
    (fun k hk => hgate k hk)
    (fun k hk => QRLE.zone_next ha hh hk (hl k hk.le))
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.1)
    (fun k hk => hg' k hk.le)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.1)
    (fun k hk => (hm' k hk.le).2.2.2.2.2.2.2.2.1)

/-- **The operator half at a record class**, from ZONEMETA, ZONEARITH, GUARD, GUARDLEFT, GUARDLENALL, the
register facts and the gate half. -/
theorem hlfZoneJ5PassGD_of (Da Cw Dr : ℕ → ℕ) (ha : QRLE.ZoneArith F γ Da Cw Dr)
    (hm : QRLE.HLFZoneMetaStmt T F γ G C dstar L e n c Da Cw Dr)
    (hg : QRLE.HLFGuardStmt T F γ G C dstar L e n c)
    (hleft : QRLE.HLFGuardLeftStmt T F γ G C dstar L e n c)
    (hlen : QRLE.HLFGuardLenAllStmt T F γ G C dstar L e n c)
    (hreg : ∀ (ω : Disorder) (k : ℕ), QUZ.RegF (QRLE.rS T F γ L e c ω k))
    (hG : QFGeoFrz.HLFGateOneQStmt T F γ G C dstar L e n c) :
    QFGeoFrz.HLFZoneJ5PassGDStmt T F γ G C dstar L e n c := by
  intro P hP v bv hcore b hb hlt hsub ω hω j hj _ _ _
  have hzc := zc_zone_class T F γ G C dstar L e n c Da Cw Dr ha hm hg hleft hlen hreg hG
    P hP v bv hcore b hb hlt hsub ω hω j hj
  exact ⟨hzc.2.j5, hzc.2.dg⟩

end Class

/-! ## 4. At every record class of `F3g` -/

section Top
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The operator half of ZONE at gap-tested disorders, at every record class of `F3g`**
(`QFGeoFrz.HLFZoneJ5PassGDStmt`), from the gate half `hG` and GUARD's assignment clause `ha`. -/
theorem allRec_hlfZoneJ5PassGD_F3g (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (P : DisorderLaw)
    (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) (hfp : T.fp.ϑ = T.ϑ)
    (hG : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFGateOneQStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c)
    (ha : AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QRLE.HLFGuardAsgStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => QFGeoFrz.HLFZoneJ5PassGDStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  have hz := QRLE.zoneArith_cw (QRLE.zoneArith_F3g (Crec := Crec) P q γ (d := 313) (by norm_num))
    (fun k => QUZi.cellB_le (QXFinal3.F3g Crec P q) k)
  have eH : (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ).hist =
      locHist (QXFinal3.F3g Crec P q) γ L ω j (key (QXFinal3.F3g Crec P q) γ ω L j i) :=
    QUBxRowsRef.recSt_hist (QXFinal3.F3g Crec P q) γ L ω j i _
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hh : (recC (QXFinal3.F3g Crec P q) γ L ω j i pv keep τ).hist =
      PX.FH.Hist.restrict (QIv (key (QXFinal3.F3g Crec P q) γ ω L j i))
        (FC.rHY (QXFinal3.F3g Crec P q).bp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
          ((QXFinal3.F3g Crec P q).n γ) ω 0 ((QXFinal3.F3g Crec P q).plus L)
          ((QXFinal3.F3g Crec P q).D L) j) := eH
  exact hlfZoneJ5PassGD_of T _ γ G C dstar L _ _ _ _ _ _ hz
    (QRLE.allRec_hlfZoneMeta_F3g T G C dstar P q cut hL hfp L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfGuard_of_asg T G C dstar cut hL hfp ha L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfGuardLeft T G C dstar cut L ω j i t hcap pv τ hτ hne keep)
    (QRLE.allRec_hlfGuardLenAll T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)
    (fun ω' k => regF_class hfp hA L _ _ _ hh ω' k)
    (hG L ω j i t hcap pv τ hτ hne keep)

end Top

end QFGeoJ5OpTop
