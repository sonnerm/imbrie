import imbrie.QAShellRun
import imbrie.QAGaugeWindowGrades
import imbrie.QFEgAs
import imbrie.QFInrRegII

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {ω : Disorder} {N j : ℕ} {e : CD.Key} {c : QPT2Cat.T2Class} {r : QPT2Cat.KRow}
  {x y : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "ρ" => QPFRow.rowII (QXFinal3.T3g Crec P QUConst.qStar) F₀ γ L e c r

theorem registered (hγ : (F₀).InRange γ) (hL : 0 < L) (hω : AJGood.UnitBox ω)
    (hc : QPRLT2.LocData F₀ γ L ω N e c) :
    QFInrRegDef.RowRegII ρ x r.t := by
  have hleg := QUDRFin.legal_F3g P QUConst.qStar hγ
  obtain ⟨_,hA⟩ := QPBX.adm_rHY hleg hω L N
  have hG := (I1HistAdm.adm_of_FH hA).1
  refine ⟨hL,QUSur.startM_free hleg _ _ _ _ _,PX.SH.withRq_valid (F₀).bp hleg.valid,
    ?_,?_,?_,?_,?_⟩
  · change c.hist.Pairwise _
    rw [hc.1]
    exact hG.1.filter _
  · intro b hb
    change b ∈ c.hist at hb
    rw [hc.1] at hb
    have hz := hG.2.2 b (QFInrRegII.restrict_sub (QPT2Code.QIv e) b hb)
    exact ⟨hz.CB,hz.BS⟩
  · intro m _
    change (I1Geom.fReg (F₀).par c.hist m).cells.Pairwise _
    rw [hc.1]
    exact QFInrRegII.fReg_cells hG _ m
  · intro m _
    change I1TStep.ClockH (I1Geom.fReg (F₀).par c.hist m) (I1OpRun.birthsAt c.hist m)
    rw [hc.1]
    exact QFInrRegII.clockH_restrict hG _ m
  · intro m _
    change Function.Injective (PX.FH.oCell (L := L) (PX.FH.Hist.trips c.hist m)
      (FH.fRegFrom (FH.FPar.ofReg (F₀).par).a (FH.Reg.cc I1Geom.reg0) c.hist (m+1)))
    rw [hc.1]
    exact QFInrRegII.inj_restrict hG _ m

structure AtPass {L : ℕ} (p : Params) (Y : GState L) (R : PP.Reg) (j : ℕ) : Prop where
  clock : Y.st.k = j+1
  roster : GF.Roster p Y
  bb : QULe.PendBB Y.st
  coh : PCoh Y.st R
  wf : PP.WFReg QPConstEx.parT j R
  pending : RegBound p Y
  floor : ∀ i, QPConstEx.aT (j+1) ≤ (Y.st.ord.entry i).grade

omit [QRPC.Adm Crec] in
theorem at_pass (hγ : (F₀).InRange γ) (hω : AJGood.UnitBox ω)
    (hc : QPRLT2.LocData F₀ γ L ω N e c) (hR : QFInrRegDef.RowRegII ρ x r.t) (hj : j < r.t) :
    AtPass (QPFRow.W ρ x).P (QRD7.ZAG ρ x j) (QRD7.runAG ρ x j).F j := by
  let R := QPFRow.ownG ρ x
  let cn : QUO2aRun.TabMode := fun _ _ => false
  let Y := QRD7.runAG ρ x j
  let p := (QPFRow.W ρ x).P
  have hL := QXFinal.legal_X P.densityBound hγ
  have hM := QRS5P.runMR_of_reg (par := (ρ).par') (W := QPFRow.W ρ x) (R := R) (cn := cn)
    (ω := (ρ).emb x) (o := 0) ((ρ).F.D L) hR.valid hR.start hR.hs hR.hA r.t hR.hfd hR.hck
  have hfin := fun i (hi : i < r.t) => (QFEgAs.okRun_of_regII ρ hR R cn hi.le).1.selFin
  have hg := QAGauge.wRunR_grades (ρ).par' (QPFRow.W ρ x) R cn ((ρ).emb x) 0 (QPFRow.start ρ x)
    I1Geom.reg0 (ρ).hist hR.valid
    (QAGauge.start_grades (F := F₀) (γ := γ) hL ((ρ).emb x) (ρ).mask ((ρ).emb x) 0 ((F₀).plus L)) r.t hfin
  have hm := hM j hj.le
  have hk : Y.Y.st.k = j+1 := hm.k
  have hb := QRS5P.pendBB_runR (par := (ρ).par') (W := QPFRow.W ρ x) (R := R) (cn := cn)
    (ω := (ρ).emb x) (o := 0) (Y0 := QPFRow.start ρ x) (F0 := I1Geom.reg0) (H := (ρ).hist)
    (QULe.pendBB_fstartY _ _ _ _ _ _ _) j
  refine ⟨hk,hm.rosterZ,QULe.pendBB_cpassC p Y.Y _ _ hb,
    ⟨hm.pcoh.stored,hm.pcoh.free⟩,?_,?_,?_⟩
  · obtain ⟨_,hA⟩ := QPBX.adm_rHY hL hω L N
    refine (congrArg (PP.WFReg QPConstEx.parT j) hm.F).mpr ?_
    change PP.WFReg QPConstEx.parT j (I1Geom.fReg QPConstEx.parT c.hist j)
    rw [hc.1]
    exact QUSw.wfReg_restrict (I1HistAdm.adm_of_FH hA).1 (QPT2Code.QIv e) j
  · have hb := QAShell.run_bound (ρ).par' (QPFRow.W ρ x) R cn ((ρ).emb x) 0 (QPFRow.start ρ x) I1Geom.reg0
      (ρ).hist hR.valid
      (QAShell.start_bound (F := F₀) (γ := γ) hL ((ρ).emb x) (ρ).mask ((ρ).emb x) 0 ((F₀).plus L)) r.t
      hM hR.hfd (fun i hi => hg i hi.le) j hj.le
    exact QCHull.regBound_cpassC p Y.Y _ _ hb
      (QCReg.base_card_r hR.valid hm.roster.st (hg j hj.le).pos)
  · have ht : QPConstEx.aT (j+1) ≤ p.b Y.Y.st.k := by
      rw [hk]; exact QPConstEx.aT_strictMono.monotone (Nat.le_succ _)
    exact fun i => ht.trans (QCInv.ordGe_cpassC p hR.valid Y.Y _ _ (hg j hj.le).ord (hfin j hj) i)

end QAAligned
