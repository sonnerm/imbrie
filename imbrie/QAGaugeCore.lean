import imbrie.QAGaugeFacts
import imbrie.QFEgTab
import imbrie.QFEgHl
import imbrie.QFEgSep
import imbrie.QFEgLd
import imbrie.QRS4CUniq
import imbrie.QFEgNeed
import imbrie.QFEtStart
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QFGeoHA
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPGeoFzDef
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QRLE
import imbrie.QRM11L
import imbrie.QRM12N
import imbrie.QUO2aRun

/-! # The lead estimate for frozen Type II rows

* `QAGauge.base_frame` identifies the base frozen frame with the reference
  rotation under table canonicity.
* `QAGauge.allRec_coreReads` proves `CoreReads` across all record classes:
  at every own core, the surviving canonical table reads the exact lead.
* Bare-field/bond readout helpers (`spinFactor`, `sampleVal`, `bare_read`,
  `affected`, `bare_at`, `bare_dist_zero_S0`, `lowCost`, `sum_unique`,
  `off_core_S0`) support downstream cost accounting.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QUO2aRun

namespace QAGauge
open QPFRow QPFRowGen QPBXTCCertP QPBXTCCert QPT2Cat QPGeoFz QRM11L QRM12N I1OpRun I1OpStep QFGeoHA
variable {L : ℕ}

open QRLE QFEgNeed
variable {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ} {sp : ℕ → ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
  {e : CD.Key} {n : ℕ} {c : T2Class} {C' θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist} {Q : PP.Iv}

variable {b : FH.BirthRec} {h : KRow} {v : Fin c.rows.length} {x y : crd (QuC e) → ℝ}

/-! ## The canonical table survives at the row clock -/

section Read

section Tables
open QRS4C

theorem unique_core_step (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : (stepDataT P Z R' bs t).tIdx → Bool)
    {V : Finset (Fin L)} (hg : QUSv.GuardSepZ P Z bs V) (τ₀ : TIx L bs) :
    TabUniq2 (outR (stepDataT P Z R' bs t) cn).st (clip L (tB τ₀)) := by
  have hnl : ∀ j : {j // (stepDataT P Z R' bs t).asgA j = none},
      ¬ QRS4C.TabOf ((outR (stepDataT P Z R' bs t) cn).st.atom (.inl j)) (clip L (tB τ₀)) := by
    rintro ⟨j,hna⟩ hj
    obtain ⟨r,hr⟩ := tabOf_kind hj
    have hex : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j :=
      ⟨τ₀, (QCPers.asgAtom_table (Z := Z) (j := j) hr).2 (by
        show (clip L (tB τ₀) ∩ clip L (tB τ₀)).Nonempty
        rw [Finset.inter_self]; exact τ₀.2)⟩
    change (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then some (Classical.choose h) else none) = none at hna
    rw [dite_eq_left hex] at hna
    cases hna
  intro j j' hj hj'
  rcases j with j | τ
  · exact absurd hj (hnl j)
  rcases j' with j' | τ'
  · exact absurd hj' (hnl j')
  rw [tabOf_table_iff (outR_kind_inr P Z R' bs t cn τ)] at hj
  rw [tabOf_table_iff (outR_kind_inr P Z R' bs t cn τ')] at hj'
  refine congrArg _ (show τ = τ' from ?_)
  by_contra hne
  obtain ⟨s,hs⟩ := τ₀.2
  have hsub : ∀ i : TIx L bs, clip L (tB i) ⊆ clip L (I1VCompose.tS i) :=
    fun i => clip_mono (hg.BS _ (List.get_mem _ i.1))
  exact Finset.disjoint_left.1 (hg.sep τ τ' hne) (hsub τ (hj.symm ▸ hs)) (hsub τ' (hj'.symm ▸ hs))

theorem table_run (ρ : FormalRow) (R : Prov ρ.L) (cn : TabMode) (z : ρ.κ → ℝ)
    (k : ℕ) (hk : k < ρ.clock) (τ : TIx ρ.L (birthsAt ρ.hist k))
    (hcn : cn k ((birthsAt ρ.hist k).get τ.1) = true)
    (hlast : ∀ k', k < k' → k' < ρ.clock → ∀ b ∈ birthsAt ρ.hist k',
      Disjoint (clip ρ.L (tB τ)) (clip ρ.L b.2.1))
    {V : Finset (Fin ρ.L)} (hg : QUSv.GuardSepZ (W ρ z).P
      (FC.wPassC ρ.par' (W ρ z) (runG ρ R cn z k)) (birthsAt ρ.hist k) V)
    (hV : clip ρ.L (I1VCompose.tS τ) ⊆ V) :
    (∃ i r, ((runG ρ R cn z ρ.clock).Y.st.atom i).kind = .table (clip ρ.L (tB τ)) r) ∧
    ∀ i r, ((runG ρ R cn z ρ.clock).Y.st.atom i).kind = .table (clip ρ.L (tB τ)) r →
      ((runG ρ R cn z ρ.clock).Y.st.atom i).op = canonTab (clip ρ.L (tB τ))
        (birthOp (W ρ z).P (FC.wPassC ρ.par' (W ρ z) (runG ρ R cn z k)) (tC τ) (tB τ)) := by
  obtain ⟨j,hop,r,hkind⟩ := QFEgTab.hasTab_runG ρ R cn z k ρ.clock hk τ hcn hlast
  refine ⟨⟨j,r,hkind⟩,?_⟩
  have he : (QFEgTab.stepKG ρ R cn z k).Atab τ =
      birthOp (W ρ z).P (FC.wPassC ρ.par' (W ρ z) (runG ρ R cn z k)) (tC τ) (tB τ) :=
    QUZ.S.atab_eq_in _ (ρ.F.D ρ.L) _ I1Geom.reg0 _ hg τ hV
  have hu : TabUniq2 (runG ρ R cn z ρ.clock).Y.st (clip ρ.L (tB τ)) := by
    refine tabUniq2_wRunR ρ.par' (W ρ z) R cn (ρ.emb z) 0 (start ρ z) I1Geom.reg0 ρ.hist
      τ.2 k ?_ ρ.clock hk hlast
    rw [wRunR_succ]
    exact unique_core_step _ _ _ _ _ _ hg τ
  intro i r' hi
  have hij := hu i j ((tabOf_table_iff hi).2 rfl) ((tabOf_table_iff hkind).2 rfl)
  rw [hij,hop,he]

end Tables

theorem tested {T : Bix → Prop} {j : ℕ} {q : Trip} (ht : T (j,q)) :
    modeOf T j q = true := decide_eq_true ht

theorem untested {T : Bix → Prop} {j : ℕ} {q : Trip} (ht : ¬ T (j,q)) :
    modeOf T j q = false := decide_eq_false ht

theorem core_index (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ) (e : CD.Key) (hsp : ∀ i, 0 ≤ sp i)
    (hb : b ∈ c.hist) (hp : b ∈ c.piv) (hBS : b.B.Sub b.S) (hne : (clip L b.B).Nonempty)
    (hact : ∃ s ∈ act h, InQ b s) :
    ∃ τ : TIx L (birthsAt c.hist b.k), (birthsAt c.hist b.k).get τ.1 = (b.C,b.B,b.S) ∧
      modeOf (rowC T F γ sp L e c h).tst b.k ((birthsAt c.hist b.k).get τ.1) = true := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.1 (mem_birthsAt_self hb)
  refine ⟨⟨i,by rw [hi]; exact hne⟩,hi,?_⟩
  change modeOf _ _ ((birthsAt c.hist b.k).get i) = true
  rw [hi]
  suffices ht : (rowC T F γ sp L e c h).tst (b.k,b.C,b.B,b.S) from tested ht
  refine (QFEgSep.tst_iff T F γ sp L e c h (b.k,b.C,b.B,b.S)).2 ⟨hp,?_⟩
  obtain ⟨s,hs,hq⟩ := hact
  exact QRM12.inCone_of_meet (q := s) hsp
    (Finset.mem_Icc.2 ⟨hBS.1.trans hq.1,hq.2.trans hBS.2⟩) (Finset.mem_Icc.2 (Finset.mem_filter.1 hs).2)

theorem reference_support {j : ℕ} {V : Finset (Fin L)} {Z : GState L} {P : PX.Params}
    (hz : QUSv.ZInv V Z.st) (hg : QUSv.GuardSepZ P Z (birthsAt c.hist j) V)
    (hb : b ∈ c.hist) (hj : j = b.k) (hne : (clip L b.B).Nonempty) (hs : clip L b.S ⊆ V) :
    MFI.SupportedOn (clip L b.S) (birthOp P Z b.C b.B) := by
  subst j
  have ha := hg.asg _ (mem_birthsAt_self hb) hne hs
  have hi := QUSv.asg_items P Z hz (Finset.Subset.refl _) ha (Or.inl hs)
  exact QUSv.birthOp_suppG P Z hi.1 hi.2

theorem lam_read (T : T2Par) (e : CD.Key) (sp : ℕ → ℝ) (y : crd (QuC e) → ℝ)
    (hact : QRM11N.ActInLam L c)
    (hr : h ∈ c.rows) (ha : ∃ s ∈ act h, InQ b s) (hsafe : safeK F γ 2 c h b) (hBS : b.B.Sub b.S)
    (hK : MFI.SupportedOn (clip L b.S) (KbG (rowC T F γ sp L e c h) y (QPFRow.bixRec.symm b))) :
    QUCore.tabΛ (clip L b.B) (KbG (rowC T F γ sp L e c h) y (QPFRow.bixRec.symm b))
      ((rowC T F γ sp L e c h).u (F.plus L)) ((rowC T F γ sp L e c h).u' (F.plus L)) =
      QRM11.lam T F γ L e c h b y := by
  obtain ⟨s,hs,hq⟩ := ha
  obtain ⟨h0,hL⟩ := hact _ hr s hs
  rw [(QRM11.lam_own T hsafe hs hq h0 hL y).1]
  rw [QUCore.tabΛ_eq_lam hK (clip_mono hBS) (Finset.Subset.refl _)
    (fun _ hiS hiB => QRM11.lab_eq_of_safe hsafe (F.plus L) hiS hiB)]
  rfl

end Read

/-! ## The reference rotations at earlier births -/

section Frozen

section Frame
variable (ρ : FormalRow)
abbrev frozen (x y : ρ.κ → ℝ) : Side ρ.L :=
  rSide ρ (frzProv (baseFr (QRRA.routeAC ρ) x)) (modeOf ρ.tst) y

theorem base_frame (hD : QPGauge.Canon (ρ.F.D ρ.L)) {x : ρ.κ → ℝ} {j : ℕ}
    (htc : ∀ m < j, QRD7.TabCanonG ρ (modeOf ρ.tst) x m) (q : Trip) :
    baseFr (QRRA.routeAC ρ) x (j,q) = refG ρ x (j,q) := by
  let rt := QRRA.routeAC ρ
  let R := mixProv ρ.tst (frzProv (piR rt x x)) (ownG ρ x)
  have he : FC.wPassC ρ.par' (W ρ x) (runG ρ R (modeOf ρ.tst) x j) = zG ρ x j := by
    exact (congrArg (FC.wPassC ρ.par' (W ρ x))
      (runG_phi_pi ρ ρ.tst (modeOf ρ.tst) (pvAG ρ) x x j)).trans (QRRA.zgCG_base ρ hD htc)
  change R j q (FC.wPassC ρ.par' (W ρ x) (runG ρ R (modeOf ρ.tst) x j)) = _
  rw [he]
  unfold R mixProv
  split
  next hT =>
    change piR (QRRA.routeAC ρ) x x (j,q) = _
    rw [QRRA.piR_routeAC ρ x x hT]
    have hK : QRRA.KgCG ρ x x (j,q) = KbG ρ x (j,q) := by
      unfold QRRA.KgCG
      rw [QRRA.zgCG_base ρ hD htc]
    rw [hK]
    exact QUO2b.rotAc_rule hD _ _ (slicesG_herm ρ (QPS3.herm_start ρ x) (j,q))
  · rfl

theorem ref_smul (hs : DScale (ρ.F.D ρ.L)) {x y : ρ.κ → ℝ} {q : Bix} {u : ℝ}
    (hu : 0 < u) (he : KbG ρ y q = (u : ℂ) • KbG ρ x q) : refG ρ y q = refG ρ x q := by
  unfold refG sRot
  refine QUO2b.controlled_congr _ fun e => ?_
  unfold KbG at he
  rw [he,QRM11W.slice_smul]
  exact hs _ _ _ hu

theorem roster_prov (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ)
    (hL : FC.LegalRunHyp (ρ.F.P ρ.γ) ρ.F.par (ρ.F.n ρ.γ) C' θ0 β' Kc)
    (hs : ρ.hist.Pairwise (fun β β' => β.k ≤ β'.k)) (k : ℕ) :
    I1QRel.SameRoster (run ρ.par' 0 ρ.hist (ownS ρ y) k).Y (run ρ.par' 0 ρ.hist (rSide ρ R cn y) k).Y ∧
    I1QRel.SameRoster (zst ρ.par' 0 ρ.hist (ownS ρ y) k) (zst ρ.par' 0 ρ.hist (rSide ρ R cn y) k) := by
  have hP : (W ρ y).P.Valid := PX.SJ.withRq_valid ρ.F.bp (ρ.F.P ρ.γ) _ 0 hL.valid
  have hgf : I1QPass.PendGF (start ρ y).st :=
    (QULh.minv_start hL (ρ.emb y) ρ.mask (ρ.emb y) 0 (ρ.F.plus ρ.L)).pendGF
  have hr := fun S cm => QRS5Z.sameRoster_runR (par := ρ.par') (W := W ρ y) (D := ρ.F.D ρ.L)
    (ω := ρ.emb y) (o := 0) (H := ρ.hist) (Y0 := start ρ y) (F0 := I1Geom.reg0)
    (R := S) (cn := cm) rfl hs hP hgf k
  obtain ⟨⟨E⟩, ⟨E'⟩⟩ := hr (ownG ρ y) (fun _ _ => false)
  obtain ⟨⟨G₀⟩, ⟨G'⟩⟩ := hr R cn
  unfold ownS
  rw [zst_id _ _ _ _ rfl, zst_id _ _ _ _ rfl, run_rSide, run_rSide]
  exact ⟨⟨E.trans G₀.symm⟩, ⟨E'.trans G'.symm⟩⟩

theorem bare_herm (x y : ρ.κ → ℝ) (j : ℕ) :
    QUZ.BareF (run ρ.par' 0 ρ.hist (frozen ρ x y) j).Y.st ∧
    I1WHerm.HermSt (run ρ.par' 0 ρ.hist (frozen ρ x y) j).Y.st := by
  unfold frozen
  rw [run_rSide]
  have h : GF.StartS (start ρ y) := QUSup.startS_fstartY_any _ _ _ _ _ _ _
  exact ⟨(QRS5Z.bareF_runR ρ.par' (W ρ y) (frzProv (baseFr (QRRA.routeAC ρ) x))
      (modeOf ρ.tst) (ρ.emb y) 0 (start ρ y) I1Geom.reg0 ρ.hist (bareF_of_startS h) j).1,
    (QRRA.hermSt_wRunR_any (QPS3.herm_start ρ y) j).1⟩

theorem frozen_rq (x y : ρ.κ → ℝ) (j : ℕ) {K : Finset (Fin ρ.L)}
    (el : I1RLDefs.LocIso K (run ρ.par' 0 ρ.hist (ownS ρ y) j).Y (run ρ.par' 0 ρ.hist (frozen ρ x y) j).Y)
    (g : I1RLDefs.OSub K (run ρ.par' 0 ρ.hist (ownS ρ y) j).Y) :
    (W ρ y).P.rq ρ.L (run ρ.par' 0 ρ.hist (frozen ρ x y) j).Y.st.part
        ((run ρ.par' 0 ρ.hist (frozen ρ x y) j).Y.st.ord.entry (el.eo g).1).book
        (run ρ.par' 0 ρ.hist (frozen ρ x y) j).Y.st.k =
      (W ρ y).P.rq ρ.L (run ρ.par' 0 ρ.hist (ownS ρ y) j).Y.st.part
        ((run ρ.par' 0 ρ.hist (ownS ρ y) j).Y.st.ord.entry g.1).book
        (run ρ.par' 0 ρ.hist (ownS ρ y) j).Y.st.k := by
  obtain ⟨-,hk,hp⟩ := run_indep ρ.par' 0 ρ.hist (ownS ρ y) (frozen ρ x y) rfl rfl rfl rfl j
  show PX.RT.rqW ρ.F.bp (ρ.F.P ρ.γ) (ρ.emb y) 0 ρ.L _ _ _ =
    PX.RT.rqW ρ.F.bp (ρ.F.P ρ.γ) (ρ.emb y) 0 ρ.L _ _ _
  rw [hk]
  exact rqW_congr _ _ hp _ _ (el.eo_book g) _

end Frame

theorem hom_near (hLoc : QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c)
    (hR : ∀ L e c, RunScl T F γ L e c)
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hS : QFGeoFrz.GapQSclStmt T F γ)
    {P : Plan T F γ L e n c C dstar} (hP : AdmP G P) (ho : CoreOwnAtP G P v b)
    (hbox : QUBxRowsRef.bbox F γ L b.k b.S ⊆ QuC e) (hhi : 0 ≤ b.S.hi)
    (hnt : ∀ j, j + 1 ≤ b.k → padB F γ (j + 1) + QUGSep.gk F.par j ≤ padB F γ (b.k + 1))
    (hlen : ∀ j ≤ b.k, ∀ q ∈ birthsAt c.hist j, q.2.2.len ≤ QUGSep.gk F.par j)
    (hxy : QPFRowRad.JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y)
    (j : ℕ) (hj : j ≤ b.k) (q : Trip) (hq : q ∈ birthsAt c.hist j)
    (hn : I1RLStepAux.NearK (KR F γ L b (j+1)) q) :
    ∃ u : ℝ, 0 < u ∧ KbG (rowv T F γ sp L e c v) y (j,q) =
      (u : ℂ) • KbG (rowv T F γ sp L e c v) x (j,q) := by
  obtain ⟨hx,hy,u,hu,hyu⟩ := hxy
  have hnest := bbox_sub_of_near (hnt j (succ_le_of_near hn)) (hlen j hj q hq) hhi hn
  have hagree := QRYShH.agree_dil (b := QPFRow.bixRec (j,q)) ho hnest (hnest.trans hbox) u x
  rw [hyu] at hy ⊢
  have hloc := hLoc P hP v b ho (QPFRow.bixRec (j,q)) (QRGLHom.mem_hist_of_birthsAt hq)
    (hj.trans_lt ho.2.1) hnest _ _ (hD L e c _ hy) (hS L e c _ (u v) (hu v) (hD L e c x hx)) hagree
  refine ⟨u v,hu v,?_⟩
  unfold rowv
  rw [QRGLHom.kbG_rowC, QRGLHom.kbG_rowC, QFGeoConsHom.kbd_eq_of_birthLoc hloc]
  exact kbHomU_of_runScl hR L e c (QPFRow.bixRec (j,q)) _ (u v) (hu v)

end Frozen

/-! ## Local comparison with the fully frozen run -/

section FreezeLoc

variable {Da Cw Dr : ℕ → ℕ}

abbrev fy (ρ : FormalRow) (x y : ρ.κ → ℝ) (j : ℕ) :=
  zst ρ.par' 0 ρ.hist (frozen ρ x y) j

theorem fy_eq (ρ : FormalRow) (x y : ρ.κ → ℝ) (j : ℕ) :
    fy ρ x y j = FC.wPassC ρ.par' (W ρ y)
      (runG ρ (frzProv (baseFr (QRRA.routeAC ρ) x)) (modeOf ρ.tst) y j) := by
  unfold fy frozen
  rw [zst_id _ _ _ _ rfl,run_rSide]
  rfl

set_option backward.isDefEq.lazyWhnfCore false in
theorem frozen_loc (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc)
    (hfp : T.fp.ϑ = T.ϑ) (hA : FH.Adm (FH.FPar.ofReg F.par) g hard FH.CC.empty H)
    (hh : c.hist = FH.Hist.restrict Q H)
    (ha : ZoneArith F γ Da Cw Dr) (hS : 0 ≤ b.S.hi)
    (hpad : ∀ j ≤ b.k, rKm F γ b j + (2 * Da j + Cw j + Dr j) + Da j ≤ rK F γ b j)
    (hlen : ∀ j ≤ b.k, ∀ q ∈ birthsAt c.hist j, q.2.2.len ≤ QUGSep.gk F.par j)
    (hm : ∀ j ≤ b.k, ZMBody T F γ L e c Da Cw Dr b (ofSample (QuC e) y) j)
    (hz : ∀ j ≤ b.k, QUZ.ZC (zoneR F γ L b j) (rS T F γ L e c (ofSample (QuC e) y) j))
    (hasg : ∃ ω₀ : Disorder, ∀ j ≤ b.k, QULh.AsgMR (QPT1Def.WT F T.fp γ ω₀).P (zS T F γ L e c ω₀ j)
      (birthsAt c.hist j) (KmR F γ L b j))
    (hF : QFGeoZQ.HLFFactsQ T F γ G C dstar L e n c)
    (hCan : QPGauge.Canon (F.D L)) (hDs : DScale (F.D L))
    {P : Plan T F γ L e n c C dstar} (hP : AdmP G P) (ho : CoreOwnAtP G P v b) (hb : b ∈ c.hist)
    (htx : ∀ j < (c.rows.get v).t, QRD7.TabCanonG (rowv T F γ sp L e c v)
      (modeOf (rowv T F γ sp L e c v).tst) x j)
    (hty : ∀ j < (c.rows.get v).t, QRD7.TabCanonG (rowv T F γ sp L e c v)
      (modeOf (rowv T F γ sp L e c v).tst) y j)
    (hgx : QFGeoFrz.GapQ T F γ L e c (ofSample (QuC e) x))
    (hgy : QFGeoFrz.GapQ T F γ L e c (ofSample (QuC e) y))
    (hhom : ∀ j ≤ b.k, ∀ q ∈ birthsAt c.hist j, I1RLStepAux.NearK (KR F γ L b (j+1)) q →
      ∃ u : ℝ, 0 < u ∧ KbG (rowv T F γ sp L e c v) y (j,q) =
        (u : ℂ) • KbG (rowv T F γ sp L e c v) x (j,q)) :
    QLRun.LocEq (KmR F γ L b b.k) (zS T F γ L e c (ofSample (QuC e) y) b.k)
      (fy (rowv T F γ sp L e c v) x y b.k) ∧
    QUSv.GuardSepZ (QPT1Def.WT F T.fp γ (ofSample (QuC e) y)).P (fy (rowv T F γ sp L e c v) x y b.k)
      (birthsAt c.hist b.k) (KmR F γ L b b.k) := by
  let ρ := rowv T F γ sp L e c v
  let ω := ofSample (QuC e) y
  let W' := QPT1Def.WT F T.fp γ ω
  let s := frozen ρ x y
  let ws := run T.fp 0 c.hist s
  let zs := zst T.fp 0 c.hist s
  let M := KmR F γ L b
  let Z := zoneR F γ L b
  let K := KR F γ L b
  let I := fun j => LocInv (K j) (rS T F γ L e c ω j) (ws j)
  have sub := Finset.Subset.refl (QUBxRowsRef.bbox F γ L b.k b.S)
  have bt := ho.2.1
  obtain ⟨Zr,Zq,hzone⟩ := hF.zone P hP v b ho b hb bt sub ω hgy
  have hcl := hF.clos P hP v b ho b hb bt sub ω
  have hne := hF.near P hP v b ho b hb bt sub ω
  have hin := hF.inter P hP v b ho b hb bt sub ω
  have hgu := hF.guard P hP v b ho b hb bt sub ω
  have hre := hF.reg P hP v b ho b hb bt sub ω
  have hhe := hF.herm P hP v b ho b hb bt sub ω
  have hsp := hF.split P hP v b ho b hb bt sub ω
  have hro := hF.rot P hP v b ho b hb bt sub
  have hbo := hF.box P hP v b ho b hb bt sub
  have ha0 := hF.a0 P hP v b ho b hb bt sub
  have hsort : c.hist.Pairwise (fun β β' => β.k ≤ β'.k) := hh.symm ▸ QULt.restrict_sorted hA Q
  have hE := roster_prov ρ (frzProv (baseFr (QRRA.routeAC ρ) x)) (modeOf ρ.tst) y hL hsort
  have hreg := fun k => QFGeoJ5OpTop.regF_class (γ := γ) hfp hA L e c Q hh ω k
  have hEq : ∀ j, (ws j).F = (rS T F γ L e c ω j).F :=
    fun j => (run_indep T.fp 0 c.hist (ownS ρ y) s rfl rfl rfl rfl j).1
  have hcl' : ∀ j ≤ b.k, QLShell.AllClos (M j) (K j) (ws j).Y :=
    fun j hj => (hE j).1.elim fun E => clos_iso E (hcl j hj)
  have hne' : ∀ j ≤ b.k, I1RPPass.NearOK W'.P (M j) (K j) (ws j).Y :=
    fun j hj => (hE j).1.elim fun E => near_iso E (hne j hj) (hcl' j hj)
  have hin' : ∀ j ≤ b.k, I1RLRun.InterOK (zs j) :=
    fun j hj => (hE j).2.elim fun E => QULe.interOK_rIso E (hin j hj)
  obtain ⟨ω₀,hasg⟩ := hasg
  have hg : ∀ j ≤ b.k, QUSv.GuardSepZ W'.P (zs j) (birthsAt c.hist j) (M j) := by
    intro j hj
    obtain ⟨E⟩ := (hE j).2
    have ha' := asg_class hL hfp hA hh ω₀ ω j (hasg j hj)
    exact QUSv.GuardSepZ.of_asgMR (ha'.rIso E) (hm j hj).2.2.2.2.2.2.1
  have hMZ : ∀ j ≤ b.k, M j ⊆ Z j :=
    fun j hj => (kmR_sub_zoneM b j).trans (zoneM_sub_zoneR ha b hj)
  have hframe : ∀ j ≤ b.k, ∀ q, s.R j q (zs j) = refG ρ x (j,q) :=
    fun j hj => base_frame ρ hCan (fun m hm => htx m (hm.trans (hj.trans_lt bt)))
  have hrot : ∀ j ≤ b.k, QUGCfStep.RotSupp (fun q => s.R j q (zs j)) (birthsAt c.hist j) (M j) := by
    intro j hj
    rw [funext (hframe j hj)]
    exact rot_ref ρ x j (M j) (hro _ hgx j hj)
  have hpass : ∀ j ≤ b.k, I j → QUSv.ZInv (Z j) (ws j).Y.st →
      QUZ.FAZ (Z j) (ws j).Y.st → QUSv.ZInv (M j) (zs j).st := by
    intro j hj hi hs hf
    obtain ⟨E⟩ := (hE j).1
    have hp : PW.P2 (ws j).Y :=
      (QULe.interOK_rIso E ⟨p2_own hL hfp hA hh ω, (hne j hj).bb⟩).1
    exact pass_transfer ha hj hS (hpad j hj) (hm j hj) (hreg j) (hz j hj) E (hEq j)
      hi.y.1.symm (hne' j hj) hp (bare_herm ρ x y j).2 (bare_herm ρ x y j).1 hs hf
  have hrun : ∀ j ≤ b.k, (∀ m ≤ j, I m) →
      QUSv.ZInv (Z j) (ws j).Y.st ∧ QUZ.FAZ (Z j) (ws j).Y.st := by
    intro j
    induction j with
    | zero =>
      intro hj _
      exact ⟨(hz 0 hj).s, (hz 0 hj).fa⟩
    | succ j ih =>
      intro hj hi
      have hj' := Nat.le_of_succ_le hj
      obtain ⟨hs,hf⟩ := ih hj' (fun m hm => hi m (Nat.le_succ_of_le hm))
      have hp := hpass j hj' (hi j (Nat.le_succ _)) hs hf
      refine shift T.fp (F.D L) s (hMZ j hj') (zone_next ha hS hj (hlen j hj')) hp hf (hg j hj')
        ?_ (hrot j hj')
      have he : regN T.fp 0 c.hist s j = regN T.fp 0 c.hist (mSide T F γ L e c ω) j := hEq (j+1)
      rw [he]
      exact (hm j hj').2.2.2.2.2.2.2.1
  have hstart : I 0 := locInv_refl (K 0) (I1WRun.wStart (start ρ y) I1Geom.reg0)
  have localRun : LocRunA T.fp 0 c.hist (ownS ρ y) s K M Zr Z Zq M (b.k + 1) := by
    refine ⟨WRel.refl _,fltLoc_id,ha0,kmR_sub_kR _,kR_succ_sub _,hstart,fun j hj hi => ?_⟩
    have hjk := Nat.lt_succ_iff.1 hj
    obtain ⟨z1,k1,g1,g2,g3,z2,k2⟩ := hzone j hjk
    obtain ⟨hs,hf⟩ := hrun j hjk hi
    obtain ⟨E⟩ := (hE j).1
    have hc := cell_iso E (hm j hjk).2.2.2.2.1
    refine
      { vz := ⟨QLShell.SameVal.refl _,z1,hs,k1,hMZ j hjk,hcl j hjk,hcl' j hjk,
          fun el g _ => frozen_rq ρ x y j el g⟩
        near := hne j hjk
        near' := hne' j hjk
        prim := ⟨g1,g2,g3,hhe j hjk,(hre j hjk).1,hsp j hjk⟩
        prim' := ⟨fun cl => (hf cl).1,fun cl => (hf cl).2,fun cl hn => cell_in_zone ha hS (hc cl) hn,
          fun a _ => (bare_herm ρ x y j).2.atom a,?_,?_⟩
        inter := hin j hjk
        inter' := hin' j hjk
        step := ⟨z2,hpass j hjk (hi j le_rfl) hs hf,k2,Finset.Subset.refl _,hgu j hjk,hg j hjk,
          (hre j hjk).2,(hre j hjk).2,hbo j hjk⟩
        rot := hro _ hgy j hjk
        rot' := hrot j hjk
        orc := ?_
        mode := ?_
        radius := ?_ }
    · change I1TCover.RegDisj (ws j).F
      rw [hEq]
      exact (hre j hjk).1
    · intro i hi'
      rw [split_iso (w' := ws j) E (hEq j) (hreg j)]
      exact hi'.trans (kmR_sub_kR b j)
    · intro _ q hq _ hn
      obtain ⟨u,hu,he⟩ := hhom j hjk q hq hn
      change (ownS ρ y).R j q (zst ρ.par' 0 ρ.hist (ownS ρ y) j) = s.R j q (zs j)
      rw [hframe j hjk,zst_ownS]
      change refG ρ y (j,q) = refG ρ x (j,q)
      exact ref_smul ρ hDs (x := x) (y := y) (q := (j,q)) hu he
    · intro τ _
      by_cases ht : ρ.tst (j,(birthsAt ρ.hist j).get τ.1)
      · have ht' : s.cn j ((birthsAt ρ.hist j).get τ.1) = true := tested ht
        rcases mode_row ρ (x := x) (hty j (hjk.trans_lt bt)) τ with he | he
        · exact Or.inl he
        · exact Or.inr ⟨he.1,fun hf' => False.elim (Bool.noConfusion (ht'.symm.trans hf'))⟩
      · exact Or.inl (show false = s.cn j ((birthsAt ρ.hist j).get τ.1) from (untested ht).symm)
    · intro q _ _
      obtain ⟨-,hk,-⟩ := run_indep T.fp 0 c.hist (ownS ρ y) s rfl rfl rfl rfl j
      have hzk : (zst T.fp 0 c.hist s j).st.k = (zst T.fp 0 c.hist (ownS ρ y) j).st.k := by
        rw [zst_id _ _ _ _ rfl, zst_id _ _ _ _ rfl, pass_k, pass_k, hk]
      show rad _ (I1WRun.boxS _ _ 0 L (zst T.fp 0 c.hist (ownS ρ y) j).st.k q.2.2) =
        rad _ (I1WRun.boxS _ _ 0 L (zst T.fp 0 c.hist s j).st.k q.2.2)
      rw [hzk]
      rfl
  exact ⟨(locZ_of_opsA (locOps T.fp) QFGeoLK.locStepK localRun (Nat.lt_succ_self b.k)).1,
    hg b.k le_rfl⟩

end FreezeLoc

/-! ## The leading difference at the own table -/

section Core
set_option backward.isDefEq.lazyWhnfCore false

/-- An own pivot's table exists and every copy reads the lead. -/
def CoreRead (ρ : FormalRow) (x y : ρ.κ → ℝ) (B : PP.Iv) (lead : ℝ) : Prop :=
  let w := stFz (QRRA.routeAC ρ) x y
  (∃ i r, (w.Y.st.atom i).kind = .table (clip ρ.L B) r) ∧
  ∀ i r, (w.Y.st.atom i).kind = .table (clip ρ.L B) r →
    QFGeoExit.rowC ρ (ρ.F.plus ρ.L) (w.Y.st.atom i).op = lead

theorem read_of_loc (hsp : ∀ i, 0 ≤ sp i) (hact : QRM11N.ActInLam L c)
    (hh : h ∈ c.rows) (hb : b ∈ c.hist) (hp : b ∈ c.piv) (hbt : b.k < h.t)
    (ha : ∃ s ∈ act h, InQ b s) (hsafe : safeK F γ 2 c h b)
    (hne : (clip L b.B).Nonempty)
    (hz : QUSv.ZInv (KmR F γ L b b.k) (zS T F γ L e c (ofSample (QuC e) y) b.k).st)
    (hg : QUSv.GuardSepZ (QPT1Def.WT F T.fp γ (ofSample (QuC e) y)).P
      (zS T F γ L e c (ofSample (QuC e) y) b.k) (birthsAt c.hist b.k) (KmR F γ L b b.k))
    (he : QLRun.LocEq (KmR F γ L b b.k) (zS T F γ L e c (ofSample (QuC e) y) b.k)
      (fy (rowC T F γ sp L e c h) x y b.k))
    (hg' : QUSv.GuardSepZ (QPT1Def.WT F T.fp γ (ofSample (QuC e) y)).P (fy (rowC T F γ sp L e c h) x y b.k)
      (birthsAt c.hist b.k) (KmR F γ L b b.k)) :
    CoreRead (rowC T F γ sp L e c h) x y b.B (QRM11.lam T F γ L e c h b y) := by
  let ρ := rowC T F γ sp L e c h
  let M := KmR F γ L b b.k
  have hSV : clip L b.S ⊆ M := clip_sub_kmR b
  have hBS : b.B.Sub b.S := hg.BS _ (mem_birthsAt_self hb)
  obtain ⟨τ,hτ,hcn⟩ := core_index T F γ e hsp hb hp hBS hne ha
  have hC : tC τ = b.C := by unfold tC; rw [hτ]
  have hB : tB τ = b.B := by unfold tB; rw [hτ]
  have hV : clip L (I1VCompose.tS τ) ⊆ M := by unfold I1VCompose.tS; rw [hτ]; exact hSV
  have hl := QFEgHl.hlast_of_safeK (F := F) (γ := γ) T sp L e c h b hsafe.1 b.k rfl τ hτ
  obtain ⟨el,hv⟩ := he
  have hAo := QPRLV2.AsgIn.mono (hg.asg _ (mem_birthsAt_self hb) hne hSV) hSV
  have hAf := QPRLV2.AsgIn.mono (hg'.asg _ (mem_birthsAt_self hb) hne hSV) hSV
  have hbo : birthOp (W ρ y).P (fy ρ x y b.k) b.C b.B =
      birthOp (W ρ y).P (zst ρ.par' 0 ρ.hist (ownS ρ y) b.k) b.C b.B :=
    QPGLoc.birthOp_eq (P := (W ρ y).P) (P' := (W ρ y).P) el hv (QPGLoc.b_eq_of rfl el.k_eq) hAo hAf
  rw [fy_eq,zst_ownS] at hbo
  have hK : MFI.SupportedOn (clip L b.S) (birthOp (W ρ y).P (zst ρ.par' 0 ρ.hist (ownS ρ y) b.k) b.C b.B) :=
    reference_support hz hg hb rfl hne hSV
  rw [zst_ownS] at hK
  rw [fy_eq] at hg'
  have ht := table_run ρ (frzProv (baseFr (QRRA.routeAC ρ) x)) (modeOf ρ.tst) y b.k hbt τ hcn hl hg' hV
  rw [hB,hC,hbo] at ht
  refine ⟨ht.1, fun i r hi => ?_⟩
  change QFGeoExit.rowC ρ (F.plus L)
    ((runG ρ (frzProv (baseFr (QRRA.routeAC ρ) x)) (modeOf ρ.tst) y ρ.clock).Y.st.atom i).op = _
  rw [ht.2 i r hi]
  exact lam_read T e sp y hact hh ha hsafe hBS hK

/-- The hypotheses seen by the lead clause at the record class. -/
def CoreReads (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (G : DRGeoP)
    (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  QPGauge.Canon (F.D L) → DScale (F.D L) → ∀ P : Plan T F γ L e n c C dstar, AdmP G P →
    ∀ v : Fin c.rows.length, (∀ z ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
      QRD7.TabCanonG (rowv T F γ sp L e c v) (modeOf (rowv T F γ sp L e c v).tst) z j) →
    ∀ b, CoreOwnAtP G P v b → safeK F γ 2 c (c.rows.get v) b →
    ∀ x y, QPFRowRad.JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y →
      CoreRead (rowv T F γ sp L e c v) x y b.B (QRM11.lam T F γ L e c (c.rows.get v) b y)

variable {Da Cw Dr : ℕ → ℕ}

theorem reads_of (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc)
    (hfp : T.fp.ϑ = T.ϑ) (hA : FH.Adm (FH.FPar.ofReg F.par) g hard FH.CC.empty H)
    (hh : c.hist = FH.Hist.restrict Q H) (ha : ZoneArith F γ Da Cw Dr)
    (hpad : ∀ (b : FH.BirthRec) j, j ≤ b.k →
      rKm F γ b j + (2 * Da j + Cw j + Dr j) + Da j ≤ rK F γ b j)
    (hm : HLFZoneMetaStmt T F γ G C dstar L e n c Da Cw Dr)
    (hF : QFGeoZQ.HLFFactsQ T F γ G C dstar L e n c)
    (hleft : HLFGuardLeftStmt T F γ G C dstar L e n c)
    (hlen : HLFGuardLenAllStmt T F γ G C dstar L e n c)
    (hasg : HLFGuardAsgStmt T F γ G C dstar L e n c)
    (hG : QFGeoFrz.HLFGateOneQStmt T F γ G C dstar L e n c)
    (hD : QFGeoFrz.GapQDomStmt T F γ) (hscl : QFGeoFrz.GapQSclStmt T F γ)
    (hsp : ∀ i, 0 ≤ sp i) (hact : QRM11N.ActInLam L c)
    (hpv : ∀ b ∈ c.piv, b ∈ c.hist) (hbox : QRM11L.PivInQuC F γ L e c)
    (hnt : ∀ b : FH.BirthRec, ∀ j, j + 1 ≤ b.k → padB F γ (j + 1) + QUGSep.gk F.par j ≤ padB F γ (b.k + 1))
    (hLoc : QFGeoFrz.BirthLocHomRQ T F γ G C dstar L e n c)
    (hR : ∀ L e c, RunScl T F γ L e c) : CoreReads T F γ sp G C dstar L e n c := by
  intro hCan hDs P hP v htc b ho hsafe x y hxy
  have hb := hpv b ho.1
  have hbt := ho.2.1
  have hbb := Finset.Subset.refl (QUBxRowsRef.bbox F γ L b.k b.S)
  have hhi := hleft P hP v b ho b hb hbt hbb
  have hl := hlen P hP v b ho b hb hbt hbb
  have hgx := hD L e c x hxy.1
  have hgy := hD L e c y hxy.2.1
  have hz := QFGeoJ5OpTop.zc_zone_class T F γ G C dstar L e n c Da Cw Dr ha hm hF.guard hleft hlen
    (fun ω k => QFGeoJ5OpTop.regF_class hfp hA L e c Q hh ω k) hG
    P hP v b ho b hb hbt hbb _ hgy
  obtain ⟨he,hg⟩ := frozen_loc (sp := sp) hL hfp hA hh ha hhi (hpad b) hl
    (hm P hP v b ho b hb hbt hbb _) (fun j hj => (hz j hj).1) (hasg P hP v b ho b hb hbt hbb)
    hF hCan hDs hP ho hb (htc x hxy.1) (htc y hxy.2.1) hgx hgy
    (hom_near hLoc hR hD hscl hP ho (hbox _ ho.1) hhi (hnt b) hl hxy)
  exact read_of_loc hsp hact (List.get_mem _ v) hb ho.1 hbt ho.2.2.1 hsafe
    (QRM11N.n1_pivBInLam_of_act hact P v b ho)
    ((hz b.k le_rfl).2.s.anti (kmR_sub_zoneM b b.k)) (hF.guard P hP v b ho b hb hbt hbb _ b.k le_rfl) he hg

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
/-- Both core identities across all record classes. -/
theorem allRec_coreReads (sp : ℕ → ℝ) (hsp : ∀ i, 0 ≤ sp i) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
    (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : QPBXTCStop.CutFam (QXFinal3.F3g Crec P q) γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000) :
    QPBXTCCertP.AllRec (QXFinal3.F3g Crec P q) γ cut fun L e n c =>
      CoreReads (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ sp G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  let F := QXFinal3.F3g Crec P q
  let T := QXFinal3.T3g Crec P q
  have hL := QXFinal.legal_X P.densityBound hγ
  have hz := zoneArith_cw (zoneArith_F3g (Crec := Crec) P q γ (d := 313) (by norm_num))
    (fun k => QUZi.cellB_le F k)
  have eH : (recC F γ L ω j i pv keep τ).hist = QPT2Code.locHist F γ L ω j (QPT2Cover.key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  obtain ⟨g,hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hh : (recC F γ L ω j i pv keep τ).hist = FH.Hist.restrict (QPT2Code.QIv (QPT2Cover.key F γ ω L j i))
      (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) := eH
  exact reads_of (T := T) (F := F) hL rfl hA hh hz (pad_F3g P q γ)
    (allRec_hlfZoneMeta_F3g T G C dstar P q cut hL rfl L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfFactsQ_F3g_of_t2s G C dstar P q hγ cut hl L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfGuardLeft T G C dstar cut L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfGuardLenAll T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)
    (QFGeoAsgStmt.allRec_hlfGuardAsg_F3g_of_t2s G C dstar P q hγ cut hl L ω j i t hcap pv τ hτ hne keep)
    (QFGeoGOneTop.allRec_hlfGateOneQ_F3g T G C dstar P q cut hL L ω j i t hcap pv τ hτ hne keep)
    (QFGeoConsLink.gapQDom_F3g P q γ) (QFGeoConsLink.gapQScl_F3g P q γ) hsp
    (QRM11A.allRec_actInLam F γ cut L ω j i t hcap pv τ hτ hne keep)
    (fun _ hb => (QFEgSep.recC_piv_boxOK F γ L ω j i pv keep τ hb).1)
    (QRM11P.pq_pivInQuC_recC F γ L ω j i pv keep τ) (hnt_F3g P q γ)
    (QFGeoAuditR1.allRec_birthLocHomRQ_F3g_of_t2s G C dstar P q hγ cut hl L ω j i t hcap pv τ hτ hne keep)
    (QRGLScl.runScl_F3g' P q γ)

end Core

/-! ## The contribution of surviving bare fields and bonds -/

section BareCost

open QFEtStart

section Bare

def spinFactor (z : Config L) : Fin L ⊕ Fin (L+1) → ℝ
  | .inl i => spinSign (z i)
  | .inr k => leftSpin z k * rightSpin z k

theorem spinFactor_le (z : Config L) (src : Fin L ⊕ Fin (L+1)) : |spinFactor z src| ≤ 1 := by
  rcases src with i | k
  · exact (abs_spinSign (z i)).le
  rw [spinFactor, abs_mul]
  exact (mul_le_mul (abs_leftSpin_le z k) (abs_rightSpin_le z k) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem spinFactor_congr (z z' : Config L) (src : Fin L ⊕ Fin (L+1))
    (hz : ∀ i ∈ bareSites src, z i = z' i) : spinFactor z src = spinFactor z' src := by
  rcases src with i | k
  · rw [spinFactor,spinFactor,hz i (Finset.mem_singleton_self _)]
  rw [spinFactor,spinFactor,leftSpin_congr k z z' (fun i hi => hz i ((mem_bareSites_inr k i).2 (.inl hi))),
    rightSpin_congr k z z' (fun i hi => hz i ((mem_bareSites_inr k i).2 (.inr hi)))]

def sampleVal (Q : Finset ℤ) (z : crd Q → ℝ) (k : ℤ × Fin 3) : ℝ :=
  if h : k ∈ crd Q then z ⟨k,h⟩ else 0

theorem bond_sample (Q : Finset ℤ) (z : crd Q → ℝ) (s : ℤ) :
    bond (ofSample Q z) s = sampleVal Q z (s,2) := by
  by_cases h : s ∈ Q
  · simp only [bond,ofSample,sampleVal,h,mem_crd h 2,↓reduceDIte]
  · have hn : (s, (2 : Fin 3)) ∉ crd Q := fun h' => h (Finset.mem_product.1 h').1
    simp only [bond,ofSample,sampleVal,h,hn,↓reduceDIte]

theorem bare_read (ρ : FormalRow) (Q : Finset ℤ) (z : crd Q → ℝ)
    (src : Fin ρ.L ⊕ Fin (ρ.L+1)) (pl : Config ρ.L) :
    QFGeoExit.rowC ρ pl (bareTerm (ofSample Q z) 0 src) =
      sampleVal Q z (bareC src) * (spinFactor (ρ.u pl) src - spinFactor (ρ.u' pl) src) := by
  rcases src with i | k
  · rw [QFEgLd.rowC_field,zero_add,QFEgLd.field_ofSample]
    rfl
  simp only [QFGeoExit.rowC,bareTerm,Matrix.diagonal_apply_eq,Complex.ofReal_re,zero_add,
    bond_sample,bareC,spinFactor,mul_assoc,mul_sub]

theorem affected {i : Fin L} {pl : Config L} (hne : lab h.z h.I pl i ≠ lab h.z' h.I pl i) :
    (i.val : ℤ) ∈ act h := by
  unfold lab at hne
  unfold act
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
  split_ifs at hne with h1 h2 h2
  · exact absurd rfl hne
  · exact ⟨Or.inl ⟨h1.2.2, fun hz' => h2 ⟨h1.1, h1.2.1, hz'⟩⟩, h1.1, h1.2.1⟩
  · exact ⟨Or.inr ⟨h2.2.2, fun hz => h1 ⟨h2.1, h2.2.1, hz⟩⟩, h2.1, h2.2.1⟩
  · exact absurd rfl hne

theorem bare_at (src : Fin L ⊕ Fin (L+1)) (i : Fin L) (hi : i ∈ bareSites src) :
    (bareC src).1 = (i.val : ℤ) ∨ (bareC src).2 = 2 ∧ (bareC src).1 + 1 = (i.val : ℤ) := by
  rcases src with f | k
  · have he : i = f := Finset.mem_singleton.1 hi
    subst f
    exact .inl rfl
  rw [bareC]
  rcases (mem_bareSites_inr k i).1 hi with hi | hi
  · exact .inl (by dsimp; omega)
  · exact .inr ⟨rfl,by dsimp; omega⟩

theorem bare_dist_zero_S0 (src : Fin L ⊕ Fin (L+1)) (i : Fin L) (hi : i ∈ bareSites src)
    (ha : (i.val : ℤ) ∈ S0 c h) : distK c h (bareC src) = 0 := by
  have he := ha
  rcases bare_at src i hi with h1 | ⟨h2,h1⟩
  · exact distK_eq_zero_of_mem (x := (bareC src).1) (h1.symm ▸ he) _
  · change distK c h ((bareC src).1,(bareC src).2) = 0
    rw [h2]
    exact distK_bond_halo (h1.symm ▸ he)

end Bare

def lowCost : QUBxRowsDR.PK → ℝ
  | .low => 2
  | _ => 0

theorem lowCost_nn (a : QUBxRowsDR.PK) : 0 ≤ lowCost a := by
  cases a <;> norm_num [lowCost]

theorem sum_unique {α κ : Type*} {A : Finset α} {S : Finset κ}
    (f : α → ℝ) (g : κ → ℝ) (hg : ∀ k, 0 ≤ g k) (R : α → κ → Prop)
    (hu : ∀ j ∈ A, ∀ j' ∈ A, ∀ k, R j k → R j' k → j = j')
    (h : ∀ j ∈ A, f j ≠ 0 → ∃ k ∈ S, R j k ∧ |f j| ≤ g k) :
    |∑ j ∈ A, f j| ≤ ∑ k ∈ S, g k := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ j ∈ A, |f j| ≤ ∑ j ∈ A, ∑ k ∈ S, if R j k then g k else 0 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hnn : ∀ k ∈ S, 0 ≤ if R j k then g k else 0 :=
        fun k _ => ite_nonneg (hg k) le_rfl
      by_cases hf : f j = 0
      · rw [hf,abs_zero]
        exact Finset.sum_nonneg hnn
      obtain ⟨k,hk,hr,hk'⟩ := h j hj hf
      exact hk'.trans ((le_of_eq (ite_eq_left hr).symm).trans (Finset.single_le_sum hnn hk))
    _ ≤ ∑ k ∈ S, g k := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hR : ∃ j ∈ A, R j k
      · obtain ⟨j,hj,hr⟩ := hR
        rw [Finset.sum_eq_single_of_mem j hj,ite_eq_left hr]
        exact fun i hi hne => ite_eq_right (fun h' => hne (hu i hi j hj k h' hr))
      · rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (fun hr => hR ⟨j,hj,hr⟩))]
        exact hg k

section Cost
variable {Pl : Plan T F γ L e n c C dstar}

theorem off_core_S0 (ho : CoreOwnAtP G Pl v b) (hs : safeK F γ 2 c (c.rows.get v) b)
    (hhi : 0 ≤ b.S.hi) {src : Fin L ⊕ Fin (L+1)} (hd : Disjoint (bareSites src) (clip L b.B))
    (i : Fin L) (hi : i ∈ bareSites src) (ha : (i.val : ℤ) ∈ S0 c (c.rows.get v))
    (k : crd (QuC e)) (hk : k.1 = bareC src) :
    Pl.d.pivot (Pl.d.group v) k ≠ some v := by
  intro he
  have hi' : (i.val : ℤ) ∈ S0 c (c.rows.get v) \ qS b := by
    refine Finset.mem_sdiff.2 ⟨ha,fun h => Finset.disjoint_left.1 hd hi ?_⟩
    rw [mem_clip]
    simpa [qS] using h
  have hfar : ∀ q ∈ QUBxRowsRef.bbox F γ L b.k b.S, 1 < |((q - (i.val : ℤ) : ℤ) : ℝ)| := by
    intro q hq
    have hU := bbox_sub_boxU F γ L b (by omega) hq
    exact (lt_add_of_pos_left 1 hs.2.1).trans_le (hs.2.2 q hU _ hi')
  have hnear : ∀ q, q = (i.val : ℤ) ∨ q + 1 = (i.val : ℤ) → q ∉ QUBxRowsRef.bbox F γ L b.k b.S := by
    intro q hq h
    have hh := hfar q h
    rcases hq with hq | hq
    · rw [hq,sub_self] at hh
      norm_num at hh
    · rw [show q - (i.val : ℤ) = -1 by omega] at hh
      norm_num at hh
  have hbox := (ho.2.2.2.2.1 k).1 he
  rw [hk] at hbox
  rcases hbox with hq | ⟨hneg,hq⟩
  · exact hnear _ ((bare_at src i hi).imp_right And.right) hq
  · have ht := bare_at src i hi
    rw [hneg] at ht
    exact hnear 0 (Or.inl (by rcases ht with hh | ⟨-,hh⟩ <;> dsimp at hh <;> omega)) hq

end Cost

end BareCost

end QAGauge
