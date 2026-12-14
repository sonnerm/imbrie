import imbrie.QAGaugePositive
import imbrie.QAGaugeG6
import imbrie.QPFRow
import imbrie.QPT2CatCode
import imbrie.QXFinal3
import imbrie.QFInrRegII

/-! # Register of atoms meeting an actual row window

The completed class run, its formal copy, and a run with arbitrary
frames have the same roster. At the clock of a row the formal copy
agrees locally with the full run. The row window and the atom diameter
then place the relevant atoms in the physical register.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW

namespace QAGauge
open QPFRow QPT2Cat QXFinal3

theorem run_roster {T : T2Par} {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hfp : T.fp.ϑ = T.ϑ)
    {L : ℕ} {e : CD.Key} {c : T2Class} {sp : ℕ → ℝ} {h : KRow}
    {x : crd (QuC e) → ℝ}
    (hR : QFInrRegDef.RowRegII (QRM12N.rowC T F γ sp L e c h) x h.t)
    (R : QUO2aRun.Prov L) (cn : QUO2aRun.TabMode) (ω : Disorder) :
    I1QRel.SameRoster (runG (QRM12N.rowC T F γ sp L e c h) R cn x h.t).Y
      (QULt.Z2 T F γ L ω (maskFn (Qu e) c) c.hist h.t) := by
  let ρ := QRM12N.rowC T F γ sp L e c h
  obtain ⟨E⟩ := QRS5Z.sameRoster_runR (par := ρ.par') (W := W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (Y0 := start ρ x) (F0 := I1Geom.reg0) (H := ρ.hist)
    (R := R) (cn := cn) hR.start.k hR.hs hR.valid hR.start.roster.st.pendGF h.t |>.1
  refine ⟨E.trans ?_⟩
  change I1QRel.RIso (QPLR.fZ (QPT1Def.WT F T.fp γ (ρ.emb x)) (F.D L) (start ρ x) I1Geom.reg0 c.hist h.t) _
  rw [QRLE.WT_eq_wpar T F γ _ hfp]
  have hP := PX.SJ.withRq_valid F.bp (F.P γ) (ρ.emb x) 0 hL.valid
  have hgf := (QULh.minv_start hL (ρ.emb x) (maskFn (Qu e) c) (ρ.emb x) 0 (F.plus L)).pendGF
  have h0 : I1QRel.SameRoster (start ρ x) (FC.fstartY (F.Pr γ ω) (F.n γ) ρ.mask ω 0 L (F.plus L)) :=
    PX.LR.sameRoster_fstartY (P := F.Pr γ (ρ.emb x)) (P' := F.Pr γ ω)
      (show SB.K (F.Pr γ (ρ.emb x)) = SB.K (F.Pr γ ω) from rfl) fun _ => rfl
  exact Classical.choice (I1JRun.lemmaR_i_runF hP (QUZx.sameMeta_Pr F γ (ρ.emb x) ω)
    (F.D L) (F.D L) _ _ c.hist h0 hgf h.t)

structure WindowAtoms {L : ℕ} (Y : GState L) (A : Finset Y.st.aIdx) : Prop where
  register : PosReg Y.st A QPConstExCI.DsT
  origin : ∀ i ∈ A, ∀ p s α I, (Y.st.atom i).kind = .pos p s α I →
    1 ≤ p ∧ s ∈ I ∧ PKOutputs.IsInterval I ∧ I.card ≤ 183 * p

def WindowRegister (ρ : FormalRow) (I : PP.Iv) : Prop :=
  ∀ (x : ρ.κ → ℝ) (R : QUO2aRun.Prov ρ.L) (cn : QUO2aRun.TabMode),
    let Y := (runG ρ R cn x ρ.clock).Y
    ∀ A : Finset Y.st.aIdx, (∀ i ∈ A, (Y.st.atom i).IsPos) →
      (∀ i ∈ A, ¬ Disjoint (I1RLDefs.aSupp Y i) (QPRLV2Row.winSites ρ.L I)) → WindowAtoms Y A

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem allRec_register (sp : ℕ → ℝ) (P : DisorderLaw) (q : Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ)
    (hl : QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    QPBXTCCertP.AllRec (F3g Crec P q) γ cut fun L e _ c => ∀ h ∈ c.rows,
      WindowRegister (QRM12N.rowC (T3g Crec P q) (F3g Crec P q) γ sp L e c h) h.I := by
  intro L ω j i t hcap pv u hu _ keep h hr x R cn Y A hA htouch
  let T := T3g Crec P q
  let F := F3g Crec P q
  let e := QPT2Cover.key F γ ω L j i
  let c := QPBXTCCert.recC F γ L ω j i pv keep u
  let ρ := QRM12N.rowC T F γ sp L e c h
  let ω₀ := ext (QuC e) ω
  let K := QULt.KT2 0 (QULd.pF 4000) (QUGSep.gk F.par) QULq.gdB L ω j e c
  let Z := QULg.ZF T F γ L ω j h.t
  have hL := QXFinal.legal_X P.densityBound hγ
  have hc := QRM12ZL.locData_recC F γ L ω j i pv keep u
  have hj : 1 ≤ j := by
    cases j with
    | zero => exact (QULn.noCapFail_step0_F3g P q γ ω i t hcap).elim
    | succ => exact Nat.succ_pos _
  have hrow := QPBXTCStop.rowOK_of_allCx F γ cut (QPBXTCStop.rowsAllCx_of_every _ _ _
    (QPBXTCStop.rowsAll_every_of_legal hL (QUTreeF3.s_le_F3g (Crec := Crec) P q γ))) hcap hu pv keep h hr
  have ht := hrow.1
  have hR : QFInrRegDef.RowRegII ρ x ρ.clock :=
    QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep u sp h x h.t (Nat.le_succ_of_le ht)
  obtain ⟨E⟩ := run_roster (T := T) (sp := sp) (c := c) (h := h) (e := e) (x := x)
    hL rfl hR R cn ω₀
  have hd : QLPass.AllDiam (617 * QPConstEx.aT (h.t + 1)) Y := by
    apply QULk.allDiam_of_rIso E
    obtain ⟨g,hAdm⟩ := QPBX.adm_rHY hL hcap.1 L j
    have hdi := QULt.allDiam_formalCg P q (L := L) hL hAdm (QPT2Code.QIv e) ω₀ (maskFn (Qu e) c) h.t
    change QLPass.AllDiam _ (QULt.Z2 T F γ L ω₀ (maskFn (Qu e) c) c.hist h.t)
    rw [show c.hist = _ from hc.1]
    exact hdi
  have hK : ∀ a ∈ A, I1RLDefs.aSupp Y a ⊆ K h.t := fun a ha => QULd.win_inner hrow hd
    (QULt.hWB_F3 P.densityBound (QPConstEx.epsOf γ) (r0 := 0) (cp := 4000) le_rfl (by norm_num) j h.t hj ht)
    (htouch a ha)
  have hRt := QULt.t2RunsNC_ofg P q hγ (cp := 4000) (r0 := 0) (by norm_num) hl
    (QULt.rqT2B_F3g P q hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl (by norm_num))
  have hloc : QLRun.LocEq (K h.t) Z (QULt.Z2 T F γ L ω₀ (maskFn (Qu e) c) c.hist h.t) := by
    unfold Z
    rcases Nat.eq_zero_or_pos h.t with h0 | hp
    · rw [h0]
      exact QULcH0.iv0_T2 hc (QULn.pos_L i) (fun x hx => QULk.KT_mem _ _ _ _ L _ j hx)
    · exact hRt.iv1 L ω j i t hj hcap c hc h.t hp (Nat.le_succ_of_le ht)
  obtain ⟨E',-⟩ := hloc
  have hϑ := T.fp.ϑ_one
  have hτ := QPConstEx.τT_pos P.densityBound
  have hfull : Z.st = (F.runAt γ ω L h.t).1.st := (QULg.st_full (T := T) hL hϑ hτ hcap.1 L j h.t ht).trans
    ((QUDelRun.runFacts (T := T) hL hϑ hτ (L := L) hcap.1).st_eq j h.t ht).symm
  have hi := (QPFacts.run_inv hL hcap.1 L h.t).1
  have hw : WellFormed (F.Pr γ ω) ω 0 Z.st := by rw [hfull]; exact hi.wf
  have hh : GHist (F.Pr γ ω) ω 0 Z.st := by rw [hfull]; exact hi.hist
  have hn := PX.Dprev_nonneg (F.Pr γ ω) Z.st.k
  have he : ∀ k, (F.Pr γ ω).Dprev k = (F.P γ).Dprev k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Params.Dprev,Params.Dprev,ih]; rfl
  have eY : I1RLDefs.LocIso (K h.t) Y Z := (I1RLDefs.LocIso.ofRIso E _).trans E'.symm
  refine ⟨(posReg_of_loc hw hh hA hn hK eY).mono
    (Finset.Subset.refl _) hn ((he _).trans_le (dprev_bound P q hγ _)), ?_⟩
  intro a ha p s α I hk
  let j' := (eY.ea ⟨a,hK a ha⟩).1
  have hk' : (Z.st.atom j').kind = .pos p s α I := by
    have hkind : I1ZDefs.eraseρ (Z.st.atom j').kind = I1ZDefs.eraseρ (Y.st.atom a).kind :=
      eY.ea_kind ⟨a,hK a ha⟩
    rw [hk] at hkind
    cases he' : (Z.st.atom j').kind <;> rw [he'] at hkind <;> simp [I1ZDefs.eraseρ] at hkind ⊢
    exact hkind
  have hcard : (I.card : ℝ) ≤ 183 * (p : ℝ) := hw.j7 _ _ _ _ _ hk'
  exact ⟨(hw.j0.pos _ _ _ _ _ hk').1, (hw.j2.pos _ _ _ _ _ hk').2.2.2.1, hh.posIval _ _ _ _ _ hk',
    by exact_mod_cast hcard⟩

end QAGauge
