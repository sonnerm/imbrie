import imbrie.QAEncoderDirect
import imbrie.QAGaugeWeightRows
import imbrie.QAGaugeWindow
import imbrie.QPFRow
import imbrie.QPFRowII
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QFInrRegII

/-! # Physical weights on both sides of a pass in the aligned row -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW
namespace QAAligned
open QAGauge.Budget QPFRow QPT2Cat

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {Y : GState L} {V : Finset (Fin L)} {ω : Disorder}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

theorem baseReg {ρ : FormalRow} {p : QUO2aRun.Bix → Prop} {x : ρ.κ → ℝ} {n : ℕ}
    (h : QFInrRegDef.RowRegII (QRM12.withTst ρ p) x n) :
    QFInrRegDef.RowRegII ρ x n :=
  ⟨h.hL, h.start, h.valid, h.hs, h.hA, h.hfd, h.hck, h.inj⟩

theorem loc_pass {T : T2Par} {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hfp : T.fp.ϑ = T.ϑ)
    {L : ℕ} {e : CD.Key} {c : T2Class} {h : KRow} (ω₀ : Disorder)
    {x : crd (QuC e) → ℝ}
    (hR : QFInrRegDef.RowRegII (rowII T F γ L e c h) x h.t)
    (y : crd (QuC e) → ℝ) {A V : Finset (Fin L)} (hV : V ⊆ A) {Z : GState L} {m : ℕ}
    (hmid : QLRun.LocEq A Z (I1JPass.gpassF (wpar T F γ ω₀).P
      (QULt.Z2 T F γ L ω₀ (maskFn (Qu e) c) c.hist m))) :
    let ρ := rowII T F γ L e c h
    let t := pair ρ x y
    Nonempty (I1RLDefs.LocIso V (t.zA m) Z) := by
  intro ρ t
  obtain ⟨E, _⟩ := hmid
  obtain ⟨E₁⟩ := QRS5Z.sameRoster_runR (par := ρ.par') (W := W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (Y0 := start ρ x) (F0 := I1Geom.reg0) (H := ρ.hist)
    (R := ownG ρ x) (cn := fun _ _ => false)
    hR.start.k hR.hs hR.valid hR.start.roster.st.pendGF m |>.2
  obtain ⟨E₂⟩ := QRLE.sameRoster_passZ2 (T := T) (L := L) hL c.hist (maskFn (Qu e) c) (ρ.emb x) ω₀ m
  refine ⟨(I1RLDefs.LocIso.ofRIso E₁ V).trans ?_⟩
  have he : I1RLDefs.LocIso V (I1JPass.gpassF (wpar T F γ (ρ.emb x)).P
      (QULt.Z2 T F γ L (ρ.emb x) (maskFn (Qu e) c) c.hist m)) Z :=
    (I1RLDefs.LocIso.ofRIso E₂ V).trans (E.mono hV).symm
  change I1RLDefs.LocIso V (I1JPass.gpassF (QPT1Def.WT F T.fp γ (ρ.emb x)).P
    (QPLR.fZ (QPT1Def.WT F T.fp γ (ρ.emb x)) (F.D L) (start ρ x) I1Geom.reg0 c.hist m)) Z
  rw [QRLE.WT_eq_wpar T F γ _ hfp]
  exact he

theorem run_roster_at {T : T2Par} {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hfp : T.fp.ϑ = T.ϑ)
    {L : ℕ} {e : CD.Key} {c : T2Class} {h : KRow}
    {x : crd (QuC e) → ℝ}
    (hR : QFInrRegDef.RowRegII (rowII T F γ L e c h) x h.t)
    (R : QUO2aRun.Prov L) (cn : QUO2aRun.TabMode) (ω : Disorder) (k : ℕ) :
    I1QRel.SameRoster (runG (rowII T F γ L e c h) R cn x k).Y
      (QULt.Z2 T F γ L ω (maskFn (Qu e) c) c.hist k) := by
  let ρ := rowII T F γ L e c h
  obtain ⟨E⟩ := QRS5Z.sameRoster_runR (par := ρ.par') (W := W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (Y0 := start ρ x) (F0 := I1Geom.reg0) (H := ρ.hist)
    (R := R) (cn := cn) hR.start.k hR.hs hR.valid hR.start.roster.st.pendGF k |>.1
  refine ⟨E.trans ?_⟩
  change I1QRel.RIso (QPLR.fZ (QPT1Def.WT F T.fp γ (ρ.emb x)) (F.D L) (start ρ x) I1Geom.reg0 c.hist k) _
  rw [QRLE.WT_eq_wpar T F γ _ hfp]
  have hP := PX.SJ.withRq_valid F.bp (F.P γ) (ρ.emb x) 0 hL.valid
  have hgf := (QULh.minv_start hL (ρ.emb x) (maskFn (Qu e) c) (ρ.emb x) 0 (F.plus L)).pendGF
  have h0 : I1QRel.SameRoster (start ρ x) (FC.fstartY (F.Pr γ ω) (F.n γ) ρ.mask ω 0 L (F.plus L)) :=
    PX.LR.sameRoster_fstartY (P := F.Pr γ (ρ.emb x)) (P' := F.Pr γ ω)
      (show SB.K (F.Pr γ (ρ.emb x)) = SB.K (F.Pr γ ω) from rfl) fun _ => rfl
  exact Classical.choice (I1JRun.lemmaR_i_runF hP (QUZx.sameMeta_Pr F γ (ρ.emb x) ω)
    (F.D L) (F.D L) _ _ c.hist h0 hgf k)

theorem all_weights (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hl : QULt.ClsStepB T₀ F₀ γ 0 4000) :
    QPBXTCCertP.AllRec F₀ γ cut fun L e _ c => ∀ h ∈ c.rows,
      let ρ := rowII T₀ F₀ γ L e c h
      ∀ x y, Weights (pair ρ x y) ρ.clock (inner L e) (QAGauge.postBox L e) ε₀ := by
  intro L ω j i t hcap pv u hu _ keep h hr ρ x y
  let T := T₀
  let F := F₀
  let e := QPT2Cover.key F γ ω L j i
  let c := QPBXTCCert.recC F γ L ω j i pv keep u
  let ω₀ := ext (QuC e) ω
  let K := QULt.KT2 0 (QULd.pF 4000) (QUGSep.gk F.par) QULq.gdB L ω j e c
  have hL := QXFinal.legal_X P.densityBound hγ
  have hc := QRM12ZL.locData_recC F γ L ω j i pv keep u
  have hct : h.t ≤ j := QRM12ZC.row_clock_le hu pv keep hr
  have hR : QFInrRegDef.RowRegII ρ x ρ.clock :=
    baseReg <| QFInrRegII.regRecII_F3g P QUConst.qStar hγ L ω j i t hcap pv keep u (fun _ => 0) h x h.t (Nat.le_succ_of_le hct)
  have hRt := QULt.t2RunsNC_ofg P QUConst.qStar hγ (cp := 4000) (r0 := 0) (by norm_num) hl
    (QULt.rqT2B_F3g P QUConst.qStar hγ (cp := 4000) (r0 := 0) (by norm_num) le_rfl (by norm_num))
  have hϑ := T.fp.ϑ_one
  have hτ := QPConstEx.τT_pos P.densityBound
  constructor
  · intro k hk U hne hs
    have hk' : k < j := Nat.lt_of_lt_of_le hk hct
    obtain ⟨E⟩ := run_roster_at (T := T) (c := c) (h := h) (e := e) (x := x)
      hL rfl hR (ownG ρ x) (fun _ _ => false) ω₀ k
    let Z := QULg.ZF T F γ L ω j k
    have hfull : Z.st = (F.runAt γ ω L k).1.st :=
      (QULg.st_full (T := T) hL hϑ hτ hcap.1 L j k hk'.le).trans
        ((QUDelRun.runFacts (T := T) hL hϑ hτ (L := L) hcap.1).st_eq j k hk'.le).symm
    have hloc : QLRun.LocEq (K k) Z (QULt.Z2 T F γ L ω₀ (maskFn (Qu e) c) c.hist k) := by
      unfold Z
      rcases Nat.eq_zero_or_pos k with h0 | hp
      · rw [h0]
        exact QULcH0.iv0_T2 hc (QULn.pos_L i) (fun x hx => QULk.KT_mem _ _ _ _ L _ j hx)
      exact hRt.iv1 L ω j i t (by omega) hcap c hc k hp (by omega)
    obtain ⟨E',-⟩ := hloc
    have hK : inner L e k ⊆ K k := QULd.inner_anti (QULk.dK_le_dKg _ _ _ _ _)
    have eY := (I1RLDefs.LocIso.ofRIso E U).trans (E'.mono (hs.trans hK)).symm
    have ey' : I1RLDefs.LocIso U (runG ρ (ownG ρ x) (fun _ _ => false) x k).Y Z := eY
    refine Before.of_witness hγ hcap.1 k hne ⟨Z,hfull,?_⟩
    exact ⟨ey'⟩
  intro k hk U hne hs
  have hk' : k < j := Nat.lt_of_lt_of_le hk hct
  have hmid := hRt.mid L ω j i t (by omega) hcap c hc k (by omega)
  have hV : QAGauge.postBox L e k ⊆ QULt.KmT2 0 (QULd.pF 4000) (QUGSep.gk F.par) QULq.gdB L ω j e c k :=
    Finset.Subset.refl _
  have hw := loc_pass (T := T) (h := h) (c := c) (e := e) hL rfl ω₀ (x := x) hR y (hs.trans hV) hmid
  exact After.of_witness hγ hcap.1 k hne ⟨_,QAGauge.physical_full (T := T) hL hϑ hτ hcap.1 L j k hk'.le,hw⟩

end QAAligned
