import imbrie.QAAlignedSupport
import imbrie.QAGaugeRegister
import imbrie.QAWidePos

/-! # Cost of visible positive records in a variable second run -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX
namespace QAAligned

section Actual
variable {T : QPT2Cat.T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : QPT2Cat.T2Class}
  {C : I1BRun.Consts} {dstar : ℝ} {G : QPBXTCCertP.DRGeoP} {sp : ℕ → ℝ}
  {Pl : QPBXTCCert.Plan T F γ L e n c C dstar} {v : Fin c.rows.length} {o : QPBXTCCertP.OwnW}

def OriginalBound (sp : ℕ → ℝ) (Pl : QPBXTCCert.Plan T F γ L e n c C dstar) (v : Fin c.rows.length) : Prop :=
  let ρ := QFGeoHA.rowv T F γ sp L e c v
  let V := QAGauge.affectedSites L (c.rows.get v)
  let S := QPDR.piv (Pl.d.pivot (Pl.d.group v))
  let ε := (F.P γ).ε
  ∀ x ∈ QPGateL.domRGap T F γ L e c,
    let Y := (QRD7.runAG ρ x ρ.clock).Y
    ∀ Y' : PW.GState L, QAGauge.Original V Y' →
    ∀ E : I1RLDefs.LocIso (QUNear.UL L) Y Y', ∀ k ∈ S,
    ∀ (Wc us Cφ r : ℝ) (M : ℕ), 0 ≤ Wc → 0 ≤ r → 1 ≤ us - r * M / 2 → 0 < Cφ → 1024 + Cφ ≤ M →
      ∑ j ∈ QAGauge.visiblePos ρ E, 2 * QAGauge.originalEnvelope Wc ε us (QFEgNeed.phiDist (fun i : ρ.κ => i.1.1) Cφ k)
        (Y.st.atom j) ≤ QAGauge.posContribution Wc ε us r M (512 * QPGeoFz.floorK C dstar (Pl.kind v k))

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem allRec_originalBound (sp : ℕ → ℝ) (ι : QPT2Cat.T2Class → QPT2Cat.KRow → FH.BirthRec → Prop)
    (C : I1BRun.Consts) (hbox : 2 ≤ C.Cbox) (dstar : ℝ)
    (P : DisorderLaw) (q : QXFinal3.Par) (hS : 0 < q.S) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : QPBXTCStop.CutFam (QXFinal3.F3g Crec P q) γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P q (QXFinal3.T3g Crec P q).fp γ)
    (hl : QULt.ClsStepB (QXFinal3.T3g Crec P q) (QXFinal3.F3g Crec P q) γ 0 4000) :
    QPBXTCCertP.AllRec (QXFinal3.F3g Crec P q) γ cut fun L e n c =>
      let T := QXFinal3.T3g Crec P q
      let F := QXFinal3.F3g Crec P q
      let G := QAWide.geo F γ ι
      ∀ Pl : QPBXTCCert.Plan T F γ L e n c C dstar, QPBXTCCertP.AdmP G Pl → ∀ v o, QPBXTCCertP.OwnAt G Pl v o →
        OriginalBound sp Pl v := by
  intro L ω j i t hcap pv u hu hne keep T F G Pl hP v o ho
  let e := QPT2Cover.key F γ ω L j i
  let c := QPBXTCCert.recC F γ L ω j i pv keep u
  let h := c.rows.get v
  have hr := List.get_mem c.rows v
  have hw := QAGauge.allRec_register sp P q hγ cut hl L ω j i t hcap pv u hu hne keep h hr
  have hact := QRM11A.allRec_actInLam F γ cut L ω j i t hcap pv u hu hne keep
  have hvalid := (QUDRFin.legal_F3g P q hγ).valid
  unfold OriginalBound
  intro ρ V S ε x hx Y Y' hy' E k hk Wc us Cφ r M hW hr0 hus hC hM
  have hloc : QRD7.LocRunHypG ρ x :=
    (QRM12W3.locRunHypG_withTst (QPFRow.rowII T F γ L e c h) (QRM12.inCone sp h) x).2
      (QFT2sKeyCGeo.locRunHypG_recC_F3gS P q hγ hs hcap.1 i pv keep u h
        (QRM12ZC.row_clock_le hu pv keep hr) hx (QRGC.clsTestsIn_recC_F3g P q hγ hcap.1 i pv keep u hx))
  have hx' : QAGauge.Original V Y := QAGauge.original_run (ρ := ρ) _ _ x ρ.clock (fun _ hk => (checked_own hloc).split hk V)
  have hp : ∀ a ∈ QAGauge.visiblePos ρ E, (Y.st.atom a).IsPos := fun _ ha => (Finset.mem_filter.1 ha).2.1
  have hit : ∀ a ∈ QAGauge.visiblePos ρ E, ∀ p s α I, (Y.st.atom a).kind = .pos p s α I → ¬ Disjoint I V :=
    fun _ ha _ _ _ _ he => QAGauge.visible_original (T := T) (F := F) (γ := γ) (e := e) (c := c) (sp := sp)
      (h := h) E hx' hy' ha he
  have hhitW : ∀ a ∈ QAGauge.visiblePos ρ E, ¬ Disjoint (I1RLDefs.aSupp Y a) (QPRLV2Row.winSites L h.I) := by
    intro a ha
    obtain ⟨p,s,α,I,he⟩ := hp a ha
    obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.1 (hit _ ha _ _ _ _ he)
    refine Finset.not_disjoint_iff.2 ⟨z,Finset.mem_union_right _ ?_,QAGauge.affected_win hz'⟩
    rw [he,I1RLDefs.kindSupp]
    exact Finset.mem_insert_of_mem hz
  have hw' : QAGauge.WindowAtoms Y (QAGauge.visiblePos ρ E) :=
    hw x (QPFRow.ownG ρ x) (fun _ _ => false) (QAGauge.visiblePos ρ E) hp hhitW
  have hsurv : QAGauge.Survivor (F.P γ) c.hist h.t Y :=
    (fun {P₁ P₂ : Params} {H t} {Z : PW.GState L} (h0 : QAGauge.Survivor P₁ H t Z) (ha : P₁.a = P₂.a) =>
      (⟨h0.inside, ha ▸ h0.grade⟩ : QAGauge.Survivor P₂ H t Z))
      (QAGauge.survivor_run ρ hvalid.a_mono.monotone (QPFRow.ownG ρ x) (fun _ _ => false) x ρ.clock).1 rfl
  have hR : QFInrRegDef.RowRegII ρ x ρ.clock :=
    QFInrRegII.regRecII_F3g P q hγ L ω j i t hcap pv keep u sp h x h.t
      (Nat.le_succ_of_le (QRM12ZC.row_clock_le hu pv keep hr))
  have hBS : ∀ a ∈ c.piv, a ∈ c.hist ∧ a.B.Sub a.S := by
    intro a ha
    have hmem := (QFEgSep.recC_piv_boxOK F γ L ω j i pv keep u ha).1
    exact ⟨hmem,(hR.hA _ hmem).2⟩
  have hε : 0 < ε := hvalid.ε_pos
  have hε1 : ε ≤ 1 := hvalid.ε_lt_one.le
  have hsmall : 4 * QPConstExCI.DsT * ε ^ (us - r * M / 2) < 1 := by
    have hd := QPConstExCI.one_le_DsT
    have h1 : ε ^ (us - r * M / 2) ≤ ε := (Real.rpow_le_rpow_of_exponent_ge hε hε1 hus).trans_eq (Real.rpow_one _)
    have h0 : 0 ≤ 4 * QPConstExCI.DsT := mul_nonneg (by norm_num) (zero_le_one.trans hd)
    have hcoef : 4 * QPConstExCI.DsT < 8 * (32 * QPConstExCI.DsT) ^ 2 := by
      have hdpos : 0 < QPConstExCI.DsT := lt_of_lt_of_le zero_lt_one hd
      have ha : 4 * QPConstExCI.DsT < 8 * (32 * QPConstExCI.DsT) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right (by norm_num : (4 : ℝ) < 8 * 32) hdpos
      have hb : 1 ≤ 32 * QPConstExCI.DsT :=
        le_trans (by norm_num : (1 : ℝ) ≤ 32 * 1) (mul_le_mul_of_nonneg_left hd (by norm_num))
      have hc : 32 * QPConstExCI.DsT ≤ (32 * QPConstExCI.DsT) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hb) hb
      exact lt_of_lt_of_le ha (mul_le_mul_of_nonneg_left hc (by norm_num))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 h0)
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right hcoef hε) (QAGauge.raw_small P q hS hγ))
  refine QAGauge.scaled_sum hW hε hε1 hr0 (zero_le_one.trans hus) hsmall hw'.register _ k.1.1 ?_
  intro a ha
  obtain ⟨p,s,α,I,he⟩ := hp a ha
  obtain ⟨hp',hs',hint,hcard⟩ := hw'.origin a ha _ _ _ _ he
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.1 (hit _ ha _ _ _ _ he)
  have hcnt := QAWide.kind_contact (G := G) (Pl := Pl) (v := v) hbox rfl (fun _ hs => hs.1) hP ho hact hBS
    hsurv hvalid.a_mono.monotone he hp' hz (Finset.mem_filter.1 hz').2 k hk
  exact QAWide.original_reach hC hM he hp' hs' hint hcard hz hcnt

end Actual

end QAAligned
