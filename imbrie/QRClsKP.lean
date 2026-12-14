import imbrie.QRM7W10F
import imbrie.QRM7W7TD
import imbrie.QRM7W11C
import imbrie.QRM7W9G1
import imbrie.QRYCDistWit
import imbrie.QRM7CN
import imbrie.QRYCDistLam
import imbrie.QRYCDistAsm
import imbrie.QRYCBlk
import imbrie.QRYCDim
import imbrie.QRGenTopKP
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPGeoFzNum
import imbrie.QPPiv9bSafe
import imbrie.QPBXTCLinkF3
import imbrie.QPT2CatCode
import imbrie.QRGeoKP
import imbrie.QRYShM
import imbrie.QXFinal3

/-! # QRClsKP · the `cls` field of `qaStatement_3Q_topKP` (`geoIP`, `safeK⁺` at `c⁺ = 318`)

Log: `QR_CLSKP_log.md`. New file; nothing edited. `witSpecR_F3g_P` is the former `QRYCDist.witSpecR_F3g` (removed;
`imbrie_attic/_removed_decls/QRYCDistWit.lean`) at `geoIP` (only the core witness changes: `safeKP_of_minLive` with
`padRoom_F3g` in place of `safeK_of_minLive`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPT2Cat QXFinal3

namespace QRClsKP

open PX.FH QPBXTCCert QPBXTCCertP QPBXTCCertYC QPBXTCCls QPClsWin QPGeoFz QPPiv9b QPBXTCLink QRYCDist QRGeoKP QRYShM

section Wit
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem witSpecR_F3g_P {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {KA p' : ℝ}
    (hK : QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 3 ≤ KA) (zs ps : ZsO (F3g Crec P QUConst.qStar) γ)
    (hBud : ClsBudgetsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec) (prPaper KA p') zs ps)
    (hLam : QRYCDist.GuardLam (F3g Crec P QUConst.qStar) γ) :
    QRYCDist.WitSpecR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (geoIP (F3g Crec P QUConst.qStar) γ ι) (QPBXY.kTg Crec) (prPaper KA p') zs ps
      (QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 1) := by
  intro L ω j i t hf τ hτ hne v s
  have hc : QPDRP9.cQneed (F3g Crec P QUConst.qStar) = 1784109 / 7 := QUConst.cQneed_F3g P QUConst.qStar
  have hKA216 : (216 : ℝ) ≤ KA := by rw [hc] at hK; linarith
  have hKAB : QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 1 ≤ KA := by linarith
  obtain ⟨hO, hZ, hP, hT, hS, hSh⟩ := clsBudgets_of_W hBud
  obtain ⟨x, hx, hxr, hsel⟩ := rec_row_tagged hτ (List.get_mem _ v)
  have hnone := (selY_keep_iff _ _ _ _ _ hO hZ hP hT hS hSh hf hτ hne x.1).mp hsel
  have hg := gradePosR_F3g P QUConst.qStar hγ _ L ω j i t hf τ hτ hne x hx
  obtain ⟨-, hn⟩ := effF_clsW_none hg hnone
  rw [← hxr]
  let H := histF (F3g Crec P QUConst.qStar) γ L ω j i
  let c := recY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec)
    (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') zs ps) L ω j i t τ
  have hcH : c.hist = H := hist_recC
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, hthin, hpst, -⟩ := clsNW_none_iff.mp hn'
  have hact : (act x.2).Nonempty := act_ne_of_not_thin (hthin x.2 (mem_rowsAt hx))
  have G := QRYC.geoHyp_histFg hγ hf.1 L j i x.2.t
  have G' : GeoHyp c.hist x.2.t (QRYC.aFg Crec P QUConst.qStar)
      (FPar.ofReg (F3g Crec P QUConst.qStar).par).sep := hcH ▸ G
  have hLam' : ∀ Q ∈ c.hist, ∀ Q' ∈ c.hist, ¬ Disjoint (gS Q) (gS Q') → gS Q ⊆ gS Q' ∨ gS Q' ⊆ gS Q := by
    rw [hcH]; exact hLam L ω j i hf.1
  have hcs : ∀ Q ∈ c.hist, Q.k < x.2.t → ¬ Disjoint (gS Q) (act x.2) →
      Q ∈ csW (F3g Crec P QUConst.qStar) γ ω j i τ := by
    intro Q hQ _ hd
    rw [hcH] at hQ
    obtain ⟨y, hyQ, hya⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hyQ
    have hm : MeetN x.1 Q := ⟨y, ⟨x.2.I, (tagged_spec hx).2, act_inIv hya⟩, Or.inl ⟨hy1, hy2⟩⟩
    refine mem_coresW.mpr ⟨hQ, Or.inr ⟨x, hx, hm⟩, fun hbs => hpst ⟨Q, hbs, hm⟩, fun bs hbs hsub => ?_⟩
    -- repair (R): a core nested in `b*` has its guard inside `S*` (`QRM7.guardNest_F3g`), so `y` meets `b*`
    have hbsS := bstar_mem hbs
    have hbsH : bs ∈ H := (List.mem_filter.mp hbsS).1
    have hQS : Q ∈ selCores H (rootInfo τ) (tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ) :=
      List.mem_filter.mpr ⟨hQ, decide_eq_true (Or.inr ⟨x, hx, hm⟩)⟩
    have hne : Q ≠ bs := by
      rintro rfl
      exact hpst ⟨Q, hbs, hm⟩
    have hS := QRM7.guardNest_F3g hγ hf.1 L j i hQ hbsH hne (bstar_max hbs hQS) hsub
    exact hpst ⟨bs, hbs, y, ⟨x.2.I, (tagged_spec hx).2, act_inIv hya⟩,
      Or.inl ⟨le_trans hS.1 hy1, le_trans hy2 hS.2⟩⟩
  have htg : ∀ b, tgF (F3g Crec P QUConst.qStar) γ b = QRYC.aFg Crec P QUConst.qStar b.k := fun _ => rfl
  have hta : ∀ b : PX.FH.BirthRec, ((F3g Crec P QUConst.qStar).P γ).a (b.k + 1) =
      QRYC.aFg Crec P QUConst.qStar b.k := fun _ => rfl
  have hbox : ∀ b ∈ c.hist, ∀ y ∈ QUBxRowsRef.bbox (F3g Crec P QUConst.qStar) γ L b.k b.S,
      Gd (QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 1 - 1) (tgF (F3g Crec P QUConst.qStar) γ) b y := by
    intro b hb y hy
    rw [hcH] at hb
    have e : QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 1 - 1 = QPDRP9.cQneed (F3g Crec P QUConst.qStar) := by ring
    rw [e]
    exact QRYC.boxGdRU_F3g hγ le_rfl p' L ω j i hf.1 b hb y hy
  by_cases hfree : ∃ y ∈ regW (F3g Crec P QUConst.qStar) γ (prPaper KA p') ω j i τ x.2 s, FreeAt c x.2 y
  · obtain ⟨y, hyR, hy⟩ := hfree
    exact ⟨.free y, freeWit s G' htg hKA216 hLam' hcs hact hyR hy⟩
  · have hfree' : ∀ y ∈ regW (F3g Crec P QUConst.qStar) γ (prPaper KA p') ω j i τ x.2 s, ¬ FreeAt c x.2 y :=
      fun y hy hfy => hfree ⟨y, hy, hfy⟩
    let R := regW (F3g Crec P QUConst.qStar) γ (prPaper KA p') ω j i τ x.2 s
    have hKA0 : 0 ≤ KA := by linarith
    have cover : ∃ P', LiveAt H x.2.t P' ∧ CandIn x.2 R P' := by
      have hy := endS_mem hact s
      have h1 := hfree' _ (mem_reg_self _)
      simp only [FreeAt, not_and, not_forall, not_not] at h1
      obtain ⟨Q, hQ, hQt, hQy⟩ := h1 hy
      rw [hcH] at hQ
      obtain ⟨P', hP, -, hsub⟩ := G.absorb Q hQ hQt
      have hPy : InQ P' (endS x.2 s) := ⟨hsub.1.trans hQy.1, hQy.2.trans hsub.2⟩
      exact ⟨P', hP, ⟨hP.2.1, _, hy, mem_reg_self _, hPy⟩⟩
    have hex : ∃ n, ∃ P', LiveAt H x.2.t P' ∧ CandIn x.2 R P' ∧ P'.k = n := by
      obtain ⟨P', hP, hc'⟩ := cover
      exact ⟨_, P', hP, hc', rfl⟩
    obtain ⟨b, hb, hbc, hbk⟩ := Nat.find_spec hex
    have hmin : ∀ P', LiveAt H x.2.t P' → CandIn x.2 R P' → b.k ≤ P'.k := by
      intro P' hP hc'
      rw [hbk]
      exact Nat.find_min' hex ⟨P', hP, hc', rfl⟩
    have hb' : LiveAt c.hist x.2.t b := hcH ▸ hb
    have hmin' : ∀ P', LiveAt c.hist x.2.t P' → CandIn x.2 R P' → b.k ≤ P'.k := hcH ▸ hmin
    -- ownership: box-admissible, safe
    have hbox' := QPPiv9a.boxOK_of_cand_F3g hγ hf hτ hx hn hbc
    obtain ⟨hbk', y0, hy0, hy0R, hy0q⟩ := hbc
    have hcsb : b ∈ csW (F3g Crec P QUConst.qStar) γ ω j i τ :=
      cand_mem_coresW hx (tagged_spec hx).2 hpst hb.1 hy0 hy0q
    have hpad := QRYC.pad_le_F3g (Crec := Crec) (P := P) (q := QUConst.qStar) (γ := γ) b.k
    have hR : ∀ z : ℤ, b.B.lo - (padK (F3g Crec P QUConst.qStar) γ b.k +
        1730 * QRYC.aFg Crec P QUConst.qStar b.k) ≤ z →
        z ≤ b.B.hi + (padK (F3g Crec P QUConst.qStar) γ b.k + 1730 * QRYC.aFg Crec P QUConst.qStar b.k) →
        z ∈ R := by
      intro z h1 h2
      refine gd_sub_reg hcsb hy0R (gd_of_inQ hKA0 hy0q) ?_
      have htg' : (tgF (F3g Crec P QUConst.qStar) γ b : ℝ) = (QRYC.aFg Crec P QUConst.qStar b.k : ℕ) := rfl
      have hpadR : ((padK (F3g Crec P QUConst.qStar) γ b.k : ℕ) : ℝ) ≤
          42371 * ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ) := by exact_mod_cast hpad
      have ha0 : (0 : ℝ) ≤ ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ) := Nat.cast_nonneg _
      have hK' : (44101 : ℝ) ≤ KA := by rw [hc] at hK; linarith
      have hmul : (44101 : ℝ) * ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ) ≤
          KA * ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hK' ha0
      have h1' : ((b.B.lo : ℤ) : ℝ) - (((padK (F3g Crec P QUConst.qStar) γ b.k : ℕ) : ℝ) +
          1730 * ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ)) ≤ z := by
        have := (Int.cast_le (R := ℝ)).mpr h1; push_cast at this ⊢; linarith
      have h2' : (z : ℝ) ≤ ((b.B.hi : ℤ) : ℝ) + (((padK (F3g Crec P QUConst.qStar) γ b.k : ℕ) : ℝ) +
          1730 * ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ)) := by
        have := (Int.cast_le (R := ℝ)).mpr h2; push_cast at this ⊢; linarith
      have hk : (prPaper KA p').KA = KA := rfl
      refine ⟨?_, ?_⟩ <;> rw [hk, htg'] <;> linarith
    have hsepb : ((padK (F3g Crec P QUConst.qStar) γ b.k : ℕ) : ℤ) +
        1730 * QRYC.aFg Crec P QUConst.qStar b.k <
        (FPar.ofReg (F3g Crec P QUConst.qStar).par).sep (QRYC.aFg Crec P QUConst.qStar b.k) := by
      have h := QRYC.sep_geg (Crec := Crec) (P := P) (q := QUConst.qStar)
        (QRYC.aFg Crec P QUConst.qStar b.k) (QRYC.aF_posg b.k)
      have := QRYC.aF_posg (Crec := Crec) (P := P) (q := QUConst.qStar) b.k
      omega
    have hroom : ∀ b' ∈ c.hist, b'.k < b.k → padK (F3g Crec P QUConst.qStar) γ b'.k +
        216 * QRYC.aFg Crec P QUConst.qStar b'.k + 318 * QRYC.aFg Crec P QUConst.qStar b.k ≤
        padK (F3g Crec P QUConst.qStar) γ b.k :=
      fun b' _ hk => padRoom_F3g (Crec := Crec) (P := P) (q := QUConst.qStar) (γ := γ) hk
    have hsafe := safeKP_of_minLive (F3g Crec P QUConst.qStar) γ G' rfl rfl hsepb hR hfree' hb' hmin' hroom
    have hown : OwnOK (geoIP (F3g Crec P QUConst.qStar) γ ι) c x.2 (.core b) :=
      ⟨mem_piv_recC.mpr ⟨hb.1, hbox'⟩, hbk', ⟨y0, hy0, hy0q⟩, hsafe⟩
    exact ⟨.core b, coreWit s G' htg hta hKA216 hKAB hbox hLam' hcs hact hfree' hb' ⟨hbk', y0, hy0, hy0R, hy0q⟩
      hmin' hown⟩


end Wit

/-! ## The class field -/

section Cls
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- The frozen radius used here (`cQneed + 3 ≤ 320000 ≤ KmaxL6 = 331000`). -/
theorem kA_ok (P : DisorderLaw) : QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 3 ≤ (320000 : ℝ) := by
  rw [QUConst.cQneed_F3g]; norm_num

/-- **`ClsBudgetsW` at `(KA, p') = (320000, 23/20)`, `(zsQ₀, psProj)`, from the W9 bridge form** (no `G1Stmt`, `G2Stmt`, `E`). -/
theorem clsBudgetsW_KP (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hB : 21 ≤ Crec.Bsh) (hI : QRM7.RootIvStmt (F3g Crec P QUConst.qStar) γ)
    (hT : QRM7.TailBridgeStmt (F3g Crec P QUConst.qStar) γ
      (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ)) :
    ClsBudgetsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec) (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ)
      (QRM7.psProj (F3g Crec P QUConst.qStar) γ) :=
  ⟨QRM7.budZspanR_F3g_final P hγ 320000 (23 / 20) _, QRM7.w6_budPrebR_F3g_final P hγ 320000 (23 / 20),
    QRM7.w9_budThinR_F3g_of_bridge P hγ 320000 (23 / 20) hI hT,
    QRM7.w11_budPstarR_F3g P γ 320000 (23 / 20) _ hγ (QRFootW.pointPlyV2_final P γ),
    QRM7.w10_budShortR_F3g hγ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB⟩

/-- **`HallDistCW` at `geoIP`** from `DistAsmStmt` (proved: `QRYCDist.distAsm`), `WitSpecR` at `geoIP`
(`witSpecR_F3g_P`, `guardLam_F3g`) and `HallCapR` (`hallCapR_v2_final`). -/
theorem hallDistCW_KP (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hBud : ClsBudgetsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec) (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ)
      (QRM7.psProj (F3g Crec P QUConst.qStar) γ)) :
    QRYC.HallDistCW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (geoIP (F3g Crec P QUConst.qStar) γ ι) (QPBXY.kTg Crec)
      (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ) (QRM7.psProj (F3g Crec P QUConst.qStar) γ)
      (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ) := by
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hK0, hK1⟩, ⟨hδ0, hδ1⟩⟩ := QPGeoFz.consts_le_oneg (Crec := Crec) P hγ
  have hc : QPDRP9.cQneed (F3g Crec P QUConst.qStar) = 1784109 / 7 := QUConst.cQneed_F3g P QUConst.qStar
  have hKA : (prPaper 320000 (23 / 20)).KA = 320000 := rfl
  refine QRYCDist.hallDistCW_of_parts QRYCDist.distAsm rfl
    (fun b => (F3g Crec P QUConst.qStar).par.a_pos (b.k + 1)) hu0.le ?_ hv0.le ?_ hK0.le hK1 hδ0.le hδ1
    (witSpecR_F3g_P hγ ι (kA_ok P) _ _ hBud (QRYCDist.guardLam_F3g hγ))
    (QRL6V2C.hallCapR_v2_final hγ (by rw [hc]; norm_num) (by unfold QRL6V2.KmaxL6; norm_num) (by norm_num)
      (QRL6V2.zsLe_zsQ₀_refl P γ) hBud)
  · rw [hKA]; linarith
  · rw [hKA]; linarith

/-- **`ClsLeavesCg` at `geoIP`**, `(KA, p', zs, ps) = (320000, 23/20, zsQ₀, psProj)`: everything but
`TagSumW` and the two W9 bridge leaves is produced. -/
theorem clsLeavesCg_KP (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hB : 21 ≤ Crec.Bsh) (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hI : QRM7.RootIvStmt (F3g Crec P QUConst.qStar) γ)
    (hT : QRM7.TailBridgeStmt (F3g Crec P QUConst.qStar) γ
      (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ))
    (tags : QRYC.TagSumW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (geoIP (F3g Crec P QUConst.qStar) γ ι) (QPBXY.kTg Crec)
      (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ) (QRM7.psProj (F3g Crec P QUConst.qStar) γ)) :
    QRYC.ClsLeavesCg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι) 320000 (23 / 20)
      (QRL6V2.zsQ₀ Crec P γ) (QRM7.psProj (F3g Crec P QUConst.qStar) γ) :=
  have hBud := clsBudgetsW_KP P hγ hB hI hT
  ⟨by have := kA_ok (Crec := Crec) P; linarith, hBud, QRYCBlk.blkNeW_F3g hγ _ _ _ _ _ _,
    QRYCDim.blkDimW_F3g hγ _ _ _ _ _ _, tags, hallDistCW_KP P hγ ι hBud⟩

/-- **The `cls` field at `geoIP`** (headline). Remaining hypotheses: `RootIvStmt`, `TailBridgeStmt` (W9), `TagSumW`
(M9, at `geoIP`, `(320000, 23/20, zsQ₀, psProj)`), and `21 ≤ Bsh` (a constant-record inequality). -/
theorem clsSlotsg_KP (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hB : 21 ≤ Crec.Bsh) (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hI : QRM7.RootIvStmt (F3g Crec P QUConst.qStar) γ)
    (hT : QRM7.TailBridgeStmt (F3g Crec P QUConst.qStar) γ
      (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QRL6V2.zsQ₀ Crec P γ))
    (tags : QRYC.TagSumW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (geoIP (F3g Crec P QUConst.qStar) γ ι) (QPBXY.kTg Crec)
      (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ) (QRM7.psProj (F3g Crec P QUConst.qStar) γ)) :
    QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ ι) :=
  QR3P.Gen.clsSlotsg_of_leavesCP hγ ι ⟨_, _, _, _, clsLeavesCg_KP P hγ hB ι hI hT tags⟩

end Cls

end QRClsKP
