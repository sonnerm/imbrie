import imbrie.QAWide
import imbrie.QRL6V2C2
import imbrie.QRM7CN
import imbrie.QRYCDistAsm
import imbrie.QRYCDistWit
import imbrie.QPT2CatCode
import imbrie.QXFinal3
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPGeoFzDef
import imbrie.QPGeoFzNum

/-! # Hall distances at reduced spatial slope
The discrete Hall construction still uses site distances. Increase the
four input coefficients there and divide the resulting estimate by 512.
See QRClsKP for the original witness selection. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPT2Cat QXFinal3

namespace QAWide

open PX.FH QPBXTCCls QPClsWin QPGeoFz QRYCDist


def raw (F : QPRun.RuleFam) (γ : ℝ) (ι : T2Class → KRow → BirthRec → Prop) : QPBXTCCertP.DRGeoP :=
  ⟨distK, 1, safe F γ, ι⟩

section Wit
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem witSpecR_F3g_P {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {KA p' : ℝ}
    (hK : QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 3 ≤ KA) (zs ps : ZsO (F3g Crec P QUConst.qStar) γ)
    (hBud : QPClsWin.ClsBudgetsW (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec) (prPaper KA p') zs ps)
    (hLam : QRYCDist.GuardLam (F3g Crec P QUConst.qStar) γ) :
    QRYCDist.WitSpecR (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (raw (F3g Crec P QUConst.qStar) γ ι) (QPBXY.kTg Crec) (prPaper KA p') zs ps
      (QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 1) := by
  intro L ω j i t hf τ hτ hne v s
  have hc : QPDRP9.cQneed (F3g Crec P QUConst.qStar) = 1784109 / 7 := QUConst.cQneed_F3g P QUConst.qStar
  have hKA216 : (216 : ℝ) ≤ KA := by rw [hc] at hK; linarith
  have hKAB : QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 1 ≤ KA := by linarith
  obtain ⟨hO, hZ, hP, hT, hS, hSh⟩ := QPClsWin.clsBudgets_of_W hBud
  obtain ⟨x, hx, hxr, hsel⟩ := rec_row_tagged hτ (List.get_mem _ v)
  have hnone := (QPBXTCCertYC.selY_keep_iff _ _ _ _ _ hO hZ hP hT hS hSh hf hτ hne x.1).mp hsel
  have hg := QPClsWin.gradePosR_F3g P QUConst.qStar hγ _ L ω j i t hf τ hτ hne x hx
  obtain ⟨-, hn⟩ := effF_clsW_none hg hnone
  rw [← hxr]
  let H := histF (F3g Crec P QUConst.qStar) γ L ω j i
  let c := recY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec)
    (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') zs ps) L ω j i t τ
  have hcH : c.hist = H := hist_recC
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, hthin, hpst, -⟩ := clsNW_none_iff.mp hn'
  have hact : (QPBXTCCert.act x.2).Nonempty := act_ne_of_not_thin (hthin x.2 (mem_rowsAt hx))
  have G := QRYC.geoHyp_histFg hγ hf.1 L j i x.2.t
  have G' : QPPiv9b.GeoHyp c.hist x.2.t (QRYC.aFg Crec P QUConst.qStar)
      (FPar.ofReg (F3g Crec P QUConst.qStar).par).sep := hcH ▸ G
  have hLam' : ∀ Q ∈ c.hist, ∀ Q' ∈ c.hist, ¬ Disjoint (gS Q) (gS Q') → gS Q ⊆ gS Q' ∨ gS Q' ⊆ gS Q := by
    rw [hcH]; exact hLam L ω j i hf.1
  have hcs : ∀ Q ∈ c.hist, Q.k < x.2.t → ¬ Disjoint (gS Q) (QPBXTCCert.act x.2) →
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
    have hQS : Q ∈ selCores H (rootInfo τ) (QPBXTCCertYC.tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ) :=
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
    have cover : ∃ P', QPPiv9b.LiveAt H x.2.t P' ∧ CandIn x.2 R P' := by
      have hy := endS_mem hact s
      have h1 := hfree' _ (mem_reg_self _)
      simp only [FreeAt, not_and, not_forall, not_not] at h1
      obtain ⟨Q, hQ, hQt, hQy⟩ := h1 hy
      rw [hcH] at hQ
      obtain ⟨P', hP, -, hsub⟩ := G.absorb Q hQ hQt
      have hPy : QPBXTCCert.InQ P' (endS x.2 s) := ⟨hsub.1.trans hQy.1, hQy.2.trans hsub.2⟩
      exact ⟨P', hP, ⟨hP.2.1, _, hy, mem_reg_self _, hPy⟩⟩
    have hex : ∃ n, ∃ P', QPPiv9b.LiveAt H x.2.t P' ∧ CandIn x.2 R P' ∧ P'.k = n := by
      obtain ⟨P', hP, hc'⟩ := cover
      exact ⟨_, P', hP, hc', rfl⟩
    obtain ⟨b, hb, hbc, hbk⟩ := Nat.find_spec hex
    have hmin : ∀ P', QPPiv9b.LiveAt H x.2.t P' → CandIn x.2 R P' → b.k ≤ P'.k := by
      intro P' hP hc'
      rw [hbk]
      exact Nat.find_min' hex ⟨P', hP, hc', rfl⟩
    have hb' : QPPiv9b.LiveAt c.hist x.2.t b := hcH ▸ hb
    have hmin' : ∀ P', QPPiv9b.LiveAt c.hist x.2.t P' → CandIn x.2 R P' → b.k ≤ P'.k := hcH ▸ hmin
    -- ownership: box-admissible, safe
    have hbox' := QPPiv9a.boxOK_of_cand_F3g hγ hf hτ hx hn hbc
    obtain ⟨hbk', y0, hy0, hy0R, hy0q⟩ := hbc
    have hcsb : b ∈ csW (F3g Crec P QUConst.qStar) γ ω j i τ :=
      cand_mem_coresW hx (tagged_spec hx).2 hpst hb.1 hy0 hy0q
    have hpad := QRYC.pad_le_F3g (Crec := Crec) (P := P) (q := QUConst.qStar) (γ := γ) b.k
    have hR : ∀ z : ℤ, b.B.lo - (padK (F3g Crec P QUConst.qStar) γ b.k +
        101730 * QRYC.aFg Crec P QUConst.qStar b.k) ≤ z →
        z ≤ b.B.hi + (padK (F3g Crec P QUConst.qStar) γ b.k + 101730 * QRYC.aFg Crec P QUConst.qStar b.k) →
        z ∈ R := by
      intro z h1 h2
      refine gd_sub_reg hcsb hy0R (gd_of_inQ hKA0 hy0q) ?_
      have htg' : (tgF (F3g Crec P QUConst.qStar) γ b : ℝ) = (QRYC.aFg Crec P QUConst.qStar b.k : ℕ) := rfl
      have hpadR : ((padK (F3g Crec P QUConst.qStar) γ b.k : ℕ) : ℝ) ≤
          42371 * ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ) := by exact_mod_cast hpad
      have ha0 : (0 : ℝ) ≤ ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ) := Nat.cast_nonneg _
      have hK' : (144101 : ℝ) ≤ KA := by rw [hc] at hK; linarith
      have hmul : (144101 : ℝ) * ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ) ≤
          KA * ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hK' ha0
      have h1' : ((b.B.lo : ℤ) : ℝ) - (((padK (F3g Crec P QUConst.qStar) γ b.k : ℕ) : ℝ) +
          101730 * ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ)) ≤ z := by
        have := (Int.cast_le (R := ℝ)).mpr h1; push_cast at this ⊢; linarith
      have h2' : (z : ℝ) ≤ ((b.B.hi : ℤ) : ℝ) + (((padK (F3g Crec P QUConst.qStar) γ b.k : ℕ) : ℝ) +
          101730 * ((QRYC.aFg Crec P QUConst.qStar b.k : ℕ) : ℝ)) := by
        have := (Int.cast_le (R := ℝ)).mpr h2; push_cast at this ⊢; linarith
      have hk : (prPaper KA p').KA = KA := rfl
      refine ⟨?_, ?_⟩ <;> rw [hk, htg'] <;> linarith
    have hsepb : ((padK (F3g Crec P QUConst.qStar) γ b.k : ℕ) : ℤ) +
        101730 * QRYC.aFg Crec P QUConst.qStar b.k <
        (FPar.ofReg (F3g Crec P QUConst.qStar).par).sep (QRYC.aFg Crec P QUConst.qStar b.k) := by
      have h := QRYC.sep_geg (Crec := Crec) (P := P) (q := QUConst.qStar)
        (QRYC.aFg Crec P QUConst.qStar b.k) (QRYC.aF_posg b.k)
      have := QRYC.aF_posg (Crec := Crec) (P := P) (q := QUConst.qStar) b.k
      omega
    have hroom : ∀ b' ∈ c.hist, b'.k < b.k → padK (F3g Crec P QUConst.qStar) γ b'.k +
        216 * QRYC.aFg Crec P QUConst.qStar b'.k + 4096 * QRYC.aFg Crec P QUConst.qStar b.k ≤
        padK (F3g Crec P QUConst.qStar) γ b.k :=
      fun b' _ hk => QAWide.padRoom_F3g (Crec := Crec) (P := P) (q := QUConst.qStar) (γ := γ) hk
    have hsafe := safe_of_minLive (F3g Crec P QUConst.qStar) γ G' rfl rfl hsepb hR hfree' hb' hmin' hroom
    have hown : QPBXTCCertP.OwnOK (raw (F3g Crec P QUConst.qStar) γ ι) c x.2 (.core b) :=
      ⟨mem_piv_recC.mpr ⟨hb.1, hbox'⟩, hbk', ⟨y0, hy0, hy0q⟩, hsafe⟩
    exact ⟨.core b, coreWit s G' htg hta hKA216 hKAB hbox hLam' hcs hact hfree' hb' ⟨hbk', y0, hy0, hy0R, hy0q⟩
      hmin' hown⟩


end Wit

/-! ## The class field -/

section Cls
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem scaledConsts (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    (0 < 512 * (uFzg Crec) P γ ∧ 512 * (uFzg Crec) P γ ≤ 1) ∧ (0 < 512 * (vFzg Crec) P γ ∧ 512 * (vFzg Crec) P γ ≤ 1) ∧ (0 < 512 * (KFzg Crec) P γ ∧ 512 * (KFzg Crec) P γ ≤ 1) ∧
      (0 < 512 * (δFzg Crec) P γ ∧ 512 * (δFzg Crec) P γ ≤ 1) := by
  have hβ := (betaLog_posg (Crec := Crec)) P hγ
  have hβe := (betaLog_eqg (Crec := Crec)) P hγ
  have hκ := (κFz_valg (Crec := Crec)) P
  have hℓ := (ell_gtg (Crec := Crec)) P hγ
  rw [hκ] at hβe
  have hl12 : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hl12' : Real.log 12 ≤ 11 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
    linarith
  unfold uFzg vFzg KFzg δFzg
  rw [hκ]
  simp only [← mul_div_assoc]
  refine ⟨⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩,
    ⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩,
    ⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩,
    ⟨div_pos (by linarith) hβ, (div_le_one hβ).2 (by linarith)⟩⟩

theorem hallDistCW_KP (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (hBud : QPClsWin.ClsBudgetsW (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec) (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ)
      (QRM7.psProj (F3g Crec P QUConst.qStar) γ)) :
    QRYC.HallDistCW (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (geo (F3g Crec P QUConst.qStar) γ ι) (QPBXY.kTg Crec)
      (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ) (QRM7.psProj (F3g Crec P QUConst.qStar) γ)
      (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ) := by
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hK0, hK1⟩, ⟨hδ0, hδ1⟩⟩ := scaledConsts (Crec := Crec) P hγ
  have hc : QPDRP9.cQneed (F3g Crec P QUConst.qStar) = 1784109 / 7 := QUConst.cQneed_F3g P QUConst.qStar
  have hKA : (prPaper 320000 (23 / 20)).KA = 320000 := rfl
  have hh : QRYC.HallDistCW (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (raw (F3g Crec P QUConst.qStar) γ ι) (QPBXY.kTg Crec)
      (prPaper 320000 (23 / 20)) (QRL6V2.zsQ₀ Crec P γ) (QRM7.psProj (F3g Crec P QUConst.qStar) γ)
      (512 * uFzg Crec P γ) (512 * vFzg Crec P γ) (512 * KFzg Crec P γ) (512 * δFzg Crec P γ) := by
    refine QRYCDist.hallDistCW_of_parts QRYCDist.distAsm rfl
      (fun b => (F3g Crec P QUConst.qStar).par.a_pos (b.k + 1)) hu0.le ?_ hv0.le ?_ hK0.le hK1 hδ0.le hδ1
      (witSpecR_F3g_P hγ ι (by rw [hc]; norm_num) _ _ hBud (QRYCDist.guardLam_F3g hγ))
      (QRL6V2C.hallCapR_v2_final hγ (by rw [hc]; norm_num) (by unfold QRL6V2.KmaxL6; norm_num) (by norm_num)
        (QRL6V2.zsLe_zsQ₀_refl P γ) hBud)
    · rw [hKA]; linarith
    · rw [hKA]; linarith

  intro L ω j i t hf τ hτ hne hw
  obtain ⟨H, own, ha, hd⟩ := hh L ω j i t hf τ hτ hne hw
  refine ⟨H, own, ha, ?_⟩
  intro v k hg hk x hx
  have he := hd v k hg hk x hx
  simp only [raw, geo] at he ⊢
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 512)).2
  linarith only [he]

end Cls
end QAWide
