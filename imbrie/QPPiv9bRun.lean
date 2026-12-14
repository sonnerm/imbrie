import imbrie.QPPiv9bSafe
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.PPDefs
import imbrie.QPBXTCCert
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPGeoFzDef
import imbrie.QPPiv9aRep

/-! # QPPiv9bRun · `PivSafeE` holds at the frozen geometry on F3 (M8a, task 1)

Round-2 follow-up of M8a (2026-12-08). Log: `QP_PIV9B_log.md`. New file; no existing file edited.

* `geoHyp_histF`: the register facts `GeoHyp` of `QPPiv9bSafe` hold for the actual local history of every
  shell at `F3`, on the unit box, with the tags `a k = a_{k+1}` and `sep = ⌊A t^p⌋₊` of the register
  (`QPPiv9bReg`: absorption, the run lemma, separation of live births; `LAdm`: `B ⊆ S`, `|S| ≤ ⌊G a⌋`;
  the F3 constants `G = 216`, `q₋ = 17/10`, `A = 10^16`).
* `pad_le_F3`: the pad of the unclipped birth box is at most `42371 a_{k+1}`.
* **`pivSafeE_F3`**: `PivSafeE` holds at `F3 P q`, every in-range `γ`, every cut, every `YConsts`, every pair
  of oracles `zs, ps`, every `ClsPar` with `K_A ≥ cQneed (F3 P q) = 1784109/7`, at the frozen geometry
  `geo F γ` (`= QPSpine.geoSp`). The witness is the live candidate of least clock (`safeK_of_minLive`).
* `pivSafeE_geoSp`: the same at the spine's `geoSp` and `prPaper K_A p'`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXTCStop QXFinal3

namespace QPPiv9b

open PP PX.FH QPBXTCCert QUY2Erase QPBXTCCls QPClsWin QPGeoFz QPPiv9a

variable {P : DisorderLaw} {q : Par} {γ : ℝ}

/-! ## 1. Constants of F3 -/

theorem F3_G : (F3 P q).par.G = 216 := rfl
theorem F3_qm : (F3 P q).par.qm = 17 / 10 := rfl
theorem F3_A : (F3 P q).par.A = 10 ^ 16 := rfl

/-- The tag of clock `k` (`a_{k+1}`), as the register reads it. -/
abbrev aF (P : DisorderLaw) (q : Par) (k : ℕ) : ℕ := (FPar.ofReg (F3 P q).par).a k

theorem aF_eq (k : ℕ) : aF P q k = (F3 P q).par.a (k + 1) := rfl

theorem aF_ratio (k k' : ℕ) (h : k' < k) : 17 * aF P q k' ≤ 10 * aF P q k := by
  have h1 := (F3 P q).par.lo_ratio (k' + 1)
  rw [F3_qm] at h1
  have h2 : (17 : ℝ) * ((F3 P q).par.a (k' + 1) : ℝ) ≤ 10 * ((F3 P q).par.a (k' + 1 + 1) : ℝ) := by
    linarith
  have h3 : 17 * (F3 P q).par.a (k' + 1) ≤ 10 * (F3 P q).par.a (k' + 1 + 1) := by exact_mod_cast h2
  have h4 := I1HistAdm.ofReg_mono (F3 P q).par (show k' + 1 ≤ k by omega)
  simp only [FPar.ofReg] at h4
  rw [aF_eq, aF_eq]
  omega

/-- `⌊A t^p⌋₊ ≥ 10^16 t` for `t ≥ 1`. -/
theorem sep_ge (t : ℕ) (ht : 1 ≤ t) : 10 ^ 16 * t ≤ (FPar.ofReg (F3 P q).par).sep t := by
  show 10 ^ 16 * t ≤ ⌊(F3 P q).par.A * (t : ℝ) ^ (F3 P q).par.p⌋₊
  apply Nat.le_floor
  rw [F3_A]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t : ℝ) ≤ (t : ℝ) ^ (F3 P q).par.p := Real.self_le_rpow_of_one_le ht' (F3 P q).par.p_gt.le
  push_cast
  nlinarith

theorem aF_pos (k : ℕ) : 0 < aF P q k := (F3 P q).par.a_pos (k + 1)

/-- **The pad of the unclipped box at `F3`**: `padK ≤ 42371 a_{k+1}`. -/
theorem pad_le_F3 (k : ℕ) : padK (F3 P q) γ k ≤ 42371 * aF P q k := by
  let F := F3 P q
  have ha1 : (1 : ℝ) ≤ (F.par.a (k + 1) : ℝ) := by exact_mod_cast F.par.a_pos (k + 1)
  have hreach := QPDRP9.reach_le_real F.bp (F.P γ) F.par (fun _ => rfl) k (H := QPDRP9.Hof F) le_rfl
  have hPa : (F.P γ).a (k + 1) = F.par.a (k + 1) := rfl
  have hH : QPDRP9.Hof F ≤ 30013 := by
    show (((210 + 12145 + 3 : ℕ) : ℝ)) * (17 / 10) / (17 / 10 - 1) ≤ 30013
    norm_num
  have hr : ((padK F γ k : ℕ) : ℝ) ≤ ((12145 : ℝ) + 210 + QPDRP9.Hof F + 3) * F.par.a (k + 1) := by
    unfold padK
    rw [hPa]
    have e1 : (F.bp.Kcmp : ℝ) = 12145 := rfl
    have e2 : (F.bp.Cinv : ℝ) = 210 := rfl
    push_cast
    rw [e1, e2]
    nlinarith
  have hr' : ((padK F γ k : ℕ) : ℝ) ≤ ((42371 * aF P q k : ℕ) : ℝ) := by
    rw [aF_eq]
    push_cast
    nlinarith
  exact_mod_cast hr'

/-! ## 2. The register facts on the run -/

/-- **`GeoHyp` for the actual local history** at `F3`, on the unit box, at every clock `t`. -/
theorem geoHyp_histF (hγ : (F3 P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (i : (St (F3 P q) γ ω L j).ord.idx) (t : ℕ) :
    GeoHyp (histF (F3 P q) γ L ω j i) t (aF P q) (FPar.ofReg (F3 P q).par).sep := by
  have hL := ladm_histF (QXFinal.legal_X P.densityBound hγ) hω L j (key (F3 P q) γ ω L j i)
  refine ⟨exists_live _ t, fun P' b' hP hb' h1 h2 => ladm_live_disjoint hL hP hb' h1 h2,
    fun P' P'' hP hP' hne hk => ladm_live_sep hL hP hP' hne hk, hL.BS, ?_,
    I1HistAdm.ofReg_mono _, fun k k' h => aF_ratio k k' h, aF_pos, ?_⟩
  · intro Q hQ
    have h := hL.glen Q hQ
    have e : (FPar.ofReg (F3 P q).par).gl ((FPar.ofReg (F3 P q).par).a Q.k) =
        ⌊(F3 P q).par.G * ((aF P q Q.k : ℕ) : ℝ)⌋₊ := rfl
    rw [e, F3_G] at h
    have e2 : ⌊(216 : ℝ) * ((aF P q Q.k : ℕ) : ℝ)⌋₊ = 216 * aF P q Q.k := by
      rw [show (216 : ℝ) * ((aF P q Q.k : ℕ) : ℝ) = ((216 * aF P q Q.k : ℕ) : ℝ) by push_cast; ring]
      exact Nat.floor_natCast _
    rw [e2] at h
    exact h
  · intro k
    have h := sep_ge (P := P) (q := q) (aF P q k) (aF_pos k)
    have := aF_pos (P := P) (q := q) k
    omega

/-! ## 3. `PivSafeE` -/

/-- **`PivSafeE` at the frozen geometry on F3** for every `K_A ≥ cQneed`: the live candidate of least clock
of a radial endpoint component is `safeK F γ 2`. -/
theorem pivSafeE_F3 (hγ : (F3 P q).InRange γ) (cut : CutFam (F3 P q) γ) (k : YConsts) (pr : ClsPar)
    (hKA : QPDRP9.cQneed (F3 P q) ≤ pr.KA) (zs ps : ZsO (F3 P q) γ) :
    PivSafeE (F3 P q) γ cut (geo (F3 P q) γ) k pr zs ps := by
  intro L ω j i t hf τ hτ hne x hx hn s hnf
  let H := histF (F3 P q) γ L ω j i
  let c := recY (F3 P q) γ k (clsW (F3 P q) γ pr zs ps) L ω j i t τ
  let R := regW (F3 P q) γ pr ω j i τ x.2 s
  have hcH : c.hist = H := hist_recC
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, hthin, hpst, -⟩ := clsNW_none_iff.mp hn'
  have hact : (act x.2).Nonempty := act_ne_of_not_thin (hthin x.2 (mem_rowsAt hx))
  have hKA0 : 0 ≤ pr.KA := le_trans (by rw [QUConst.cQneed_F3]; norm_num) hKA
  have G := geoHyp_histF hγ hf.1 L j i x.2.t
  -- a live candidate exists: the endpoint is active and not free
  have hfree : ∀ y ∈ R, ¬ FreeAt c x.2 y := hnf
  have cover : ∀ y ∈ act x.2, y ∈ R → ∃ P', LiveAt H x.2.t P' ∧ CandIn x.2 R P' ∧ InQ P' y := by
    intro y hy hyR
    have h1 := hfree y hyR
    simp only [FreeAt, not_and, not_forall, not_not] at h1
    obtain ⟨Q, hQ, hQt, hQy⟩ := h1 hy
    rw [hcH] at hQ
    obtain ⟨P', hP, -, hsub⟩ := G.absorb Q hQ hQt
    have hPy : InQ P' y := ⟨hsub.1.trans hQy.1, hQy.2.trans hsub.2⟩
    exact ⟨P', hP, ⟨hP.2.1, y, hy, hyR, hPy⟩, hPy⟩
  have hex : ∃ n, ∃ P', LiveAt H x.2.t P' ∧ CandIn x.2 R P' ∧ P'.k = n := by
    obtain ⟨P', hP, hc, -⟩ := cover _ (endS_mem hact s) (mem_reg_self _)
    exact ⟨_, P', hP, hc, rfl⟩
  obtain ⟨b, hb, hbc, hbk⟩ := Nat.find_spec hex
  have hmin : ∀ P', LiveAt H x.2.t P' → CandIn x.2 R P' → b.k ≤ P'.k := by
    intro P' hP hc
    rw [hbk]
    exact Nat.find_min' hex ⟨P', hP, hc, rfl⟩
  refine ⟨b, hb.1, hbc, ?_⟩
  show safeK (F3 P q) γ 2 c x.2 b
  -- the component contains the `K_A a_b`-neighbourhood of `B_b`
  obtain ⟨-, y0, hy0, hy0R, hy0q⟩ := hbc
  have hcs : b ∈ csW (F3 P q) γ ω j i τ := cand_mem_coresW hx (tagged_spec hx).2 hpst hb.1 hy0 hy0q
  have hpad := pad_le_F3 (P := P) (q := q) (γ := γ) b.k
  have hR : ∀ z : ℤ, b.B.lo - (padK (F3 P q) γ b.k + 1730 * aF P q b.k) ≤ z →
      z ≤ b.B.hi + (padK (F3 P q) γ b.k + 1730 * aF P q b.k) → z ∈ R := by
    intro z h1 h2
    refine gd_sub_reg hcs hy0R (gd_of_inQ hKA0 hy0q) ?_
    have htg : (tgF (F3 P q) γ b : ℝ) = (aF P q b.k : ℕ) := rfl
    have hc : QPDRP9.cQneed (F3 P q) = 1784109 / 7 := QUConst.cQneed_F3 P q
    have hpadR : ((padK (F3 P q) γ b.k : ℕ) : ℝ) ≤ 42371 * ((aF P q b.k : ℕ) : ℝ) := by exact_mod_cast hpad
    have ha0 : (0 : ℝ) ≤ ((aF P q b.k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hK : (44101 : ℝ) ≤ pr.KA := by rw [hc] at hKA; linarith
    have hmul : (44101 : ℝ) * ((aF P q b.k : ℕ) : ℝ) ≤ pr.KA * ((aF P q b.k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hK ha0
    have h1' : ((b.B.lo : ℤ) : ℝ) - (((padK (F3 P q) γ b.k : ℕ) : ℝ) + 1730 * ((aF P q b.k : ℕ) : ℝ)) ≤ z := by
      have := (Int.cast_le (R := ℝ)).mpr h1; push_cast at this ⊢; linarith
    have h2' : (z : ℝ) ≤ ((b.B.hi : ℤ) : ℝ) + (((padK (F3 P q) γ b.k : ℕ) : ℝ) + 1730 * ((aF P q b.k : ℕ) : ℝ)) := by
      have := (Int.cast_le (R := ℝ)).mpr h2; push_cast at this ⊢; linarith
    refine ⟨?_, ?_⟩
    · rw [htg]; linarith
    · rw [htg]; linarith
  have hsepb : ((padK (F3 P q) γ b.k : ℕ) : ℤ) + 1730 * aF P q b.k <
      (FPar.ofReg (F3 P q).par).sep (aF P q b.k) := by
    have h := sep_ge (P := P) (q := q) (aF P q b.k) (aF_pos b.k)
    have := aF_pos (P := P) (q := q) b.k
    omega
  have G' : GeoHyp c.hist x.2.t (aF P q) (FPar.ofReg (F3 P q).par).sep := hcH ▸ G
  have hb' : LiveAt c.hist x.2.t b := hcH ▸ hb
  have hmin' : ∀ P', LiveAt c.hist x.2.t P' → CandIn x.2 R P' → b.k ≤ P'.k := hcH ▸ hmin
  exact safeK_of_minLive (F3 P q) γ G' rfl rfl hsepb hR hfree hb' hmin'

/-- **`PivSafeE` at the spine's geometry** `geoSp` and the spine's parameters `prPaper K_A p'`, for every
`K_A ≥ cQneed = 1784109/7`, every `p'` and every pair of oracles. -/
theorem pivSafeE_geoSp (hγ : (F3 P QUConst.qStar).InRange γ) {KA : ℝ}
    (hKA : QPDRP9.cQneed (F3 P QUConst.qStar) ≤ KA) (p' : ℝ) (zs ps : ZsO (F3 P QUConst.qStar) γ) :
    PivSafeE (F3 P QUConst.qStar) γ (QPBXTCLink.cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (QPSpine.geoSp (F3 P QUConst.qStar) γ) QPBXY.kT (prPaper KA p') zs ps :=
  pivSafeE_F3 hγ _ _ (prPaper KA p') hKA zs ps

end QPPiv9b
