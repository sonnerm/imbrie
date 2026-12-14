import imbrie.QPPiv9aRep
import imbrie.QPPiv9bSpine
import imbrie.QPPiv9bSafe
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.PPDefs
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QPGeoFzNum
import imbrie.QPGeoFzDef
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel

/-! # QRYCPiv · the pivot fields of `ClsInputsEg` at a constant record (Y side, class package)

Log: `QR_YC_log.md`. New file. Generic (`ConstRec`) copies of `QPPiv9b.pivSafeE_F3` and
`QPPiv9a.boxGdRU_F3`; the proofs are the originals with `F3 P q ↦ F3g Crec P q` (only `par`, the register
and the legal run are read, none of which depends on the constant record). With them `ClsInputsEg` reduces
to `ClsInputsRg` (radius `K_A ≥ cQneed`, `ActWinR`, `TagNodupR`, `∃ zs ps, ClsBudgetsW ∧ HallSlotsW`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPT2Code QPBXTCStop QXFinal3

namespace QRYC

open PP PX.FH QPBXTCCert QPBXTCCertP
  QUY2Erase QPBXTCCls QPClsWin QPGeoFz QPPiv9a QPPiv9b QPBXTCLink QPSpine

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : Par} {γ : ℝ}

/-! ## 1. Constants of F3 -/

theorem F3_Gg : (F3g Crec P q).par.G = 216 := rfl
theorem F3_qmg : (F3g Crec P q).par.qm = 17 / 10 := rfl
theorem F3_Ag : (F3g Crec P q).par.A = 10 ^ 16 := rfl

/-- The tag of clock `k` (`a_{k+1}`), as the register reads it. -/
abbrev aFg (Crec : QRPC.ConstRec) (P : DisorderLaw) (q : Par) (k : ℕ) : ℕ := (FPar.ofReg (F3g Crec P q).par).a k

theorem aF_eqg (k : ℕ) : aFg Crec P q k = (F3g Crec P q).par.a (k + 1) := rfl

theorem aF_ratiog (k k' : ℕ) (h : k' < k) : 17 * aFg Crec P q k' ≤ 10 * aFg Crec P q k := by
  have h1 := (F3g Crec P q).par.lo_ratio (k' + 1)
  rw [F3_qmg] at h1
  have h2 : (17 : ℝ) * ((F3g Crec P q).par.a (k' + 1) : ℝ) ≤ 10 * ((F3g Crec P q).par.a (k' + 1 + 1) : ℝ) := by
    linarith
  have h3 : 17 * (F3g Crec P q).par.a (k' + 1) ≤ 10 * (F3g Crec P q).par.a (k' + 1 + 1) := by exact_mod_cast h2
  have h4 := I1HistAdm.ofReg_mono (F3g Crec P q).par (show k' + 1 ≤ k by omega)
  simp only [FPar.ofReg] at h4
  rw [aF_eqg, aF_eqg]
  omega

/-- `⌊A t^p⌋₊ ≥ 10^16 t` for `t ≥ 1`. -/
theorem sep_geg (t : ℕ) (ht : 1 ≤ t) : 10 ^ 16 * t ≤ (FPar.ofReg (F3g Crec P q).par).sep t := by
  show 10 ^ 16 * t ≤ ⌊(F3g Crec P q).par.A * (t : ℝ) ^ (F3g Crec P q).par.p⌋₊
  apply Nat.le_floor
  rw [F3_Ag]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t : ℝ) ≤ (t : ℝ) ^ (F3g Crec P q).par.p := Real.self_le_rpow_of_one_le ht' (F3g Crec P q).par.p_gt.le
  push_cast
  nlinarith

theorem aF_posg (k : ℕ) : 0 < aFg Crec P q k := (F3g Crec P q).par.a_pos (k + 1)

/-- **The pad of the unclipped box at `F3`**: `padK ≤ 42371 a_{k+1}`. -/
theorem pad_le_F3g (k : ℕ) : padK (F3g Crec P q) γ k ≤ 42371 * aFg Crec P q k := by
  let F := F3g Crec P q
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
  have hr' : ((padK F γ k : ℕ) : ℝ) ≤ ((42371 * aFg Crec P q k : ℕ) : ℝ) := by
    rw [aF_eqg]
    push_cast
    nlinarith
  exact_mod_cast hr'

/-! ## 2. The register facts on the run -/

/-- **`GeoHyp` for the actual local history** at `F3`, on the unit box, at every clock `t`. -/
theorem geoHyp_histFg (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) (t : ℕ) :
    GeoHyp (histF (F3g Crec P q) γ L ω j i) t (aFg Crec P q) (FPar.ofReg (F3g Crec P q).par).sep := by
  have hL := ladm_histF (QXFinal.legal_X P.densityBound hγ) hω L j (key (F3g Crec P q) γ ω L j i)
  refine ⟨exists_live _ t, fun P' b' hP hb' h1 h2 => ladm_live_disjoint hL hP hb' h1 h2,
    fun P' P'' hP hP' hne hk => ladm_live_sep hL hP hP' hne hk, hL.BS, ?_,
    I1HistAdm.ofReg_mono _, fun k k' h => aF_ratiog k k' h, aF_posg, ?_⟩
  · intro Q hQ
    have h := hL.glen Q hQ
    have e : (FPar.ofReg (F3g Crec P q).par).gl ((FPar.ofReg (F3g Crec P q).par).a Q.k) =
        ⌊(F3g Crec P q).par.G * ((aFg Crec P q Q.k : ℕ) : ℝ)⌋₊ := rfl
    rw [e, F3_Gg] at h
    have e2 : ⌊(216 : ℝ) * ((aFg Crec P q Q.k : ℕ) : ℝ)⌋₊ = 216 * aFg Crec P q Q.k := by
      rw [show (216 : ℝ) * ((aFg Crec P q Q.k : ℕ) : ℝ) = ((216 * aFg Crec P q Q.k : ℕ) : ℝ) by push_cast; ring]
      exact Nat.floor_natCast _
    rw [e2] at h
    exact h
  · intro k
    have h := sep_geg (Crec := Crec) (P := P) (q := q) (aFg Crec P q k) (aF_posg (Crec := Crec) k)
    have := aF_posg (Crec := Crec) (P := P) (q := q) k
    omega

/-! ## 3. `PivSafeE` -/

/-- **`PivSafeE` at the frozen geometry on F3** for every `K_A ≥ cQneed`: the live candidate of least clock
of a radial endpoint component is `safeK F γ 2`. -/
theorem pivSafeE_F3g (hγ : (F3g Crec P q).InRange γ) (cut : CutFam (F3g Crec P q) γ) (k : YConsts) (pr : ClsPar)
    (hKA : QPDRP9.cQneed (F3g Crec P q) ≤ pr.KA) (zs ps : ZsO (F3g Crec P q) γ) :
    PivSafeE (F3g Crec P q) γ cut (geo (F3g Crec P q) γ) k pr zs ps := by
  intro L ω j i t hf τ hτ hne x hx hn s hnf
  let H := histF (F3g Crec P q) γ L ω j i
  let c := recY (F3g Crec P q) γ k (clsW (F3g Crec P q) γ pr zs ps) L ω j i t τ
  let R := regW (F3g Crec P q) γ pr ω j i τ x.2 s
  have hcH : c.hist = H := hist_recC
  have hn' := hn
  change clsNW _ _ _ _ _ _ _ _ _ = none at hn'
  obtain ⟨-, -, -, hthin, hpst, -⟩ := clsNW_none_iff.mp hn'
  have hact : (act x.2).Nonempty := act_ne_of_not_thin (hthin x.2 (mem_rowsAt hx))
  have hKA0 : 0 ≤ pr.KA := le_trans (by rw [QUConst.cQneed_F3g]; norm_num) hKA
  have G := geoHyp_histFg hγ hf.1 L j i x.2.t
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
  show safeK (F3g Crec P q) γ 2 c x.2 b
  -- the component contains the `K_A a_b`-neighbourhood of `B_b`
  obtain ⟨-, y0, hy0, hy0R, hy0q⟩ := hbc
  have hcs : b ∈ csW (F3g Crec P q) γ ω j i τ := cand_mem_coresW hx (tagged_spec hx).2 hpst hb.1 hy0 hy0q
  have hpad := pad_le_F3g (Crec := Crec) (P := P) (q := q) (γ := γ) b.k
  have hR : ∀ z : ℤ, b.B.lo - (padK (F3g Crec P q) γ b.k + 1730 * aFg Crec P q b.k) ≤ z →
      z ≤ b.B.hi + (padK (F3g Crec P q) γ b.k + 1730 * aFg Crec P q b.k) → z ∈ R := by
    intro z h1 h2
    refine gd_sub_reg hcs hy0R (gd_of_inQ hKA0 hy0q) ?_
    have htg : (tgF (F3g Crec P q) γ b : ℝ) = (aFg Crec P q b.k : ℕ) := rfl
    have hc : QPDRP9.cQneed (F3g Crec P q) = 1784109 / 7 := QUConst.cQneed_F3g (Crec := Crec) P q
    have hpadR : ((padK (F3g Crec P q) γ b.k : ℕ) : ℝ) ≤ 42371 * ((aFg Crec P q b.k : ℕ) : ℝ) := by exact_mod_cast hpad
    have ha0 : (0 : ℝ) ≤ ((aFg Crec P q b.k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hK : (44101 : ℝ) ≤ pr.KA := by rw [hc] at hKA; linarith
    have hmul : (44101 : ℝ) * ((aFg Crec P q b.k : ℕ) : ℝ) ≤ pr.KA * ((aFg Crec P q b.k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hK ha0
    have h1' : ((b.B.lo : ℤ) : ℝ) - (((padK (F3g Crec P q) γ b.k : ℕ) : ℝ) + 1730 * ((aFg Crec P q b.k : ℕ) : ℝ)) ≤ z := by
      have := (Int.cast_le (R := ℝ)).mpr h1; push_cast at this ⊢; linarith
    have h2' : (z : ℝ) ≤ ((b.B.hi : ℤ) : ℝ) + (((padK (F3g Crec P q) γ b.k : ℕ) : ℝ) + 1730 * ((aFg Crec P q b.k : ℕ) : ℝ)) := by
      have := (Int.cast_le (R := ℝ)).mpr h2; push_cast at this ⊢; linarith
    refine ⟨?_, ?_⟩
    · rw [htg]; linarith
    · rw [htg]; linarith
  have hsepb : ((padK (F3g Crec P q) γ b.k : ℕ) : ℤ) + 1730 * aFg Crec P q b.k <
      (FPar.ofReg (F3g Crec P q).par).sep (aFg Crec P q b.k) := by
    have h := sep_geg (Crec := Crec) (P := P) (q := q) (aFg Crec P q b.k) (aF_posg b.k)
    have := aF_posg (Crec := Crec) (P := P) (q := q) b.k
    omega
  have G' : GeoHyp c.hist x.2.t (aFg Crec P q) (FPar.ofReg (F3g Crec P q).par).sep := hcH ▸ G
  have hb' : LiveAt c.hist x.2.t b := hcH ▸ hb
  have hmin' : ∀ P', LiveAt c.hist x.2.t P' → CandIn x.2 R P' → b.k ≤ P'.k := hcH ▸ hmin
  exact safeK_of_minLive (F3g Crec P q) γ G' rfl rfl hsepb hR hfree hb' hmin'

/-- **`PivSafeE` at the spine's geometry** `geoSp` and the spine's parameters `prPaper K_A p'`, for every
`K_A ≥ cQneed = 1784109/7`, every `p'` and every pair of oracles. -/
theorem pivSafeE_geoSpg (hγ : (F3g Crec P QUConst.qStar).InRange γ) {KA : ℝ}
    (hKA : QPDRP9.cQneed (F3g Crec P QUConst.qStar) ≤ KA) (p' : ℝ) (zs ps : ZsO (F3g Crec P QUConst.qStar) γ) :
    PivSafeE (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPSpine.geoSp (F3g Crec P QUConst.qStar) γ) (QPBXY.kTg Crec) (prPaper KA p') zs ps :=
  pivSafeE_F3g hγ _ _ (prPaper KA p') hKA zs ps


/-- **`BoxGdR` at `F3` on the unit box, for every `K_A ≥ cQneed (F3g Crec P q)`** (and any `p'`). -/
theorem boxGdRU_F3g {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {KA : ℝ}
    (hKA : QPDRP9.cQneed (F3g Crec P q) ≤ KA) (p' : ℝ) : BoxGdRU (F3g Crec P q) γ (prPaper KA p') := by
  intro L ω j i hω b hb x hx
  let F := F3g Crec P q
  obtain ⟨-, -, hBS, hmeet, hlen⟩ := QPBX.rec_facts (QXFinal.legal_X P.densityBound hγ) hω L j
    (key F γ ω L j i) b hb
  have hS0 : 0 ≤ b.S.hi := by
    have h1 := hmeet.2
    have h2 := QULeftMech.key_lo_ge F γ ω L j i
    simp only [QIv] at h1
    omega
  have hx' : x ∈ (boxOf 0 L b.S (padK F γ b.k)).sites := hx
  have hxI := bbox_int (L := L) hBS hS0 hx'
  -- the real bound `|S| + r ≤ K_A a_{k+1}`
  have ha1 : (1 : ℝ) ≤ (F.par.a (b.k + 1) : ℝ) := by exact_mod_cast F.par.a_pos (b.k + 1)
  have hg : (b.S.len : ℝ) ≤ F.par.G * F.par.a (b.k + 1) :=
    ((Nat.cast_le (α := ℝ)).mpr hlen).trans (QPBX.gG_le F.par b.k)
  have hreach := QPDRP9.reach_le_real F.bp (F.P γ) F.par (fun _ => rfl) b.k (H := QPDRP9.Hof F) le_rfl
  have hG0 : 0 ≤ F.par.G := (QPT1PriceCount.G_pos F.par).le
  have hH0 : 0 ≤ QPDRP9.Hof F := by
    unfold QPDRP9.Hof
    have := F.par.qm_gt
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  have hPa : (F.P γ).a (b.k + 1) = F.par.a (b.k + 1) := rfl
  have hr : ((padK F γ b.k : ℕ) : ℝ) ≤ ((F.bp.Kcmp : ℝ) + F.bp.Cinv + QPDRP9.Hof F + 3) *
      F.par.a (b.k + 1) := by
    unfold padK
    rw [hPa]
    push_cast
    nlinarith
  have hc : ((F.bp.Kcmp : ℝ) + F.bp.Cinv + QPDRP9.Hof F + 3) + F.par.G ≤ QPDRP9.cQneed F := by
    unfold QPDRP9.cQneed
    have : (0 : ℝ) ≤ F.bp.Kcmp := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ F.bp.Cinv := Nat.cast_nonneg _
    linarith
  have htot : ((b.S.len : ℝ) + (padK F γ b.k : ℕ)) ≤ KA * (tgF F γ b : ℝ) := by
    have e : (tgF F γ b : ℝ) = F.par.a (b.k + 1) := rfl
    rw [e]
    have h0 : (0 : ℝ) ≤ F.par.a (b.k + 1) := by linarith
    nlinarith
  have hxR : ((b.B.lo : ℤ) : ℝ) - ((b.S.len : ℝ) + (padK F γ b.k : ℕ)) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ ((b.B.hi : ℤ) : ℝ) + ((b.S.len : ℝ) + (padK F γ b.k : ℕ)) := by
    obtain ⟨h1, h2⟩ := hxI
    constructor
    · have := (Int.cast_le (R := ℝ)).mpr h1; push_cast at this; linarith
    · have := (Int.cast_le (R := ℝ)).mpr h2; push_cast at this; linarith
  exact ⟨by change (b.B.lo : ℝ) - KA * (tgF F γ b : ℝ) ≤ x; linarith [hxR.1],
    by change (x : ℝ) ≤ b.B.hi + KA * (tgF F γ b : ℝ); linarith [hxR.2]⟩


/-! ## The class package after M8, at a constant record -/

/-- **`QPPiv9b.ClsInputsR` at a constant record**: what is left of `ClsInputsEg` once the pivot fields are
discharged (`pivSafeE_F3g`, `boxGdRU_F3g`). -/
def ClsInputsRg (Crec : QRPC.ConstRec) (P : DisorderLaw) (γ : ℝ) (G : DRGeoP) : Prop :=
  ∃ KA p' : ℝ, QPDRP9.cQneed (F3g Crec P QUConst.qStar) ≤ KA ∧
    ActWinR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) ∧
    TagNodupR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) ∧
    ∃ zs ps : ZsO (F3g Crec P QUConst.qStar) γ,
      ClsBudgetsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
        (prPaper KA p') zs ps ∧
      HallSlotsW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
        (T3g Crec P QUConst.qStar) G (QPBXY.kTg Crec) (prPaper KA p') zs ps
        (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ)

/-- **`ClsInputsRg` gives `ClsInputsEg`** at every geometry of the spine family `geoI ι`
(generic `QPPiv9b.clsInputsE_of_R`). -/
theorem clsInputsEg_of_Rg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    (h : ClsInputsRg Crec P γ (geoI (F3g Crec P QUConst.qStar) γ ι)) :
    ClsInputsEg Crec P γ (geoI (F3g Crec P QUConst.qStar) γ ι) := by
  obtain ⟨KA, p', hK, ha, ht, zs, ps, hc, hh⟩ := h
  have hK0 : 0 ≤ KA := le_trans (by rw [QUConst.cQneed_F3g]; norm_num) hK
  exact ⟨KA, p', hK0, boxGdRU_F3g hγ hK p', ha, ht, zs, ps, hc,
    pivSafeE_F3g hγ _ _ (prPaper KA p') hK zs ps, hh⟩

end QRYC
