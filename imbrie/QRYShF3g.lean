import imbrie.QRYShM
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.PPDefs
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPGeoFzDef
import imbrie.QPPiv9aRep
import imbrie.QPPiv9bSafe
import imbrie.QRYCPiv

/-! # QRYShF3g · `PivSafeE` at `safeK⁺` on F3g (M12 case B)

Log: `QR_M12_PIVK_log.md`. New file; no existing file edited.

`geoP F γ c⁺ := ⟨distK, 1, safeKP F γ c⁺, inertK F γ 12⟩` is `QPGeoFz.geo` with `safeK F γ 2` replaced by
`safeK⁺` at the constant `c⁺`. `pivSafeEP_F3g` is `QRYC.pivSafeE_F3g` for it, for every `c⁺ ≤ 318`: the same
least-clock live witness, with the margin of `QRYShM.safeKP_of_minLive` (pad room from `padRoom_F3g`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPBXTCStop QXFinal3

namespace QRYShF3g

open PP PX.FH QPBXTCCert QPBXTCCertP
  QUY2Erase QPBXTCCls QPClsWin QPGeoFz QPPiv9a QPPiv9b
  QRYC QRYShM

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : Par} {γ : ℝ}

/-- The frozen geometry with `safeK⁺` (constant `c⁺`) in place of `safeK F γ 2`. -/
def geoP (F : RuleFam) (γ : ℝ) (cplus : ℝ) : DRGeoP := ⟨distK, 1, safeKP F γ cplus, inertK F γ 12⟩

/-- **`PivSafeE` at `safeK⁺` on F3g**, for every `c⁺ ≤ 318` and `K_A ≥ cQneed`. -/
theorem pivSafeEP_F3g (cplus : ℝ) (hc : cplus ≤ 318) (hγ : (F3g Crec P q).InRange γ) (cut : CutFam (F3g Crec P q) γ) (k : YConsts) (pr : ClsPar)
    (hKA : QPDRP9.cQneed (F3g Crec P q) ≤ pr.KA) (zs ps : ZsO (F3g Crec P q) γ) :
    PivSafeE (F3g Crec P q) γ cut (geoP (F3g Crec P q) γ cplus) k pr zs ps := by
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
  show safeKP (F3g Crec P q) γ cplus c x.2 b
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
  have hroom : ∀ b' ∈ c.hist, b'.k < b.k → padK (F3g Crec P q) γ b'.k + 216 * aFg Crec P q b'.k +
      318 * aFg Crec P q b.k ≤ padK (F3g Crec P q) γ b.k :=
    fun b' _ hk => padRoom_F3g (Crec := Crec) (P := P) (q := q) (γ := γ) hk
  exact safeKP_mono (F3g Crec P q) γ hc
    (safeKP_of_minLive (F3g Crec P q) γ G' rfl rfl hsepb hR hfree hb' hmin' hroom)

end QRYShF3g
