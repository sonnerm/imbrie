import imbrie.QRLEFactsLeft
import imbrie.QRLEFactsPad
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPConstExGeom
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRM11L

/-! # QRLEFactsNear · `HLFNearStmt` at every record class

`NearOK` of the run state `rS … j` at the pass box `KmR b j ⊆ KR b j`:
* the K-free part (`SelFin`, `Book`, `Σ_q ⊆ B_q`) through the roster identity of the completed run along
  `Hist.restrict Q H` and the formal run (`QULe.sameRoster_run`, LR's `MInv` along the restriction), graded
  finiteness along `wRunC` (`QULj.gf_wRunC`);
* `PosClos` from the diameter `617 a_{j+1}` of every atom (`QULt.allDiam_complC`) and the box arithmetic
  (`rKm_pass`, `rKm_below`: margins `≥ 6072 a_{j+1}` and `≥ 6285 a_{j+1}`-type, audit `tail_zone.md` §3). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTCStop QRM11L

/-! ## 1. Balls -/

section Ball
variable {L : ℕ}

theorem mem_ballS_iff (S : PP.Iv) (hS0 : 0 ≤ S.hi) (r : ℕ) (i : Fin L) :
    i ∈ ballS L S r ↔ S.lo - (r : ℤ) ≤ (i : ℕ) ∧ ((i : ℕ) : ℤ) ≤ S.hi + r := by
  have hS := S.le
  have hiL := i.isLt
  simp only [ballS, Finset.mem_filter, Finset.mem_univ, true_and, boxOf, absIv,
    Birth.Geometry.Ival.clip, Birth.Geometry.Ival.pad, Birth.Geometry.Ival.ofEnds,
    Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]
  simp only [max_def, min_def]
  split_ifs <;> omega

/-- One step of reach: a site within `D` of a site of the `r`-ball is in the `(r + D)`-ball. -/
theorem ball_reach (S : PP.Iv) (hS0 : 0 ≤ S.hi) (r D : ℕ) (x y : Fin L) (hx : x ∈ ballS L S r)
    (h1 : y.val ≤ x.val + D) (h2 : x.val ≤ y.val + D) : y ∈ ballS L S (r + D) := by
  rw [mem_ballS_iff S hS0] at hx ⊢
  push_cast
  omega

theorem rKm_le_rK {F : RuleFam} {γ : ℝ} (b : PX.FH.BirthRec) (j : ℕ) : rKm F γ b j ≤ rK F γ b j :=
  Nat.sub_le _ _

theorem ballS_mono_near (S : PP.Iv) (hS0 : 0 ≤ S.hi) {r r' : ℕ} (h : r ≤ r') {i : Fin L} (hi : i ∈ ballS L S r) :
    i ∈ ballS L S r' := by
  rw [mem_ballS_iff S hS0] at hi ⊢
  omega

/-- **The reach of the pass box in `KR`** from two radius inequalities. -/
theorem reach_KmR_KR {F : RuleFam} {γ : ℝ} (b : PX.FH.BirthRec) (hS0 : 0 ≤ b.S.hi) {j D : ℕ}
    (hj : j ≤ b.k)
    (h1 : rKm F γ b j + D ≤ rK F γ b j) (h2 : ∀ m < j, rKm F γ b j + D ≤ rKm F γ b m) :
    ∀ x ∈ KmR F γ L b j, ∀ y : Fin L, y.val ≤ x.val + D → x.val ≤ y.val + D → y ∈ KR F γ L b j := by
  intro x hx y hy1 hy2
  simp only [KmR, KR, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  have hxj := hx.2.2 j le_rfl
  have hyj := ball_reach b.S hS0 _ D x y hxj hy1 hy2
  refine ⟨hx.1, fun m hm => ?_, fun m hm => ?_⟩
  · rcases Nat.lt_or_ge m j with h | h
    · exact ballS_mono_near b.S hS0 (by have := h2 m h; have := rKm_le_rK (F := F) (γ := γ) b m; omega) hyj
    · have : m = j := le_antisymm hm h
      subst this
      exact ballS_mono_near b.S hS0 h1 hyj
  · exact ballS_mono_near b.S hS0 (h2 m hm) hyj

end Ball

/-! ## 2. The radius arithmetic at the `aT` schedule -/

section Arith
open QPConstEx

variable {F : RuleFam} {γ : ℝ}

/-- The hypotheses of `padArith_of_aT`. -/
structure AtHyp (F : RuleFam) (γ : ℝ) : Prop where
  ha : (F.P γ).a = aT
  hK : F.bp.Kcmp = 12145
  hC : F.bp.Cinv = 210
  hk0 : F.bp.k0 = 1
  hg : ∀ k, QUGSep.gk F.par k = 216 * aT (k + 1)

theorem padB_succ (h : AtHyp F γ) (m : ℕ) :
    padB F γ (m + 2) = padB F γ (m + 1) + 12355 * aT (m + 2) + 3 * aT (m + 1) := by
  have hr2 : reach F.bp (F.P γ) (m + 1 + 1) = reach F.bp (F.P γ) (m + 1) + (210 + 12145 + 3) * aT (m + 1) := by
    unfold reach
    rw [h.ha, h.hk0, h.hC, h.hK, Finset.sum_Ico_succ_top (by omega)]
  unfold padB
  rw [h.ha, h.hK, h.hC, hr2]
  omega

theorem padB_one (h : AtHyp F γ) : padB F γ 1 = 12355 * aT 1 + 3 := by
  have hr : reach F.bp (F.P γ) 1 = 0 := by
    unfold reach
    rw [h.hk0]
    simp
  unfold padB
  rw [h.ha, h.hK, h.hC, hr]
  omega

theorem padB_mono (h : AtHyp F γ) {m m' : ℕ} (hm : m ≤ m') : padB F γ (m + 1) ≤ padB F γ (m' + 1) := by
  induction m', hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have := padB_succ h n
    rw [show n + 1 + 1 = n + 2 from rfl]
    omega

theorem rK_zero (b : PX.FH.BirthRec) : rK F γ b 0 = padB F γ (b.k + 1) := rfl

theorem rK_succ (b : PX.FH.BirthRec) (j : ℕ) :
    rK F γ b (j + 1) = padB F γ (b.k + 1) - padB F γ (j + 1) - QUGSep.gk F.par j := rfl

theorem rKm_def (b : PX.FH.BirthRec) (j : ℕ) :
    rKm F γ b j = rK F γ b j - F.bp.Kcmp * (F.P γ).a (j + 1) / 2 := rfl

theorem aT_succ_le (n : ℕ) : aT (n + 2) ≤ 9 * aT (n + 1) / 5 := by
  rw [aT_succ_succ]

theorem aT_mono' {m n : ℕ} (h : m ≤ n) : aT m ≤ aT n := aT_mono_pad h

/-- **Pass margin**: `rKm j + 617 a_{j+1} ≤ rK j` for every clock `j ≤ b.k`. -/
theorem rKm_pass (h : AtHyp F γ) (b : PX.FH.BirthRec) {j : ℕ} (hj : j ≤ b.k) :
    rKm F γ b j + 617 * aT (j + 1) ≤ rK F γ b j := by
  rw [rKm_def, h.hK, h.ha]
  rcases j with _ | j
  · rw [rK_zero]
    have e0 : aT (0 + 1) = 40 := aT_one
    have h1 : padB F γ (0 + 1) ≤ padB F γ (b.k + 1) := padB_mono h (Nat.zero_le _)
    have h2 : padB F γ (0 + 1) = 12355 * aT (0 + 1) + 3 := padB_one h
    omega
  · rw [rK_succ, h.hg]
    have hp : padB F γ (j + 1 + 1) ≤ padB F γ (b.k + 1) := padB_mono h (show j + 1 ≤ b.k from hj)
    have hs : padB F γ (j + 1 + 1) = padB F γ (j + 1) + 12355 * aT (j + 1 + 1) + 3 * aT (j + 1) :=
      padB_succ h j
    have hm : aT (j + 1) ≤ aT (j + 1 + 1) := aT_mono' (by omega)
    have hd : aT (j + 1 + 1) ≤ 9 * aT (j + 1) / 5 := aT_succ_le j
    have ha1 : 40 ≤ aT (j + 1) := aT_ge j
    omega

/-- **Below**: `rKm j + 617 a_{j+1} ≤ rKm m` for `m < j ≤ b.k`. -/
theorem rKm_below (h : AtHyp F γ) (b : PX.FH.BirthRec) {j m : ℕ} (hmj : m < j) (hj : j ≤ b.k) :
    rKm F γ b j + 617 * aT (j + 1) ≤ rKm F γ b m := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [rKm_def, rKm_def, h.hK, h.ha]
  have hp : padB F γ (j + 1 + 1) ≤ padB F γ (b.k + 1) := padB_mono h (show j + 1 ≤ b.k from hj)
  have hs : padB F γ (j + 1 + 1) = padB F γ (j + 1) + 12355 * aT (j + 1 + 1) + 3 * aT (j + 1) :=
    padB_succ h j
  have hm : aT (j + 1) ≤ aT (j + 1 + 1) := aT_mono' (by omega)
  have hd : aT (j + 1 + 1) ≤ 9 * aT (j + 1) / 5 := aT_succ_le j
  have ha1 : 40 ≤ aT (j + 1) := aT_ge j
  rcases m with _ | m
  · rw [rK_zero, rK_succ, h.hg]
    have e0 : aT (0 + 1) = 40 := aT_one
    have h1 : padB F γ (0 + 1) ≤ padB F γ (j + 1) := padB_mono h (Nat.zero_le _)
    have h2 : padB F γ (0 + 1) = 12355 * aT (0 + 1) + 3 := padB_one h
    omega
  · rw [rK_succ, rK_succ, h.hg, h.hg]
    obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 + 1 := ⟨j - 1, by omega⟩
    have hpm : padB F γ (m + 1) ≤ padB F γ (j0 + 1) := padB_mono h (show m ≤ j0 from by omega)
    have hs0 : padB F γ (j0 + 1 + 1) = padB F γ (j0 + 1) + 12355 * aT (j0 + 1 + 1) + 3 * aT (j0 + 1) :=
      padB_succ h j0
    have ham : aT (m + 1) ≤ aT (j0 + 1 + 1) := aT_mono' (by omega)
    have ham2 : aT (m + 1 + 1) ≤ aT (j0 + 1 + 1) := aT_mono' (by omega)
    have hp2 : padB F γ (j0 + 1 + 1 + 1) ≤ padB F γ (b.k + 1) :=
      padB_mono h (show j0 + 1 + 1 ≤ b.k from hj)
    have hs1 : padB F γ (j0 + 1 + 1 + 1) = padB F γ (j0 + 1 + 1) + 12355 * aT (j0 + 1 + 1 + 1) + 3 * aT (j0 + 1 + 1) :=
      padB_succ h (j0 + 1)
    omega

end Arith

/-! ## 3. The state facts along the completed run of a restriction -/

section Core
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist}

/-- **`NearOK` of the completed run along a restriction**, from the diameter `D` of every atom and the
reach of `Km` in `K`: the roster identity with the formal run carries `Book`, `Σ_q ⊆ B_q`; graded finiteness
is `QULj.gf_wRunC`. -/
theorem nearOK_runT (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H) (Q : PP.Iv) {L : ℕ} (ω' : Disorder)
    (μ' : ℤ → Bool) (k : ℕ) {Km K : Finset (Fin L)} {D : ℕ}
    (hd : QLPass.AllDiam D (runT F T.fp γ L ω' μ' (PX.FH.Hist.restrict Q H) k).Y)
    (hreach : ∀ x ∈ Km, ∀ y : Fin L, y.val ≤ x.val + D → x.val ≤ y.val + D → y ∈ K) :
    I1RPPass.NearOK (WT F T.fp γ ω').P Km K (runT F T.fp γ L ω' μ' (PX.FH.Hist.restrict Q H) k).Y := by
  have hP := PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid
  have h0 := QULh.minv_start hL ω' μ' ω' 0 (F.plus L)
  obtain ⟨e⟩ := (QULe.sameRoster_run (par := T.fp) (W := WT F T.fp γ ω') (D := F.D L)
    (ω := ω') (o := 0) (Y0 := FC.fstartY (F.Pr γ ω') (F.n γ) μ' ω' 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := PX.FH.Hist.restrict Q H) rfl (QULt.restrict_sorted hA Q) hP
    h0.pendGF k).1
  have hM := (QULt.minv_runC hL hA Q ω' μ' L k).1.nearInv
  have hgf := QULj.gf_wRunC (par := T.fp) (W := WT F T.fp γ ω') (D := F.D L) (ω := ω') (o := 0)
    (Y0 := FC.fstartY (F.Pr γ ω') (F.n γ) μ' ω' 0 L (F.plus L)) (F0 := I1Geom.reg0)
    (H := PX.FH.Hist.restrict Q H) rfl (QULt.restrict_sorted hA Q) hP h0.pendGF h0.gf k
  exact ⟨I1RPRun.selFin_of_gf hgf, QULp.book_of_rIso e hM.book,
    I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hd) hreach, QULp.bb_of_rIso e hM.bb⟩

end Core

/-! ## 4. NEAR at every record class -/

section Main
open QPConstEx

/-- **NEAR at every record class (generic core).** Hypotheses: `LegalRunHyp` (`T.fp.ϑ = T.ϑ` is NOT needed,
`WT` is used throughout); the schedule hypotheses `AtHyp` of the box arithmetic, and the diameter bound
`617 a_{k+1}` of every atom of the completed run along every restriction of an admissible history
(`hdiam`, QULt's `allDiam_complC` at `F3`). -/
theorem allRec_hlfNear_of (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) (hat : AtHyp F γ)
    (hdiam : ∀ {L : ℕ} {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist},
      PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H → ∀ (Q : PP.Iv) (ω' : Disorder)
        (μ' : ℤ → Bool) (k : ℕ),
        QLPass.AllDiam (617 * aT (k + 1)) (runT F T.fp γ L ω' μ' (PX.FH.Hist.restrict Q H) k).Y) :
    AllRec F γ cut fun L e n c => HLFNearStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep P hP v bv hcv b hb hlt hsub ω' k hkb
  have hg := allRec_hlfGuardLeft T G C dstar cut L ω j i t hcap pv τ hτ hne keep P hP v bv hcv b hb hlt hsub
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have e1 : rS T F γ L (key F γ ω L j i) (recC F γ L ω j i pv keep τ) ω' k =
      runT F T.fp γ L ω' (maskFn (Qu (key F γ ω L j i)) (recC F γ L ω j i pv keep τ))
        (PX.FH.Hist.restrict (QIv (key F γ ω L j i))
          (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j)) k := by
    rw [rS, run_mSide]
    unfold runD
    rw [eH]
    rfl
  rw [e1]
  exact nearOK_runT (T := T) hL hA (QIv (key F γ ω L j i)) ω' _ k (hdiam hA _ ω' _ k)
    (reach_KmR_KR b hg hkb (rKm_pass hat b hkb) (fun m hm => rKm_below hat b hm hkb))

theorem atHyp_F3g {Crec : QRPC.ConstRec} (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) :
    AtHyp (QXFinal3.F3g Crec P q) γ :=
  ⟨rfl, rfl, rfl, rfl, fun k => QULd.gk_parT k⟩

/-- **NEAR at every record class of `F3g`**: only `LegalRunHyp`. -/
theorem allRec_hlfNear_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts)
    (dstar : ℝ) (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (cut : CutFam (QXFinal3.F3g Crec P q) γ)
    {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp ((QXFinal3.F3g Crec P q).P γ) (QXFinal3.F3g Crec P q).par
      ((QXFinal3.F3g Crec P q).n γ) C' θ0 β' Kc) :
    AllRec (QXFinal3.F3g Crec P q) γ cut
      fun L e n c => HLFNearStmt T (QXFinal3.F3g Crec P q) γ G C dstar L e n c :=
  allRec_hlfNear_of T G C dstar cut hL (atHyp_F3g P q γ)
    (fun hA Q ω' μ' k => QULt.allDiam_complCg P q T.fp hL hA Q ω' μ' k)

end Main

end QRLE
