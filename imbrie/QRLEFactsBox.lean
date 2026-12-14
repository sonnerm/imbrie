import imbrie.QRLEFactsLeft
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.I1OpRun

/-! # QRLEFactsBox · `HLFBoxStmt` from the guard lengths and a margin of the family -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RP QPRun

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTCStop I1OpRun

/-- Radii of balls: monotone. -/
theorem ballS_mono {L : ℕ} (S : PP.Iv) {r r' : ℕ} (h : r ≤ r') : ballS L S r ⊆ ballS L S r' := by
  intro i hi
  have hS := S.le
  have hiL := i.isLt
  simp only [ballS, Finset.mem_filter, Finset.mem_univ, true_and, boxOf, absIv,
    Birth.Geometry.Ival.clip, Birth.Geometry.Ival.pad, Birth.Geometry.Ival.ofEnds,
    Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc] at hi ⊢
  omega

/-- Growth of a ball by a distance (the left quirk is excluded by `0 ≤ S.hi`). -/
theorem ballS_grow {L : ℕ} (S : PP.Iv) (hh : 0 ≤ S.hi) {r d : ℕ} {x y : Fin L}
    (hx : x ∈ ballS L S r) (hd1 : (y.val : ℤ) ≤ x.val + d) (hd2 : (x.val : ℤ) ≤ y.val + d) :
    y ∈ ballS L S (r + d) := by
  have hS := S.le
  have hiL := y.isLt
  have hxL := x.isLt
  simp only [ballS, Finset.mem_filter, Finset.mem_univ, true_and, boxOf, absIv,
    Birth.Geometry.Ival.clip, Birth.Geometry.Ival.pad, Birth.Geometry.Ival.ofEnds,
    Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc] at hx ⊢
  omega

/-- **BOXARITH.** The radii of the boxes: the next box `K (j+1)` plus twice the guard fits in every pass box
`Km m`, `m ≤ j` (per clock). -/
def BoxArith (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (b : PX.FH.BirthRec) (j m : ℕ), m ≤ j → j + 1 ≤ b.k →
    rK F γ b (j + 1) + 2 * QUGSep.gk F.par j ≤ rKm F γ b m

/-- `Margin` of the boxes. -/
theorem margin_KR {F : RuleFam} {γ : ℝ} {L : ℕ} (hba : BoxArith F γ) (b : PX.FH.BirthRec)
    (hh : 0 ≤ b.S.hi) (j : ℕ) (hj : j + 1 ≤ b.k) :
    QUGSep.Margin (KR F γ L b (j + 1)) (KmR F γ L b j) (QUGSep.gk F.par j) := by
  intro x hx y hy1 hy2
  simp only [KR, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨-, hx1, hx2⟩ := hx
  have hxb := hx1 (j + 1) le_rfl
  have hyb : y ∈ ballS L b.S (rK F γ b (j + 1) + 2 * QUGSep.gk F.par j) :=
    ballS_grow b.S hh hxb (by omega) (by omega)
  simp only [KmR, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by omega, fun m hm => ?_, fun m hm => ?_⟩
  · refine ballS_mono b.S ?_ hyb
    have := hba b j m hm hj
    have h2 : rKm F γ b m ≤ rK F γ b m := by unfold rKm; omega
    omega
  · exact ballS_mono b.S (hba b j m hm hj) hyb

/-- **BOX from the guard lengths and `BoxArith`**. -/
theorem box_of_len {F : RuleFam} {γ : ℝ} {L : ℕ} (hba : BoxArith F γ) (H : I1Hist.Hist)
    (b : PX.FH.BirthRec) (hh : 0 ≤ b.S.hi)
    (hlen : ∀ j ≤ b.k, ∀ q ∈ birthsAt H j, q.2.2.len ≤ QUGSep.gk F.par j) :
    ∀ j ≤ b.k, ∃ W, QPRLV2.BoxOK (birthsAt H j) (KR F γ L b (j + 1)) W (KmR F γ L b j) := by
  intro j hj
  by_cases hjk : j + 1 ≤ b.k
  · exact ⟨_, QUGSep.boxOK_of_margin (hlen j hj) (margin_KR hba b hh j hjk)⟩
  · have hE : KR F γ L b (j + 1) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      simp only [KR, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
    refine ⟨∅, ?_, ?_, ?_, ?_⟩
    · rw [hE]
    · exact Finset.empty_subset _
    · intro c _ hc
      rw [hE] at hc
      obtain ⟨p, hp⟩ := hc
      simp at hp
    · intro c _ hc
      obtain ⟨p, hp⟩ := hc
      simp at hp


/-- **GUARDLEN for all births** (the frozen `HLFGuardLenStmt` only asks it for births whose block meets `Λ`;
`NearK` is about the guard, so BOX needs it without that restriction). -/
def HLFGuardLenAllStmt (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
    (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  HLFCtx T F γ G C dstar L e n c fun b => ∀ j ≤ b.k, ∀ q ∈ birthsAt c.hist j, q.2.2.len ≤ QUGSep.gk F.par j

/-- **BOX per class.** -/
theorem hlfBox_of {T : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ}
    {e : CD.Key} {n : ℕ} {c : T2Class} (hba : BoxArith F γ)
    (hlen : HLFGuardLenAllStmt T F γ G C dstar L e n c) (hleft : HLFGuardLeftStmt T F γ G C dstar L e n c) :
    HLFBoxStmt T F γ G C dstar L e n c := by
  intro P hP v bv hcore b hb hlt hsub
  exact box_of_len hba c.hist b (hleft P hP v bv hcore b hb hlt hsub) (hlen P hP v bv hcore b hb hlt hsub)

/-- **GUARDLEN for all births at every record class**, from admissibility of the actual history. -/
theorem allRec_hlfGuardLenAll (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam}
    {γ : ℝ} (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) :
    AllRec F γ cut fun L e n c => HLFGuardLenAllStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep P _ v bv _ b hb _ _ j' hj' q hq
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  rw [eH] at hq
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hq
  subst hβk
  have hm := List.mem_of_mem_filter hβ
  exact (hA.recs β hm).glen

/-- **BOX at every record class.** Hypotheses: `LegalRunHyp` and `BoxArith F γ` (the family margin). -/
theorem allRec_hlfBox (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) (hba : BoxArith F γ) :
    AllRec F γ cut fun L e n c => HLFBoxStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep
  exact hlfBox_of hba (allRec_hlfGuardLenAll T G C dstar cut hL L ω j i t hcap pv τ hτ hne keep)
    (allRec_hlfGuardLeft T G C dstar cut L ω j i t hcap pv τ hτ hne keep)

end QRLE
