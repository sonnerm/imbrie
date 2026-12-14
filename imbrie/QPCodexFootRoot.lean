import imbrie.QPClsWin
import imbrie.QPBXTCRows
import imbrie.QPBXBitsGeo
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCertYC

/-! # M7. Windows of tagged rows inside the root shell -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover
  QPBXT QPBXTC QPBXTCStop QPBXTCCertYC QPBXTCRows

namespace QPCodex

variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- An inner tag is older than the root. Every window of that tag lies in
each root window, since every root window contains the principal booking. -/
theorem tag_eq_root_or_windows_inside (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (hω : AJGood.UnitBox ω) {cut : CutFam F γ} {L j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t)
    {x : SInfo L × KRow} (hx : x ∈ tagF (F := F) (γ := γ) ω τ) :
    let root := sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t
    x.1 = root ∨ (x.1.clock < j ∧ ∀ I ∈ x.1.wins, ∀ J ∈ root.wins,
      J.lo ≤ I.lo ∧ I.hi ≤ J.hi) := by
  let root := sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t
  let inside (σ : SInfo L) := σ = root ∨ (σ.clock < j ∧ ∀ I ∈ σ.wins, ∀ J ∈ root.wins,
      J.lo ≤ I.lo ∧ I.hi ≤ J.hi)
  have he : CWin inside (texShellAtC F γ ω L j i t) := by
    refine ⟨Or.inl rfl, ?_, fun _ => trivial⟩
    refine CWin.mono (SO := SOB j (QUBxTree.sitesN (St F γ ω L j)
      ((St F γ ω L j).ord.entry i).book)) ?_ _ ((cgood_texCAt h hω L j).ord i)
    intro σ hs
    refine Or.inr ⟨hs.1, ?_⟩
    intro I hI J hJ
    obtain ⟨lr, _, rfl⟩ := List.mem_map.mp hJ
    apply (sor_of_sob (ctx := _) (fun y hy => ?_) hs).2 I hI
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact QPKeys.ivOf_mem ((QPBXBitsGeo.winS_mono (Nat.zero_le lr.1) (Nat.zero_le lr.2))
      (QPBXBitsGeo.phys_sub_winS00 _ _ hz))
  have hall := labelingsC_all _ inside _ he τ hτ
  obtain ⟨p, hp, htag⟩ := mem_tagged hx
  exact htag ▸ (shellRows_toL _ _ inside τ hall p hp).1

/-- The window-containment field used by the M7 class budgets, for any cut of a legal run. -/
theorem footRoot_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (cut : CutFam F γ) : QPClsWin.FootRootR F γ cut := by
  intro L ω j i t hf τ hτ _ x hx I hI
  let root := sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t
  rcases tag_eq_root_or_windows_inside h hf.1 hτ hx with he | ⟨_, hin⟩
  · exact ⟨I, he ▸ hI, le_rfl, le_rfl⟩
  · have hm : (QLWin.dl t, QLWin.dr t) ∈ depths t := by
      cases t <;> simp [depths, QLWin.dl, QLWin.dr]
    have hJ : QPBXT.ivOf root.S ∈ root.wins := List.mem_map.mpr ⟨_, hm, rfl⟩
    exact ⟨_, hJ, hin I hI _ hJ⟩

/-- M7 window containment throughout the F3 range, including the cut used by the spine. -/
theorem footRoot_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (cut : CutFam (QXFinal3.F3 P q) γ) :
    QPClsWin.FootRootR (QXFinal3.F3 P q) γ cut :=
  footRoot_of_legal (QXFinal.legal_X P.densityBound hγ) cut

end QPCodex
