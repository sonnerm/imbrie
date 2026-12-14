import imbrie.QRM7W6P
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6

/-! # QRM7W10L · M7 W10 leaf `ProjLenR` (projected footprint length, proportional to the grade)

Log: `QR_M7_CORESR_log.md`. New file; no existing file edited.

`ProjLenR C`: a non-root, non-`Z` node of grade `> 144` of a surviving term has two footprint sites whose
projections differ by at least `⌈grade / C⌉`. It is the proportional strengthening of W6's `ProjWideR`
(which asks only `2 s + 1 = 7`). Needed by W10 (`QR_M7_W10_log.md` §4): the class tests are physical, the
W4 point ply is per projected point.

**Proved at `C = 4`** (`projLenR_F3g`), along `QRM7W6P.projWideR_F3g`: a non-stop principal is not dense, so
`plen > Σ_{below} leafMass = msub (q ++ [0]) ≥ grade / 4` (`w6p_mass`), and the `plen` non-repeated cells
are cells of window sites, at projected spread `≥ plen − 1 ≥ msub ≥ ⌈grade/4⌉` (`wide_of_cells`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRM7

open PX.FH CLEx QPBXTCCertYC QPBXTCCls QPClsWin QRL6

section Stmt
variable (F : RuleFam) (γ : ℝ)

/-- **`ProjLenR C`** (frozen 2026-12-09, W10 leaf): every non-root, non-`Z` tagged node of grade `> 144` of
a surviving term has two footprint sites at projected distance `≥ ⌈grade / C⌉`. -/
def ProjLenR (cut : CutFam F γ) (Z : ZsO F γ) (C : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ Z L ω j i t τ x.1 → 144 < x.1.grade →
          ∃ z₁ z₂ : ℤ, FootN x.1 z₁ ∧ FootN x.1 z₂ ∧
            piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) z₁ + (x.1.grade + C - 1) / C ≤
              piS (QUY1Tree.rootCell (St F γ ω L j)) (repF F γ L ω j i) z₂

end Stmt

section Main
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

/-- **`ProjLenR` at `C = 4`, proved at F3g** (no leaf). -/
theorem projLenR_F3g {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) :
    ProjLenR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ Crec P γ) 4 := by
  intro L ω j i t hf τ hτ hne x hx hr hnz hg
  have hleg := QXFinal.legal_X P.densityBound hγ
  have hmap : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd =
      tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := QRL6F.pfTagP_map_snd _ _ τ []
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (hmap ▸ hx)
  obtain ⟨q, -, hsh⟩ := QRL6G.tagPF_shO hτ he hr
  have hns : ¬ QPBXY.StopAt (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i (q ++ [0]) :=
    fun hs => hnz ⟨q, hsh, hs⟩
  have hnd : ¬ QUY1Frontier.Dense (QUY1Tree.lpos (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i))
      (QUY1Tree.leafCells (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i)
        (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j)))
      (fun l => ((F3g Crec P QUConst.qStar).P γ).s *
        QUY1Tree.leafMass (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) l) (2 / 3)
      (QUY1Tree.below (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0])) :=
    fun hd => hns (Or.inr (Or.inr hd))
  set T := QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i with hT
  set G := QUY1Tree.below T (q ++ [0]) with hG
  set ρ := QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j) with hρ
  have hs3 := s_F3g (Crec := Crec) P γ
  have hplen : ∑ l ∈ G, QUY1Tree.leafMass T l < QUY1Frontier.plen (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) G := by
    unfold QUY1Frontier.Dense at hnd
    rw [not_le] at hnd
    simp only [hs3] at hnd
    rw [← Finset.mul_sum] at hnd
    push_cast at hnd
    by_contra hcon
    rw [not_lt] at hcon
    have : (QUY1Frontier.plen (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) G : ℝ) ≤
        ∑ l ∈ G, (QUY1Tree.leafMass T l : ℝ) := by exact_mod_cast hcon
    linarith
  have hGne : G.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE] at hplen
    simp [QUY1Frontier.plen] at hplen
  obtain ⟨hv, hgr⟩ := w6p_mass (Crec := Crec) P hγ hf hτ hx hr hsh hGne
  obtain ⟨y0, hy0⟩ := hv
  have hmsum : QUY1Tree.msub T (q ++ [0]) = ∑ l ∈ G, QUY1Tree.leafMass T l := QUY1Tree.msub_eq_sum hy0
  set S := G.biUnion (QUY1Tree.leafCells T ρ) \ QUY1Frontier.rep (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) with hS
  have hcard : S.card = QUY1Frontier.plen (QUY1Tree.lpos T) (QUY1Tree.leafCells T ρ) G := rfl
  refine wide_of_cells (σ := e.2.1) ρ (repF (F3g Crec P QUConst.qStar) γ L ω j i) S
    (fun n hn => (Finset.mem_sdiff.1 hn).2) (fun n hn => ?_) ((e.2.1.grade + 4 - 1) / 4) ?_
  · obtain ⟨hn1, -⟩ := Finset.mem_sdiff.1 hn
    obtain ⟨l, hl, hl'⟩ := Finset.mem_biUnion.1 hn1
    simp only [QUY1Tree.leafCells, Finset.mem_image] at hl'
    obtain ⟨y, hy, rfl⟩ := hl'
    exact ⟨y, rfl, QRM7.ll_leafIv_foot hleg hf.1 hsh l hl y hy⟩
  · have hgr' : e.2.1.grade ≤ 4 * QUY1Tree.msub T (q ++ [0]) := hgr
    rw [hcard]
    omega

end Main

end QRM7
