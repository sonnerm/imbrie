import imbrie.QRM7LL
import imbrie.QRM7W9G

/-!
# Projecting the actual booking of a shell

The principal cells and all shell cells are the images, in the later
partition, of the corresponding bookings at formation. Every principal
cell lies in the projected footprint. The larger shell booking can include
connector cells beyond the largest row window.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW

namespace QAAlignment

variable {L : ℕ}

theorem cell_image {X : State L} {I S : Finset ℕ} (h : QPBXTCCover.Cv X.part I S) :
    S.image (QUY1Tree.rootCell X) = I.image (QUY1Tree.rootCell X) := by
  refine Finset.Subset.antisymm (Finset.image_mono _ h.1) ?_
  intro c hc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨z, hz, hz'⟩ := h.2 x hx
  exact Finset.mem_image.mpr ⟨z, hz, (QRL6V2C.rootCell_SC hz').symm⟩

theorem principal_cover {Y : GState L} (P : Params) (T : QUBxTree.Trees Y)
    (hc : QUTreeCover.CGood T) (hn : QPBXTCCover.NGood T) (a : Weak.AccIx P Y.st) :
    QPBXTCCover.Cv Y.st.part (QUBxTree.sitesN Y.st (Y.st.ord.entry a.1.1).book)
      (QUTreeCover.lsites (QUBxTree.genOf P T a).pr) := by
  apply QPBXTCCover.cv_sitesN
  · simp only [QUBxTree.genOf, QUBxTree.prinT]
    split_ifs
    · exact Finset.Subset.refl _
    · exact (hn.ord a.1.1).1
  · simp only [QUBxTree.genOf, QUBxTree.prinT]
    split_ifs
    · exact fun _ h => QUTreeCover.hit_sitesN Y.st _ h
    · exact hc.ord a.1.1

theorem shell_cover {Y : GState L} (P : Params) (T : QUBxTree.Trees Y)
    (hc : QUTreeCover.CGood T) (hn : QPBXTCCover.NGood T) (a : Weak.AccIx P Y.st) :
    QPBXTCCover.Cv Y.st.part (QUBxTree.sitesN Y.st (Weak.tBook Y.st a.1.1 a.1.2))
      (QUTreeCover.lsites (QUBxTree.genOf P T a).pr ∪ QUTreeCover.lsites (QUBxTree.genOf P T a).cs) := by
  have hl := QPBXTCCover.gen_ng P T hn a (Finset.Subset.refl _)
  exact QPBXTCCover.cv_sitesN (Finset.union_subset hl.1 hl.2.1) (QUTreeCover.gen_hit P T hc a)

section Actual
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx} {q : List ℕ} {σ : QPBXT.SInfo L}
  (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hω : AJGood.UnitBox ω)
  (hs : QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ)
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)

include h hω hs

/-- No exclusion of repeated cells is needed for this projection. -/
theorem principal_hull {c : ℕ} (hc : c ∈ QRM7.zcells F γ L ω j i (q ++ [0])) :
    QRL6.ProjHull ρ₀ (QRM7.repF F γ L ω j i) σ (QRM7.projC (QRM7.repF F γ L ω j i) c) := by
  obtain ⟨l, hl, hlc⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hlc
  have hp : QPBXTCCls.FootN σ (y : ℤ) := QRM7.ll_leafIv_foot h hω hs l hl y hy
  exact ⟨y, y, hp, hp, le_rfl, le_rfl⟩

end Actual
end QAAlignment
