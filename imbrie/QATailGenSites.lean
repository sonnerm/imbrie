import imbrie.QATailGenerator
import imbrie.QCurrentTailSupport
import imbrie.QAAlignment

/-! # Cell intervals, support and principal floors of a sibling generator -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX QRM7.QCurrentTail

namespace QATail.Seed
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
local notation "T₀" => QPBXY.rootT F γ L ω j i
local notation "ρ₀" => QUY1Tree.rootCell (QPT2Cover.St F γ ω L j)

structure Info (Y : State L) (T : QUBxTree.AT) (p : List ℕ) (e : QPBXTC.CEx L)
    (r : ℕ) : Prop where
  interval : QUPortLen.IvN (QRL6V2C.nodeCells T (QUY1Tree.rootCell Y) p)
  sites : QRM7.SuppL (cellSites Y (QRL6V2C.nodeCells T (QUY1Tree.rootCell Y) p)) e
  coef : CoefficientAt T (p ++ [0])
  exists_cell : ((QUY1Tree.below T (p ++ [0])).biUnion (QUY1Tree.leafCells T (QUY1Tree.rootCell Y))).Nonempty
  floor : r ≤ QUY1Tree.msub T (p ++ [0])

section Actual
variable {n : ℕ} {p : List ℕ} {d : QUBxTree.AT}
local notation "X" => QPT2Cover.St F γ ω L n
local notation "B" => QUBxTree.runTrees F γ ω L n
local notation "Pr" => F.Pr γ ω

theorem generator_info
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (hn : n < j) (a : Weak.AccIx Pr X)
    (hp : QUY1Tree.sub T₀ p = some (Head (QUBxTree.genOf Pr B a) d)) :
    Info (QPT2Cover.St F γ ω L j) T₀ p (QPBXTC.cshellEx Pr n (QPBXTC.texCAt F γ ω L n) a)
      ((F.Pr γ ω).ashell (n+1)) := by
  have hv : (F.Pr γ ω).Valid := SH.withRq_valid F.bp h.valid
  have wf := (QPFacts.run_inv h hω L n).1.wf
  have hb := (PX.WeakB.tBook_facts hv wf a).1
  have hc := QUTreeCover.cGood_runTrees h hω L n
  have hg := QPBXTCCover.nGood_runTrees h hω L n
  have href := QRM7.bc_refines h (ω := ω) (L := L) hn.le
  have cell : QRL6V2C.nodeCells T₀ ρ₀ p = (QUBxTree.sitesN X (Weak.tBook X a.1.1 a.1.2)).image ρ₀ := by
    rw [QRL6V2C.nodeCells_gcons hp]
    exact QAAlignment.cell_image ((QAAlignment.shell_cover Pr B hc hg a).mono href)
  have hpr : QUY1Tree.sub T₀ (p ++ [0]) = some (QUBxTree.prinT Pr B a.1.1) :=
    QRL6V2CLink.sub_snoc hp rfl
  constructor
  · rw [cell]
    apply rootCell_image_interval _ (QUPortLen.ivN_sitesN hb)
    intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.isLt
  · rw [cell]
    apply (QRM7.suppL_cshellEx Pr n (QPBXTCRows.book_of_wf wf) (QRM7.lj2_texCAt h hω L n).1 a).mono
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      Finset.mem_image.mpr ⟨y.val, Finset.mem_image.mpr ⟨y,hy,rfl⟩,rfl⟩⟩
  · refine ⟨_,hpr,?_⟩
    unfold QUBxTree.prinT
    split_ifs
    · trivial
    · have ho := coefficient_of_tm ((QPBXTCLink.linv_canon h hω L n).1.ord a.1.1)
      exact ho
  · rw [QPBXTCCover.below_cells _ _ _ hpr]
    have he := QAAlignment.cell_image ((QAAlignment.principal_cover Pr B hc hg a).mono href)
    rw [show ((QUTreeCover.lsites (QUBxTree.prinT Pr B a.1.1)).image ρ₀) = _ from he]
    exact (QUPortLen.sitesN_nonempty (wf.j2.ord a.1.1).2.2).image _
  · rw [QUY1Tree.msub,hpr]
    change (F.Pr γ ω).ashell (n+1) ≤ (QUBxTree.prinT Pr B a.1.1).mass
    rw [QUBxTreeRun.mass_prinT Pr B (QUBxTreeRun.good_runTrees h hω L n).mord]
    have hk : (QPT2Cover.St F γ ω L n).k = n+1 := by rw [Nat.add_comm]; exact RP.runStW_clock _ _ _ _ _ _ n
    rw [← hk]
    exact Weak.ashell_le_reset' Pr X hv (QUBxTreeRun.mem_sel Pr (QUBxTreeRun.accIx_sel Pr a)).1

end Actual
end QATail.Seed
