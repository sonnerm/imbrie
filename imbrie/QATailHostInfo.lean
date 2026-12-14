import imbrie.QATailHost

/-! # The principal of an enclosing generator is disjoint from the selected connector's interior -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QATail
variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {Kc : Count.Consts} {L : ℕ}
  {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St F γ ω L j).ord.idx}
local notation "T₀" => QPBXY.rootT F γ L ω j i

def Principal (Y : State L) (T : QUBxTree.AT) (p : List ℕ) (e : QPBXTC.CEx L) : Prop :=
  match e with
  | .shell _ _ _ a _ _ _ =>
    QRM7.SuppL
      (QRM7.QCurrentTail.cellSites Y ((QUY1Tree.below T (p ++ [0])).biUnion (QUY1Tree.leafCells T (QUY1Tree.rootCell Y)))) a
  | _ => True

theorem Host.principal {y : QUBxTree.AT} {p : List ℕ} {e : QPBXTC.CEx L}
    (ha : Host F γ ω L j y e)
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (hy : QUY1Tree.sub T₀ p = some y) :
    Principal (QPT2Cover.St F γ ω L j) T₀ p e := by
  obtain ⟨n,hn,a,rfl,r,rfl⟩ := ha
  have hp := QRL6V2CLink.sub_snoc (i := 0) hy rfl
  have hc := QUTreeCover.cGood_runTrees h hω L n
  have hg := QPBXTCCover.nGood_runTrees h hω L n
  have href := QRM7.bc_refines h (ω := ω) (L := L) hn.le
  have hb := QAAlignment.cell_image ((QAAlignment.principal_cover (F.Pr γ ω) _ hc hg a).mono href)
  rw [QPBXTC.cshellEx,QPBXTC.cshEx,QPBXTC.cshExC,Principal,QPBXTCCover.below_cells _ _ _ hp,hb]
  apply ((QRM7.lj2_texCAt h hω L n).1.ord a.1.1).offd.mono
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,
    Finset.mem_image.mpr ⟨u.val,Finset.mem_image.mpr ⟨u,hu,rfl⟩,rfl⟩⟩

theorem Host.cost {y : QUBxTree.AT} {p : List ℕ} {e : QPBXTC.CEx L}
    (ha : Host F γ ω L j y e)
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hω : AJGood.UnitBox ω) (hy : QUY1Tree.sub T₀ p = some y) :
    QRM7.QCurrentTail.CoefficientAt T₀ (p ++ [0]) ∧
      (F.Pr γ ω).ashell (clock e + 1) ≤ QUY1Tree.msub T₀ (p ++ [0]) := by
  obtain ⟨n,hn,a,rfl,r,rfl⟩ := ha
  have hd := Seed.generator_info h hω hn a hy
  exact ⟨hd.coef,hd.floor⟩

theorem Host.timed {y : QUBxTree.AT} {e : QPBXTC.CEx L}
    (ha : Host F γ ω L j y e) : Timed (turn F γ ω L) (clock e) e := by
  obtain ⟨n,_,a,rfl,r,rfl⟩ := ha
  have hr := at_run F γ ω L n
  exact ⟨le_rfl,hr.ord _,fun _ => hr.atom _⟩

end QATail
