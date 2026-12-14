import imbrie.QRM7W8d
import imbrie.QCurrentTailAtom
import imbrie.QCurrentTailIntervals
import imbrie.QRM7BC

/-!
# Actual labelled support in the cells of an embedded record tree

The old LJ2 invariant supplies termwise support for ordinary and pending
records. This file derives the corresponding positive-atom invariant
from the actual expression constructors, then combines the invariants
with existing tree cover and actual partition coarsening. Thus a
historical ordinary record or positive connector, when placed at a
root-tree position, has each labelled operator supported on that
position's root cells. This is a concrete support supplier for the
occurrence-path argument; identifying every path sibling with these
historical records remains separate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXT QPBXTC
  QUBxTree QUTreeCover QPBXTCCover

namespace QRM7.QCurrentTail

variable {L : ℕ}

/-- Physical sites belonging to a specified set of root-cell indices. -/
def cellSites (X : State L) (cells : Finset ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x => QUY1Tree.rootCell X x.val ∈ cells

def treeSites (X : State L) (T : AT) : Finset (Fin L) :=
  cellSites X ((lsites T).image (QUY1Tree.rootCell X))

/-- Existing cover, transported through actual coarsening, places a
record's booking inside the root cells of its provenance tree. -/
theorem booking_sub_treeSites {X Y : State L} {B : Finset (Fin X.part.n)} {T : AT}
    (coarsen : X.part.Refines Y.part)
    (cover : ∀ c ∈ B, Hit X.part (lsites T) c) :
    X.part.phys B ⊆ treeSites Y T := by
  intro x hx
  obtain ⟨y, hy, site⟩ := cover (X.part.cellOf x) (X.part.mem_phys.mp hx)
  have same : SC Y.part x.val y.val :=
    (SC.of_cell (X.part.mem_cellOf x) hy).mono coarsen
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_image.mpr ⟨y.val, site, (rootCell_eq_of_SC same).symm⟩⟩

/-- Termwise positive-atom support. It is established from the actual
pinch/unchanged-carry grammar, not from support of the summed operator. -/
def PositiveAtomSupp {Y : GState L} (e : CExP Y) : Prop :=
  ∀ a, (Y.st.atom a).IsPos →
    SuppL (Y.st.part.phys (Y.st.atom a).book) (e.atom a)

theorem positiveAtomSupp_start {Y : GState L} (booking : J2 Y.st) :
    PositiveAtomSupp (CExP.start Y) := by
  intro a pos
  obtain ⟨p, x, weight, origin, kind⟩ := pos
  exact SuppL.note (SuppL.leaf (booking.pos a p x weight origin kind).1)

theorem positiveAtomSupp_pass (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}
    (previous : PositiveAtomSupp e) (records : LJ2 e) : PositiveAtomSupp (e.pass P j) := by
  rintro (a | i) pos
  · exact (previous a pos).note
  · exact (records.ord i.1).pinch.note

theorem positiveAtomSupp_step {Y : GState L} {e : CExP Y} (g : GData Y)
    (previous : PositiveAtomSupp e) : PositiveAtomSupp (e.step g) := by
  rintro (a | birth) pos
  · exact ((previous a.1 pos).mono (Partition.phys_subset_rebook Y.st.part g.part _)).note
  · obtain ⟨p, x, weight, origin, kind⟩ := pos
    exact absurd kind (by simp [GData.out, GData.outSt, StrongData.out])

section ActualRun
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- Positive atoms of the actual legal run have termwise booked support. -/
theorem positiveAtomSupp_texCAt
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (unit : AJGood.UnitBox ω) :
    ∀ j, PositiveAtomSupp (texCAt F γ ω L j)
  | 0 => positiveAtomSupp_start (QPFacts.run_inv legal unit L 0).1.wf.j2
  | j + 1 => positiveAtomSupp_step _
      (positiveAtomSupp_pass (F.Pr γ ω) j (positiveAtomSupp_texCAt legal unit j)
        (lj2_texCAt legal unit L j).1)

/-- An ordinary historical record, at its literal occurrence in the
root tree, has every labelled operator supported on that position's
root cells. The embedding is the only path-navigation premise. -/
theorem actual_ordinary_position_support
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (unit : AJGood.UnitBox ω) {s j : ℕ} (earlier : s ≤ j)
    (i : (St F γ ω L j).ord.idx) (r : (St F γ ω L s).ord.idx) {p : List ℕ}
    (position : QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p =
      some ((runTrees F γ ω L s).ord r)) :
    SuppL (cellSites (St F γ ω L j) (zcells F γ L ω j i p))
      ((texCAt F γ ω L s).ord r) := by
  have support := (lj2_texCAt legal unit L s).1.ord r
  have cover := (cGood_runTrees legal unit L s).ord r
  have inclusion := booking_sub_treeSites (bc_refines legal earlier) cover
  unfold zcells
  rw [below_cells _ p _ position]
  exact support.mono inclusion

/-- The corresponding support statement for each actual positive
connector, retaining all labels and cuts. -/
theorem actual_positive_atom_position_support
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (unit : AJGood.UnitBox ω) {s j : ℕ} (earlier : s ≤ j)
    (i : (St F γ ω L j).ord.idx) (a : (St F γ ω L s).aIdx)
    (positive : ((St F γ ω L s).atom a).IsPos) {p : List ℕ}
    (position : QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p =
      some ((runTrees F γ ω L s).atom a)) :
    SuppL (cellSites (St F γ ω L j) (zcells F γ L ω j i p))
      ((texCAt F γ ω L s).atom a) := by
  have support := positiveAtomSupp_texCAt legal unit s a positive
  have cover := (cGood_runTrees legal unit L s).atom a
  have inclusion := booking_sub_treeSites (bc_refines legal earlier) cover
  unfold zcells
  rw [below_cells _ p _ position]
  exact support.mono inclusion

end ActualRun

#print axioms positiveAtomSupp_texCAt
#print axioms actual_ordinary_position_support
#print axioms actual_positive_atom_position_support

end QRM7.QCurrentTail
