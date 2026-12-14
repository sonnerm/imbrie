import imbrie.QCurrentTailFrontier

/-!
# The coefficient frontier has one projected point on the actual run

The leaf-interval and word-interval run invariants already exist in
`QUPortLen` and `QUPortWord`. Node cover already exists in
`QPBXTCCover`. This file combines those actual invariants, without a
new interval premise, to prove the missing coefficient-cell assertion:
every coefficient subtree of an ordinary root has an interval of root
cells. Therefore every selected zero-span coefficient really projects
to its canonical point. Bookkeeping list suffixes are excluded by the
coefficient sort in `QCurrentTailFrontier`.

This closes the geometric point certificate for ECoef. The operator
path argument needed for G1 remains separate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXT QPBXTC
  QUBxTree QUTreeCover QPBXTCCover QUPortLen QUPortWord

namespace QRM7.QCurrentTail

variable {L : ℕ}

/-- An interval of physical sites maps to an interval of the ordered
partition cells. The sites are required to lie in the actual volume. -/
theorem rootCell_image_interval (X : State L) {S : Finset ℕ}
    (interval : IvN S) (volume : ∀ x ∈ S, x < L) :
    IvN (S.image (QUY1Tree.rootCell X)) := by
  intro a ha b hb c left right
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have lx := volume x hx
  have ly := volume y hy
  rcases eq_or_lt_of_le left with eq | ltleft
  · rw [← eq]
    exact Finset.mem_image_of_mem _ hx
  rcases eq_or_lt_of_le right with eq | ltright
  · rw [eq]
    exact Finset.mem_image_of_mem _ hy
  have cn : c < X.part.n := by
    have yn : QUY1Tree.rootCell X y < X.part.n := by
      simp only [QUY1Tree.rootCell, ly, ↓reduceDIte]
      exact Fin.isLt _
    omega
  obtain ⟨z, hz⟩ := X.part.cell_nonempty ⟨c, cn⟩
  have zcell : QUY1Tree.rootCell X z = c := by
    simp only [QUY1Tree.rootCell, z.isLt, ↓reduceDIte, Fin.eta]
    rw [X.part.cellOf_eq hz]
  have xz : x < z := by
    apply X.part.cell_lt (j := X.part.cellOf ⟨x, lx⟩) (j' := ⟨c, cn⟩) _
      (X.part.mem_cellOf _) hz
    simp only [QUY1Tree.rootCell, lx, ↓reduceDIte] at ltleft
    exact Fin.lt_def.mpr ltleft
  have zy : z < y := by
    apply X.part.cell_lt (j := ⟨c, cn⟩) (j' := X.part.cellOf ⟨y, ly⟩) _
      hz (X.part.mem_cellOf _)
    simp only [QUY1Tree.rootCell, ly, ↓reduceDIte] at ltright
    exact Fin.lt_def.mpr ltright
  exact Finset.mem_image.mpr ⟨z, interval x hx y hy z xz.le zy.le, zcell⟩

/-- Read both existing length invariants at any child. -/
theorem lengths_child {B : ℝ} {t y : AT} {k : ℕ}
    (leaf : LeafLen B t) (word : WordLen B t)
    (child : QUY1Tree.child t k = some y) : LeafLen B y ∧ WordLen B y := by
  cases t with
  | leaf _ _ _ _ => simp [QUY1Tree.child] at child
  | word _ _ _ _ s g =>
    rcases k with _ | _ | k
    · simp [QUY1Tree.child] at child
      subst child
      exact ⟨leaf.1, word.2.1⟩
    · simp [QUY1Tree.child] at child
      subst child
      exact ⟨leaf.2, word.2.2⟩
    · simp [QUY1Tree.child] at child
  | gnil => simp [QUY1Tree.child] at child
  | gcons _ _ _ p cs r =>
    rcases k with _ | _ | _ | k
    · simp [QUY1Tree.child] at child
      subst child
      exact ⟨leaf.1, word.1⟩
    · simp [QUY1Tree.child] at child
      subst child
      exact ⟨leaf.2.1, word.2.1⟩
    · simp [QUY1Tree.child] at child
      subst child
      exact ⟨leaf.2.2, word.2.2⟩
    · simp [QUY1Tree.child] at child
  | cnil => simp [QUY1Tree.child] at child
  | ccons c r =>
    rcases k with _ | _ | k
    · simp [QUY1Tree.child] at child
      subst child
      exact ⟨leaf.1, word.1⟩
    · simp [QUY1Tree.child] at child
      subst child
      exact ⟨leaf.2, word.2⟩
    · simp [QUY1Tree.child] at child
  | split _ c =>
    rcases k with _ | k
    · simp [QUY1Tree.child] at child
      subst child
      exact ⟨leaf, word⟩
    · simp [QUY1Tree.child] at child

/-- Read the existing length invariants at an arbitrary actual position. -/
theorem lengths_sub {B : ℝ} : ∀ (p : List ℕ) (t y : AT),
    LeafLen B t → WordLen B t → QUY1Tree.sub t p = some y →
      LeafLen B y ∧ WordLen B y
  | [], t, y, leaf, word, sub => by
    have eq : t = y := Option.some.inj sub
    subst eq
    exact ⟨leaf, word⟩
  | k :: p, t, y, leaf, word, sub => by
    rw [QUY1Tree.sub_cons] at sub
    cases child : QUY1Tree.child t k with
    | none => simp [child] at sub
    | some c =>
      rw [child] at sub
      obtain ⟨hl, hw⟩ := lengths_child leaf word child
      exact lengths_sub p c y hl hw sub

/-- Node cover turns the word's interval into its exact cell image. -/
theorem cells_eq_of_cover {X : State L} {iv S : Finset ℕ} (cover : Cv X.part iv S) :
    S.image (QUY1Tree.rootCell X) = iv.image (QUY1Tree.rootCell X) := by
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image cover.1
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, same⟩ := cover.2 x hx
    rw [rootCell_eq_of_SC same]
    exact Finset.mem_image_of_mem _ hy

/-- A coefficient tree has interval cells, from the existing node cover
and length invariants. List-valued nodes need no such assertion. -/
theorem coefficient_interval (X : State L) {B : ℝ} : ∀ t : AT,
    LeafLen B t → WordLen B t → NT X.part t →
    (∀ x ∈ lsites t, x < L) → Coefficient t →
      IvN ((lsites t).image (QUY1Tree.rootCell X))
  | .leaf _ _ _ iv, leaf, _, _, volume, _ =>
      rootCell_image_interval X leaf.1 volume
  | .word _ _ iv _ s g, _, word, node, _, _ => by
      change IvN ((lsites s ∪ lsites g).image (QUY1Tree.rootCell X))
      rw [cells_eq_of_cover node.1]
      apply rootCell_image_interval X word.1.1
      intro x hx
      obtain ⟨y, _, lx, _, _⟩ := node.1.2 x hx
      exact lx
  | .gnil, _, _, _, _, coef => coef.elim
  | .gcons .., _, _, _, _, coef => coef.elim
  | .cnil, _, _, _, _, coef => coef.elim
  | .ccons .., _, _, _, _, coef => coef.elim
  | .split _ y, leaf, word, node, volume, coef =>
      coefficient_interval X y leaf word node volume coef

/-- Subtree mass is monotone along an actual prefix. -/
theorem subtree_mass_le_of_prefix {T : AT} {p q : List ℕ} {y z : AT}
    (hpre : q <+: p) (atP : QUY1Tree.sub T p = some y)
    (atQ : QUY1Tree.sub T q = some z) :
    QUY1Tree.msub T p ≤ QUY1Tree.msub T q := by
  rw [QUY1Tree.msub_eq_sum atP, QUY1Tree.msub_eq_sum atQ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (QPBXTCLink.below_mono hpre)
    (fun _ _ _ => Nat.zero_le _)

section ActualRun
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- Every coefficient position of the actual ordinary root has interval
root cells. All interval and cover premises are supplied by existing
canonical-run theorems. -/
theorem actual_coefficient_interval
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (unit : AJGood.UnitBox ω) {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {p : List ℕ}
    (coef : CoefficientAt (QPBXY.rootT F γ L ω j i) p) :
    IvN (zcells F γ L ω j i p) := by
  obtain ⟨y, sub, cy⟩ := coef
  have leaves := (QUPortLen.len_runTrees legal unit L j).ord i
  have words := (QUPortWord.word_runTrees legal unit L j).ord i
  have nodes := (QPBXTCCover.nGood_runTrees legal unit L j).ord i
  obtain ⟨hl, hw⟩ := lengths_sub p _ y leaves words sub
  unfold zcells
  rw [QPBXTCCover.below_cells _ p y sub]
  apply coefficient_interval (St F γ ω L j) y hl hw (NT.sub p _ y nodes.2 sub) _ cy
  intro x hx
  have hroot := lsites_sub p _ y sub hx
  have hbook := nodes.1 hroot
  obtain ⟨z, _, eq⟩ := Finset.mem_image.mp hbook
  rw [← eq]
  exact z.isLt

/-- The exposed principal of an actual shell occurrence has interval
cells whenever it is not hidden strictly below an opaque tree leaf. The
existing non-stop lemma supplies this nonemptiness hypothesis. -/
theorem actual_principal_interval
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (unit : AJGood.UnitBox ω) {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {q : List ℕ} {σ : SInfo L}
    (occ : QRL6.ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ)
    (nonempty : (QUY1Tree.below (QPBXY.rootT F γ L ω j i) (q ++ [0])).Nonempty) :
    IvN (zcells F γ L ω j i (q ++ [0])) := by
  rcases QRL6V2CLink.shO_rootT legal unit occ with
      ⟨d, iv, x, pr, cs, rest, sub, link⟩ |
      ⟨p, hpre, strict, kind, mass, clock, iv, leaf⟩
  · exact actual_coefficient_interval legal unit
      ⟨pr, QRL6V2CLink.sub_snoc sub rfl, coefficient_of_prinLink link⟩
  · have empty := QRL6V2CLink.below_empty_of_leaf leaf
      (hpre.trans (List.prefix_append _ _))
      (show p.length < (q ++ [0]).length by simp; omega)
    exact (Finset.not_nonempty_empty (empty ▸ nonempty)).elim

/-- The repaired frontier's point is every projected cell of the
selected coefficient, on the actual canonical run. -/
theorem actual_frontier_point
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (unit : AJGood.UnitBox ω) {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {p : List ℕ}
    (selected : p ∈ maxZeroCoef F γ L ω j i) {c : ℕ}
    (cell : c ∈ zcells F γ L ω j i p) :
    projC (repF F γ L ω j i) c = pt0 F γ L ω j i p := by
  exact point_eq_of_zero_interval (mem_maxZeroCoef.mp selected).2.2.1
    (actual_coefficient_interval legal unit (mem_maxZeroCoef.mp selected).2.1) cell

/-- Under the repaired auxiliary split, every zero-span coefficient
meeting the node hull is small. The actual selected ancestor, its point,
and its larger mass are all derived; no point-owner premise is assumed. -/
theorem actual_zero_coefficient_small
    (legal : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    {ω : Disorder} (unit : AJGood.UnitBox ω) {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {τ : CLEx L} {σ : QPBXT.SInfo L} {p : List ℕ}
    (aux : ECoef F γ L ω j i t τ σ)
    (coef : CoefficientAt (QPBXY.rootT F γ L ω j i) p)
    (zero : zpl F γ L ω j i p = 0) {c : ℕ}
    (cell : c ∈ zcells F γ L ω j i p)
    (hull : QRL6.ProjHull (QUY1Tree.rootCell (St F γ ω L j))
      (repF F γ L ω j i) σ (projC (repF F γ L ω j i) c)) :
    (QUY1Tree.msub (QPBXY.rootT F γ L ω j i) p : ℝ) <
      (19 / 78 : ℝ) * σ.grade := by
  obtain ⟨q, selected, hpre⟩ := zero_coefficient_has_frontier coef zero ⟨c, cell⟩
  have ownerCell := zcells_prefix hpre cell
  have point := actual_frontier_point legal unit selected ownerCell
  have ownerSmall : ¬ (σ.grade : ℝ) ≤ (78 / 19 : ℝ) *
      QUY1Tree.msub (QPBXY.rootT F γ L ω j i) q := by
    intro large
    apply aux
    refine ⟨q, selected, ?_, large⟩
    rw [← point]
    exact hull
  obtain ⟨y, atP, _⟩ := coef
  obtain ⟨z, atQ, _⟩ := (mem_maxZeroCoef.mp selected).2.1
  have mass : (QUY1Tree.msub (QPBXY.rootT F γ L ω j i) p : ℝ) ≤
      QUY1Tree.msub (QPBXY.rootT F γ L ω j i) q := by
    exact_mod_cast subtree_mass_le_of_prefix hpre atP atQ
  have strict := lt_of_not_ge ownerSmall
  linarith

end ActualRun


end QRM7.QCurrentTail
