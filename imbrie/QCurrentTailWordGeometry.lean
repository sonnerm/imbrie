import imbrie.QCurrentTailCells
import imbrie.QCurrentTailSupport

/-!
# Surviving actual commutator words have interval prefixes

Generator-list suffixes can be disconnected. A nonzero operator prefix
instead forces successive interval supports to meet. This file proves
interval and support conclusions for the exact fold in `QPBXMono.G`,
at every prefix, and joins first-extension geometry to actual pinching
cancellation. The labelled occurrence-path provenance is still separate.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open MBL ImbrieModel BoundedMBL PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXT QPBXTC
  QUBxTree QUTreeCover QPBXTCCover QUPortLen

namespace QRM7.QCurrentTail
variable {L : ℕ}

theorem cellSites_union (Z : State L) (A B : Finset ℕ) :
    cellSites Z (A ∪ B) = cellSites Z A ∪ cellSites Z B := by
  ext x
  simp [cellSites]

theorem cellSites_disjoint (Z : State L) {A B : Finset ℕ} (disjoint : Disjoint A B) :
    Disjoint (cellSites Z A) (cellSites Z B) := by
  apply Finset.disjoint_left.mpr
  intro x xa xb
  exact Finset.disjoint_left.mp disjoint
    (Finset.mem_filter.mp xa).2 (Finset.mem_filter.mp xb).2

/-- Two meeting intervals have an interval union. -/
theorem interval_union_of_meet {A B : Finset ℕ} (aiv : IvN A) (biv : IvN B)
    (meet : (A ∩ B).Nonempty) : IvN (A ∪ B) := by
  obtain ⟨z, hz⟩ := meet
  obtain ⟨za, zb⟩ := Finset.mem_inter.mp hz
  intro a ha b hb c ac cb
  rcases Finset.mem_union.mp ha with ha | ha <;>
    rcases Finset.mem_union.mp hb with hb | hb
  · exact Finset.mem_union_left _ (aiv a ha b hb c ac cb)
  · rcases le_total c z with cz | zc
    · exact Finset.mem_union_left _ (aiv a ha z za c ac cz)
    · exact Finset.mem_union_right _ (biv z zb b hb c zc cb)
  · rcases le_total c z with cz | zc
    · exact Finset.mem_union_right _ (biv a ha z zb c ac cz)
    · exact Finset.mem_union_left _ (aiv z za b hb c zc cb)
  · exact Finset.mem_union_right _ (biv a ha b hb c ac cb)

/-- Nonzero commutators force interval supports to meet. -/
theorem interval_union_of_nonzero_comm (Z : State L) {A B : Finset ℕ}
    (aiv : IvN A) (biv : IvN B) {X Y : Op L}
    (supportX : MFI.SupportedOn (cellSites Z A) X)
    (supportY : MFI.SupportedOn (cellSites Z B) Y)
    (nonzero : PX.comm Y X ≠ 0) : IvN (A ∪ B) := by
  apply interval_union_of_meet aiv biv
  by_contra no
  have disjoint : Disjoint B A := Finset.disjoint_left.mpr fun c cb ca =>
    no ⟨c, Finset.mem_inter.mpr ⟨ca, cb⟩⟩
  apply nonzero
  exact sub_eq_zero.mpr
    (BoundedMBL.commute_supported_disjoint supportY supportX (cellSites_disjoint Z disjoint)).eq

/-- Exact nested commutator fold, with its declared cell supports. -/
def operatorWord (X : Op L) (xs : List (Finset ℕ × Op L)) : Op L :=
  (xs.map Prod.snd).foldl (fun Y A => PX.comm A Y) X

def wordCells (S : Finset ℕ) (xs : List (Finset ℕ × Op L)) : Finset ℕ :=
  (xs.map Prod.fst).foldl (· ∪ ·) S

theorem fold_comm_zero : ∀ xs : List (Op L),
    xs.foldl (fun Y A => PX.comm A Y) 0 = 0
  | [] => rfl
  | X :: xs => by simpa [PX.comm] using fold_comm_zero xs

/-- A nonzero final word has no zero operator prefix. -/
theorem operatorWord_prefix_nonzero {X : Op L} {xs ys : List (Finset ℕ × Op L)}
    (hpre : ys <+: xs) (nonzero : operatorWord X xs ≠ 0) :
    operatorWord X ys ≠ 0 := by
  obtain ⟨rest, rfl⟩ := hpre
  intro zero
  apply nonzero
  unfold operatorWord at zero ⊢
  rw [List.map_append, List.foldl_append, zero, fold_comm_zero]

/-- The exact fold in `QPBXMono.G` preserves interval support unions
along every surviving word. -/
theorem operatorWord_interval_support (Z : State L) :
    ∀ (xs : List (Finset ℕ × Op L)) (S : Finset ℕ) (X : Op L),
      IvN S → MFI.SupportedOn (cellSites Z S) X →
      (∀ e ∈ xs, IvN e.1 ∧ MFI.SupportedOn (cellSites Z e.1) e.2) →
      operatorWord X xs ≠ 0 →
      IvN (wordCells S xs) ∧
        MFI.SupportedOn (cellSites Z (wordCells S xs)) (operatorWord X xs)
  | [], S, X, interval, support, _, _ => ⟨interval, support⟩
  | e :: xs, S, X, interval, support, entries, nonzero => by
      have entryFacts := entries e (List.mem_cons_self ..)
      have commNonzero : PX.comm e.2 X ≠ 0 := by
        intro zero
        apply nonzero
        simp only [operatorWord, List.map_cons, List.foldl_cons, zero]
        exact fold_comm_zero _
      have nextInterval := interval_union_of_nonzero_comm Z interval entryFacts.1
        support entryFacts.2 commNonzero
      have nextSupport : MFI.SupportedOn (cellSites Z (S ∪ e.1)) (PX.comm e.2 X) := by
        rw [cellSites_union, Finset.union_comm]
        exact PX.WeakB.supp_comm entryFacts.2 support
      exact operatorWord_interval_support Z xs (S ∪ e.1) (PX.comm e.2 X)
        nextInterval nextSupport
        (fun entry member => entries entry (List.mem_cons_of_mem _ member)) nonzero

theorem operatorWord_every_prefix (Z : State L) {S : Finset ℕ} {X : Op L}
    (interval : IvN S) (support : MFI.SupportedOn (cellSites Z S) X)
    {xs ys : List (Finset ℕ × Op L)}
    (entries : ∀ e ∈ xs, IvN e.1 ∧ MFI.SupportedOn (cellSites Z e.1) e.2)
    (nonzero : operatorWord X xs ≠ 0) (hpre : ys <+: xs) :
    IvN (wordCells S ys) ∧
      MFI.SupportedOn (cellSites Z (wordCells S ys)) (operatorWord X ys) := by
  apply operatorWord_interval_support Z ys S X interval support
  · obtain ⟨rest, rfl⟩ := hpre
    exact fun e he => entries e (List.mem_append.mpr (Or.inl he))
  · exact operatorWord_prefix_nonzero hpre nonzero

/-- Direct adapter to the current source's `QPBXMono.G`. -/
theorem actual_G_interval_support (Z : State L) {S0 : Finset ℕ} {X : Op L} {m : ℕ}
    (S : Fin m → Finset ℕ) (ops : Fin m → Op L)
    (interval : IvN S0) (support : MFI.SupportedOn (cellSites Z S0) X)
    (entries : ∀ k, IvN (S k) ∧ MFI.SupportedOn (cellSites Z (S k)) (ops k))
    (nonzero : QPBXMono.G X ops ≠ 0) :
    IvN ((List.ofFn S).foldl (· ∪ ·) S0) ∧
      MFI.SupportedOn (cellSites Z ((List.ofFn S).foldl (· ∪ ·) S0)) (QPBXMono.G X ops) := by
  have result := operatorWord_interval_support Z (List.ofFn fun k => (S k, ops k)) S0 X
    interval support (fun e he => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
      exact entries k) (by simpa [operatorWord, QPBXMono.G, List.map_ofFn, Function.comp_def] using nonzero)
  simpa [wordCells, operatorWord, QPBXMono.G, List.map_ofFn, Function.comp_def] using result

def leftFiber (O : Finset ℕ) (a : ℕ) : Finset ℕ :=
  O.filter fun c => projC O c = projC O a

/-- Geometry supplies the intersection premise of actual pinching
cancellation at the first strict extension to the left. -/
theorem first_extension_zero_of_intervals (Z : State L) {O A B : Finset ℕ}
    (aiv : IvN A) (biv : IvN B)
    (shared : ∀ c ∈ A, c ∈ B → c ∈ O)
    {a y : ℕ} (ha : a ∈ A) (least : ∀ x ∈ A, a ≤ x)
    (hy : y ∈ B) (extension : projC O y < projC O a) {X Y : Op L}
    (supportX : MFI.SupportedOn (cellSites Z A) X)
    (supportY : MFI.SupportedOn (cellSites Z B) Y)
    (fixed : dephase (cellSites Z (leftFiber O a)) X = X) :
    dephase (cellSites Z (leftFiber O a)) (PX.comm X Y) = 0 := by
  apply first_extension_zero supportX supportY _ fixed
  intro x hx
  obtain ⟨xa, xb⟩ := Finset.mem_inter.mp hx
  have cell := interval_first_extension_overlap aiv biv shared ha least hy extension
    (Finset.mem_filter.mp xa).2 (Finset.mem_filter.mp xb).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr cell⟩

#print axioms operatorWord_every_prefix
#print axioms actual_G_interval_support
#print axioms first_extension_zero_of_intervals

end QRM7.QCurrentTail
