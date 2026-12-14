import Mathlib.Probability.ProductMeasure

/-!
# QMSigma: outer measure of events on disjoint coordinate sets under `Measure.infinitePi`

Core of **Lemma M1** of `imbrie/machine_readout_run.md` (§4, line 231 at `17a2a67`: "product bound
from locality, no measurability") in the exact form claimed by `imbrie/CP2_Cylinders.md`
("Result and scope", lines 7–9): for a product of probability measures on an arbitrary index
type, finitely many arbitrary events on pairwise disjoint coordinate sets have
`μ*(⋂ A_j) = ∏ μ*(A_j)`. The paper supplies: the law is a product measure; the coordinate sets
are pairwise disjoint; each event is a cylinder over its set. Nothing else is assumed here: no
measurability of the events, no countability or finiteness of the coordinate sets. `μ s` of a
`Measure` on a nonmeasurable `s` is the outer measure, so the statements are about outer measure.

Port of the draft `cp2_ref/CP2_Sigma.lean` of the CP2 package (compiled there against Mathlib
alone; not trusted here, rechecked). Differences from the draft: sections restructured (the
draft redeclared `J` under an outer `[Fintype J]`); `Set.mem_setOf_eq` is deprecated in this
Mathlib (`Set.mem_ofPred_eq`); two `simp only` that made no progress removed; `#print axioms`
removed. New here: `cylinder_of_dependsOn` and `dependsOn_outer_product`
(finset-indexed families, each event given by Mathlib's `DependsOn` instead of an explicit
base set).

Headlines: `disjoint_cylinders_outer_product` (the draft's M1), `dependsOn_outer_product`.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory

namespace QMSigma

section Sigma

variable {J : Type*} [Fintype J] {K : J → Type*} {X : (j : J) → K j → Type*}
  [∀ j k, MeasurableSpace (X j k)]
  (μ : (j : J) → (k : K j) → Measure (X j k)) [∀ j k, IsProbabilityMeasure (μ j k)]

/-- Finitely many blocks indexed by a sigma type: arbitrary events, one per block. -/
theorem sigma_outer_product (E : (j : J) → Set (∀ k, X j k)) :
    Measure.infinitePi (fun p : Σ j, K j => μ p.1 p.2)
      {ω | ∀ j, (fun k => ω ⟨j, k⟩) ∈ E j} =
    ∏ j, Measure.infinitePi (μ j) (E j) := by
  let ν : (j : J) → Measure (∀ k, X j k) := fun j => Measure.infinitePi (μ j)
  have hmap := Measure.infinitePi_map_piCurry μ
  change _ = Measure.infinitePi ν at hmap
  rw [Measure.infinitePi_eq_pi ν] at hmap
  have h := congrArg (fun m : Measure (∀ j, ∀ k, X j k) => m (Set.pi Set.univ E)) hmap
  rw [(MeasurableEquiv.piCurry X).map_apply] at h
  have hset : (MeasurableEquiv.piCurry X) ⁻¹' Set.pi Set.univ E =
      {ω | ∀ j, (fun k => ω ⟨j, k⟩) ∈ E j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
      MeasurableEquiv.coe_piCurry]
    rfl
  rw [hset] at h
  exact h.trans (Measure.pi_pi ν E)

end Sigma

section Labelled

variable {J : Type*} [Fintype J] {I A : Type*} [MeasurableSpace A] (label : I → J)
  (ρ : I → Measure A) [∀ i, IsProbabilityMeasure (ρ i)]

/-- The same with blocks given as the fibers of a label `I → J`. -/
theorem labelled_outer_product (E : (j : J) → Set ({i : I // label i = j} → A)) :
    Measure.infinitePi ρ {ω | ∀ j, (fun i : {i : I // label i = j} => ω i.val) ∈ E j} =
    ∏ j, Measure.infinitePi (fun i : {i : I // label i = j} => ρ i.val) (E j) := by
  let e : (Σ j, {i : I // label i = j}) ≃ I := Equiv.sigmaFiberEquiv label
  let M : (j : J) → {i : I // label i = j} → Measure A := fun _ i => ρ i.val
  let event : Set (I → A) := {ω | ∀ j, (fun i : {i : I // label i = j} => ω i.val) ∈ E j}
  have hm := Measure.infinitePi_map_piCongrLeft ρ e
  have hm' := congrArg (fun m : Measure (I → A) => m event) hm
  rw [(MeasurableEquiv.piCongrLeft (fun _ : I => A) e).map_apply] at hm'
  have hset : (MeasurableEquiv.piCongrLeft (fun _ : I => A) e) ⁻¹' event =
      {ω | ∀ j, (fun i : {i : I // label i = j} => ω ⟨j, i⟩) ∈ E j} := by
    ext ω
    simp only [Set.mem_preimage, event, Set.mem_ofPred_eq]
    apply forall_congr'
    intro j
    have heq : (fun i : {i : I // label i = j} =>
        (MeasurableEquiv.piCongrLeft (fun _ : I => A) e) ω i.val) =
        (fun i => ω ⟨j, i⟩) := by
      funext i
      change (MeasurableEquiv.piCongrLeft (fun _ : I => A) e) ω (e ⟨j, i⟩) = ω ⟨j, i⟩
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => A) e ω ⟨j, i⟩
    rw [heq]
  rw [hset] at hm'
  exact hm'.symm.trans (sigma_outer_product M E)

/-- One arbitrary cylinder has the outer measure of its base under the product over its fiber. -/
theorem labelled_cylinder_outer (j : J) (S : Set ({i : I // label i = j} → A)) :
    Measure.infinitePi ρ {ω | (fun i : {i : I // label i = j} => ω i.val) ∈ S} =
    Measure.infinitePi (fun i : {i : I // label i = j} => ρ i.val) S := by
  classical
  let E : (k : J) → Set ({i : I // label i = k} → A) :=
    fun k => if h : k = j then h.symm ▸ S else Set.univ
  have he : E j = S := by simp [E]
  have he' (k : J) (hk : k ≠ j) : E k = Set.univ := by simp [E, hk]
  have hset : {ω : I → A | ∀ k, (fun i : {i : I // label i = k} => ω i.val) ∈ E k} =
      {ω | (fun i : {i : I // label i = j} => ω i.val) ∈ S} := by
    ext ω
    constructor
    · intro h
      simpa [he] using h j
    · intro h k
      by_cases hk : k = j
      · subst k
        simpa [he] using h
      · simp [he' k hk]
  have hp : (∏ k, Measure.infinitePi (fun i : {i : I // label i = k} => ρ i.val) (E k)) =
      Measure.infinitePi (fun i : {i : I // label i = j} => ρ i.val) S := by
    rw [Finset.prod_eq_single j]
    · rw [he]
    · intro k _ hkj
      rw [he' k hkj, measure_univ]
    · simp
  have h := labelled_outer_product label ρ E
  rw [hset, hp] at h
  exact h

/-- M1 for the fibers of a label. -/
theorem labelled_cylinders_outer_product
    (E : (j : J) → Set ({i : I // label i = j} → A)) :
    Measure.infinitePi ρ {ω | ∀ j, (fun i : {i : I // label i = j} => ω i.val) ∈ E j} =
    ∏ j, Measure.infinitePi ρ {ω | (fun i : {i : I // label i = j} => ω i.val) ∈ E j} := by
  rw [labelled_outer_product label ρ E]
  exact Finset.prod_congr rfl fun j _ => (labelled_cylinder_outer label ρ j (E j)).symm

end Labelled

section DisjointSets

variable {I J : Type*}

/-- A pairwise disjoint family as fibers; `none` collects the unused coordinates. -/
noncomputable def boxLabel (T : J → Set I) (i : I) : Option J := by
  classical
  exact if h : ∃ j, i ∈ T j then some (Classical.choose h) else none

theorem boxLabel_some_iff (T : J → Set I) (hT : ∀ j k, j ≠ k → Disjoint (T j) (T k))
    (i : I) (j : J) : boxLabel T i = some j ↔ i ∈ T j := by
  classical
  unfold boxLabel
  split
  · rename_i h
    constructor
    · intro hEq
      have hj : Classical.choose h = j := Option.some.inj hEq
      rw [← hj]
      exact Classical.choose_spec h
    · intro hi
      have hk : Classical.choose h = j := by
        by_contra hn
        exact Set.disjoint_left.mp (hT (Classical.choose h) j hn) (Classical.choose_spec h) hi
      simp [hk]
  · rename_i h
    constructor
    · intro hEq
      cases hEq
    · intro hi
      exact False.elim (h ⟨j, hi⟩)

/-- **M1** (the draft's form): pairwise disjoint coordinate sets `T j`, arbitrary base sets
`E j` over them; exact equality of outer measures. -/
theorem disjoint_cylinders_outer_product [Fintype J] {A : Type*} [MeasurableSpace A]
    (ρ : I → Measure A) [∀ i, IsProbabilityMeasure (ρ i)]
    (T : J → Set I) (hT : ∀ j k, j ≠ k → Disjoint (T j) (T k))
    (E : (j : J) → Set ({i : I // i ∈ T j} → A)) :
    Measure.infinitePi ρ {ω | ∀ j, (fun i : {i : I // i ∈ T j} => ω i.val) ∈ E j} =
    ∏ j, Measure.infinitePi ρ {ω | (fun i : {i : I // i ∈ T j} => ω i.val) ∈ E j} := by
  classical
  let label := boxLabel T
  let F : (k : Option J) → Set ({i : I // label i = k} → A)
    | none => Set.univ
    | some j => {f | (fun i : {i : I // i ∈ T j} =>
        f ⟨i.val, (boxLabel_some_iff T hT i.val j).2 i.property⟩) ∈ E j}
  have hall : {ω : I → A | ∀ k, (fun i : {i : I // label i = k} => ω i.val) ∈ F k} =
      {ω | ∀ j, (fun i : {i : I // i ∈ T j} => ω i.val) ∈ E j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Option.forall, F, Set.mem_univ, true_and]
  have hsingle (j : J) :
      {ω : I → A | (fun i : {i : I // label i = some j} => ω i.val) ∈ F (some j)} =
      {ω | (fun i : {i : I // i ∈ T j} => ω i.val) ∈ E j} := by
    rfl
  have hnone : {ω : I → A | (fun i : {i : I // label i = none} => ω i.val) ∈ F none} =
      Set.univ := by rfl
  have h := labelled_cylinders_outer_product label ρ F
  rw [hall, Fintype.prod_option, hnone, measure_univ, one_mul] at h
  simpa only [hsingle] using h

end DisjointSets

section DependsOnForm

variable {ι I A : Type*} [MeasurableSpace A] (ρ : I → Measure A) [∀ i, IsProbabilityMeasure (ρ i)]

omit [MeasurableSpace A] in
/-- An event that depends only on the coordinates in `T` is the cylinder over `T` of its
own restriction to `T`. -/
theorem cylinder_of_dependsOn (T : Set I) (E : Set (I → A)) (hE : DependsOn (· ∈ E) T) :
    {ω : I → A | (fun i : {i : I // i ∈ T} => ω i.val) ∈
      (fun ω : I → A => fun i : {i : I // i ∈ T} => ω i.val) '' E} = E := by
  ext ω
  constructor
  · rintro ⟨ω', hω', heq⟩
    exact Eq.mp (hE fun i hi => congrFun heq ⟨i, hi⟩) hω'
  · intro hω
    exact ⟨ω, hω, rfl⟩

/-- **M1, finitely many events indexed by a finset.** Events `E i` (`i ∈ S`) on the product
space, each depending only on the coordinates in `T i`, the sets `T i` pairwise disjoint on
`S`: the outer measure of the intersection is the product of the outer measures. No
measurability of any `E i`, no countability or finiteness of any `T i`. -/
theorem dependsOn_outer_product (S : Finset ι) (T : ι → Set I) (E : ι → Set (I → A))
    (hT : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (T i) (T j))
    (hE : ∀ i ∈ S, DependsOn (· ∈ E i) (T i)) :
    Measure.infinitePi ρ (⋂ i ∈ S, E i) = ∏ i ∈ S, Measure.infinitePi ρ (E i) := by
  classical
  let T' : S → Set I := fun j => T j.val
  have hT' : ∀ j k : S, j ≠ k → Disjoint (T' j) (T' k) := fun j k hjk =>
    hT j.val j.property k.val k.property fun h => hjk (Subtype.ext h)
  let E' : (j : S) → Set ({i : I // i ∈ T' j} → A) :=
    fun j => (fun ω : I → A => fun i : {i : I // i ∈ T' j} => ω i.val) '' E j.val
  have hcyl (j : S) :
      {ω : I → A | (fun i : {i : I // i ∈ T' j} => ω i.val) ∈ E' j} = E j.val :=
    cylinder_of_dependsOn (T' j) (E j.val) (hE j.val j.property)
  have hall : (⋂ i ∈ S, E i) =
      {ω : I → A | ∀ j : S, (fun i : {i : I // i ∈ T' j} => ω i.val) ∈ E' j} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h j
      have hj : ω ∈ E j.val := h j.val j.property
      rw [← hcyl j] at hj
      exact hj
    · intro h i hi
      have hj := h ⟨i, hi⟩
      have hm : ω ∈ {ω : I → A | (fun k : {k : I // k ∈ T' ⟨i, hi⟩} => ω k.val) ∈
          E' ⟨i, hi⟩} := hj
      rw [hcyl] at hm
      exact hm
  rw [hall, disjoint_cylinders_outer_product ρ T' hT' E', ← Finset.prod_coe_sort S]
  exact Finset.prod_congr rfl fun j _ => by rw [hcyl j]

end DependsOnForm

end QMSigma
