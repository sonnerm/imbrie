import imbrie.QRM7W8b
import imbrie.ext.Definitions
import imbrie.ext.bounded_mbl.OrbitalRemoteRepair

/-!
# Operator steps of the passive-tail argument

The pinching is the existing computational `BoundedMBL.dephase`. The
operators are the existing `cmp`, `PX.comm`, and `shellHom`. These lemmas
prove the algebraic propagation used by W9G's invariants (I1)--(I3),
including the first-extension commutator cancellation. They do not assume
that an arbitrary pair of overlapping operators commutes.

The remaining work is to establish the required support and passive-set
conditions along the actual labelled-expression path, including the
zero-span sibling and later-birth cases.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open MBL BoundedMBL

namespace QRM7.QCurrentTail

variable {L : ℕ}

/-- A fixed point of computational pinching cannot change its labels. -/
theorem fixed_dephase_entry {K : Finset (Fin L)} {A : Op L}
    (fixed : dephase K A = A) {s t : Config L} (nz : A s t ≠ 0) :
    ∀ i ∈ K, s i = t i := by
  by_contra no
  have entry := congrFun (congrFun fixed s) t
  simp only [dephase, Matrix.of_apply, eq_false no, ↓reduceIte] at entry
  exact nz entry.symm

/-- Conversely, preserving every label in K makes the pinching exact. -/
theorem dephase_fixed_of_entries {K : Finset (Fin L)} {A : Op L}
    (same : ∀ s t, A s t ≠ 0 → ∀ i ∈ K, s i = t i) : dephase K A = A := by
  ext s t
  by_cases nz : A s t = 0
  · simp [dephase, nz]
  · simp [dephase, eq_true (same s t nz)]

/-- The pinching has the bimodule property for a left fixed factor. -/
theorem dephase_mul_left {K : Finset (Fin L)} {A : Op L}
    (fixed : dephase K A = A) (B : Op L) :
    dephase K (A * B) = A * dephase K B := by
  ext s t
  simp only [dephase, Matrix.of_apply, Matrix.mul_apply]
  by_cases st : ∀ i ∈ K, s i = t i
  · simp only [eq_true st, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro u _
    by_cases au : A s u = 0
    · simp [au]
    · have ut : ∀ i ∈ K, u i = t i := fun i hi =>
        (fixed_dephase_entry fixed au i hi).symm.trans (st i hi)
      simp [eq_true ut]
  · simp only [eq_false st, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro u _
    by_cases au : A s u = 0
    · simp [au]
    · have ut : ¬ ∀ i ∈ K, u i = t i := fun same =>
        st fun i hi => (fixed_dephase_entry fixed au i hi).trans (same i hi)
      simp [eq_false ut]

/-- The symmetric bimodule identity for a right fixed factor. -/
theorem dephase_mul_right {K : Finset (Fin L)} {B : Op L}
    (fixed : dephase K B = B) (A : Op L) :
    dephase K (A * B) = dephase K A * B := by
  ext s t
  simp only [dephase, Matrix.of_apply, Matrix.mul_apply]
  by_cases st : ∀ i ∈ K, s i = t i
  · simp only [eq_true st, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro u _
    by_cases bu : B u t = 0
    · simp [bu]
    · have su : ∀ i ∈ K, s i = u i := fun i hi =>
        (st i hi).trans (fixed_dephase_entry fixed bu i hi).symm
      simp [eq_true su]
  · simp only [eq_false st, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro u _
    by_cases bu : B u t = 0
    · simp [bu]
    · have su : ¬ ∀ i ∈ K, s i = u i := fun same =>
        st fun i hi => (same i hi).trans (fixed_dephase_entry fixed bu i hi)
      simp [eq_false su]

theorem dephase_idempotent (K : Finset (Fin L)) (A : Op L) :
    dephase K (dephase K A) = dephase K A := by
  ext s t
  by_cases st : ∀ i ∈ K, s i = t i
  · simp [dephase, eq_true st]
  · simp [dephase, eq_false st]

theorem dephase_star (K : Finset (Fin L)) (A : Op L) :
    dephase K (star A) = star (dephase K A) := by
  ext s t
  have rev : (∀ i ∈ K, s i = t i) ↔ ∀ i ∈ K, t i = s i :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases st : ∀ i ∈ K, s i = t i
  · simp [dephase, Matrix.star_apply, eq_true st, eq_true (rev.mp st)]
  · have ts := mt rev.mpr st
    simp [dephase, Matrix.star_apply, eq_false st, eq_false ts]

theorem dephase_smul (K : Finset (Fin L)) (c : ℂ) (A : Op L) :
    dephase K (c • A) = c • dephase K A := by
  ext s t
  by_cases st : ∀ i ∈ K, s i = t i
  · simp [dephase, eq_true st]
  · simp [dephase, eq_false st]

/-- Every entrywise multiplier, including an adaptively selected kernel,
commutes with the pinching. No locality assumption on the kernel is used. -/
theorem dephase_schur (K : Finset (Fin L)) (κ : Config L → Config L → ℂ) (A : Op L) :
    dephase K (Matrix.of fun s t => κ s t * A s t) =
      Matrix.of fun s t => κ s t * dephase K A s t := by
  ext s t
  by_cases st : ∀ i ∈ K, s i = t i
  · simp [dephase, eq_true st]
  · simp [dephase, eq_false st]

/-- Label compression also commutes with the pinching. -/
theorem dephase_cmp (K S : Finset (Fin L)) (z z' : Config L) (A : Op L) :
    dephase K (QPBXW.cmp S z z' A) = QPBXW.cmp S z z' (dephase K A) := by
  ext s t
  by_cases st : ∀ i ∈ K, s i = t i <;> by_cases h2 : QPBXW.Agree S z' t <;>
    by_cases h3 : QPBXW.Agree S z s <;>
    simp [dephase, st, h2, h3, QPBXW.cmp, QPBXW.proj, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Antisymmetrization preserves both a fixed point and a zero pinching. -/
theorem dephase_antisym (K : Finset (Fin L)) (A : Op L) :
    dephase K (PX.antisym A) = PX.antisym (dephase K A) := by
  unfold PX.antisym
  rw [dephase_smul, FreeRotation.sector_sub]
  change _ = (1 / 2 : ℂ) • (dephase K A - star (dephase K A))
  rw [← Matrix.star_eq_conjTranspose, dephase_star]

/-- The actual shell numerator/kernel operation preserves the pinching
invariants of its principal block. -/
theorem dephase_shellHom (K : Finset (Fin L)) (c : ℝ)
    (κ : Config L → Config L → ℝ) (A : Op L) :
    dephase K (QPBXMono.shellHom c κ A) =
      QPBXMono.shellHom c κ (dephase K A) := by
  simp only [QPBXMono.shellHom, AddMonoidHom.mk'_apply]
  rw [dephase_smul, dephase_antisym, dephase_schur]

/-- A commutator with a passive factor transports a zero-pinching defect. -/
theorem dephase_comm_left {K : Finset (Fin L)} {A : Op L}
    (fixed : dephase K A = A) (B : Op L) :
    dephase K (PX.comm A B) = PX.comm A (dephase K B) := by
  unfold PX.comm
  rw [FreeRotation.sector_sub, dephase_mul_left fixed, dephase_mul_right fixed]

theorem zero_dephase_comm {K : Finset (Fin L)} {A B : Op L}
    (fixed : dephase K A = A) (zero : dephase K B = 0) :
    dephase K (PX.comm A B) = 0 := by
  rw [dephase_comm_left fixed, zero]
  simp [PX.comm]

/-- A later gate that preserves the tail labels transports both pinching
invariants exactly. Unitarity is not needed for this algebraic identity. -/
theorem dephase_conj {K : Finset (Fin L)} {U : Op L}
    (fixed : dephase K U = U) (A : Op L) :
    dephase K (U * A * star U) = U * dephase K A * star U := by
  have starFixed : dephase K (star U) = star U := by rw [dephase_star, fixed]
  rw [dephase_mul_right starFixed, dephase_mul_left fixed]

/-- A passive operator supported on S flips only in S minus K. -/
theorem controlled_of_dephase_fixed {K S : Finset (Fin L)} {A : Op L}
    (support : MFI.SupportedOn S A) (fixed : dephase K A = A) :
    ControlledOn (S \ K) S A := by
  refine ⟨?_, support⟩
  rintro s t ⟨i, outside, diff⟩
  by_cases ins : i ∈ S
  · have ink : i ∈ K := by
      by_contra no
      exact outside (Finset.mem_sdiff.mpr ⟨ins, no⟩)
    by_contra nz
    exact diff (fixed_dephase_entry fixed nz i ink)
  · exact HeavyTail.apply_eq_zero_of_commute_z A i (support i ins (pauli 2)).symm s t diff

/-- The first extension in the passive-tail argument: if the two supports
overlap only in K and the incoming path factor is passive on K, the
commutator has zero pinching on K. -/
theorem first_extension_zero {K S T : Finset (Fin L)} {A B : Op L}
    (supportA : MFI.SupportedOn S A) (supportB : MFI.SupportedOn T B)
    (overlap : S ∩ T ⊆ K) (fixed : dephase K A = A) :
    dephase K (PX.comm A B) = 0 := by
  have ca := controlled_of_dephase_fixed supportA fixed
  have cb := controlled_of_dephase_fixed (FreeRotation.supported_dephase supportB)
    (dephase_idempotent K B)
  have disA : Disjoint (S \ K) T := by
    apply Finset.disjoint_left.mpr
    intro i hi hit
    exact (Finset.mem_sdiff.mp hi).2 (overlap (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hit⟩))
  have disB : Disjoint (T \ K) S := by
    apply Finset.disjoint_left.mpr
    intro i hi his
    exact (Finset.mem_sdiff.mp hi).2 (overlap (Finset.mem_inter.mpr ⟨his, (Finset.mem_sdiff.mp hi).1⟩))
  rw [dephase_comm_left fixed]
  exact sub_eq_zero.mpr (ca.commute cb disA disB).eq

/-- At the root, a block with agreeing K-labels cannot survive a zero
pinching when all of K is labelled. -/
theorem cmp_zero_of_zero_dephase {K S : Finset (Fin L)} {A : Op L}
    (labelled : K ⊆ S) (z z' : Config L) (same : ∀ i ∈ K, z i = z' i)
    (zero : dephase K A = 0) : QPBXW.cmp S z z' A = 0 := by
  ext s t
  by_contra nz
  obtain ⟨left, right, an⟩ := QRM7.w8_cmp_entry nz
  have st : ∀ i ∈ K, s i = t i := fun i hi =>
    (left i (labelled hi)).trans ((same i hi).trans (right i (labelled hi)).symm)
  have entry := congrFun (congrFun zero s) t
  simp [dephase, eq_true st] at entry
  exact an entry

end QRM7.QCurrentTail
