import imbrie.ext.bounded_mbl.Sector
import imbrie.ext.heavy_tail.TreeBase

/-!
# One local diagonalization stage

A stage can flip spins in an inner set and read spectators in a larger window.
The support and the flip set play different roles when estimating the change
in terms left over from a stage.
-/

open Matrix MBL
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace BoundedMBL

/-- The matrix flips only sites of `F` and is supported on `W`, including its spectators. -/
structure ControlledOn {L : ℕ} (F W : Finset (Fin L)) (A : Op L) : Prop where
  flips : FlipsIn F A
  support : MFI.SupportedOn W A

namespace ControlledOn

variable {L : ℕ} {F G W X : Finset (Fin L)} {A B : Op L}

theorem mono (h : ControlledOn F W A) {F' W' : Finset (Fin L)}
    (hF : F ⊆ F') (hW : W ⊆ W') : ControlledOn F' W' A :=
  ⟨h.flips.mono hF, h.support.mono hW⟩

theorem mul (hA : ControlledOn F W A) (hB : ControlledOn G X B) :
    ControlledOn (F ∪ G) (W ∪ X) (A * B) :=
  ⟨(hA.flips.mono Finset.subset_union_left).mul (hB.flips.mono Finset.subset_union_right),
    fun j hj Q => (hA.support j (fun h => hj (Finset.mem_union_left _ h)) Q).mul_right
      (hB.support j (fun h => hj (Finset.mem_union_right _ h)) Q)⟩

theorem sub (hA : ControlledOn F W A) (hB : ControlledOn F W B) : ControlledOn F W (A - B) :=
  ⟨fun s t h => by simp [Matrix.sub_apply, hA.flips s t h, hB.flips s t h],
    hA.support.sub hB.support⟩

theorem star (h : ControlledOn F W A) : ControlledOn F W (star A) := by
  refine ⟨h.flips.star, fun j hj Q => ?_⟩
  have heq := congrArg Star.star (h.support j hj (Star.star Q)).eq
  change siteOp j Q * Star.star A = Star.star A * siteOp j Q
  simpa only [star_mul, Anderson.star_siteOp, star_star] using heq.symm

/-- Terms may share spectators. They commute if neither can flip a site read by the other. -/
theorem commute (hA : ControlledOn F W A) (hB : ControlledOn G X B)
    (hFX : Disjoint F X) (hGW : Disjoint G W) : Commute A B :=
  HeavyTail.commute_of_localized W X A B
    (WeakLink.localize_eq_of_commute _ _ fun j hj Q => (hA.support j hj Q).symm)
    (WeakLink.localize_eq_of_commute _ _ fun j hj Q => (hB.support j hj Q).symm)
    (fun j _ hj s t h => hA.flips s t ⟨j, fun hjF => Finset.disjoint_left.mp hFX hjF hj, h⟩)
    (fun j hj _ s t h => hB.flips s t ⟨j, fun hjG => Finset.disjoint_left.mp hGW hjG hj, h⟩)

end ControlledOn

/-- The correction created by a stage has the union of the two flip sets and windows. -/
theorem controlled_conj_sub {L : ℕ} {F G W X : Finset (Fin L)}
    (S : Matrix.unitaryGroup (Config L) ℂ) {A : Op L}
    (hS : ControlledOn F W (S : Op L)) (hA : ControlledOn G X A) :
    ControlledOn (F ∪ G) (W ∪ X) ((S : Op L) * A * star (S : Op L) - A) := by
  have h := (hS.mul hA).mul hS.star
  simp only [Finset.union_right_comm F G F, Finset.union_right_comm W X W, Finset.union_self] at h
  exact h.sub (hA.mono Finset.subset_union_right Finset.subset_union_right)

/-- A term whose only overlap with a stage consists of shared spectators is fixed exactly. -/
theorem conj_eq_of_disjoint_flips {L : ℕ} {F G W X : Finset (Fin L)}
    (S : Matrix.unitaryGroup (Config L) ℂ) {A : Op L}
    (hS : ControlledOn F W (S : Op L)) (hA : ControlledOn G X A)
    (hFX : Disjoint F X) (hGW : Disjoint G W) : (S : Op L) * A * star (S : Op L) = A := by
  rw [(hS.commute hA hFX hGW).eq, Matrix.mul_assoc, show (S : Op L) * star (S : Op L) = 1 from Unitary.coe_mul_star_self S, mul_one]

/-- Operator-norm cost of conjugating a leftover term by one stage. -/
theorem norm_conj_sub_le {L : ℕ} (S : Matrix.unitaryGroup (Config L) ℂ) (A : Op L) :
    ‖(S : Op L) * A * star (S : Op L) - A‖ ≤ 2 * ‖(S : Op L) - 1‖ * ‖A‖ := by
  let U : Op L := S
  have hsplit : U * A * star U - A = (U - 1) * A * star U + A * star (U - 1) := by
    rw [star_sub, star_one]
    noncomm_ring
  change ‖U * A * star U - A‖ ≤ 2 * ‖U - 1‖ * ‖A‖
  have hU : ‖star U‖ ≤ 1 := by rw [norm_star]; exact WeakLink.norm_unitary_le_one S
  rw [hsplit]
  calc
    _ ≤ ‖(U - 1) * A * star U‖ + ‖A * star (U - 1)‖ := norm_add_le _ _
    _ ≤ ‖(U - 1) * A‖ * ‖star U‖ + ‖A‖ * ‖star (U - 1)‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (‖U - 1‖ * ‖A‖) * 1 + ‖A‖ * ‖U - 1‖ := by
      rw [norm_star (U - 1)]
      gcongr
      exact norm_mul_le _ _
    _ = _ := by ring

section Window

open WeakLink (blockOp blockRes)

variable {L : ℕ} (c : Composition L) (i : Fin c.length)

/-- Embedding the window preserves the specified flip set, including spectator constraints. -/
theorem controlled_blockOp (F : Finset (Fin (c.blocksFun i))) {A : Op (c.blocksFun i)}
    (h : FlipsIn F A) :
    ControlledOn (F.map (c.embedding i).toEmbedding) (HeavyTail.blockSites c i) (blockOp c i A) := by
  have hs : MFI.SupportedOn (HeavyTail.blockSites c i) (blockOp c i A) :=
    fun j hj Q => (HeavyTail.blockOp_commute_siteOp c i A j Q
      (by simpa [HeavyTail.blockSites] using hj)).symm
  refine ⟨?_, hs⟩
  rintro s t ⟨j, hj, hst⟩
  obtain ⟨k, x, rfl⟩ := WeakLink.exists_embedding_eq c j
  by_cases hki : k = i
  · subst k
    have hx : x ∉ F := fun hx => hj (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    have hzero := h (blockRes c i s) (blockRes c i t) ⟨x, hx, hst⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa only [Function.update_self] using hzero
  · exact HeavyTail.apply_eq_zero_of_commute_z _ _ (HeavyTail.blockOp_commute_siteOp c i A _
      (pauli 2) (by rwa [c.index_embedding])) s t hst

/-- Diagonalize on the window and tensor the same rotation with the identity outside.
Only the inner flip count enters the perturbation estimate. -/
theorem exists_window_unitary (F : Finset (Fin (c.blocksFun i))) (e : Config (c.blocksFun i) → ℝ)
    (V : Op (c.blocksFun i)) (hV : V.IsHermitian) (hF : FlipsIn F V)
    (δ ν : ℝ) (hδ : 0 < δ)
    (hgap : ∀ s t : Config (c.blocksFun i), s ≠ t → (∀ j, j ∉ F → s j = t j) →
      δ ≤ |e s - e t|)
    (hν : ‖V‖ ≤ ν) (hνδ : 8 * ν ≤ δ) :
    ∃ S : Matrix.unitaryGroup (Config L) ℂ,
      ControlledOn (F.map (c.embedding i).toEmbedding) (HeavyTail.blockSites c i) (S : Op L) ∧
      (∃ d : Config (c.blocksFun i) → ℂ,
        (S : Op L) * blockOp c i (diagonal (fun s => (e s : ℂ)) + V) * star (S : Op L)
          = diagonal (fun s => d (blockRes c i s))) ∧
      ‖(S : Op L) - 1‖ ≤ 4 * (2 : ℝ) ^ F.card * ν / δ := by
  obtain ⟨U, hU, ⟨d, hd⟩, hn⟩ := exists_sector_unitary F e V hV hF δ ν hδ hgap hν hνδ
  refine ⟨HeavyTail.blockUnit c i U, controlled_blockOp c i F hU, ⟨d, ?_⟩, ?_⟩
  · rw [HeavyTail.blockUnit_coe, HeavyTail.star_blockOp, ← WeakLink.blockOp_mul,
      ← WeakLink.blockOp_mul, hd, WeakLink.blockOp_diagonal]
  · rw [HeavyTail.blockUnit_coe, ← WeakLink.blockOp_one c i, ← HeavyTail.blockOp_sub]
    exact (HeavyTail.norm_blockOp_le c i _).trans hn

end Window

end BoundedMBL
