import imbrie.ext.weak_link.Tensor

/-!
Decomposition of the chain Hamiltonian along a `Composition`: the sum of the block
Hamiltonians plus the terms of the bonds that join different blocks.
-/

open MBL Matrix

noncomputable section

namespace WeakLink

variable {L : ℕ} (c : Composition L)

/-- The field term of the site `x`. -/
private def siteTerm (L : ℕ) (f : ℕ → Fin 3 → ℝ) (x : Fin L) : Op L :=
  ∑ α : Fin 3, (f x.val α : ℂ) • siteOp x (pauli α)

private theorem chainHam_eq (f : ℕ → Fin 3 → ℝ) (cc : ℕ → ℝ) (e : ℕ → Fin 3 → ℝ) :
    chainHam L f cc e = ∑ x : Fin L, (siteTerm L f x + bondTerm L cc e x.val) := rfl

/-- A block Hamiltonian, as an operator on the chain: the field terms of the sites of the
block and the terms of the bonds inside the block. -/
private theorem blockOp_chainHam (f : ℕ → Fin 3 → ℝ) (cc : ℕ → ℝ) (e : ℕ → Fin 3 → ℝ)
    (i : Fin c.length) :
    blockOp c i (chainHam (c.blocksFun i) (fun k => f (c.sizeUpTo i + k))
        (fun k => cc (c.sizeUpTo i + k)) (fun k => e (c.sizeUpTo i + k))) =
      ∑ k : Fin (c.blocksFun i), (siteTerm L f (c.embedding i k) +
        if k.val + 1 < c.blocksFun i then bondTerm L cc e (c.embedding i k).val else 0) := by
  rw [chainHam, blockOp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [blockOp_add, blockOp_sum, siteTerm]
  congr 1
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [blockOp_smul, blockOp_siteOp, Composition.coe_embedding]
  · by_cases h : k.val + 1 < c.blocksFun i
    · have hL : (c.embedding i k).val + 1 < L := by
        have := (c.embedding i ⟨k.val + 1, h⟩).isLt
        rw [Composition.coe_embedding] at this ⊢
        simpa [add_assoc] using this
      have e1 : c.embedding i ⟨k.val + 1, h⟩ = ⟨(c.embedding i k).val + 1, hL⟩ := by
        apply Fin.ext
        simp [Composition.coe_embedding, add_assoc]
      simp only [h, ↓reduceDIte, ↓reduceIte, bondTerm, hL]
      rw [blockOp_smul, blockOp_sum]
      simp only [blockOp_smul, blockOp_mul, blockOp_siteOp, e1, Fin.eta,
        ← Composition.coe_embedding]
    · simp only [h, ↓reduceDIte, ↓reduceIte, blockOp_zero]

open Classical in
/-- The bond after a site is inside the block of the site unless it joins two blocks. -/
private theorem bond_split (cc : ℕ → ℝ) (e : ℕ → Fin 3 → ℝ) (i : Fin c.length)
    (k : Fin (c.blocksFun i)) :
    (if k.val + 1 < c.blocksFun i then bondTerm L cc e (c.embedding i k).val else 0) =
      bondTerm L cc e (c.embedding i k).val -
        (if ∃ h : (c.embedding i k).val + 1 < L,
            c.index (c.embedding i k) ≠ c.index ⟨(c.embedding i k).val + 1, h⟩
          then bondTerm L cc e (c.embedding i k).val else 0) := by
  by_cases h : k.val + 1 < c.blocksFun i
  · have hP : ¬ ∃ h' : (c.embedding i k).val + 1 < L,
        c.index (c.embedding i k) ≠ c.index ⟨(c.embedding i k).val + 1, h'⟩ := by
      rintro ⟨h', hne⟩
      apply hne
      have e1 : (⟨(c.embedding i k).val + 1, h'⟩ : Fin L) = c.embedding i ⟨k.val + 1, h⟩ := by
        apply Fin.ext
        simp [Composition.coe_embedding, add_assoc]
      rw [e1, c.index_embedding, c.index_embedding]
    simp only [h, hP, ↓reduceIte, sub_zero]
  · by_cases hL : (c.embedding i k).val + 1 < L
    · have hP : ∃ h' : (c.embedding i k).val + 1 < L,
          c.index (c.embedding i k) ≠ c.index ⟨(c.embedding i k).val + 1, h'⟩ := by
        refine ⟨hL, ?_⟩
        rw [c.index_embedding]
        intro heq
        have hmem : (⟨(c.embedding i k).val + 1, hL⟩ : Fin L) ∈ Set.range (c.embedding i) :=
          c.mem_range_embedding_iff'.2 heq
        obtain ⟨k', hk'⟩ := hmem
        have hv := congrArg Fin.val hk'
        simp only [Composition.coe_embedding] at hv
        have := k'.isLt
        omega
      simp only [h, hP, ↓reduceIte, sub_self]
    · have hb : bondTerm L cc e (c.embedding i k).val = 0 := by
        simp only [bondTerm, hL, ↓reduceDIte]
      simp only [hb, ite_self, sub_zero]

/-- A sum over the sites of the chain, organized by blocks. -/
private theorem sum_blocks {M : Type*} [AddCommMonoid M] (G : Fin L → M) :
    ∑ i : Fin c.length, ∑ k : Fin (c.blocksFun i), G (c.embedding i k) = ∑ x, G x := by
  rw [← Fintype.sum_sigma' (fun i k => G (c.embedding i k))]
  exact Equiv.sum_comp c.blocksFinEquiv G

open Classical in
/-- Along a composition, the chain Hamiltonian is the sum of the block Hamiltonians plus
the terms of the bonds that join different blocks. -/
theorem chainHam_decompose {L : ℕ} (c : Composition L) (f : ℕ → Fin 3 → ℝ) (cc : ℕ → ℝ)
    (e : ℕ → Fin 3 → ℝ) :
    chainHam L f cc e =
      (∑ i : Fin c.length, blockOp c i
        (chainHam (c.blocksFun i) (fun k => f (c.sizeUpTo i + k))
          (fun k => cc (c.sizeUpTo i + k)) (fun k => e (c.sizeUpTo i + k)))) +
      ∑ j : Fin L,
        (if ∃ h : j.val + 1 < L, c.index j ≠ c.index ⟨j.val + 1, h⟩
          then bondTerm L cc e j.val else 0) := by
  rw [chainHam_eq]
  simp only [blockOp_chainHam, bond_split]
  rw [sum_blocks c (fun x => siteTerm L f x + (bondTerm L cc e x.val -
      if ∃ h : x.val + 1 < L, c.index x ≠ c.index ⟨x.val + 1, h⟩
        then bondTerm L cc e x.val else 0)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  abel
end WeakLink
