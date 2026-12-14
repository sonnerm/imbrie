import imbrie.ext.weak_link.Chain

/-!
Algebra of tensor products of block operators along a `Composition`:
multiplicativity of `tensor`, the algebraic properties of `blockOp`, and the identification of
a single-site operator inside a block with the single-site operator of the chain.
-/

open MBL Matrix

noncomputable section

namespace WeakLink

variable {L : ℕ} (c : Composition L)

/-- Configurations of the chain are families of block configurations. -/
def blockEquiv : Config L ≃ (∀ i : Fin c.length, Config (c.blocksFun i)) where
  toFun s i := blockRes c i s
  invFun f x := f (c.blocksFinEquiv.symm x).1 (c.blocksFinEquiv.symm x).2
  left_inv s := by
    funext x
    change s (c.blocksFinEquiv (c.blocksFinEquiv.symm x)) = s x
    rw [Equiv.apply_symm_apply]
  right_inv f := by
    funext i k
    change f (c.blocksFinEquiv.symm (c.blocksFinEquiv ⟨i, k⟩)).1
      (c.blocksFinEquiv.symm (c.blocksFinEquiv ⟨i, k⟩)).2 = f i k
    rw [Equiv.symm_apply_apply]

theorem blockEquiv_apply (s : Config L) (i : Fin c.length) : blockEquiv c s i = blockRes c i s :=
  rfl

/-- Every site lies in exactly one block. -/
theorem exists_embedding_eq (x : Fin L) :
    ∃ (i : Fin c.length) (k : Fin (c.blocksFun i)), c.embedding i k = x :=
  ⟨c.index x, c.invEmbedding x, c.embedding_comp_inv x⟩

theorem embedding_block_unique {i j : Fin c.length} {k : Fin (c.blocksFun i)}
    {k' : Fin (c.blocksFun j)} (h : c.embedding i k = c.embedding j k') : i = j := by
  rw [← c.index_embedding i k, h, c.index_embedding]

/-- Two different configurations differ on some block. -/
private theorem exists_blockRes_ne {s t : Config L} (h : s ≠ t) :
    ∃ i, blockRes c i s ≠ blockRes c i t := by
  by_contra H
  apply h
  apply (blockEquiv c).injective
  funext i
  by_contra hi
  exact H ⟨i, hi⟩

theorem tensor_mul (x y : ∀ i : Fin c.length, Op (c.blocksFun i)) :
    tensor c x * tensor c y = tensor c (fun i => x i * y i) := by
  ext s t
  simp only [tensor, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [← Finset.prod_mul_distrib]
  exact Fintype.sum_equiv (blockEquiv c) _ _ (fun u => rfl)

theorem tensor_diagonal (d : ∀ i : Fin c.length, Config (c.blocksFun i) → ℂ) :
    tensor c (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun s => ∏ i, d i (blockRes c i s)) := by
  ext s t
  simp only [tensor, Matrix.of_apply]
  by_cases h : s = t
  · subst h
    simp
  · obtain ⟨i, hi⟩ := exists_blockRes_ne c h
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem tensor_one : tensor c (fun i => (1 : Op (c.blocksFun i))) = 1 := by
  have h := tensor_diagonal c (fun i _ => (1 : ℂ))
  simpa using h

theorem star_tensor (x : ∀ i : Fin c.length, Op (c.blocksFun i)) :
    star (tensor c x) = tensor c (fun i => star (x i)) := by
  ext s t
  simp only [tensor, Matrix.star_apply, Matrix.of_apply]
  exact map_prod (starRingEnd ℂ) _ _

/-- Entries of a block operator: the factor of the block times the identity elsewhere. -/
theorem blockOp_apply (i : Fin c.length) (x : Op (c.blocksFun i)) (s t : Config L) :
    blockOp c i x s t = x (blockRes c i s) (blockRes c i t) *
      ∏ j ∈ Finset.univ.erase i, (1 : Op (c.blocksFun j)) (blockRes c j s) (blockRes c j t) := by
  simp only [blockOp, tensor, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- If `s` and `t` differ on a block other than `i`, the identity factors off `i` vanish. -/
private theorem prod_erase_eq_zero {i j : Fin c.length} (hji : j ≠ i) {s t : Config L}
    (hj : blockRes c j s ≠ blockRes c j t) :
    ∏ l ∈ Finset.univ.erase i, (1 : Op (c.blocksFun l)) (blockRes c l s) (blockRes c l t) = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) (Matrix.one_apply_ne hj)

private theorem siteOp_apply' {m : ℕ} (i : Fin m) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : Config m) :
    siteOp i A s t = if ∀ j, j ≠ i → s j = t j then A (s i) (t i) else 0 := rfl

private theorem ite_of_holds {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  simp only [h, ↓reduceIte]

theorem blockOp_one (i : Fin c.length) : blockOp c i 1 = 1 := by
  rw [blockOp, Function.update_eq_self i (fun j => (1 : Op (c.blocksFun j)))]
  exact tensor_one c

theorem blockOp_mul (i : Fin c.length) (x y : Op (c.blocksFun i)) :
    blockOp c i (x * y) = blockOp c i x * blockOp c i y := by
  rw [blockOp, blockOp, blockOp, tensor_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem blockOp_add (i : Fin c.length) (x y : Op (c.blocksFun i)) :
    blockOp c i (x + y) = blockOp c i x + blockOp c i y := by
  ext s t
  simp only [Matrix.add_apply, blockOp_apply, add_mul]

theorem blockOp_smul (i : Fin c.length) (a : ℂ) (x : Op (c.blocksFun i)) :
    blockOp c i (a • x) = a • blockOp c i x := by
  ext s t
  simp only [Matrix.smul_apply, blockOp_apply, smul_eq_mul, mul_assoc]

theorem blockOp_zero (i : Fin c.length) : blockOp c i 0 = 0 := by
  ext s t
  simp only [Matrix.zero_apply, blockOp_apply, zero_mul]

theorem blockOp_sum {ι : Type*} (S : Finset ι) (i : Fin c.length)
    (x : ι → Op (c.blocksFun i)) :
    blockOp c i (∑ k ∈ S, x k) = ∑ k ∈ S, blockOp c i (x k) := by
  ext s t
  simp only [Matrix.sum_apply, blockOp_apply, Finset.sum_mul]

theorem blockOp_diagonal (i : Fin c.length) (d : Config (c.blocksFun i) → ℂ) :
    blockOp c i (Matrix.diagonal d) = Matrix.diagonal (fun s => d (blockRes c i s)) := by
  ext s t
  rw [blockOp_apply]
  by_cases h : s = t
  · subst h
    simp
  · rw [Matrix.diagonal_apply_ne _ h]
    by_cases hi : blockRes c i s = blockRes c i t
    · obtain ⟨j, hj⟩ := exists_blockRes_ne c h
      have hji : j ≠ i := fun e => hj (e ▸ hi)
      rw [prod_erase_eq_zero c hji hj, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ hi, zero_mul]

theorem blockOp_siteOp (i : Fin c.length) (k : Fin (c.blocksFun i))
    (P : Matrix (Fin 2) (Fin 2) ℂ) :
    blockOp c i (siteOp k P) = siteOp (c.embedding i k) P := by
  ext s t
  rw [blockOp_apply, siteOp_apply', siteOp_apply']
  by_cases H : ∀ x, x ≠ c.embedding i k → s x = t x
  · have h1 : ∀ k', k' ≠ k → blockRes c i s k' = blockRes c i t k' := fun k' hk' =>
      H _ (fun e => hk' ((c.embedding i).injective e))
    have h2 : ∀ j ∈ Finset.univ.erase i,
        (1 : Op (c.blocksFun j)) (blockRes c j s) (blockRes c j t) = 1 := by
      intro j hj
      have : blockRes c j s = blockRes c j t := by
        funext k'
        exact H _ (fun e => Finset.ne_of_mem_erase hj (embedding_block_unique c e))
      rw [this, Matrix.one_apply_eq]
    rw [Finset.prod_eq_one h2, mul_one]
    exact (ite_of_holds h1 _ _).trans (ite_of_holds H _ _).symm
  · simp only [H, ↓reduceIte]
    rw [not_forall] at H
    obtain ⟨x, hx⟩ := H
    rw [Classical.not_imp] at hx
    obtain ⟨hxne, hst⟩ := hx
    obtain ⟨j, k', rfl⟩ := exists_embedding_eq c x
    by_cases hj : j = i
    · subst hj
      have hk : k' ≠ k := fun e => hxne (e ▸ rfl)
      have : ¬ ∀ k'', k'' ≠ k → blockRes c j s k'' = blockRes c j t k'' :=
        fun h => hst (h k' hk)
      simp only [this, ↓reduceIte, zero_mul]
    · have hne : blockRes c j s ≠ blockRes c j t := fun e => hst (congrFun e k')
      rw [prod_erase_eq_zero c hj hne, mul_zero]

theorem blockOp_commute {i j : Fin c.length} (hij : i ≠ j)
    (x : Op (c.blocksFun i)) (y : Op (c.blocksFun j)) :
    Commute (blockOp c i x) (blockOp c j y) := by
  change blockOp c i x * blockOp c j y = blockOp c j y * blockOp c i x
  rw [blockOp, blockOp, tensor_mul, tensor_mul]
  congr 1
  funext l
  by_cases h : l = i
  · subst h
    simp [Function.update_of_ne hij]
  · by_cases h' : l = j
    · subst h'
      simp [Function.update_of_ne h]
    · simp [Function.update_of_ne h, Function.update_of_ne h']

/-- Conjugating a block operator by a tensor product of unitaries. -/
theorem tensor_conj_blockOp (u : ∀ i : Fin c.length, Op (c.blocksFun i))
    (hu : ∀ i, u i * star (u i) = 1) (i : Fin c.length) (x : Op (c.blocksFun i)) :
    tensor c u * blockOp c i x * star (tensor c u) = blockOp c i (u i * x * star (u i)) := by
  rw [star_tensor, blockOp, tensor_mul, tensor_mul, blockOp]
  congr 1
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Function.update_of_ne h, hu]
end WeakLink
