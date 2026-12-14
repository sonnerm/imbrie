import imbrie.ext.heavy_tail.Chain
import imbrie.ext.heavy_tail.Localized
import imbrie.ext.weak_link.Locality

/-!
# Splitting the chain at a classical site

The two pieces `[0, c]` and `[c, n)` share the site `c`. They are embedded with two different
compositions of `n`. Operators on the two pieces commute when both are diagonal at `c`.
-/

open MBL Matrix

noncomputable section

namespace HeavyTail

open WeakLink (blockOp blockOp_siteOp blockOp_commute exists_embedding_eq)

variable {n : ℕ} (c : Composition n)

theorem index_eq_iff (i : Fin c.length) (x : Fin n) :
    c.index x = i ↔ c.sizeUpTo i ≤ x.val ∧ x.val < c.sizeUpTo i + c.blocksFun i := by
  rw [eq_comm, ← c.mem_range_embedding_iff', c.mem_range_embedding_iff, Nat.succ_eq_add_one,
    c.sizeUpTo_succ']

theorem blockOp_commute_siteOp (i : Fin c.length) (X : Op (c.blocksFun i)) (y : Fin n)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) (hy : c.index y ≠ i) :
    Commute (blockOp c i X) (siteOp y Q) := by
  obtain ⟨j, k, rfl⟩ := exists_embedding_eq c y
  rw [c.index_embedding] at hy
  rw [← blockOp_siteOp]
  exact blockOp_commute c (Ne.symm hy) _ _

/-- The sites of a block. -/
def blockSites (i : Fin c.length) : Finset (Fin n) := Finset.univ.filter fun x => c.index x = i

theorem localize_blockOp (i : Fin c.length) (X : Op (c.blocksFun i)) :
    localize (blockSites c i) (blockOp c i X) = blockOp c i X :=
  WeakLink.localize_eq_of_commute _ _ fun y hy Q =>
    blockOp_commute_siteOp c i X y Q (by simpa [blockSites] using hy)

/-- An operator commuting with `σ^z_j` has no matrix elements between configurations that
differ at `j`. -/
theorem apply_eq_zero_of_commute_z {n : ℕ} (M : Op n) (j : Fin n)
    (h : Commute M (siteOp j (pauli 2))) (s t : Config n) (hst : s j ≠ t j) : M s t = 0 := by
  rw [Anderson.siteOp_pauli_two] at h
  have h1 := congrFun (congrFun h.eq s) t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
  have hz : Anderson.zsign (s j) = -Anderson.zsign (t j) := by
    generalize s j = a at hst
    generalize t j = b at hst
    fin_cases a <;> fin_cases b <;> simp [Anderson.zsign] at hst ⊢
  rw [hz] at h1
  have h2 : M s t * (Anderson.zsign (t j) * Anderson.zsign (t j)) = 0 := by
    linear_combination (Anderson.zsign (t j) / 2) * h1
  rwa [Anderson.zsign_mul_self, mul_one] at h2

theorem commute_z_of_apply {n : ℕ} (M : Op n) (j : Fin n)
    (h : ∀ s t : Config n, s j ≠ t j → M s t = 0) : Commute M (siteOp j (pauli 2)) := by
  rw [Anderson.siteOp_pauli_two]
  ext s t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hst : s j = t j
  · rw [hst, mul_comm]
  · rw [h s t hst, zero_mul, mul_zero]

/-- Operators on two pieces commute when both are diagonal on the common sites. -/
theorem blockOp_commute_overlap (cL : Composition n) (iL : Fin cL.length) (cR : Composition n)
    (iR : Fin cR.length) (X : Op (cL.blocksFun iL)) (Y : Op (cR.blocksFun iR))
    (h : ∀ j : Fin n, cL.index j = iL → cR.index j = iR →
      Commute (blockOp cL iL X) (siteOp j (pauli 2)) ∧
        Commute (blockOp cR iR Y) (siteOp j (pauli 2))) :
    Commute (blockOp cL iL X) (blockOp cR iR Y) :=
  commute_of_localized (blockSites cL iL) (blockSites cR iR) _ _ (localize_blockOp cL iL X)
    (localize_blockOp cR iR Y)
    (fun j hj hj' s t hst => apply_eq_zero_of_commute_z _ j
      (h j (by simpa [blockSites] using hj) (by simpa [blockSites] using hj')).1 s t hst)
    (fun j hj hj' s t hst => apply_eq_zero_of_commute_z _ j
      (h j (by simpa [blockSites] using hj) (by simpa [blockSites] using hj')).2 s t hst)

theorem blockOp_siteT (i : Fin c.length) (F : ℕ → ℝ) (k : ℕ) (hk : k < c.blocksFun i) :
    blockOp c i (siteT (c.blocksFun i) (fun j => F (c.sizeUpTo i + j)) k) =
      siteT n F (c.sizeUpTo i + k) := by
  have hn : c.sizeUpTo i + k < n := by
    have := (c.embedding i ⟨k, hk⟩).isLt
    rwa [Composition.coe_embedding] at this
  have e : c.embedding i ⟨k, hk⟩ = ⟨c.sizeUpTo i + k, hn⟩ := Fin.ext (c.coe_embedding _ _)
  simp only [siteT, hk, hn, ↓reduceDIte]
  rw [WeakLink.blockOp_smul, blockOp_siteOp, e]

theorem blockOp_bondT (i : Fin c.length) (A B : ℕ → ℝ) (k : ℕ) (hk : k + 1 < c.blocksFun i) :
    blockOp c i (bondT (c.blocksFun i) (fun j => A (c.sizeUpTo i + j))
      (fun j => B (c.sizeUpTo i + j)) k) = bondT n A B (c.sizeUpTo i + k) := by
  have hn : c.sizeUpTo i + k + 1 < n := by
    have := (c.embedding i ⟨k + 1, hk⟩).isLt
    rwa [Composition.coe_embedding] at this
  have e0 : c.embedding i ⟨k, by omega⟩ = ⟨c.sizeUpTo i + k, by omega⟩ :=
    Fin.ext (c.coe_embedding _ _)
  have e1 : c.embedding i ⟨k + 1, hk⟩ = ⟨c.sizeUpTo i + k + 1, hn⟩ :=
    Fin.ext (c.coe_embedding _ _)
  simp only [bondT, hk, hn, ↓reduceDIte]
  rw [WeakLink.blockOp_mul, blockOp_siteOp, blockOp_siteOp, e0, e1]
  rfl

/-- A chain on a block, as an operator on the whole chain. -/
theorem blockOp_chain (i : Fin c.length) (F A B : ℕ → ℝ) :
    blockOp c i (chain (c.blocksFun i) (fun j => F (c.sizeUpTo i + j))
        (fun j => A (c.sizeUpTo i + j)) (fun j => B (c.sizeUpTo i + j))) =
      ∑ k ∈ Finset.range (c.blocksFun i), (siteT n F (c.sizeUpTo i + k) +
        if k + 1 < c.blocksFun i then bondT n A B (c.sizeUpTo i + k) else 0) := by
  rw [chain, WeakLink.blockOp_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [WeakLink.blockOp_add, blockOp_siteT c i F k (Finset.mem_range.mp hk)]
  congr 1
  split_ifs with h
  · exact blockOp_bondT c i A B k h
  · simp only [bondT, h, ↓reduceDIte, WeakLink.blockOp_zero]

theorem exists_left_block (n w : ℕ) (hw : 0 < w) (hwn : w < n) :
    ∃ (c : Composition n) (i : Fin c.length), c.sizeUpTo i = 0 ∧ c.blocksFun i = w := by
  refine ⟨⟨[w, n - w], ?_, ?_⟩, ⟨0, ?_⟩, ?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · simp only [List.sum_cons, List.sum_nil]
    omega
  · simp [Composition.length]
  · simp
  · simp [Composition.blocksFun]

theorem exists_right_block (n p : ℕ) (hp : 0 < p) (hpn : p < n) :
    ∃ (c : Composition n) (i : Fin c.length), c.sizeUpTo i = p ∧ c.blocksFun i = n - p := by
  refine ⟨⟨[p, n - p], ?_, ?_⟩, ⟨1, ?_⟩, ?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · simp only [List.sum_cons, List.sum_nil]
    omega
  · simp [Composition.length]
  · simp [Composition.sizeUpTo]
  · simp [Composition.blocksFun]

/-- The chain is the sum of the chains on `[0, c]` and on `[c, n)`. The site `c` is counted
once with its own field and once with an arbitrary field `κ`. -/
theorem chain_split (n c : ℕ) (hcn : c + 1 < n) (F A B : ℕ → ℝ) (κ : ℝ)
    (cL : Composition n) (iL : Fin cL.length) (hL0 : cL.sizeUpTo iL = 0)
    (hLw : cL.blocksFun iL = c + 1)
    (cR : Composition n) (iR : Fin cR.length) (hR0 : cR.sizeUpTo iR = c)
    (hRw : cR.blocksFun iR = n - c) :
    chain n F A B =
      blockOp cL iL (chain (cL.blocksFun iL) (fun j => if j = c then κ else F j) A B) +
      blockOp cR iR (chain (cR.blocksFun iR) (fun j => F (c + j)) (fun j => A (c + j))
        (fun j => B (c + j))) - siteT n (fun _ => κ) c := by
  have hsite (G G' : ℕ → ℝ) (k : ℕ) (h : G k = G' k) : siteT n G k = siteT n G' k := by
    unfold siteT
    split_ifs
    · rw [h]
    · rfl
  have e1 := blockOp_chain cL iL (fun j => if j = c then κ else F j) A B
  simp only [hL0, zero_add] at e1
  have e2 := blockOp_chain cR iR F A B
  simp only [hR0] at e2
  rw [e1, e2, hLw, hRw, Finset.sum_range_succ]
  have hr : Finset.range n = Finset.range (c + (n - c)) := by
    congr 1
    omega
  rw [chain, hr, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range c, (siteT n (fun j => if j = c then κ else F j) k +
      if k + 1 < c + 1 then bondT n A B k else 0) =
      ∑ k ∈ Finset.range c, (siteT n F k + bondT n A B k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [hsite _ F k (by simp only [show k ≠ c by omega, ↓reduceIte])]
    simp only [show k + 1 < c + 1 by omega, ↓reduceIte]
  have h2 : (siteT n (fun j => if j = c then κ else F j) c +
      if c + 1 < c + 1 then bondT n A B c else 0) = siteT n (fun _ => κ) c := by
    rw [hsite _ (fun _ => κ) c (by simp only [↓reduceIte])]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
  have h3 : ∑ k ∈ Finset.range (n - c), (siteT n F (c + k) +
      if k + 1 < n - c then bondT n A B (c + k) else 0) =
      ∑ k ∈ Finset.range (n - c), (siteT n F (c + k) + bondT n A B (c + k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    split_ifs with h
    · rfl
    · simp only [bondT, show ¬ c + k + 1 < n by omega, ↓reduceDIte]
  rw [h1, h2, h3]
  abel

end HeavyTail
