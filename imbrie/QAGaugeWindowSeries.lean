import imbrie.QAGaugeWindowCount

/-! # Summing shells with connector weights

Use the weighted sum over connectors. Each
shell contributes either no connector, one, or an ordered pair.
The range of the two endpoint labels is accounted for first.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset PX

namespace QAGauge

variable {L : ℕ}

def shellFactor (u : ℝ) := 2 * (1 + (u + u^2))

def connectorSum (X : State L) (i : X.ord.idx) (w : X.aIdx → ℝ) :=
  ∑ j ∈ Weak.conn X i, (lengths X j : ℝ) * w j

theorem shell_total (X : State L) (i : X.ord.idx) (s : Finset (ShellIx X.aIdx))
    (hs : s ⊆ Weak.shells X i) (f : ShellIx X.aIdx → ℝ)
    (w : X.aIdx → ℝ) (hw : ∀ j, 0 ≤ w j)
    {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t ∈ s, f t ≤ M * (t.conns.map w).prod) :
    ∑ t ∈ s, f t ≤ M * shellFactor (connectorSum X i w) := by
  let C := Weak.conn X i
  let F := fun j => (lengths X j : ℝ) * w j
  let S : Finset (List X.aIdx) :=
    insert [] ((C.image fun j => [j]) ∪ ((C ×ˢ C).image fun z => [z.1,z.2]))
  have hmem : ∀ t ∈ s, t.conns ∈ S := by
    intro t ht
    have hsub : ∀ j ∈ t.conns, j ∈ C := fun _ hj => conns_mem (hs ht) hj
    have ha : ∀ j, j ∈ C → [j] ∈ S := fun j hj => mem_insert_of_mem
      (mem_union_left _ (mem_image.2 ⟨j,hj,rfl⟩))
    have hb : ∀ j k, j ∈ C → k ∈ C → [j,k] ∈ S := fun j k hj hk => mem_insert_of_mem
      (mem_union_right _ (mem_image.2 ⟨(j,k),mem_product.2 ⟨hj,hk⟩,rfl⟩))
    cases t with
    | base => exact mem_insert_self ..
    | oneL _ j | oneR _ j | mixD _ _ j => exact ha _ (hsub j (by simp [ShellIx.conns]))
    | mixBC _ _ j k | mixBE _ _ j k =>
      exact hb _ _ (hsub j (by simp [ShellIx.conns])) (hsub k (by simp [ShellIx.conns]))
  have hsum : ∑ c ∈ S, (c.map F).prod = 1 + (connectorSum X i w + (connectorSum X i w)^2) := by
    unfold S
    rw [sum_insert, sum_union, sum_image, sum_image]
    · simp only [List.map_nil,List.map_cons,List.prod_nil,List.prod_cons,mul_one]
      rw [sum_product,sq]
      change 1 + (_ + _) = 1 + ((∑ i ∈ C, F i) + (∑ i ∈ C, F i) * (∑ i ∈ C, F i))
      simp_rw [← Finset.mul_sum,← Finset.sum_mul]
    · intro a _ b _ hab
      simpa [Prod.ext_iff] using hab
    · intro a _ b _ hab
      simpa using hab
    · rw [disjoint_left]
      intro c h1 h2
      obtain ⟨j,_,rfl⟩ := mem_image.1 h1
      obtain ⟨z,_,hz⟩ := mem_image.1 h2
      simp at hz
    · simp only [mem_union, mem_image, not_or, not_exists, not_and]
      exact ⟨fun _ _ h => List.cons_ne_nil _ _ h, fun _ _ h => List.cons_ne_nil _ _ h⟩
  rw [← sum_fiberwise_of_maps_to hmem,shellFactor,← hsum,← mul_assoc, mul_sum]
  refine sum_le_sum fun c hc => ?_
  clear hc
  have he : (c.map F).prod = ((c.map (lengths X)).prod : ℕ) * (c.map w).prod := by
    induction c with
    | nil => simp
    | cons a c ih =>
      rw [List.map_cons,List.prod_cons,ih]
      simp only [List.map_cons,List.prod_cons,Nat.cast_mul,F]
      ring
  have hm : 0 ≤ (c.map w).prod := List.prod_nonneg fun _ hy => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.1 hy
    exact hw a
  have hn : ((s.filter fun t => t.conns = c).card : ℝ) ≤ 2 * ((c.map (lengths X)).prod : ℕ) := by
    have h1 : (s.filter fun t => t.conns = c).card ≤ 2 * (c.map (lengths X)).prod :=
      (card_le_card (filter_subset_filter _ hs)).trans (shell_count X i c)
    exact_mod_cast h1
  refine (sum_le_sum (g := fun _ => M * (c.map w).prod) (fun t ht => ?_)).trans ?_
  · obtain ⟨ht1,rfl⟩ := mem_filter.1 ht
    exact hf _ ht1
  rw [sum_const,nsmul_eq_mul,he]
  exact (mul_le_mul_of_nonneg_right hn (mul_nonneg hM hm)).trans_eq (by ring)

end QAGauge
