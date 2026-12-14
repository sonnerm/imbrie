import imbrie.QRM7W10S

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRM7

lemma w10a_div (x s : ℕ) (hs : 0 < s) : x / s * s ≤ x ∧ x < x / s * s + s := by
  have h1 := Nat.div_add_mod x s
  have h2 := Nat.mod_lt x hs
  rw [Nat.mul_comm] at h1
  constructor <;> omega

lemma w10a_exists_k (s p a a' : ℕ) (hs : 0 < s) (h1 : a ≤ p) (h2 : p ≤ a') (h3 : s ≤ a' - a) :
    ∃ k, a ≤ k * s ∧ k * s ≤ a' ∧ p < k * s + s ∧ k * s < p + s := by
  by_cases h : s ≤ p - a
  · obtain ⟨d1, d2⟩ := w10a_div p s hs
    exact ⟨p / s, by omega, by omega, by omega, by omega⟩
  · obtain ⟨d1, d2⟩ := w10a_div (a + s - 1) s hs
    exact ⟨(a + s - 1) / s, by omega, by omega, by omega, by omega⟩

lemma w10a_k_range (s P W k : ℕ) (hs : 0 < s) (h1 : P < k * s + s) (h2 : k * s < P + W + s) :
    P / s ≤ k ∧ k ≤ (P + W) / s + 1 := by
  constructor
  · have : P / s < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul hs]
      nlinarith
    omega
  · by_contra hc
    have h3 : ((P + W) / s + 2) * s ≤ k * s := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨d1, d2⟩ := w10a_div (P + W) s hs
    rw [Nat.add_mul] at h3
    omega

lemma w10a_count {α β : Type} (V : Finset α) (g : α → ℕ) (c : α → β) (p : α → ℕ)
    (hull : α → ℕ → Prop) (P0 W : β → ℕ) (u : β) (n : ℕ)
    (hP : ∀ v ∈ V, P0 (c v) ≤ p v ∧ p v ≤ P0 (c v) + W (c v))
    (hH : ∀ v ∈ V, ∃ a a' : ℕ, a ≤ p v ∧ p v ≤ a' ∧ (g v + 3) / 4 ≤ a' - a ∧
      ∀ u, a ≤ u → u ≤ a' → hull v u)
    (h18 : ∀ u b : ℕ, (V.filter fun v => Nat.log 2 (g v) = b ∧ hull v u).card ≤ 18)
    (hg : ∀ v ∈ V, 144 < g v) :
    (V.filter fun v => c v = u ∧ Nat.log 2 (g v) = n + 2).card ≤ 18 * (W u / 2 ^ n + 3) := by
  have hs : 0 < 2 ^ n := by positivity
  generalize hsdef : 2 ^ n = s at hs ⊢
  have hsub : (V.filter fun v => c v = u ∧ Nat.log 2 (g v) = n + 2) ⊆
      (Finset.Icc (P0 u / s) ((P0 u + W u) / s + 1)).biUnion
        (fun k => V.filter fun v => Nat.log 2 (g v) = n + 2 ∧ hull v (k * s)) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hvV, hcu, hlog⟩ := hv
    obtain ⟨a, a', ha, ha', hlen, hh⟩ := hH v hvV
    obtain ⟨hP1, hP2⟩ := hP v hvV
    rw [hcu] at hP1 hP2
    have hge : 2 ^ (n + 2) ≤ g v := by
      have := Nat.pow_log_le_self 2 (x := g v) (by have := hg v hvV; omega)
      rwa [hlog] at this
    have h4 : 2 ^ (n + 2) = 4 * s := by rw [pow_add, hsdef]; ring
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := w10a_exists_k s (p v) a a' hs ha ha' (by omega)
    have hr := w10a_k_range s (P0 u) (W u) k hs (by omega) (by omega)
    rw [Finset.mem_biUnion]
    exact ⟨k, Finset.mem_Icc.2 hr, Finset.mem_filter.2 ⟨hvV, hlog, hh _ hk1 hk2⟩⟩
  have hK : (Finset.Icc (P0 u / s) ((P0 u + W u) / s + 1)).card ≤ W u / s + 3 := by
    rw [Nat.card_Icc]
    have h2 : (P0 u + W u) / s ≤ P0 u / s + W u / s + 1 := by
      obtain ⟨e1, e2⟩ := w10a_div (P0 u + W u) s hs
      obtain ⟨f1, f2⟩ := w10a_div (P0 u) s hs
      obtain ⟨h1, h2⟩ := w10a_div (W u) s hs
      by_contra hc
      have : (P0 u / s + W u / s + 2) * s ≤ ((P0 u + W u) / s) * s :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.add_mul] at this
      omega
    generalize P0 u / s = x at *
    generalize W u / s = d at *
    generalize (P0 u + W u) / s = y at *
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ (Finset.Icc (P0 u / s) ((P0 u + W u) / s + 1)).card • 18 :=
        Finset.sum_le_card_nsmul _ _ _ (fun k _ => by
          have := h18 (k * s) (n + 2)
          simpa using this)
    _ ≤ 18 * (W u / s + 3) := by
        rw [smul_eq_mul]; nlinarith

lemma w10a_bin {α β : Type} (V : Finset α) (g : α → ℕ) (c : α → β) (p : α → ℕ)
    (hull : α → ℕ → Prop) (P0 W : β → ℕ) (u : β) (b : ℕ) (hb : 2 ≤ b)
    (hP : ∀ v ∈ V, P0 (c v) ≤ p v ∧ p v ≤ P0 (c v) + W (c v))
    (hH : ∀ v ∈ V, ∃ a a' : ℕ, a ≤ p v ∧ p v ≤ a' ∧ (g v + 3) / 4 ≤ a' - a ∧
      ∀ u, a ≤ u → u ≤ a' → hull v u)
    (h18 : ∀ u b : ℕ, (V.filter fun v => Nat.log 2 (g v) = b ∧ hull v u).card ≤ 18)
    (hg : ∀ v ∈ V, 144 < g v) :
    ∑ v ∈ V.filter (fun v => c v = u ∧ Nat.log 2 (g v) = b), g v ≤ 144 * W u + 108 * 2 ^ b := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 2 := ⟨b - 2, by omega⟩
  have hcard := w10a_count V g c p hull P0 W u n hP hH h18 hg
  have hs : 0 < 2 ^ n := by positivity
  have h8 : ∀ v ∈ V.filter (fun v => c v = u ∧ Nat.log 2 (g v) = n + 2), g v ≤ 8 * 2 ^ n := by
    intro v hv
    rw [Finset.mem_filter] at hv
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (g v)
    rw [hv.2.2] at this
    have h : 2 ^ (n + 2).succ = 8 * 2 ^ n := by rw [Nat.succ_eq_add_one, pow_succ, pow_add]; ring
    omega
  have h1 := Finset.sum_le_card_nsmul _ _ _ h8
  generalize hsdef : 2 ^ n = s at *
  have h4 : 2 ^ (n + 2) = 4 * s := by rw [pow_add, hsdef]; ring
  rw [h4]
  obtain ⟨d1, d2⟩ := w10a_div (W u) s hs
  rw [smul_eq_mul] at h1
  calc _ ≤ _ := h1
    _ ≤ 18 * (W u / s + 3) * (8 * s) := Nat.mul_le_mul_right _ hcard
    _ ≤ _ := by nlinarith

lemma w10a_geom (L : ℕ) : ∑ i ∈ Finset.range L, 2 ^ i + 1 = 2 ^ L := by
  induction L with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma w10a_tail (W X : ℕ) :
    ∑ b ∈ Finset.Icc 7 (Nat.log 2 X), (144 * W + 108 * 2 ^ b) ≤
      144 * W * Nat.log 2 X + 216 * X := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  have hX' := Nat.pow_log_le_self 2 (x := X) (by omega)
  have hsub : ∑ b ∈ Finset.Icc 7 (Nat.log 2 X), 2 ^ b ≤ ∑ b ∈ Finset.range (Nat.log 2 X + 1), 2 ^ b :=
    Finset.sum_le_sum_of_subset (fun b hb => by
      rw [Finset.mem_Icc] at hb; rw [Finset.mem_range]; omega)
  have hg := w10a_geom (Nat.log 2 X + 1)
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, ← Finset.mul_sum]
  have : (Nat.log 2 X + 1 - 7) * (144 * W) ≤ Nat.log 2 X * (144 * W) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [pow_succ] at hg
  nlinarith

theorem w10_binCount : W10BinCountStmt := by
  intro α β V U g c p hull P0 W X hc hP hH h18 hgX
  have hg : ∀ v ∈ V, 144 < g v := fun v hv => (hgX v hv).1
  calc ∑ v ∈ V, g v = ∑ u ∈ U, ∑ v ∈ V.filter (fun v => c v = u), g v :=
        (Finset.sum_fiberwise_of_maps_to hc g).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u _
      have hmaps : ∀ v ∈ V.filter (fun v => c v = u), Nat.log 2 (g v) ∈ Finset.Icc 7 (Nat.log 2 (X u)) := by
        intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨hvV, hcu⟩ := hv
        rw [Finset.mem_Icc]
        constructor
        · exact Nat.le_log_of_pow_le (by norm_num) (by have := hg v hvV; omega)
        · have := (hgX v hvV).2
          rw [hcu] at this
          exact Nat.log_mono_right this
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine le_trans (Finset.sum_le_sum (fun b hb => ?_)) (w10a_tail (W u) (X u))
      rw [Finset.mem_Icc] at hb
      have := w10a_bin V g c p hull P0 W u b (by omega) hP hH h18 hg
      rw [Finset.filter_filter]
      convert this using 2

end QRM7
