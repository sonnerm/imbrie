import imbrie.EndpointPivotSelection

/-! # Sharper constants for the endpoint-pivot selection

The bottom dyadic bin `k = ⌊log₂ m⌋` has `ℓ ≥ m`, so each row there contributes `≤ 1/m`
(not `≤ 1/2^k`); the bins `k ≥ j+1` give `P ∑_{k>j} 2^{-k} = P 2^{-j} < 2P/m`.
Total `P/m + 2P/m = 3P/m`. This propagates to the edge count (`3P(|Z|-1)`), the Hall
assignment (`D ≥ 3P`), and, separately, to the erasure cost: in `point_cost_le` the
top bin `k = J` has `n ≤ M` (not `≤ 2^(J+1)`), the lower bins contribute
`P₀ (2^(J+1) - 2) ≤ 2 P₀ M`, total `3 P₀ M`.
-/

noncomputable section
open Finset
open scoped BigOperators
open ImbrieModel.EndpointPivot

namespace ImbrieModel.EndpointPivot.Sharp

attribute [local instance] Classical.propDecidable

section Hall

variable {ι : Type*} [Fintype ι]

private theorem half_pow_le_sharp (j m : ℕ) (hm : m < 2 ^ (j + 1)) :
    (1 / 2 : ℝ) ^ j ≤ 2 / m ∨ m = 0 := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · exact Or.inr h0
  left
  have hm' : (m : ℝ) ≤ 2 * 2 ^ j := by
    have : m ≤ 2 * 2 ^ j := by rw [pow_succ] at hm; omega
    exact_mod_cast this
  have mpos : (0 : ℝ) < m := by exact_mod_cast hpos
  rw [one_div_pow, le_div_iff₀ mpos]
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h2]
  nlinarith

/-- Dyadic sum, sharp: `∑ 1/len ≤ 3P/m`. -/
theorem sum_inv_len_le_sharp {κ : Type*} (R : Finset κ) (ℓ : κ → ℕ) (P m : ℕ) (hm : 1 ≤ m)
    (hℓ : ∀ h ∈ R, m ≤ ℓ h) (ply : ∀ k, #{h ∈ R | Nat.log 2 (ℓ h) = k} ≤ P) :
    ∑ h ∈ R, (1 : ℝ) / ℓ h ≤ 3 * P / m := by
  set j := Nat.log 2 m
  set N := R.sup (fun h => Nat.log 2 (ℓ h)) + 1 with hN
  have hNpos : 0 < N := by rw [hN]; exact Nat.succ_pos _
  have mpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let w : ℕ → ℝ := fun k => if k = j then 1 / (m : ℝ) else (1 / 2 : ℝ) ^ k
  have step (h) (hh : h ∈ R) : (1 : ℝ) / ℓ h ≤ w (Nat.log 2 (ℓ h)) := by
    by_cases hc : Nat.log 2 (ℓ h) = j
    · have e : w (Nat.log 2 (ℓ h)) = 1 / (m : ℝ) := by simp [w, hc]
      rw [e]
      exact one_div_le_one_div_of_le mpos (by exact_mod_cast hℓ h hh)
    · have e : w (Nat.log 2 (ℓ h)) = (1 / 2 : ℝ) ^ Nat.log 2 (ℓ h) := by simp [w, hc]
      rw [e]
      have hne : ℓ h ≠ 0 := by have := hℓ h hh; omega
      have hp : ((2 ^ Nat.log 2 (ℓ h) : ℕ) : ℝ) ≤ ℓ h := by
        exact_mod_cast Nat.pow_log_le_self 2 hne
      rw [one_div_pow]
      push_cast at hp
      exact one_div_le_one_div_of_le (by positivity) hp
  have maps : ∀ h ∈ R, Nat.log 2 (ℓ h) ∈ Ico j (j + N) := by
    intro h hh
    refine mem_Ico.mpr ⟨Nat.log_mono_right (hℓ h hh), ?_⟩
    have := Finset.le_sup (f := fun h => Nat.log 2 (ℓ h)) hh
    omega
  have tail : ∑ k ∈ Ico (j + 1) (j + N), (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ j := by
    rw [sum_Ico_eq_sum_range, sum_congr rfl (fun k _ => pow_add (1 / 2 : ℝ) (j + 1) k),
      ← mul_sum]
    calc (1 / 2 : ℝ) ^ (j + 1) * ∑ k ∈ range (j + N - (j + 1)), (1 / 2 : ℝ) ^ k
        ≤ (1 / 2) ^ (j + 1) * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
      _ = (1 / 2) ^ j := by rw [pow_succ]; ring
  have wsum : ∑ k ∈ Ico j (j + N), w k ≤ 1 / (m : ℝ) + (1 / 2) ^ j := by
    rw [sum_eq_sum_Ico_succ_bot (by omega : j < j + N)]
    have e1 : w j = 1 / (m : ℝ) := by simp [w]
    have e2 : ∑ k ∈ Ico (j + 1) (j + N), w k = ∑ k ∈ Ico (j + 1) (j + N), (1 / 2 : ℝ) ^ k :=
      sum_congr rfl fun k hk => by
        have hk' : k ≠ j := by have := (mem_Ico.mp hk).1; omega
        simp [w, hk']
    rw [e1, e2]
    linarith [tail]
  have hfin : (1 / 2 : ℝ) ^ j ≤ 2 / m := by
    rcases half_pow_le_sharp j m (Nat.lt_pow_succ_log_self one_lt_two m) with h | h
    · exact h
    · omega
  calc ∑ h ∈ R, (1 : ℝ) / ℓ h ≤ ∑ h ∈ R, w (Nat.log 2 (ℓ h)) := sum_le_sum step
    _ = ∑ k ∈ Ico j (j + N), ∑ h ∈ R with Nat.log 2 (ℓ h) = k, w (Nat.log 2 (ℓ h)) :=
        (sum_fiberwise_of_maps_to maps _).symm
    _ = ∑ k ∈ Ico j (j + N), (#{h ∈ R | Nat.log 2 (ℓ h) = k} : ℝ) * w k := by
        refine sum_congr rfl fun k _ => ?_
        rw [sum_congr rfl (g := fun _ => w k)
          (fun h hh => by rw [(mem_filter.mp hh).2]), sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Ico j (j + N), (P : ℝ) * w k := by
        refine sum_le_sum fun k _ => ?_
        have hw : 0 ≤ w k := by
          simp only [w]
          split_ifs
          · positivity
          · positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ply k) hw
    _ = P * ∑ k ∈ Ico j (j + N), w k := by rw [mul_sum]
    _ ≤ P * (1 / (m : ℝ) + 2 / m) :=
        mul_le_mul_of_nonneg_left (wsum.trans (by linarith)) (by positivity)
    _ = 3 * P / m := by ring

/-- **Edge count, sharp**: at most `3P(|Z|-1)` rows have both ends in `Z`. -/
theorem card_edges_le_sharp (a b : ι → ℤ) (pos : ∀ h, a h < b h) (P : ℕ) (ply : BinPly a b P)
    (Z : Finset ℤ) : #{h | a h ∈ Z ∧ b h ∈ Z} ≤ 3 * P * (#Z - 1) := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp
  set E : Finset ι := {h | a h ∈ Z ∧ b h ∈ Z}
  set lo := Z.min' hZ
  set hi := Z.max' hZ
  set U := Ico lo hi
  let pred (y : ℤ) : ℤ := (insert lo (Z.filter (· ≤ y))).max' (insert_nonempty _ _)
  let succ (y : ℤ) : ℤ := (insert hi (Z.filter (y < ·))).min' (insert_nonempty _ _)
  have loZ : lo ∈ Z := min'_mem _ _
  have hiZ : hi ∈ Z := max'_mem _ _
  have P1 (y) (hy : y ∈ U) : pred y ∈ Z ∧ pred y ≤ y := by
    have hy' := mem_Ico.mp hy
    constructor
    · rcases mem_insert.mp (max'_mem _ _ : pred y ∈ _) with e | e
      · rw [show pred y = lo from e]; exact loZ
      · exact (mem_filter.mp e).1
    · apply max'_le
      intro z hz
      rcases mem_insert.mp hz with e | e
      · rw [e]; exact hy'.1
      · exact (mem_filter.mp e).2
  have P2 (y z) (hz : z ∈ Z) (hzy : z ≤ y) : z ≤ pred y :=
    le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hz, hzy⟩))
  have S1 (y) (hy : y ∈ U) : succ y ∈ Z ∧ y < succ y := by
    have hy' := mem_Ico.mp hy
    constructor
    · rcases mem_insert.mp (min'_mem _ _ : succ y ∈ _) with e | e
      · rw [show succ y = hi from e]; exact hiZ
      · exact (mem_filter.mp e).1
    · rw [← Int.add_one_le_iff]
      apply le_min'
      intro z hz
      rcases mem_insert.mp hz with e | e
      · rw [e]; exact hy'.2
      · exact (mem_filter.mp e).2
  have S2 (y z) (hz : z ∈ Z) (hzy : y < z) : succ y ≤ z :=
    min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hz, hzy⟩))
  let m (y : ℤ) : ℕ := (succ y - pred y).toNat
  have mpos (y) (hy : y ∈ U) : 1 ≤ m y := by
    have := (P1 y hy).2; have := (S1 y hy).2; simp only [m]; omega
  have perY (y) (hy : y ∈ U) :
      ∑ h ∈ E with a h ≤ y ∧ y < b h, (1 : ℝ) / len a b h ≤ 3 * P / m y := by
    apply sum_inv_len_le_sharp _ _ P _ (mpos y hy)
    · intro h hh
      obtain ⟨hE, hay, hyb⟩ := mem_filter.mp hh
      have hE' := (mem_filter.mp hE).2
      have := P2 y (a h) hE'.1 hay
      have := S2 y (b h) hE'.2 hyb
      simp only [len, m]; omega
    · intro k
      refine le_trans (card_le_card ?_) (ply k y)
      intro h hh
      simp only [mem_filter] at hh ⊢
      exact ⟨mem_univ _, hh.2, hh.1.2.1, hh.1.2.2⟩
  have gaps : ∑ y ∈ U, (1 : ℝ) / m y ≤ (#Z - 1 : ℕ) := by
    have maps : ∀ y ∈ U, pred y ∈ Z.erase hi := by
      intro y hy
      refine mem_erase.mpr ⟨?_, (P1 y hy).1⟩
      have := (P1 y hy).2; have := (mem_Ico.mp hy).2; omega
    rw [← sum_fiberwise_of_maps_to maps, ← card_erase_of_mem hiZ, card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun z hz => ?_
    rw [Nat.cast_one]
    obtain ⟨hzhi, hzZ⟩ := mem_erase.mp hz
    have hzU : z ∈ U := mem_Ico.mpr ⟨min'_le _ _ hzZ, lt_of_le_of_ne (le_max' _ _ hzZ) hzhi⟩
    have fib (y) (hy : y ∈ ({w ∈ U | pred w = z} : Finset ℤ)) : succ y = succ z ∧ z ≤ y := by
      obtain ⟨hyU, hp⟩ := mem_filter.mp hy
      have zy : z ≤ y := hp ▸ (P1 y hyU).2
      have lt1 : y < succ z := by
        by_contra hc
        have := P2 y (succ z) (S1 z hzU).1 (not_lt.mp hc)
        have := (S1 z hzU).2
        omega
      have le1 := S2 y (succ z) (S1 z hzU).1 lt1
      have le2 := S2 z (succ y) (S1 y hyU).1 (lt_of_le_of_lt zy (S1 y hyU).2)
      exact ⟨le_antisymm le1 le2, zy⟩
    have hM : 1 ≤ m z := mpos z hzU
    have hpz : pred z = z := le_antisymm (P1 z hzU).2 (P2 z z hzZ le_rfl)
    calc ∑ y ∈ U with pred y = z, (1 : ℝ) / m y
        = ∑ y ∈ U with pred y = z, (1 : ℝ) / m z := by
          refine sum_congr rfl fun y hy => ?_
          have := fib y hy
          simp only [m, this.1, (mem_filter.mp hy).2, hpz]
      _ = #{y ∈ U | pred y = z} * ((1 : ℝ) / m z) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (m z : ℝ) * ((1 : ℝ) / m z) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have sub : ({y ∈ U | pred y = z} : Finset ℤ) ⊆ Ico z (succ z) := by
            intro y hy
            have := fib y hy
            exact mem_Ico.mpr ⟨this.2, this.1 ▸ (S1 y (mem_filter.mp hy).1).2⟩
          have := card_le_card sub
          rw [Int.card_Ico] at this
          have e : (succ z - z).toNat = m z := by simp only [m, hpz]
          rw [e] at this
          exact_mod_cast this
      _ = ∑ _x ∈ ({z} : Finset ℤ), (1 : ℝ) := by
          rw [mul_one_div_cancel (by positivity)]; simp
      _ ≤ 1 := by norm_num
  have main : (#E : ℝ) ≤ 3 * P * (#Z - 1 : ℕ) := by
    calc (#E : ℝ) = ∑ h ∈ E, ∑ y ∈ Ico (a h) (b h), (1 : ℝ) / len a b h := by
          rw [card_eq_sum_ones, Nat.cast_sum]
          refine sum_congr rfl fun h _ => ?_
          rw [sum_const, Int.card_Ico, nsmul_eq_mul]
          have : 0 < len a b h := by simp only [len]; have := pos h; omega
          simp only [len] at this ⊢
          rw [mul_one_div_cancel (by exact_mod_cast this.ne')]; simp
      _ = ∑ y ∈ U, ∑ h ∈ E with a h ≤ y ∧ y < b h, (1 : ℝ) / len a b h := by
          apply sum_comm'
          intro h y
          simp only [mem_Ico, mem_filter, E, mem_univ, true_and, U]
          constructor
          · rintro ⟨⟨ha, hb⟩, hy1, hy2⟩
            exact ⟨⟨⟨ha, hb⟩, hy1, hy2⟩, (min'_le _ _ ha).trans hy1, hy2.trans_le (le_max' _ _ hb)⟩
          · rintro ⟨⟨⟨ha, hb⟩, hy1, hy2⟩, _⟩
            exact ⟨⟨ha, hb⟩, hy1, hy2⟩
      _ ≤ ∑ y ∈ U, 3 * (P : ℝ) * (1 / m y) := by
          refine sum_le_sum fun y hy => (perY y hy).trans_eq ?_
          ring
      _ = 3 * P * ∑ y ∈ U, (1 : ℝ) / m y := by rw [mul_sum]
      _ ≤ 3 * P * (#Z - 1 : ℕ) := mul_le_mul_of_nonneg_left gaps (by positivity)
  exact_mod_cast main

/-- **Capacity Hall assignment, sharp**: `D ≥ 3P` slots suffice. -/
theorem exists_endpoint_assignment_sharp (a b : ι → ℤ) (pos : ∀ h, a h < b h) (P D : ℕ)
    (ply : BinPly a b P) (hD : 3 * P ≤ D) :
    ∃ (side : ι → Bool) (slot : ι → Fin D), ∀ h h', side h = side h' → slot h = slot h' →
      endOf a b (side h) h = endOf a b (side h') h' → h = h' := by
  let ends (h : ι) : Finset (Bool × ℤ) := {(false, a h), (true, b h)}
  let t (h : ι) : Finset ((Bool × ℤ) × Fin D) := ends h ×ˢ univ
  have hall : ∀ s : Finset ι, #s ≤ #(s.biUnion t) := by
    intro s
    set N := s.biUnion ends
    have eq : s.biUnion t = N ×ˢ univ := by
      ext ⟨v, i⟩
      simp [t, N]
    rw [eq, card_product, card_univ, Fintype.card_fin]
    set Z := N.image Prod.snd
    have sub : s ⊆ ({h | a h ∈ Z ∧ b h ∈ Z} : Finset ι) := by
      intro h hh
      simp only [mem_filter, mem_univ, true_and, Z, mem_image]
      exact ⟨⟨(false, a h), mem_biUnion.mpr ⟨h, hh, by simp [ends]⟩, rfl⟩,
        ⟨(true, b h), mem_biUnion.mpr ⟨h, hh, by simp [ends]⟩, rfl⟩⟩
    have c1 := card_le_card sub
    have c2 := card_edges_le_sharp a b pos P ply Z
    have c3 : #Z ≤ #N := card_image_le
    calc #s ≤ 3 * P * (#Z - 1) := c1.trans c2
      _ ≤ 3 * P * #N := Nat.mul_le_mul_left _ (by omega)
      _ ≤ #N * D := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hD
  obtain ⟨f, finj, fmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨fun h => (f h).1.1, fun h => (f h).2, fun h h' e1 e2 e3 => finj ?_⟩
  have shape (h : ι) : (f h).1 = ((f h).1.1, endOf a b (f h).1.1 h) := by
    have := fmem h
    simp only [t, ends, mem_product, mem_insert, mem_singleton, mem_univ, and_true] at this
    rcases this with e | e <;> rw [e] <;> rfl
  simp only at e1 e2 e3
  have : (f h).1 = (f h').1 := by rw [shape h, shape h']; exact Prod.ext e1 e3
  exact Prod.ext this e2

end Hall

section Erasure

variable {ι : Type*} [Fintype ι]

private theorem geom_two_sharp (n : ℕ) : ∑ k ∈ range n, 2 ^ (k + 1) < 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ 2 (n + 1)]; omega

/-- Point cost, sharp: at most `3 P₀ M`. -/
theorem point_cost_le_sharp (n : ι → ℕ) (hn : ∀ h, 1 ≤ n h) (a b : ι → ℤ) (P₀ : ℕ)
    (ply : ∀ (k : ℕ) (y : ℤ), #{h | Nat.log 2 (n h) = k ∧ a h ≤ y ∧ y ≤ b h} ≤ P₀)
    (y : ℤ) (M : ℕ) :
    ∑ h ∈ ({h | a h ≤ y ∧ y ≤ b h ∧ n h ≤ M} : Finset ι), n h ≤ 3 * P₀ * M := by
  set R : Finset ι := {h | a h ≤ y ∧ y ≤ b h ∧ n h ≤ M}
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · have : R = ∅ := by
      apply eq_empty_of_forall_notMem
      intro h hh
      have := (mem_filter.mp hh).2.2.2; have := hn h; omega
    rw [this]; simp
  set J := Nat.log 2 M
  let w : ℕ → ℕ := fun k => if k = J then M else 2 ^ (k + 1)
  have maps : ∀ h ∈ R, Nat.log 2 (n h) ∈ range (J + 1) := by
    intro h hh
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_filter.mp hh).2.2.2))
  have step (h) (hh : h ∈ R) : n h ≤ w (Nat.log 2 (n h)) := by
    by_cases hc : Nat.log 2 (n h) = J
    · have e : w (Nat.log 2 (n h)) = M := by simp [w, hc]
      rw [e]; exact (mem_filter.mp hh).2.2.2
    · have e : w (Nat.log 2 (n h)) = 2 ^ (Nat.log 2 (n h) + 1) := by simp [w, hc]
      rw [e]; exact (Nat.lt_pow_succ_log_self one_lt_two (n h)).le
  have wsum : ∑ k ∈ range (J + 1), w k ≤ 3 * M := by
    rw [sum_range_succ]
    have e1 : w J = M := by simp [w]
    have e2 : ∑ k ∈ range J, w k = ∑ k ∈ range J, 2 ^ (k + 1) :=
      sum_congr rfl fun k hk => by
        have hk' : k ≠ J := by have := mem_range.mp hk; omega
        simp [w, hk']
    rw [e1, e2]
    have g := geom_two_sharp J
    have hJ : 2 ^ J ≤ M := Nat.pow_log_le_self 2 hpos.ne'
    have : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
    omega
  calc ∑ h ∈ R, n h ≤ ∑ h ∈ R, w (Nat.log 2 (n h)) := sum_le_sum step
    _ = ∑ k ∈ range (J + 1), ∑ h ∈ R with Nat.log 2 (n h) = k, w (Nat.log 2 (n h)) :=
        (sum_fiberwise_of_maps_to maps _).symm
    _ = ∑ k ∈ range (J + 1), #{h ∈ R | Nat.log 2 (n h) = k} * w k := by
        refine sum_congr rfl fun k _ => ?_
        rw [sum_congr rfl (g := fun _ => w k)
          (fun h hh => by rw [(mem_filter.mp hh).2]), sum_const, smul_eq_mul]
    _ ≤ ∑ k ∈ range (J + 1), P₀ * w k := by
        gcongr with k
        refine le_trans (card_le_card ?_) (ply k y)
        intro h hh
        simp only [R, mem_filter, mem_univ, true_and] at hh ⊢
        exact ⟨hh.2, hh.1.1, hh.1.2.1⟩
    _ = P₀ * ∑ k ∈ range (J + 1), w k := by rw [mul_sum]
    _ ≤ P₀ * (3 * M) := Nat.mul_le_mul_left _ wsum
    _ = 3 * P₀ * M := by ring

/-- **Charging erasures, sharp**: total erased cost at most `3 P₀ C ∑ mass`. -/
theorem erasure_cost_le_sharp {κ : Type*} (n : ι → ℕ) (hn : ∀ h, 1 ≤ n h) (a b : ι → ℤ)
    (P₀ : ℕ)
    (ply : ∀ (k : ℕ) (y : ℤ), #{h | Nat.log 2 (n h) = k ∧ a h ≤ y ∧ y ≤ b h} ≤ P₀)
    (C : ℕ) (W : Finset κ) (z : κ → ℤ) (mass : κ → ℕ) :
    ∑ h ∈ ({h | ∃ i ∈ W, a h ≤ z i ∧ z i ≤ b h ∧ n h ≤ C * mass i} : Finset ι), n h ≤
      3 * P₀ * C * ∑ i ∈ W, mass i := by
  set E : Finset ι := {h | ∃ i ∈ W, a h ≤ z i ∧ z i ≤ b h ∧ n h ≤ C * mass i}
  let R (i : κ) : Finset ι := {h | a h ≤ z i ∧ z i ≤ b h ∧ n h ≤ C * mass i}
  calc ∑ h ∈ E, n h ≤ ∑ h ∈ E, ∑ i ∈ W, (if h ∈ R i then n h else 0) := by
        refine sum_le_sum fun h hh => ?_
        obtain ⟨i, hi, hc⟩ := (mem_filter.mp hh).2
        have hR : h ∈ R i := mem_filter.mpr ⟨mem_univ _, hc⟩
        calc n h = (if h ∈ R i then n h else 0) := by simp [hR]
          _ ≤ _ := single_le_sum (f := fun i => if h ∈ R i then n h else 0)
              (fun _ _ => Nat.zero_le _) hi
    _ = ∑ i ∈ W, ∑ h ∈ E, (if h ∈ R i then n h else 0) := sum_comm
    _ ≤ ∑ i ∈ W, ∑ h ∈ R i, n h := by
        refine sum_le_sum fun i _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset (fun h hh => (mem_filter.mp hh).2)
    _ ≤ ∑ i ∈ W, 3 * P₀ * (C * mass i) :=
        sum_le_sum fun i _ => point_cost_le_sharp n hn a b P₀ ply (z i) (C * mass i)
    _ = 3 * P₀ * C * ∑ i ∈ W, mass i := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

end Erasure

section Dyadic

/-- The dyadic family of depth `K` is split into `2 · 3 = 6` groups. -/
theorem dyadic_assignment_sharp (K : ℕ) :
    ∃ (side : Fin (K + 1) × Fin (2 ^ K) → Bool) (slot : Fin (K + 1) × Fin (2 ^ K) → Fin 3),
      ∀ h h', side h = side h' → slot h = slot h' →
        endOf (dyA K) (dyB K) (side h) h = endOf (dyA K) (dyB K) (side h') h' → h = h' :=
  exists_endpoint_assignment_sharp _ _ (dyA_lt_dyB K) 1 3 (dyadic_binPly K) le_rfl

end Dyadic

end ImbrieModel.EndpointPivot.Sharp
