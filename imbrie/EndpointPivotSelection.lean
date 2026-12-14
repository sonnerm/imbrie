import Mathlib

/-! # Endpoint-pivot selection: the deterministic combinatorics

Source: `imbrie-log-moment/pointwise_exponential_lioms.tex`, "Capacity Hall
argument, including crossing intervals" (lines 4690–4697) and the cost-bin
charging estimates (55)–(57) (lines 4590–4626, 4640–4652, 4683–4684).

Rows are integer intervals. For the Hall argument a row `h` is the half-open
interval `[a h, b h)` with `a h < b h`; for a row whose flip set has hull
`[lo, hi]` (sites) take `a = lo`, `b = hi + 1`, so single-site rows are
allowed and `len = hi - lo + 1` is the number of sites.

* `BinPly a b P`: at every integer point `y`, at most `P` rows of each dyadic
  length bin (`2^k ≤ len < 2^(k+1)`) cover `y`. This is the manuscript's
  "fixed length-bin ply" `P` (line 4688). Covering is half-open, which is a
  weaker hypothesis than the closed one.
* `sum_inv_len_le`: rows of length at least `m` with bin ply `P` have
  `∑ 1/len ≤ 4P/m` (the dyadic sum `∑_{2L>g} 1/L ≤ 4/g` of line 4695).
* `card_edges_le`: for every finite coordinate set `Z`, the number of rows
  with both ends in `Z` is at most `4P(|Z| - 1)`. This is (60) summed over
  dyadic `L`, i.e. `|E(S)| ≤ 4P(t-1)` (lines 4692–4695). No laminarity or
  non-crossing is assumed.
* `exists_endpoint_assignment`: with `D ≥ 4P` slots per endpoint vertex,
  Hall's theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`)
  assigns every row to one of its two ends (`side`) and a slot, so that rows
  with the same `(side, slot)` have distinct assigned ends. There are
  `G = 2D` groups `(side, slot)`, independent of the number of rows and of the
  nesting depth (line 4697: "at most `G = 4D` groups"; the factor two for
  ordinary/radial pivots is not needed for ordinary pivots only).
* `erasure_cost_le`: rows of cost `n_h` with cost-bin ply `P₀` over every
  point; erasing every row that contains a special point `z_i` and has
  `n_h ≤ C m_i` costs at most `4 P₀ C ∑ m_i` in total. This is the common
  form of (55), (56), (57) and of the maximal-core deletion (line 4673): `O(n)`
  rather than `n log n`.
* `thin_rows_cost_le`: (56) as an instance of `erasure_cost_le`, with the
  anchoring of a thin row at a final active-free gap taken as the explicit
  hypothesis `anchored`. That anchoring (lines 4597–4609, 4985–5006) is the
  step the review could not reconstruct; it is NOT proved here.
* `dyadic_binPly`, `dyadic_assignment`: the full dyadic family of depth `K`
  (flip sets `[i 2^k, (i+1) 2^k)`, a parent being the disjoint union of its
  two children, so the parent's field gradient is the sum of theirs) has bin
  ply `1`; hence eight groups suffice for every `K`, although `K + 1` rows
  share the right end `2^K - 1`.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace ImbrieModel.EndpointPivot

attribute [local instance] Classical.propDecidable

section Hall

variable {ι : Type*} [Fintype ι]

/-- Number of sites of the half-open interval `[a h, b h)`. -/
def len (a b : ι → ℤ) (h : ι) : ℕ := (b h - a h).toNat

/-- Dyadic length bin: `2^bin ≤ len < 2^(bin+1)` when `len ≥ 1`. -/
def bin (a b : ι → ℤ) (h : ι) : ℕ := Nat.log 2 (len a b h)

/-- Length-bin ply: over every point at most `P` rows of each dyadic length bin. -/
def BinPly (a b : ι → ℤ) (P : ℕ) : Prop :=
  ∀ (k : ℕ) (y : ℤ), #{h | bin a b h = k ∧ a h ≤ y ∧ y < b h} ≤ P

/-- The end of `h` selected by `side`: right end `b h` if `true`, left end `a h` if `false`. -/
def endOf (a b : ι → ℤ) (side : Bool) (h : ι) : ℤ := cond side (b h) (a h)

private theorem half_pow_le (j m : ℕ) (hm : m < 2 ^ (j + 1)) :
    (1 / 2 : ℝ) ^ j * 2 ≤ 4 / m ∨ m = 0 := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · exact Or.inr h0
  left
  have hm' : (m : ℝ) ≤ 2 * 2 ^ j := by
    have : m ≤ 2 * 2 ^ j := by rw [pow_succ] at hm; omega
    exact_mod_cast this
  have mpos : (0 : ℝ) < m := by exact_mod_cast hpos
  rw [one_div_pow, le_div_iff₀ mpos]
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ h2]
  nlinarith

/-- Dyadic sum: rows of length at least `m ≥ 1` with at most `P` rows per
length bin have `∑ 1/len ≤ 4P/m`. -/
theorem sum_inv_len_le {κ : Type*} (R : Finset κ) (ℓ : κ → ℕ) (P m : ℕ) (hm : 1 ≤ m)
    (hℓ : ∀ h ∈ R, m ≤ ℓ h) (ply : ∀ k, #{h ∈ R | Nat.log 2 (ℓ h) = k} ≤ P) :
    ∑ h ∈ R, (1 : ℝ) / ℓ h ≤ 4 * P / m := by
  set j := Nat.log 2 m
  set N := R.sup (fun h => Nat.log 2 (ℓ h)) + 1
  have step (h) (hh : h ∈ R) : (1 : ℝ) / ℓ h ≤ (1 / 2 : ℝ) ^ Nat.log 2 (ℓ h) := by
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
  have geo : ∑ k ∈ Ico j (j + N), (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ j * 2 := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp_rw [pow_add]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
  have hfin : (1 / 2 : ℝ) ^ j * 2 ≤ 4 / m := by
    rcases half_pow_le j m (Nat.lt_pow_succ_log_self one_lt_two m) with h | h
    · exact h
    · omega
  calc ∑ h ∈ R, (1 : ℝ) / ℓ h ≤ ∑ h ∈ R, (1 / 2 : ℝ) ^ Nat.log 2 (ℓ h) := sum_le_sum step
    _ = ∑ k ∈ Ico j (j + N), ∑ h ∈ R with Nat.log 2 (ℓ h) = k,
          (1 / 2 : ℝ) ^ Nat.log 2 (ℓ h) := (sum_fiberwise_of_maps_to maps _).symm
    _ = ∑ k ∈ Ico j (j + N), (#{h ∈ R | Nat.log 2 (ℓ h) = k} : ℝ) * (1 / 2) ^ k := by
        refine sum_congr rfl fun k _ => ?_
        rw [sum_congr rfl (g := fun _ => (1 / 2 : ℝ) ^ k)
          (fun h hh => by rw [(mem_filter.mp hh).2]), sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Ico j (j + N), (P : ℝ) * (1 / 2) ^ k := by
        gcongr with k
        exact_mod_cast ply k
    _ = P * ∑ k ∈ Ico j (j + N), (1 / 2 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ P * (4 / m) := mul_le_mul_of_nonneg_left (geo.trans hfin) (by positivity)
    _ = 4 * P / m := by ring

/-- **Edge count** (manuscript (60) summed over dyadic scales): for any finite
set `Z` of coordinates, at most `4P(|Z|-1)` rows have both ends in `Z`. -/
theorem card_edges_le (a b : ι → ℤ) (pos : ∀ h, a h < b h) (P : ℕ) (ply : BinPly a b P)
    (Z : Finset ℤ) : #{h | a h ∈ Z ∧ b h ∈ Z} ≤ 4 * P * (#Z - 1) := by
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
  -- every row of `E` covering `y` is at least as long as the gap of `Z` at `y`
  have perY (y) (hy : y ∈ U) :
      ∑ h ∈ E with a h ≤ y ∧ y < b h, (1 : ℝ) / len a b h ≤ 4 * P / m y := by
    apply sum_inv_len_le _ _ P _ (mpos y hy)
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
  -- each gap of `Z` contributes at most one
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
  have main : (#E : ℝ) ≤ 4 * P * (#Z - 1 : ℕ) := by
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
      _ ≤ ∑ y ∈ U, 4 * (P : ℝ) * (1 / m y) := by
          refine sum_le_sum fun y hy => (perY y hy).trans_eq ?_
          ring
      _ = 4 * P * ∑ y ∈ U, (1 : ℝ) / m y := by rw [mul_sum]
      _ ≤ 4 * P * (#Z - 1 : ℕ) := mul_le_mul_of_nonneg_left gaps (by positivity)
  exact_mod_cast main

/-- **Capacity Hall assignment** (lines 4692–4697). With `D ≥ 4P` slots at each
endpoint vertex, every row gets a side and a slot such that rows sharing the
group `(side, slot)` have distinct assigned ends. -/
theorem exists_endpoint_assignment (a b : ι → ℤ) (pos : ∀ h, a h < b h) (P D : ℕ)
    (ply : BinPly a b P) (hD : 4 * P ≤ D) :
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
    have c2 := card_edges_le a b pos P ply Z
    have c3 : #Z ≤ #N := card_image_le
    calc #s ≤ 4 * P * (#Z - 1) := c1.trans c2
      _ ≤ 4 * P * #N := Nat.mul_le_mul_left _ (by omega)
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

private theorem geom_two (n : ℕ) : ∑ k ∈ range n, 2 ^ (k + 1) < 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ 2 (n + 1)]; omega

/-- Rows of cost `n_h ≤ M` containing one point, with cost-bin ply `P₀`, cost at
most `4 P₀ M` together. -/
theorem point_cost_le (n : ι → ℕ) (hn : ∀ h, 1 ≤ n h) (a b : ι → ℤ) (P₀ : ℕ)
    (ply : ∀ (k : ℕ) (y : ℤ), #{h | Nat.log 2 (n h) = k ∧ a h ≤ y ∧ y ≤ b h} ≤ P₀)
    (y : ℤ) (M : ℕ) :
    ∑ h ∈ ({h | a h ≤ y ∧ y ≤ b h ∧ n h ≤ M} : Finset ι), n h ≤ 4 * P₀ * M := by
  set R : Finset ι := {h | a h ≤ y ∧ y ≤ b h ∧ n h ≤ M}
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · have : R = ∅ := by
      apply eq_empty_of_forall_notMem
      intro h hh
      have := (mem_filter.mp hh).2.2.2; have := hn h; omega
    rw [this]; simp
  set J := Nat.log 2 M
  have maps : ∀ h ∈ R, Nat.log 2 (n h) ∈ range (J + 1) := by
    intro h hh
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_filter.mp hh).2.2.2))
  have each (h : ι) : n h ≤ 2 ^ (Nat.log 2 (n h) + 1) :=
    (Nat.lt_pow_succ_log_self one_lt_two (n h)).le
  calc ∑ h ∈ R, n h ≤ ∑ h ∈ R, 2 ^ (Nat.log 2 (n h) + 1) := sum_le_sum fun h _ => each h
    _ = ∑ k ∈ range (J + 1), ∑ h ∈ R with Nat.log 2 (n h) = k, 2 ^ (Nat.log 2 (n h) + 1) :=
        (sum_fiberwise_of_maps_to maps _).symm
    _ = ∑ k ∈ range (J + 1), #{h ∈ R | Nat.log 2 (n h) = k} * 2 ^ (k + 1) := by
        refine sum_congr rfl fun k _ => ?_
        rw [sum_congr rfl (g := fun _ => 2 ^ (k + 1))
          (fun h hh => by rw [(mem_filter.mp hh).2]), sum_const, smul_eq_mul]
    _ ≤ ∑ k ∈ range (J + 1), P₀ * 2 ^ (k + 1) := by
        gcongr with k
        refine le_trans (card_le_card ?_) (ply k y)
        intro h hh
        simp only [R, mem_filter, mem_univ, true_and] at hh ⊢
        exact ⟨hh.2, hh.1.1, hh.1.2.1⟩
    _ = P₀ * ∑ k ∈ range (J + 1), 2 ^ (k + 1) := by rw [mul_sum]
    _ ≤ 4 * P₀ * M := by
        have g := geom_two (J + 1)
        have hJ : 2 ^ J ≤ M := Nat.pow_log_le_self 2 hpos.ne'
        have : 2 ^ (J + 1 + 1) = 4 * 2 ^ J := by ring
        calc P₀ * ∑ k ∈ range (J + 1), 2 ^ (k + 1) ≤ P₀ * (4 * 2 ^ J) :=
              Nat.mul_le_mul_left _ (by omega)
          _ ≤ 4 * P₀ * M := by nlinarith

/-- **Charging erasures to special points** ((55)–(57) and the maximal-core
deletion). Every row containing a special point `z i` with `n h ≤ C · mass i`
is erased; the total erased cost is at most `4 P₀ C ∑ mass`. -/
theorem erasure_cost_le {κ : Type*} (n : ι → ℕ) (hn : ∀ h, 1 ≤ n h) (a b : ι → ℤ) (P₀ : ℕ)
    (ply : ∀ (k : ℕ) (y : ℤ), #{h | Nat.log 2 (n h) = k ∧ a h ≤ y ∧ y ≤ b h} ≤ P₀)
    (C : ℕ) (W : Finset κ) (z : κ → ℤ) (mass : κ → ℕ) :
    ∑ h ∈ ({h | ∃ i ∈ W, a h ≤ z i ∧ z i ≤ b h ∧ n h ≤ C * mass i} : Finset ι), n h ≤
      4 * P₀ * C * ∑ i ∈ W, mass i := by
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
    _ ≤ ∑ i ∈ W, 4 * P₀ * (C * mass i) :=
        sum_le_sum fun i _ => point_cost_le n hn a b P₀ ply (z i) (C * mass i)
    _ = 4 * P₀ * C * ∑ i ∈ W, mass i := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- **Thin rows, (56), conditional on anchoring.** If every thin row contains the
anchor point of a final active-free gap `i` (the point "just inside that
endpoint strip") and has `n h ≤ c · |G_i|` (`c = 4 C_θ` in the text), then the
thin rows cost at most `4 P₀ c ∑ |G_i|`. The hypothesis `anchored` is the
first-extension-marker argument of lines 4597–4609 and 4985–5006; it is an
explicit input here, not a theorem. -/
theorem thin_rows_cost_le {κ : Type*} (n : ι → ℕ) (hn : ∀ h, 1 ≤ n h) (a b : ι → ℤ) (P₀ : ℕ)
    (ply : ∀ (k : ℕ) (y : ℤ), #{h | Nat.log 2 (n h) = k ∧ a h ≤ y ∧ y ≤ b h} ≤ P₀)
    (c : ℕ) (gaps : Finset κ) (anchor : κ → ℤ) (gapLen : κ → ℕ) (thin : Finset ι)
    (anchored : ∀ h ∈ thin, ∃ i ∈ gaps, a h ≤ anchor i ∧ anchor i ≤ b h ∧ n h ≤ c * gapLen i) :
    ∑ h ∈ thin, n h ≤ 4 * P₀ * c * ∑ i ∈ gaps, gapLen i :=
  (sum_le_sum_of_subset (fun h hh => mem_filter.mpr ⟨mem_univ _, anchored h hh⟩)).trans
    (erasure_cost_le n hn a b P₀ ply c gaps anchor gapLen)

end Erasure

section Dyadic

/-- Left ends of the dyadic family: row `(k, i)` is `[i 2^k, (i+1) 2^k)`. -/
def dyA (K : ℕ) (p : Fin (K + 1) × Fin (2 ^ K)) : ℤ := ((p.2 * 2 ^ (p.1 : ℕ) : ℕ) : ℤ)

/-- Right ends (exclusive) of the dyadic family. -/
def dyB (K : ℕ) (p : Fin (K + 1) × Fin (2 ^ K)) : ℤ := (((p.2 + 1) * 2 ^ (p.1 : ℕ) : ℕ) : ℤ)

theorem dyA_lt_dyB (K : ℕ) (p) : dyA K p < dyB K p := by
  unfold dyA dyB
  have : 0 < 2 ^ (p.1 : ℕ) := by positivity
  exact_mod_cast (by nlinarith : (p.2 : ℕ) * 2 ^ (p.1 : ℕ) < ((p.2 : ℕ) + 1) * 2 ^ (p.1 : ℕ))

theorem dyadic_bin (K : ℕ) (p : Fin (K + 1) × Fin (2 ^ K)) : bin (dyA K) (dyB K) p = p.1 := by
  have : dyB K p - dyA K p = ((2 ^ (p.1 : ℕ) : ℕ) : ℤ) := by
    unfold dyA dyB; push_cast; ring
  simp only [bin, len, this, Int.toNat_natCast, Nat.log_pow one_lt_two]

/-- The dyadic family has length-bin ply one at every depth `K`. -/
theorem dyadic_binPly (K : ℕ) : BinPly (dyA K) (dyB K) 1 := by
  intro k y
  apply card_le_one.mpr
  intro p hp q hq
  simp only [mem_filter, mem_univ, true_and, dyadic_bin] at hp hq
  have e1 : p.1 = q.1 := Fin.ext (hp.1.trans hq.1.symm)
  obtain ⟨-, hp1, hp2⟩ := hp
  obtain ⟨-, hq1, hq2⟩ := hq
  simp only [dyA, dyB] at hp1 hp2 hq1 hq2
  rw [e1] at hp1 hp2
  push_cast at hp1 hp2 hq1 hq2
  have pos : (0 : ℤ) < 2 ^ (q.1 : ℕ) := by positivity
  have l1 : ((p.2 : ℕ) : ℤ) < (q.2 : ℕ) + 1 :=
    lt_of_mul_lt_mul_right (hp1.trans_lt hq2) pos.le
  have l2 : ((q.2 : ℕ) : ℤ) < (p.2 : ℕ) + 1 :=
    lt_of_mul_lt_mul_right (hq1.trans_lt hp2) pos.le
  exact Prod.ext e1 (Fin.ext (by omega))

/-- In the dyadic family of depth `K`, the `K + 1` rows `(k, 2^(K-k) - 1)` all
end at `2^K`: grouping by a shared end alone would need `K + 1` groups. -/
theorem dyadic_common_end (K : ℕ) (k : Fin (K + 1)) :
    dyB K (k, ⟨2 ^ (K - k) - 1, by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.sub_le K k)
      have := Nat.one_le_two_pow (n := K - k); omega⟩) = 2 ^ K := by
  unfold dyB
  have h1 := Nat.one_le_two_pow (n := K - k)
  simp only [Nat.sub_add_cancel h1, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.2)]
  push_cast; rfl

/-- **Non-triviality of the selection.** For every depth `K`, the dyadic family
(where a parent's flip set is the disjoint union of its two children's) is
split into `2 · 4 = 8` groups `(side, slot)` in which distinct rows have
distinct assigned ends, uniformly in `K`. -/
theorem dyadic_assignment (K : ℕ) :
    ∃ (side : Fin (K + 1) × Fin (2 ^ K) → Bool) (slot : Fin (K + 1) × Fin (2 ^ K) → Fin 4),
      ∀ h h', side h = side h' → slot h = slot h' →
        endOf (dyA K) (dyB K) (side h) h = endOf (dyA K) (dyB K) (side h') h' → h = h' :=
  exists_endpoint_assignment _ _ (dyA_lt_dyB K) 1 4 (dyadic_binPly K) le_rfl

end Dyadic

end ImbrieModel.EndpointPivot
