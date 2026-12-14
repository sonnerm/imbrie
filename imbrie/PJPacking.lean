import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# PJ: `fixgeom:packing`
-/

noncomputable section

namespace ImbrieModel.PJPacking
open Finset

/-- telescoping step -/
lemma tele_step {p y : ℝ} (hp : 1 < p) (hy : 1 < y) :
    y ^ (1 - p) + (p - 1) * y ^ (-p) ≤ (y - 1) ^ (1 - p) := by
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have h1 : (y - 1) ^ (1 - p) = y ^ (1 - p) * ((y - 1) / y) ^ (1 - p) := by
    rw [← Real.mul_rpow hy0.le (by positivity)]; congr 1; field_simp
  have h2 : y ^ (-p) = y ^ (1 - p) / y := by
    rw [Real.rpow_sub hy0, Real.rpow_one, Real.rpow_neg hy0.le]; field_simp
  have hlog : Real.log ((y - 1) / y) ≤ -(1 / y) := by
    have := Real.log_le_sub_one_of_pos (show 0 < (y - 1) / y by positivity)
    have e : (y - 1) / y - 1 = -(1 / y) := by field_simp; ring
    linarith
  have h3 : 1 + (p - 1) / y ≤ ((y - 1) / y) ^ (1 - p) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have : (p - 1) / y ≤ Real.log ((y - 1) / y) * (1 - p) := by
      have : (p - 1) * (1 / y) ≤ (p - 1) * (-Real.log ((y - 1) / y)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e : (p - 1) / y = (p - 1) * (1 / y) := by ring
      linarith
    linarith [Real.add_one_le_exp (Real.log ((y - 1) / y) * (1 - p))]
  have hpos : 0 < y ^ (1 - p) := Real.rpow_pos_of_pos hy0 _
  rw [h1, h2]
  have := mul_le_mul_of_nonneg_left h3 hpos.le
  calc y ^ (1 - p) + (p - 1) * (y ^ (1 - p) / y) = y ^ (1 - p) * (1 + (p - 1) / y) := by ring
    _ ≤ _ := this

lemma zeta_aux {p : ℝ} (hp : 1 < p) (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ range K, ((k : ℝ) + 1) ^ (-p) ≤ p / (p - 1) - (K : ℝ) ^ (1 - p) / (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
    have : p / (p - 1) - 1 / (p - 1) = 1 := by field_simp
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    linarith
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have := tele_step hp hn1
    simp only [add_sub_cancel_right] at this
    push_cast
    have e : (p - 1) * ((n : ℝ) + 1) ^ (-p) ≤ (n : ℝ) ^ (1 - p) - ((n : ℝ) + 1) ^ (1 - p) := by
      linarith
    have e2 : ((n : ℝ) + 1) ^ (-p) ≤ ((n : ℝ) ^ (1 - p) - ((n : ℝ) + 1) ^ (1 - p)) / (p - 1) := by
      rw [le_div_iff₀ hp1]; linarith
    have e3 : ((n : ℝ) ^ (1 - p) - ((n : ℝ) + 1) ^ (1 - p)) / (p - 1)
        = (n : ℝ) ^ (1 - p) / (p - 1) - ((n : ℝ) + 1) ^ (1 - p) / (p - 1) := by ring
    linarith

lemma zeta_le {p : ℝ} (hp : 1 < p) (K : ℕ) :
    ∑ k ∈ range K, ((k : ℝ) + 1) ^ (-p) ≤ p / (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp; positivity
  · have := zeta_aux hp K hK
    have : 0 ≤ (K : ℝ) ^ (1 - p) / (p - 1) := by positivity
    linarith

/-- points in a window -/
lemma pts_pack {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (g : ℝ)
    (s : Finset ι) (hs : s.Nonempty)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g < |x i - x j|) :
    ∃ i ∈ s, ∃ k ∈ s, ((s.card : ℝ) - 1) * g + x i ≤ x k := by
  induction s using Finset.induction_on_max_value x with
  | empty => exact absurd hs (by simp)
  | insert a s ha hmax ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, a, by simp, by simp⟩
    · obtain ⟨i, hi, k, hk, h⟩ := ih hne (fun i hi j hj hij =>
        hsep i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      have hka : k ≠ a := fun h => ha (h ▸ hk)
      have h1 := hsep a (Finset.mem_insert_self a s) k (Finset.mem_insert_of_mem hk) (Ne.symm hka)
      have h2 := hmax k hk
      rw [abs_of_nonneg (by linarith)] at h1
      refine ⟨i, Finset.mem_insert_of_mem hi, a, Finset.mem_insert_self a s, ?_⟩
      rw [Finset.card_insert_of_notMem ha]; push_cast
      linarith

/-- `fixgeom:packing`, the sharp constant, anchor form: `∑_{j ≠ jmax} m_j ≤ p/(p-1) · R/A`. -/
theorem sum_tags_le_sharp {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (m : ι → ℕ)
    {A p a R : ℝ} (jmax : ι) (hA : 0 < A) (hp : 1 < p) (hR : 0 ≤ R) (hm : ∀ j, 1 ≤ m j)
    (hsep : ∀ i j, i ≠ j → A * ((min (m i) (m j) : ℕ) : ℝ) ^ p < |x i - x j|)
    (hx : ∀ j, a ≤ x j ∧ x j ≤ a + R) (hmax : ∀ j, m j ≤ m jmax) :
    ∑ j ∈ univ.erase jmax, (m j : ℝ) ≤ p / (p - 1) * R / A := by
  have hp1 : 0 < p - 1 := by linarith
  have _ := hm
  -- level bound
  have level : ∀ k ∈ range (m jmax),
      ((univ.erase jmax).filter (fun j => k < m j)).card ≤ R / A * ((k : ℝ) + 1) ^ (-p) := by
    intro k hk
    have hkK : k < m jmax := Finset.mem_range.1 hk
    set s' := (univ.erase jmax).filter (fun j => k < m j) with hs'
    set s := insert jmax s' with hs
    have hjn : jmax ∉ s' := by simp [hs']
    have hcard : s.card = s'.card + 1 := Finset.card_insert_of_notMem hjn
    have hmem : ∀ j ∈ s, k < m j := by
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hkK
      · exact (Finset.mem_filter.1 hj).2
    have hg0 : 0 < A * ((k : ℝ) + 1) ^ p := by positivity
    obtain ⟨i, hi, l, hl, h⟩ := pts_pack x (A * ((k : ℝ) + 1) ^ p) s (Finset.insert_nonempty _ _)
      (by
        intro i hi j hj hij
        refine lt_of_le_of_lt ?_ (hsep i j hij)
        apply mul_le_mul_of_nonneg_left _ hA.le
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        have : k + 1 ≤ min (m i) (m j) := le_min (hmem i hi) (hmem j hj)
        exact_mod_cast this)
    have hxi := (hx i).1
    have hxl := (hx l).2
    rw [hcard] at h
    push_cast at h
    have h2 : (s'.card : ℝ) * (A * ((k : ℝ) + 1) ^ p) ≤ R := by linarith
    have e : R / A * ((k : ℝ) + 1) ^ (-p) = R / (A * ((k : ℝ) + 1) ^ p) := by
      rw [Real.rpow_neg (by positivity)]; field_simp
    rw [e, le_div_iff₀ hg0]; exact h2
  have hsum : ∑ j ∈ univ.erase jmax, (m j : ℝ)
      = ∑ k ∈ range (m jmax), (((univ.erase jmax).filter (fun j => k < m j)).card : ℝ) := by
    have : ∀ j ∈ univ.erase jmax, (m j : ℝ) = ∑ k ∈ range (m jmax), if k < m j then (1 : ℝ) else 0 := by
      intro j _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have : (range (m jmax)).filter (fun k => k < m j) = range (m j) := by
        ext k; simp only [mem_filter, mem_range]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨lt_of_lt_of_le h (hmax j), h⟩
      rw [this, card_range]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  calc _ ≤ ∑ k ∈ range (m jmax), R / A * ((k : ℝ) + 1) ^ (-p) := Finset.sum_le_sum level
    _ = R / A * ∑ k ∈ range (m jmax), ((k : ℝ) + 1) ^ (-p) := by rw [Finset.mul_sum]
    _ ≤ R / A * (p / (p - 1)) := mul_le_mul_of_nonneg_left (zeta_le hp _) (by positivity)
    _ = p / (p - 1) * R / A := by ring

end ImbrieModel.PJPacking
