import Mathlib

/-! A Pólya/Remez-type level-set bound for polynomials with large leading coefficient. -/

open MeasureTheory
open scoped ENNReal
namespace WeakLink

/-- Points with consecutive gaps `≥ w` spread out linearly. -/
private theorem sep_le (x : ℕ → ℝ) (w : ℝ) (d : ℕ) (hx : ∀ j < d, x j + w ≤ x (j + 1))
    (j : ℕ) : ∀ k, j ≤ k → k ≤ d → x j + ((k : ℝ) - j) * w ≤ x k := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => intro _; simp
  | succ k hjk ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hx k (by omega)
    have e : x j + (((k + 1 : ℕ) : ℝ) - j) * w = x j + ((k : ℝ) - j) * w + w := by
      push_cast; ring
    rw [e]
    linarith

private theorem sep_abs (x : ℕ → ℝ) (w : ℝ) (d : ℕ) (hx : ∀ j < d, x j + w ≤ x (j + 1))
    (hw : 0 < w) (j k : ℕ) (hj : j ≤ d) (hk : k ≤ d) :
    w * |(j : ℝ) - k| ≤ |x j - x k| := by
  rcases le_total j k with h | h
  · have h1 := sep_le x w d hx j k h hk
    have h2 : (j : ℝ) ≤ k := by exact_mod_cast h
    have h3 : 0 ≤ ((k : ℝ) - j) * w := mul_nonneg (by linarith) hw.le
    have e1 : |(j : ℝ) - k| = (k : ℝ) - j := by rw [abs_of_nonpos (by linarith)]; ring
    have e2 : |x j - x k| = x k - x j := by rw [abs_of_nonpos (by linarith)]; ring
    rw [e1, e2]
    linarith
  · have h1 := sep_le x w d hx k j h hj
    have h2 : (k : ℝ) ≤ j := by exact_mod_cast h
    have h3 : 0 ≤ ((j : ℝ) - k) * w := mul_nonneg (by linarith) hw.le
    have e1 : |(j : ℝ) - k| = (j : ℝ) - k := abs_of_nonneg (by linarith)
    have e2 : |x j - x k| = x j - x k := abs_of_nonneg (by linarith)
    rw [e1, e2]
    linarith

private theorem prod_abs_erase (j : ℕ) : ∀ d, j ≤ d →
    ∏ k ∈ (Finset.range (d + 1)).erase j, |(j : ℝ) - k|
      = (j.factorial : ℝ) * ((d - j).factorial : ℝ) := by
  intro d hjd
  induction d, hjd using Nat.le_induction with
  | base =>
    rw [Finset.range_add_one, Finset.erase_insert (by simp)]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [← Finset.prod_range_reflect (fun k : ℕ => |(j : ℝ) - k|) j,
      ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k < j := Finset.mem_range.1 hk
    show |(j : ℝ) - ((j - 1 - k : ℕ) : ℝ)| = ((k + 1 : ℕ) : ℝ)
    have e : (j : ℝ) - ((j - 1 - k : ℕ) : ℝ) = (k : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [e, abs_of_nonneg (by positivity)]
    push_cast; ring
  | succ d hjd ih =>
    have he : (Finset.range (d + 1 + 1)).erase j
        = insert (d + 1) ((Finset.range (d + 1)).erase j) := by
      rw [Finset.range_add_one (n := d + 1), Finset.erase_insert_of_ne (by omega)]
    have hjd' : (j : ℝ) ≤ d := by exact_mod_cast hjd
    have e1 : |(j : ℝ) - ((d + 1 : ℕ) : ℝ)| = (d : ℝ) - j + 1 := by
      rw [abs_of_nonpos (by push_cast; linarith)]
      push_cast; ring
    have e2 : d + 1 - j = (d - j) + 1 := by omega
    rw [he, Finset.prod_insert (by simp), ih, e1, e2, Nat.factorial_succ]
    push_cast [Nat.cast_sub hjd]
    ring

/-- Interpolation bound on the top coefficient. -/
private theorem coeff_bound (p : Polynomial ℂ) (d : ℕ) (hdeg : p.natDegree ≤ d) (x : ℕ → ℝ)
    (w t : ℝ) (hw : 0 < w) (hx : ∀ j < d, x j + w ≤ x (j + 1))
    (hp : ∀ j ≤ d, ‖p.eval (x j : ℂ)‖ ≤ t) : ‖p.coeff d‖ ≤ t * (2 / w) ^ d := by
  have hinj : Set.InjOn (fun j : ℕ => (x j : ℂ)) (Finset.range (d + 1) : Set ℕ) := by
    intro j hj k hk hjk
    have hj' : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hk' : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h0 : x j = x k := Complex.ofReal_injective hjk
    have h := sep_abs x w d hx hw j k hj' hk'
    rw [h0, sub_self, abs_zero] at h
    have h2 : |(j : ℝ) - k| ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_pos hw hc]
    have h3 : (j : ℝ) = k := by
      have h4 := abs_eq_zero.1 (le_antisymm h2 (abs_nonneg ((j : ℝ) - k)))
      linarith
    exact_mod_cast h3
  have hdeg' : p.degree < (Finset.range (d + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hc := Lagrange.coeff_eq_sum (v := fun j : ℕ => (x j : ℂ)) hinj hdeg'
  simp only [Finset.card_range, Nat.add_sub_cancel] at hc
  rw [hc]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      ‖p.eval (x j : ℂ) / ∏ k ∈ (Finset.range (d + 1)).erase j, ((x j : ℂ) - (x k : ℂ))‖
        ≤ t * ((d.choose j : ℝ) / w ^ d) := by
    intro j hj
    have hj' : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have ht : 0 ≤ t := le_trans (norm_nonneg _) (hp j hj')
    have hprod : w ^ d * ((j.factorial : ℝ) * ((d - j).factorial : ℝ))
        ≤ ‖∏ k ∈ (Finset.range (d + 1)).erase j, ((x j : ℂ) - (x k : ℂ))‖ := by
      rw [norm_prod, ← prod_abs_erase j d hj']
      have hcard : ((Finset.range (d + 1)).erase j).card = d := by
        rw [Finset.card_erase_of_mem hj, Finset.card_range, Nat.add_sub_cancel]
      calc w ^ d * ∏ k ∈ (Finset.range (d + 1)).erase j, |(j : ℝ) - k|
          = ∏ k ∈ (Finset.range (d + 1)).erase j, (w * |(j : ℝ) - k|) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
        _ ≤ ∏ k ∈ (Finset.range (d + 1)).erase j, ‖(x j : ℂ) - (x k : ℂ)‖ := by
            refine Finset.prod_le_prod₀ (fun k _ => mul_nonneg hw.le (abs_nonneg _))
              fun k hk => ?_
            have hk' : k ≤ d :=
              Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact sep_abs x w d hx hw j k hj' hk'
    have hfact : (d.choose j : ℝ) * ((j.factorial : ℝ) * ((d - j).factorial : ℝ))
        = d.factorial := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
    have hd1 : (1 : ℝ) ≤ d.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero d)
    have hA : 0 < (j.factorial : ℝ) * ((d - j).factorial : ℝ) := by positivity
    have hwd : 0 < w ^ d := pow_pos hw d
    have hch : 0 ≤ (d.choose j : ℝ) := Nat.cast_nonneg _
    rw [norm_div]
    generalize ‖∏ k ∈ (Finset.range (d + 1)).erase j, ((x j : ℂ) - (x k : ℂ))‖ = P
      at hprod ⊢
    generalize (j.factorial : ℝ) * ((d - j).factorial : ℝ) = A at hprod hfact hA
    have hP : 0 < P := lt_of_lt_of_le (mul_pos hwd hA) hprod
    rw [div_le_iff₀ hP]
    have h1 : (d.choose j : ℝ) / w ^ d * (w ^ d * A) ≤ (d.choose j : ℝ) / w ^ d * P :=
      mul_le_mul_of_nonneg_left hprod (div_nonneg hch hwd.le)
    have e : (d.choose j : ℝ) / w ^ d * (w ^ d * A) = d.factorial := by
      rw [← hfact]; field_simp
    calc ‖p.eval (x j : ℂ)‖ ≤ t := hp j hj'
      _ = t * 1 := (mul_one t).symm
      _ ≤ t * ((d.choose j : ℝ) / w ^ d * P) :=
          mul_le_mul_of_nonneg_left (by linarith) ht
      _ = t * ((d.choose j : ℝ) / w ^ d) * P := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose, div_pow,
    Nat.cast_pow, Nat.cast_ofNat]

/-- A closed, bounded-below set without `n + 1` points with consecutive gaps `≥ w` has
measure at most `n * w`. -/
theorem volume_le_of_noSep (w : ℝ) (hw : 0 < w) :
    ∀ (n : ℕ) (S : Set ℝ), IsClosed S → BddBelow S →
      (∀ x : ℕ → ℝ, (∀ j ≤ n, x j ∈ S) → (∀ j < n, x j + w ≤ x (j + 1)) → False) →
      volume S ≤ ENNReal.ofReal (n * w) := by
  intro n
  induction n with
  | zero =>
    intro S _ _ h
    have hS : S = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy =>
      h (fun _ => y) (fun _ _ => hy) (fun j hj => absurd hj (Nat.not_lt_zero j))
    rw [hS]
    simp
  | succ n ih =>
    intro S hc hb h
    rcases S.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    have hm : sInf S ∈ S := hc.csInf_mem hne hb
    have hS' : volume (S ∩ Set.Ici (sInf S + w)) ≤ ENNReal.ofReal (n * w) := by
      refine ih _ (hc.inter isClosed_Ici) (hb.mono Set.inter_subset_left)
        fun x hxS hxw => ?_
      refine h (fun j => match j with | 0 => sInf S | k + 1 => x k) ?_ ?_
      · intro j hj
        cases j with
        | zero => exact hm
        | succ k => exact (hxS k (by omega)).1
      · intro j hj
        cases j with
        | zero => exact (hxS 0 (Nat.zero_le _)).2
        | succ k => exact hxw k (by omega)
    have hsub : S ⊆ Set.Ico (sInf S) (sInf S + w) ∪ (S ∩ Set.Ici (sInf S + w)) := by
      intro y hy
      have h1 : sInf S ≤ y := csInf_le hb hy
      rcases lt_or_ge y (sInf S + w) with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨hy, h2⟩
    have hIco : volume (Set.Ico (sInf S) (sInf S + w)) = ENNReal.ofReal w := by
      rw [Real.volume_Ico]; congr 1; ring
    calc volume S
        ≤ volume (Set.Ico (sInf S) (sInf S + w) ∪ (S ∩ Set.Ici (sInf S + w))) :=
          measure_mono hsub
      _ ≤ volume (Set.Ico (sInf S) (sInf S + w)) + volume (S ∩ Set.Ici (sInf S + w)) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal w + ENNReal.ofReal (n * w) := by
          rw [hIco]; exact add_le_add le_rfl hS'
      _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * w) := by
          rw [← ENNReal.ofReal_add hw.le (by positivity)]
          congr 1; push_cast; ring

private theorem volume_le_of_noSep' (w : ℝ) (hw : 0 < w) (n : ℕ) (S : Set ℝ)
    (hc : IsClosed S)
    (h : ∀ x : ℕ → ℝ, (∀ j ≤ n, x j ∈ S) → (∀ j < n, x j + w ≤ x (j + 1)) → False) :
    volume S ≤ ENNReal.ofReal (n * w) := by
  have hU : S = ⋃ k : ℕ, S ∩ Set.Ici (-(k : ℝ)) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ici]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := exists_nat_ge (-y)
      exact ⟨k, hy, by linarith⟩
    · rintro ⟨k, hy, -⟩
      exact hy
  have hmono : Monotone fun k : ℕ => S ∩ Set.Ici (-(k : ℝ)) := by
    intro a b hab y hy
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hya : -(a : ℝ) ≤ y := hy.2
    exact ⟨hy.1, show -(b : ℝ) ≤ y by linarith⟩
  have hk : ∀ k : ℕ, volume (S ∩ Set.Ici (-(k : ℝ))) ≤ ENNReal.ofReal (n * w) := fun k =>
    volume_le_of_noSep w hw n _ (hc.inter isClosed_Ici) ⟨-(k : ℝ), fun y hy => hy.2⟩
      fun x hxS hxw => h x (fun j hj => (hxS j hj).1) hxw
  calc volume S = volume (⋃ k : ℕ, S ∩ Set.Ici (-(k : ℝ))) := congrArg _ hU
    _ = ⨆ k : ℕ, volume (S ∩ Set.Ici (-(k : ℝ))) := hmono.measure_iUnion
    _ ≤ ENNReal.ofReal (n * w) := iSup_le hk

/-- A polynomial of degree `d ≥ 1` with large leading coefficient is small only on a
short set: a Pólya/Remez-type level-set bound. -/
theorem volume_norm_eval_le (p : Polynomial ℂ) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : p.natDegree ≤ d) (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t)
    (hlead : a ≤ ‖p.coeff d‖) :
    volume {r : ℝ | ‖p.eval (r : ℂ)‖ ≤ t} ≤
      ENNReal.ofReal (2 * d * (t / a) ^ ((1 : ℝ) / d)) := by
  have hd0 : d ≠ 0 := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hta : 0 ≤ t / a := div_nonneg ht ha.le
  have hrnn : 0 ≤ (t / a) ^ ((1 : ℝ) / d) := Real.rpow_nonneg hta _
  have hclosed : IsClosed {r : ℝ | ‖p.eval (r : ℂ)‖ ≤ t} :=
    isClosed_le (p.continuous.comp Complex.continuous_ofReal).norm continuous_const
  have key : ∀ w, 2 * (t / a) ^ ((1 : ℝ) / d) < w →
      volume {r : ℝ | ‖p.eval (r : ℂ)‖ ≤ t} ≤ ENNReal.ofReal (d * w) := by
    intro w hw
    have hwpos : 0 < w := by linarith
    refine volume_le_of_noSep' w hwpos d _ hclosed fun x hxS hxw => ?_
    have hb := coeff_bound p d hdeg x w t hwpos hxw hxS
    have h1 : t / a < (w / 2) ^ d := by
      have e : ((t / a) ^ ((1 : ℝ) / d)) ^ d = t / a := by
        rw [one_div]; exact Real.rpow_inv_natCast_pow hta hd0
      have h2 : (t / a) ^ ((1 : ℝ) / d) < w / 2 := by linarith
      calc t / a = ((t / a) ^ ((1 : ℝ) / d)) ^ d := e.symm
        _ < (w / 2) ^ d := pow_lt_pow_left₀ h2 hrnn hd0
    have h3 : t < a * (w / 2) ^ d := by rwa [div_lt_iff₀' ha] at h1
    have h4 : (w / 2) ^ d * (2 / w) ^ d = 1 := by
      have e : w / 2 * (2 / w) = 1 := by field_simp
      rw [← mul_pow, e, one_pow]
    have h5 : t * (2 / w) ^ d < a := by
      have hpos : 0 < (2 / w) ^ d := by positivity
      calc t * (2 / w) ^ d < a * (w / 2) ^ d * (2 / w) ^ d :=
            mul_lt_mul_of_pos_right h3 hpos
        _ = a := by rw [mul_assoc, h4, mul_one]
    linarith
  have hfin : volume {r : ℝ | ‖p.eval (r : ℂ)‖ ≤ t}
      ≤ ENNReal.ofReal (d * (2 * (t / a) ^ ((1 : ℝ) / d))) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    refine (key (2 * (t / a) ^ ((1 : ℝ) / d) + ε / d)
      (by linarith [div_pos hε' hdpos])).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_coe_nnreal (p := ε), ← ENNReal.ofReal_add (by positivity) hε'.le]
    congr 1
    field_simp
  refine hfin.trans (le_of_eq ?_)
  congr 1
  ring

end WeakLink
