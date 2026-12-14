import imbrie.PPDefs

/-!
# Packing bound (`PP.A3Packing.packing`)

Route: dyadic levels.  For `m ≥ 0` the cores other than a largest one with tag `≥ 2^m` are, with a
largest one, pairwise `> A 2^{mp}` apart inside `I`, so `c_m A 2^{mp} ≤ |I|` (geometric lemma
`sep_count`).  The pointwise bound `t ≤ 2 + Σ_{m ≥ 1} 2^m [2^m ≤ t]` and a geometric series give
`Σ − max ≤ |I|/A (2 + r/(1−r)) ≤ C_p |I|/A`, `r = 2^{1−p}`.
-/

namespace PP.A3Packing

open PP

lemma gap_comm (I J : Iv) : I.gap J = J.gap I := by
  unfold Iv.gap
  rw [max_comm I.lo, min_comm I.hi]

lemma len_cast (I : Iv) : (I.len : ℝ) = (I.hi : ℝ) - I.lo + 1 := by
  have h := I.le
  have : (I.len : ℤ) = I.hi - I.lo + 1 := by
    unfold Iv.len
    exact Int.toNat_of_nonneg (by omega)
  have h2 : ((I.len : ℤ) : ℝ) = ((I.hi - I.lo + 1 : ℤ) : ℝ) := by rw [this]
  push_cast at h2
  exact h2

/-- Separation of two intervals from a positive real gap bound. -/
lemma sep_of_gap (P Q : Iv) (g : ℝ) (hg : 0 ≤ g) (h : g < (P.gap Q : ℝ)) (hl : P.lo ≤ Q.lo) :
    (P.hi : ℝ) + g + 1 ≤ Q.lo := by
  have hP := P.le
  have hQ := Q.le
  have hz : ((P.gap Q : ℕ) : ℝ) = ((max 0 (max P.lo Q.lo - min P.hi Q.hi - 1) : ℤ) : ℝ) := by
    have : (((max 0 (max P.lo Q.lo - min P.hi Q.hi - 1)).toNat : ℕ) : ℤ)
        = max 0 (max P.lo Q.lo - min P.hi Q.hi - 1) :=
      Int.toNat_of_nonneg (le_max_left _ _)
    have e : ((P.gap Q : ℕ) : ℝ) = ((((max 0 (max P.lo Q.lo - min P.hi Q.hi - 1)).toNat : ℕ) : ℤ) : ℝ) := by
      unfold Iv.gap
      norm_cast
    rw [e, this]
  rw [hz] at h
  have hpos : (0 : ℝ) < ((max 0 (max P.lo Q.lo - min P.hi Q.hi - 1) : ℤ) : ℝ) :=
    lt_of_le_of_lt hg h
  have hpos' : (0 : ℤ) < max 0 (max P.lo Q.lo - min P.hi Q.hi - 1) := by exact_mod_cast hpos
  have h1 : max 0 (max P.lo Q.lo - min P.hi Q.hi - 1) = Q.lo - P.hi - 1 := by
    rcases le_total P.hi Q.hi with h3 | h3
    · have := (max_eq_right hl : max P.lo Q.lo = Q.lo)
      have h4 : min P.hi Q.hi = P.hi := min_eq_left h3
      rw [this, h4]
      omega
    · exfalso
      have h4 : min P.hi Q.hi = Q.hi := min_eq_right h3
      have := (max_eq_right hl : max P.lo Q.lo = Q.lo)
      rw [this, h4] at hpos'
      omega
  rw [h1] at h
  push_cast at h
  linarith

/-- Geometric lemma: pairwise `g`-separated cores in `[a, b]`. -/
lemma sep_count (g : ℝ) (hg : 0 ≤ g) :
    ∀ (n : ℕ) (S : List Core) (a b : ℝ), S.length = n →
      S.Pairwise (fun X Y => g < (X.iv.gap Y.iv : ℝ)) →
      (∀ P ∈ S, a ≤ P.iv.lo ∧ (P.iv.hi : ℝ) ≤ b) → a - b ≤ g + 1 →
      (S.length : ℝ) * (g + 1) ≤ b - a + (g + 1) := by
  intro n
  induction n with
  | zero =>
    intro S a b hn _ _ hab
    have : S = [] := List.length_eq_zero_iff.mp hn
    subst this
    simp
    linarith
  | succ n ih =>
    intro S a b hn hpw hin hab
    have hne : S.toFinset.Nonempty := by
      cases S with
      | nil => simp at hn
      | cons x xs => exact ⟨x, by simp⟩
    obtain ⟨Q, hQm, hQ⟩ := Finset.exists_max_image S.toFinset (fun P => P.iv.lo) hne
    have hQS : Q ∈ S := List.mem_toFinset.mp hQm
    have hperm := List.perm_cons_erase hQS
    have hsymm : ∀ {X Y : Core}, (g < (X.iv.gap Y.iv : ℝ)) → (g < (Y.iv.gap X.iv : ℝ)) := by
      intro X Y h
      rwa [gap_comm]
    have hpw' := (hperm.pairwise_iff hsymm).mp hpw
    rw [List.pairwise_cons] at hpw'
    obtain ⟨hQrest, hpw2⟩ := hpw'
    have hlen : (S.erase Q).length = n := by
      rw [List.length_erase_of_mem hQS]; omega
    have hQb := hin Q hQS
    have hQle := Q.iv.le
    have hQle' : (Q.iv.lo : ℝ) ≤ Q.iv.hi := by exact_mod_cast hQle
    have key := ih (S.erase Q) a (Q.iv.lo - g - 1) hlen hpw2 (by
      intro P hP
      have hPS : P ∈ S := List.mem_of_mem_erase hP
      refine ⟨(hin P hPS).1, ?_⟩
      have hle : P.iv.lo ≤ Q.iv.lo := hQ P (List.mem_toFinset.mpr hPS)
      have := sep_of_gap P.iv Q.iv g hg (hQrest P hP |> fun h => by rwa [← gap_comm] at h
        ) hle
      linarith) (by linarith [hQb.1])
    have hl : (S.length : ℝ) = n + 1 := by exact_mod_cast hn
    have hl2 : ((S.erase Q).length : ℝ) = n := by exact_mod_cast hlen
    rw [hl2] at key
    rw [hl]
    have hring : ((n : ℝ) + 1) * (g + 1) = (n : ℝ) * (g + 1) + (g + 1) := by ring
    linarith [hQb.2, hQle']

lemma geo2 (T : ℕ) : (∑ m ∈ Finset.range T, 2 ^ (m + 1)) + 2 = 2 ^ (T + 1) := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ 2 (n + 1)]; omega

lemma pt_bound (T t : ℕ) (ht : t < 2 ^ (T + 1)) :
    t ≤ 2 + ∑ m ∈ Finset.range T, (if 2 ^ (m + 1) ≤ t then 2 ^ (m + 1) else 0) := by
  induction T with
  | zero => simp at ht; omega
  | succ T ih =>
    by_cases h : t < 2 ^ (T + 1)
    · have := ih h
      rw [Finset.sum_range_succ]
      omega
    · have h := not_lt.mp h
      have hs : ∑ m ∈ Finset.range T, (if 2 ^ (m + 1) ≤ t then 2 ^ (m + 1) else 0)
          = ∑ m ∈ Finset.range T, 2 ^ (m + 1) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hm' : m + 1 ≤ T + 1 := by have := Finset.mem_range.mp hm; omega
        have : 2 ^ (m + 1) ≤ t := le_trans (Nat.pow_le_pow_right (by norm_num) hm') h
        simp [this]
      have h2 := geo2 T
      rw [Finset.sum_range_succ, hs]
      simp only [h, ite_true]
      have : 2 ^ (T + 1 + 1) = 2 * 2 ^ (T + 1) := by rw [pow_succ]; ring
      omega

lemma list_bound (T : ℕ) (L : List Core) (hT : ∀ P ∈ L, P.tag < 2 ^ (T + 1)) :
    (L.map Core.tag).sum ≤ 2 * L.length +
      ∑ m ∈ Finset.range T, 2 ^ (m + 1) * L.countP (fun P => decide (2 ^ (m + 1) ≤ P.tag)) := by
  induction L with
  | nil => simp
  | cons P L ih =>
    have ih' := ih (fun Q hQ => hT Q (List.mem_cons_of_mem _ hQ))
    have hp := pt_bound T P.tag (hT P (List.mem_cons_self))
    have hc : ∀ m, (P :: L).countP (fun P => decide (2 ^ (m + 1) ≤ P.tag))
        = L.countP (fun P => decide (2 ^ (m + 1) ≤ P.tag))
          + (if 2 ^ (m + 1) ≤ P.tag then 1 else 0) := by
      intro m
      rw [List.countP_cons]
      simp
    have hsum : ∑ m ∈ Finset.range T, 2 ^ (m + 1) *
          (P :: L).countP (fun P => decide (2 ^ (m + 1) ≤ P.tag))
        = ∑ m ∈ Finset.range T, 2 ^ (m + 1) * L.countP (fun P => decide (2 ^ (m + 1) ≤ P.tag))
          + ∑ m ∈ Finset.range T, (if 2 ^ (m + 1) ≤ P.tag then 2 ^ (m + 1) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [hc m, mul_add]
      split_ifs <;> simp
    rw [hsum]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

lemma le_foldr (l : List ℕ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih x h) (le_max_right _ _)

lemma foldr_mem (l : List ℕ) (h : l ≠ []) : l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons y ys ih =>
    simp only [List.foldr_cons]
    by_cases hys : ys = []
    · subst hys; simp
    · rcases max_choice y (ys.foldr max 0) with h1 | h1
      · rw [h1]; simp
      · rw [h1]; exact List.mem_cons_of_mem _ (ih hys)

lemma real_final (p A len : ℝ) (hp : 1 < p) (hA : 0 < A) (hlen : 0 ≤ len) (n : ℕ) (c : ℕ → ℕ)
    (T : ℕ) (hn : (n : ℝ) * A ≤ len)
    (hc : ∀ m, (c m : ℝ) * (A * (((2 ^ m : ℕ) : ℝ)) ^ p) ≤ len) :
    2 * (n : ℝ) + ∑ m ∈ Finset.range T, (2 : ℝ) ^ (m + 1) * (c (m + 1) : ℝ) ≤ Cp p * len / A := by
  set q : ℝ := (2 : ℝ) ^ p with hq
  have hq2 : 2 < q := by
    have := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) hp
    simpa [hq] using this
  set r : ℝ := 2 / q with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; exact hq2
  have hrp : (2 : ℝ) ^ (1 - p) = r := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  have hCp : Cp p = 4 + 2 / (1 - r) := by unfold Cp; rw [hrp]
  have hx : 0 ≤ len / A := by positivity
  have hterm : ∀ m, (2 : ℝ) ^ (m + 1) * (c (m + 1) : ℝ) ≤ len / A * r ^ (m + 1) := by
    intro m
    have h := hc (m + 1)
    have hpow : (((2 ^ (m + 1) : ℕ) : ℝ)) ^ p = q ^ (m + 1) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [hpow] at h
    have hqpos : 0 < q := by linarith
    have hqm : 0 < q ^ (m + 1) := by positivity
    have h2 : (c (m + 1) : ℝ) ≤ len / (A * q ^ (m + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : (2 : ℝ) ^ (m + 1) * (c (m + 1) : ℝ) ≤ (2 : ℝ) ^ (m + 1) * (len / (A * q ^ (m + 1))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [hr, div_pow]
    field_simp
  have hgeo : ∑ m ∈ Finset.range T, r ^ (m + 1) ≤ r / (1 - r) := by
    have : ∑ m ∈ Finset.range T, r ^ (m + 1) = r * ∑ m ∈ Finset.range T, r ^ m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [this, geom_sum_eq hr1.ne]
    have h1r : 0 < 1 - r := by linarith
    have hrT : 0 ≤ r ^ T := by positivity
    rw [show (r ^ T - 1) / (r - 1) = (1 - r ^ T) / (1 - r) by
      rw [← neg_sub 1 r, ← neg_sub 1 (r ^ T), neg_div_neg_eq]]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right h1r]
    exact mul_le_of_le_one_right hr0.le (by linarith)
  have hsum : ∑ m ∈ Finset.range T, (2 : ℝ) ^ (m + 1) * (c (m + 1) : ℝ)
      ≤ len / A * (r / (1 - r)) := by
    calc _ ≤ ∑ m ∈ Finset.range T, len / A * r ^ (m + 1) := Finset.sum_le_sum (fun m _ => hterm m)
      _ = len / A * ∑ m ∈ Finset.range T, r ^ (m + 1) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeo hx
  have hn' : (n : ℝ) ≤ len / A := by rw [le_div_iff₀ hA]; exact hn
  have h1r : 0 < 1 - r := by linarith
  have hfin : r / (1 - r) ≤ 2 / (1 - r) := div_le_div_of_nonneg_right (by linarith) h1r.le
  have hmul : len / A * (r / (1 - r)) ≤ len / A * (2 / (1 - r)) :=
    mul_le_mul_of_nonneg_left hfin hx
  rw [hCp]
  have hring : (4 + 2 / (1 - r)) * len / A = 4 * (len / A) + len / A * (2 / (1 - r)) := by ring
  linarith

lemma A_pos (par : RegParams) : 0 < par.A := by
  have hqm := par.qm_gt
  have h0 := par.lo_ratio 0
  have h1 := par.hi_ratio 0
  have ha : (0 : ℝ) < par.a 0 := by exact_mod_cast par.a_pos 0
  have hqp : par.qm ≤ par.qp := le_of_mul_le_mul_right (h0.trans h1) ha
  have hK0 := par.K0_ge
  have hD0 := par.D0_gt
  have hC0 := par.C0_eq
  have hGe := par.G_ge
  have hAg := par.A_gt
  simp only [sCells] at hK0 hC0
  push_cast at hK0 hC0
  have hqm1 : 0 < 1 - 1 / par.qm := by
    have : 1 / par.qm < 1 := by rw [div_lt_one (by linarith)]; exact hqm
    linarith
  have hC0p : 0 < par.C0 := by linarith
  have : 0 < 2 * par.C0 / (1 - 1 / par.qm) := by positivity
  linarith

theorem packing (par : RegParams) (k : ℕ) (R : Reg) (hk1 : R.K1 par) (hts : R.TagSched par k)
    (I : Iv) (L : List Core) (hL : L.Sublist R.cores) (hin : ∀ P ∈ L, P.iv.Sub I) :
    (((L.map Core.tag).sum : ℕ) : ℝ) ≤
      (((L.map Core.tag).foldr max 0 : ℕ) : ℝ) + Cp par.p * I.len / par.A := by
  have hA := A_pos par
  have hp := par.p_gt
  have hlen : (0 : ℝ) ≤ I.len := Nat.cast_nonneg _
  have hCp : 0 ≤ Cp par.p := by
    have hr1 : (2 : ℝ) ^ (1 - par.p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    unfold Cp
    have : 0 < 2 / (1 - (2 : ℝ) ^ (1 - par.p)) := by
      apply div_pos (by norm_num); linarith
    linarith
  have htag : ∀ P ∈ L, 1 ≤ P.tag := by
    intro P hP
    obtain ⟨j, _, _, h⟩ := hts P (hL.subset hP)
    rw [h]; exact par.a_pos j
  have hpw : L.Pairwise (fun X Y => par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p
      < (X.iv.gap Y.iv : ℝ)) := List.Pairwise.sublist hL hk1
  by_cases hL0 : L = []
  · subst hL0
    simp only [List.map_nil, List.sum_nil, List.foldr_nil, Nat.cast_zero, zero_add]
    positivity
  have hmem := foldr_mem (L.map Core.tag) (by simpa using hL0)
  obtain ⟨P0, hP0, hP0t⟩ := List.mem_map.mp hmem
  set M := (L.map Core.tag).foldr max 0 with hM
  have hle : ∀ Q ∈ L, Q.tag ≤ M := fun Q hQ => le_foldr _ _ (List.mem_map_of_mem hQ)
  have hperm := List.perm_cons_erase hP0
  obtain ⟨L', hL'⟩ : ∃ L', L' = L.erase P0 := ⟨L.erase P0, rfl⟩
  have hperm' : L.Perm (P0 :: L') := hL' ▸ hperm
  have hsum : (L.map Core.tag).sum = M + (L'.map Core.tag).sum := by
    rw [(hperm'.map Core.tag).sum_eq]
    simp [hP0t]
  rw [hsum, Nat.cast_add]
  suffices h : (((L'.map Core.tag).sum : ℕ) : ℝ) ≤ Cp par.p * I.len / par.A by linarith
  have hL'sub : ∀ Q ∈ L', Q ∈ L := fun Q hQ => List.mem_of_mem_erase (hL' ▸ hQ)
  -- level counts
  have hlevel : ∀ m : ℕ, ((L'.countP (fun P => decide (2 ^ m ≤ P.tag)) : ℕ) : ℝ) *
      (par.A * (((2 ^ m : ℕ) : ℝ)) ^ par.p) ≤ I.len := by
    intro m
    set c := L'.countP (fun P => decide (2 ^ m ≤ P.tag)) with hc
    by_cases hc0 : c = 0
    · rw [hc0]; simp [hlen]
    have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
    obtain ⟨Q, hQ, hQt⟩ := List.countP_pos_iff.mp hcpos
    have hQt' : 2 ^ m ≤ Q.tag := by simpa using hQt
    have hP0big : 2 ^ m ≤ P0.tag := by
      have := hle Q (hL'sub Q hQ)
      rw [← hP0t] at this
      omega
    set g : ℝ := par.A * (((2 ^ m : ℕ) : ℝ)) ^ par.p with hg
    have hg0 : 0 ≤ g := by positivity
    set S := L.filter (fun P => decide (2 ^ m ≤ P.tag)) with hS
    have hSlen : S.length = c + 1 := by
      rw [← List.countP_eq_length_filter, hperm'.countP_eq,
        List.countP_cons_of_pos (by simpa using hP0big)]
    have hSpw : S.Pairwise (fun X Y => g < (X.iv.gap Y.iv : ℝ)) := by
      have h1 := hpw.sublist (List.filter_sublist (p := fun P => decide (2 ^ m ≤ P.tag)))
      refine List.Pairwise.imp_of_mem ?_ h1
      intro X Y hX hY hXY
      have hX' := (List.mem_filter.mp hX).2
      have hY' := (List.mem_filter.mp hY).2
      simp only [decide_eq_true_eq] at hX' hY'
      have hmin : ((2 ^ m : ℕ) : ℝ) ≤ ((min X.tag Y.tag : ℕ) : ℝ) := by
        exact_mod_cast le_min hX' hY'
      have : par.A * (((2 ^ m : ℕ) : ℝ)) ^ par.p ≤
          par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmin (by linarith)) hA.le
      exact lt_of_le_of_lt this hXY
    have hI := I.le
    have hIc : (I.lo : ℝ) ≤ I.hi := by exact_mod_cast hI
    have key := sep_count g hg0 S.length S I.lo I.hi rfl hSpw (by
      intro P hP
      have hPL := (List.mem_filter.mp hP).1
      have := hin P hPL
      refine ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩) (by linarith)
    rw [hSlen] at key
    push_cast at key
    rw [len_cast]
    have hring : ((c : ℝ) + 1) * (g + 1) = (c : ℝ) * g + c + g + 1 := by ring
    linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hn : ((L'.length : ℕ) : ℝ) * par.A ≤ I.len := by
    have h0 := hlevel 0
    have hcl : L'.countP (fun P => decide (2 ^ 0 ≤ P.tag)) = L'.length := by
      apply List.countP_eq_length.mpr
      intro Q hQ
      have := htag Q (hL'sub Q hQ)
      simpa using this
    rw [hcl] at h0
    simpa [mul_comm] using h0
  obtain ⟨T, hT⟩ : ∃ T, T = (L'.map Core.tag).sum := ⟨(L'.map Core.tag).sum, rfl⟩
  have hTb : ∀ P ∈ L', P.tag < 2 ^ (T + 1) := by
    intro P hP
    have h1 : P.tag ≤ T := hT ▸ List.le_sum_of_mem (List.mem_map_of_mem hP)
    have h2 : T < 2 ^ T := Nat.lt_two_pow_self
    have h3 : 2 ^ T ≤ 2 ^ (T + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlb := list_bound T L' hTb
  have hfin := real_final par.p par.A I.len hp hA hlen L'.length _ T hn hlevel
  have hcast : (((L'.map Core.tag).sum : ℕ) : ℝ) ≤
      2 * (L'.length : ℝ) + ∑ m ∈ Finset.range T, (2 : ℝ) ^ (m + 1) *
        ((L'.countP (fun P => decide (2 ^ (m + 1) ≤ P.tag)) : ℕ) : ℝ) := by
    exact_mod_cast hlb
  exact hcast.trans hfin

end PP.A3Packing
