import imbrie.PXStrong

/-! # PX · the counting lemmas of 6.33 and 6.44 (pure: no state)

* `Dprev_nonneg`, `Dprev_mul_Γ_le` : `0 ≤ D_{k-1}` and `D_{k-1} Γ ≤ q_* ≤ θ_0` (needs `C_invt ≥ 0`).
* `cplus_summable`, `σ5_summable`.
* `pos_count` (6.33): a finite family of positive items whose promotion interval meets a set `Z`
  of sites, with per-`(y,p)` weight at most `D_{k-1}^p`, has `Σ α Γ^p ≤ c_+ |Z|`.
* `res_count` (6.44, residuals): anchors in `Z`, per-`(y,p)` weight `≤ C_res (1+p)^5 D_{k-1}^p`:
  `Σ α Γ^p ≤ C_res σ_5 |Z|`.
* `bare_count` (6.44, bare): at most `3|Z|` bare sources meet `Z`; `norm_bareTerm_le` (unit
  sample). -/

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace PX

open MBL ImbrieModel

variable {L : ℕ} (P : Params)

theorem Dprev_nonneg (k : ℕ) : 0 ≤ P.Dprev k := by
  induction k with
  | zero => simp [Params.Dprev]
  | succ k ih => exact mul_nonneg ih (Real.exp_pos _).le

theorem logterm_nonneg (n : ℕ) : 0 ≤ Real.log (Real.exp 1 * n) / n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · apply div_nonneg _ (Nat.cast_nonneg _)
    have : (1:ℝ) ≤ n := by exact_mod_cast h
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith [Real.add_one_le_exp 1]) this)

theorem Dprev_eq (k : ℕ) : P.Dprev k =
    Real.exp (P.Cinvt * ∑ j ∈ range k, Real.log (Real.exp 1 * P.ashell j) / P.ashell j) := by
  induction k with
  | zero => simp [Params.Dprev]
  | succ k ih =>
    rw [Params.Dprev, ih, ← Real.exp_add, Finset.sum_range_succ]
    congr 1
    ring

theorem Γ_nonneg (hP : P.Valid) : 0 ≤ P.Γ := (Real.rpow_pos_of_pos hP.ε_pos _).le

theorem Dprev_mul_Γ_le (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0) (hC : 0 ≤ P.Cinvt) (k : ℕ) :
    P.Dprev k * P.Γ ≤ θ0 := by
  refine le_trans ?_ hS.q
  apply mul_le_mul_of_nonneg_right _ (Γ_nonneg P hP)
  rw [Dprev_eq]
  apply Real.exp_le_exp.2
  apply mul_le_mul_of_nonneg_left _ hC
  exact hS.Λ_summable.sum_le_tsum _ (fun j _ => logterm_nonneg _)

theorem cplus_summable (θ0 : ℝ) (hS : P.Small θ0) :
    Summable fun j : ℕ => (1 + 2 * P.Cph * (j + 1)) * θ0 ^ (j + 1) := by
  have h0 := hS.θ_pos
  have h1 : ‖θ0‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos h0]; linarith [hS.θ_le]
  have a := summable_geometric_of_lt_one h0.le (by linarith [hS.θ_le])
  have b := summable_pow_mul_geometric_of_norm_lt_one 1 h1
  have := ((a.mul_left (1 + 2 * P.Cph)).add (b.mul_left (2 * P.Cph))).mul_left θ0
  refine this.congr fun j => ?_
  simp only [pow_one]; ring

theorem σ5_summable (θ0 : ℝ) (hS : P.Small θ0) :
    Summable fun n : ℕ => (2 + n : ℝ) ^ 5 * θ0 ^ (n + 1) := by
  have h0 := hS.θ_pos
  have h1 : ‖θ0‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos h0]; linarith [hS.θ_le]
  have b := summable_pow_mul_geometric_of_norm_lt_one 5 h1
  have a := summable_geometric_of_lt_one h0.le (by linarith [hS.θ_le])
  have h2 : ∀ n : ℕ, (2 + n : ℝ) ^ 5 ≤ 1024 * ((n:ℝ) ^ 5 + 1) := by
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    rcases le_or_gt (n:ℝ) 2 with h | h
    · have h4 : (2 + (n : ℝ)) ^ 5 ≤ (4 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have : (4 : ℝ) ^ 5 = 1024 := by norm_num
      linarith [pow_nonneg hn 5]
    · have : (2 + (n:ℝ)) ^ 5 ≤ (2 * n) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      rw [mul_pow] at this
      have h32 : (2 : ℝ) ^ 5 = 32 := by norm_num
      linarith [pow_nonneg hn 5]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (((b.add a).mul_left (1024 * θ0)))
  calc (2 + n : ℝ) ^ 5 * θ0 ^ (n + 1) = θ0 * ((2 + n : ℝ) ^ 5 * θ0 ^ n) := by ring
    _ ≤ θ0 * (1024 * ((n:ℝ) ^ 5 + 1) * θ0 ^ n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h2 n) (pow_nonneg h0.le n)) h0.le
    _ = 1024 * θ0 * ((n:ℝ) ^ 5 * θ0 ^ n + θ0 ^ n) := by ring

theorem norm_bareTerm_le (ω : Disorder) (o : ℤ) (hω : AJGood.UnitBox ω)
    (src : Fin L ⊕ Fin (L + 1)) : ‖bareTerm ω o src‖ ≤ 1 := by
  have hs : ∀ b, |spinSign b| ≤ 1 := by intro b; unfold spinSign; split_ifs <;> simp
  have hl : ∀ (s : Config L) k, |leftSpin s k| ≤ 1 := by
    intro s k; unfold leftSpin
    refine Fin.cases ?_ (fun i => ?_) k <;> simp [hs]
  have hr : ∀ (s : Config L) k, |rightSpin s k| ≤ 1 := by
    intro s k; unfold rightSpin
    refine Fin.lastCases ?_ (fun i => ?_) k <;> simp [hs]
  cases src with
  | inl i =>
    unfold bareTerm
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hω.2.1 (o + i.val))).trans (hs (s i))
  | inr k =>
    unfold bareTerm
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
    have h12 : |bond ω (o + k.val - 1)| * |leftSpin s k| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) (hω.2.2 (o + k.val - 1))).trans (hl s k)
    exact (mul_le_of_le_one_left (abs_nonneg _) h12).trans (hr s k)

theorem fiber_sum {ι β : Type*} [Fintype ι] [DecidableEq β] (g : ι → β) (T : Finset β)
    (hg : ∀ i, g i ∈ T) (w : ι → ℝ) :
    ∑ i, w i = ∑ t ∈ T, ∑ i, if g i = t then w i else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp [hg i]

theorem sum_grade_le (G : Finset ℕ) (hG : ∀ q ∈ G, 1 ≤ q) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f (j + 1))
    (hs : Summable fun j => f (j + 1)) : ∑ q ∈ G, f q ≤ ∑' j, f (j + 1) := by
  have : ∑ q ∈ G, f q = ∑ j ∈ G.image (fun q => q - 1), f (j + 1) := by
    rw [Finset.sum_image (fun a ha b hb h => by
      have := hG a ha; have := hG b hb
      have h' : a - 1 = b - 1 := h
      omega)]
    exact Finset.sum_congr rfl fun q hq => by
      have := hG q hq; congr 1; omega
  rw [this]
  exact hs.sum_le_tsum _ (fun j _ => hf j)

theorem card_close_le (L r : ℕ) (z : Fin L) :
    ((Finset.univ.filter fun y : Fin L => |(y : ℤ) - z| ≤ r).card : ℝ) ≤ 2 * r + 1 := by
  have h : (Finset.univ.filter fun y : Fin L => |(y : ℤ) - z| ≤ r).card ≤
      (Finset.Icc (-(r : ℤ)) r).card := by
    apply Finset.card_le_card_of_injOn (fun y : Fin L => (y : ℤ) - z)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact abs_le.1 hy
    · intro a _ b _ hab
      apply Fin.ext
      have : (a : ℤ) = b := by simpa using hab
      exact_mod_cast this
  have h2 : (Finset.Icc (-(r : ℤ)) r).card = 2 * r + 1 := by
    rw [Int.card_Icc]; omega
  have : ((Finset.univ.filter fun y : Fin L => |(y : ℤ) - z| ≤ r).card : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by
    exact_mod_cast h2 ▸ h
  simpa using this

theorem interval_dist {L : ℕ} {I : Finset (Fin L)} (hI : PKOutputs.IsInterval I) {a b : Fin L}
    (ha : a ∈ I) (hb : b ∈ I) : |(a : ℤ) - b| + 1 ≤ I.card := by
  have hsub : Finset.Icc (min a b) (max a b) ⊆ I := by
    intro w hw
    rw [Finset.mem_Icc] at hw
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h] at hw
      exact hI a b w ha hb hw.1 hw.2
    · rw [min_eq_right h, max_eq_left h] at hw
      exact hI b a w hb ha hw.1 hw.2
  have := Finset.card_le_card hsub
  rw [Fin.card_Icc] at this
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h] at this
    have h' : (a : ℕ) ≤ b := h
    rw [abs_of_nonpos (by omega)]
    omega
  · rw [min_eq_right h, max_eq_left h] at this
    have h' : (b : ℕ) ≤ a := h
    rw [abs_of_nonneg (by omega)]
    omega

theorem pos_count {ι : Type*} [Fintype ι] (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0)
    (hC : 0 ≤ P.Cinvt) (k : ℕ) (Z : Finset (Fin L)) (p : ι → ℕ) (x : ι → Fin L) (α : ι → ℝ)
    (I0 : ι → Finset (Fin L)) (hp : ∀ i, 1 ≤ p i) (hα : ∀ i, 0 ≤ α i) (hx : ∀ i, x i ∈ I0 i)
    (hI : ∀ i, PKOutputs.IsInterval (I0 i)) (hcard : ∀ i, ((I0 i).card : ℝ) ≤ P.Cph * p i)
    (hZ : ∀ i, (I0 i ∩ Z).Nonempty)
    (hreg : ∀ y q, ∑ i, (if x i = y ∧ p i = q then α i else 0) ≤ P.Dprev k ^ q) :
    ∑ i, P.M (α i) (p i) ≤ P.cplus θ0 * Z.card := by
  choose z hz using hZ
  have hzI : ∀ i, z i ∈ I0 i := fun i => (Finset.mem_inter.1 (hz i)).1
  have hzZ : ∀ i, z i ∈ Z := fun i => (Finset.mem_inter.1 (hz i)).2
  have hCph : (0:ℝ) ≤ P.Cph := by linarith [hP.Cph]
  let m : ℕ → ℕ := fun q => ⌊P.Cph * q⌋₊
  have hdist : ∀ i, |(x i : ℤ) - z i| ≤ (m (p i) : ℤ) := by
    intro i
    have h1 := interval_dist (hI i) (hx i) (hzI i)
    have hd : (((|(x i : ℤ) - z i|).toNat : ℕ) : ℤ) = |(x i : ℤ) - z i| :=
      Int.toNat_of_nonneg (abs_nonneg _)
    have hdn : (|(x i : ℤ) - z i|).toNat + 1 ≤ (I0 i).card := by omega
    have h3 : (|(x i : ℤ) - z i|).toNat ≤ m (p i) := by
      apply Nat.le_floor
      have : (((|(x i : ℤ) - z i|).toNat + 1 : ℕ) : ℝ) ≤ ((I0 i).card : ℝ) := by
        exact_mod_cast hdn
      push_cast at this
      linarith [hcard i]
    omega
  set G : Finset ℕ := Finset.univ.image p with hG
  have hΓ := Γ_nonneg P hP
  have hDΓ : ∀ q, (P.Dprev k * P.Γ) ^ q ≤ θ0 ^ q := fun q =>
    pow_le_pow_left₀ (mul_nonneg (Dprev_nonneg P k) hΓ) (Dprev_mul_Γ_le P θ0 hP hS hC k) q
  have key : ∀ (z0 : Fin L) (q : ℕ), ∑ y : Fin L, ∑ i, (if (z i, p i, x i) = (z0, q, y) then
      P.M (α i) (p i) else 0) ≤ (1 + 2 * P.Cph * q) * θ0 ^ q := by
    intro z0 q
    have hy : ∀ y : Fin L, ∑ i, (if (z i, p i, x i) = (z0, q, y) then P.M (α i) (p i) else 0) ≤
        if |(y : ℤ) - z0| ≤ (m q : ℤ) then (P.Dprev k * P.Γ) ^ q else 0 := by
      intro y
      split_ifs with hc
      · calc _ ≤ ∑ i, P.Γ ^ q * (if x i = y ∧ p i = q then α i else 0) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs with h1 h2
              · simp only [Prod.mk.injEq] at h1
                obtain ⟨_, h2', _⟩ := h1
                simp [Params.M, h2', mul_comm]
              · simp only [Prod.mk.injEq] at h1
                exact absurd ⟨h1.2.2, h1.2.1⟩ h2
              · exact mul_nonneg (pow_nonneg hΓ _) (hα i)
              · simp
          _ = P.Γ ^ q * ∑ i, (if x i = y ∧ p i = q then α i else 0) := by rw [Finset.mul_sum]
          _ ≤ P.Γ ^ q * P.Dprev k ^ q :=
              mul_le_mul_of_nonneg_left (hreg y q) (pow_nonneg hΓ _)
          _ = _ := by rw [mul_pow, mul_comm]
      · refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
        rw [ite_eq_right_iff]
        intro h
        exfalso
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        apply hc
        have := hdist i
        rw [h3, h1, h2] at this
        exact this
    calc _ ≤ ∑ y : Fin L, (if |(y : ℤ) - z0| ≤ (m q : ℤ) then (P.Dprev k * P.Γ) ^ q else 0) :=
          Finset.sum_le_sum fun y _ => hy y
      _ = ((Finset.univ.filter fun y : Fin L => |(y : ℤ) - z0| ≤ (m q : ℤ)).card : ℝ) *
            (P.Dprev k * P.Γ) ^ q := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + 2 * P.Cph * q) * θ0 ^ q := by
          apply mul_le_mul _ (hDΓ q) (pow_nonneg (mul_nonneg (Dprev_nonneg P k) hΓ) _)
            (by positivity)
          have h1 := card_close_le L (m q) z0
          have h2 : (m q : ℝ) ≤ P.Cph * q := Nat.floor_le (by positivity)
          linarith
  have hT : ∀ i, (z i, p i, x i) ∈ Z ×ˢ (G ×ˢ (Finset.univ : Finset (Fin L))) := by
    intro i
    simp [hzZ i, hG]
  rw [fiber_sum (fun i => (z i, p i, x i)) _ hT, Finset.sum_product]
  have hc := cplus_summable P θ0 hS
  have hsum : ∀ z0 ∈ Z, ∑ t ∈ G ×ˢ (Finset.univ : Finset (Fin L)), ∑ i,
      (if (z i, p i, x i) = (z0, t) then P.M (α i) (p i) else 0) ≤ P.cplus θ0 := by
    intro z0 _
    rw [Finset.sum_product]
    calc _ ≤ ∑ q ∈ G, (1 + 2 * P.Cph * q) * θ0 ^ q := Finset.sum_le_sum fun q _ => key z0 q
      _ ≤ _ := by
        have := sum_grade_le G (by intro q hq; simp only [hG, Finset.mem_image] at hq
                                   obtain ⟨i, _, rfl⟩ := hq; exact hp i)
          (fun q => (1 + 2 * P.Cph * q) * θ0 ^ q)
          (fun j => by have := hS.θ_pos; positivity) (by simpa using hc)
        simpa [Params.cplus] using this
  calc _ ≤ ∑ z0 ∈ Z, P.cplus θ0 := Finset.sum_le_sum hsum
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem res_count {ι : Type*} [Fintype ι] (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0)
    (hC : 0 ≤ P.Cinvt) (k : ℕ) (Z : Finset (Fin L)) (p : ι → ℕ) (x : ι → Fin L) (α : ι → ℝ)
    (hp : ∀ i, 1 ≤ p i) (hα : ∀ i, 0 ≤ α i) (hZ : ∀ i, x i ∈ Z)
    (hreg : ∀ y q, ∑ i, (if x i = y ∧ p i = q then α i else 0) ≤
      P.Cres * (1 + q) ^ 5 * P.Dprev k ^ q) :
    ∑ i, P.M (α i) (p i) ≤ P.Cres * Params.σ5 θ0 * Z.card := by
  set G : Finset ℕ := Finset.univ.image p with hG
  have hΓ := Γ_nonneg P hP
  have hCres : 0 ≤ P.Cres := by linarith [hP.Cres]
  have hDΓ : ∀ q, (P.Dprev k * P.Γ) ^ q ≤ θ0 ^ q := fun q =>
    pow_le_pow_left₀ (mul_nonneg (Dprev_nonneg P k) hΓ) (Dprev_mul_Γ_le P θ0 hP hS hC k) q
  have key : ∀ (y : Fin L) (q : ℕ), ∑ i, (if (x i, p i) = (y, q) then P.M (α i) (p i) else 0) ≤
      P.Cres * ((1 + q) ^ 5 * θ0 ^ q) := by
    intro y q
    calc _ ≤ ∑ i, P.Γ ^ q * (if x i = y ∧ p i = q then α i else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have _ := hα i
            by_cases h : (x i, p i) = (y, q)
            · simp only [Prod.mk.injEq] at h
              obtain ⟨h1, h2⟩ := h
              simp [h1, h2, Params.M, mul_comm]
            · by_cases h' : x i = y ∧ p i = q
              · exact absurd (by simp [h'.1, h'.2]) h
              · simp [h, h']
      _ = P.Γ ^ q * ∑ i, (if x i = y ∧ p i = q then α i else 0) := by rw [Finset.mul_sum]
      _ ≤ P.Γ ^ q * (P.Cres * (1 + q) ^ 5 * P.Dprev k ^ q) :=
          mul_le_mul_of_nonneg_left (hreg y q) (pow_nonneg hΓ _)
      _ = P.Cres * (1 + q) ^ 5 * (P.Dprev k * P.Γ) ^ q := by rw [mul_pow]; ring
      _ ≤ P.Cres * (1 + q) ^ 5 * θ0 ^ q := mul_le_mul_of_nonneg_left (hDΓ q) (by positivity)
      _ = _ := by ring
  have hT : ∀ i, (x i, p i) ∈ Z ×ˢ G := by
    intro i
    simp [hZ i, hG]
  rw [fiber_sum (fun i => (x i, p i)) _ hT, Finset.sum_product]
  have hc := σ5_summable P θ0 hS
  have hsum : ∀ y ∈ Z, ∑ q ∈ G, ∑ i, (if (x i, p i) = (y, q) then P.M (α i) (p i) else 0) ≤
      P.Cres * Params.σ5 θ0 := by
    intro y _
    calc _ ≤ ∑ q ∈ G, P.Cres * ((1 + (q : ℝ)) ^ 5 * θ0 ^ q) :=
          Finset.sum_le_sum fun q _ => key y q
      _ = P.Cres * ∑ q ∈ G, ((1 + (q : ℝ)) ^ 5 * θ0 ^ q) := by rw [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hCres
        have := sum_grade_le G (by intro q hq; simp only [hG, Finset.mem_image] at hq
                                   obtain ⟨i, _, rfl⟩ := hq; exact hp i)
          (fun q => (1 + (q : ℝ)) ^ 5 * θ0 ^ q)
          (fun j => by have := hS.θ_pos; positivity)
          (by
            refine hc.congr fun n => ?_
            push_cast; ring_nf)
        refine this.trans (le_of_eq ?_)
        unfold Params.σ5
        refine tsum_congr fun n => ?_
        push_cast; ring_nf
  calc _ ≤ ∑ y ∈ Z, P.Cres * Params.σ5 θ0 := Finset.sum_le_sum hsum
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem bare_count (Z : Finset (Fin L)) (S : Finset (Fin L ⊕ Fin (L + 1)))
    (hS : ∀ src ∈ S, (bareSites src ∩ Z).Nonempty) : S.card ≤ 3 * Z.card := by
  have hsub : S ⊆ (Z.image Sum.inl ∪ Z.image (fun i => Sum.inr (Fin.castSucc i))) ∪
      Z.image (fun i => Sum.inr (Fin.succ i)) := by
    intro src hsrc
    obtain ⟨i, hi⟩ := hS src hsrc
    rw [Finset.mem_inter] at hi
    obtain ⟨hi1, hi2⟩ := hi
    cases src with
    | inl j =>
      simp only [bareSites, Finset.mem_singleton] at hi1
      subst hi1
      simp [hi2]
    | inr k =>
      simp only [bareSites, Finset.mem_filter, Finset.mem_univ, true_and] at hi1
      simp only [Finset.mem_union, Finset.mem_image]
      rcases hi1 with h | h
      · right; exact ⟨i, hi2, by congr 1; apply Fin.ext; simp [h]⟩
      · left; right; exact ⟨i, hi2, by congr 1; apply Fin.ext; simp [h]⟩
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Z.image (Sum.inl : Fin L → Fin L ⊕ Fin (L + 1))).card +
          (Z.image (fun i : Fin L => (Sum.inr (Fin.castSucc i) : Fin L ⊕ Fin (L + 1)))).card +
          (Z.image (fun i : Fin L => (Sum.inr (Fin.succ i) : Fin L ⊕ Fin (L + 1)))).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ Z.card + Z.card + Z.card :=
        Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
          Finset.card_image_le
    _ = 3 * Z.card := by ring

end PX
