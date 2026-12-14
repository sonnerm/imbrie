import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # QUNearAlg · near-values algebra of the weak pass above its primitives

Round of 2026-12-07 23:00, worker `QUNear` (`UP_BRIEF2.md`). Log: `QU_NEAR_log.md`.

The completed weak pass (`PX.FC.cpassC`) builds every operator it writes from four primitives of a
selected record `g` (the split `π.gd g`, the shells `π.A g t`, the record's operator, the reference
`D`) by: the cap (`I1WPass.cap`: the radial retraction onto the ball of radius `M_t`), finite sums,
one commutator with `D` (the residual), and nested commutators (`PX.FC.nest`, the words). This file
proves, in an arbitrary normed ring, how each of these moves when its inputs move, **per item** and in
the **relative (majorant) form**: if every input is within `η ×` its majorant of its partner, a word of
`m` shells is within `(η₀ + m η) ×` its majorant of its partner. No state, no index type: these are the
analytic steps of the near-values pass once the items of two states are matched.

* `cm`, `norm_cm_le`, `norm_cm_sub_le`: the commutator.
* `nestF`, **`norm_nestF_le`**, **`norm_nestF_sub_le`**: nested commutators with majorants
  (`‖A i‖, ‖A' i‖ ≤ M i`, `‖A' i − A i‖ ≤ η M i`, `‖F‖, ‖F'‖ ≤ M₀`, `‖F' − F‖ ≤ η₀ M₀`):
  `‖nest' − nest‖ ≤ (η₀ + m η) · 2^m · M₀ · ∏ M i`.
* `radial`, `radial_mem`, **`norm_radial_smul_le`**, **`norm_radial_smul_sub_le`**: the cap is
  `2`-Lipschitz (`‖cap(A') A' − cap(A) A‖ ≤ 2 ‖A' − A‖`), whatever the majorant `M ≥ 0`.
* **`norm_res_sub_le`**: the residual `g^off + [Â_g, D]`.
* `norm_sum_sub_le`: finite sums.
* **`two_comp_step`**, **`two_comp_run`**: the weighted two-component ledger (pure arithmetic). If two
  nonnegative distances obey `a' ≤ (1+α) a + β b + i_a`, `b' ≤ ρ a + (1+σ) b + i_b`, then `a + λ b` obeys a
  one-component inequality with excess `max (α + λ ρ) (σ + β/λ)`. CAUTION on its use for the run
  (`QU_NEAR_log.md` N9): if `a` is the summed distance of the atoms and `b` ONE relative number for all
  records, `β` must bound the majorants of all atoms promoted at the clock in the whole volume, so the excess
  is volume-dependent; the induction over clocks should carry per-item bounds (`QUNear.NearVal`).
-/

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace QUNearAlg

/-! ## 1. Commutators -/

section Ring
variable {R : Type*} [NormedRing R]

/-- The commutator `[A, Y] = A Y − Y A` (the convention of `PX.comm`). -/
def cm (A Y : R) : R := A * Y - Y * A

theorem norm_cm_le (A Y : R) : ‖cm A Y‖ ≤ 2 * ‖A‖ * ‖Y‖ := by
  unfold cm
  calc ‖A * Y - Y * A‖ ≤ ‖A * Y‖ + ‖Y * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖Y‖ + ‖Y‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖Y‖ := by ring

/-- **The commutator moves by the motion of each argument times the size of the other.** -/
theorem norm_cm_sub_le (A A' Y Y' : R) :
    ‖cm A' Y' - cm A Y‖ ≤ 2 * ‖A' - A‖ * ‖Y'‖ + 2 * ‖A‖ * ‖Y' - Y‖ := by
  have e : cm A' Y' - cm A Y = cm (A' - A) Y' + cm A (Y' - Y) := by
    unfold cm
    noncomm_ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_cm_le _ _) (norm_cm_le _ _))

/-- **The residual `g^off + [Â_g, D]`** between two points. -/
theorem norm_res_sub_le (g g' Ag Ag' D D' : R) :
    ‖(g' + cm Ag' D') - (g + cm Ag D)‖ ≤
      ‖g' - g‖ + 2 * ‖Ag' - Ag‖ * ‖D'‖ + 2 * ‖Ag‖ * ‖D' - D‖ := by
  have e : (g' + cm Ag' D') - (g + cm Ag D) = (g' - g) + (cm Ag' D' - cm Ag D) := by abel
  rw [e]
  calc ‖(g' - g) + (cm Ag' D' - cm Ag D)‖ ≤ ‖g' - g‖ + ‖cm Ag' D' - cm Ag D‖ := norm_add_le _ _
    _ ≤ ‖g' - g‖ + (2 * ‖Ag' - Ag‖ * ‖D'‖ + 2 * ‖Ag‖ * ‖D' - D‖) :=
        add_le_add le_rfl (norm_cm_sub_le _ _ _ _)
    _ = _ := by ring

theorem norm_sum_sub_le {ι : Type*} (s : Finset ι) (f f' : ι → R) :
    ‖∑ i ∈ s, f' i - ∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f' i - f i‖ := by
  rw [← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

/-! ## 2. Nested commutators -/

/-- **Nested commutators** `[A_{m-1}, … [A_1, [A_0, F]]]` (the fold of `PX.FC.nest`: the first shell
of the word is applied first). -/
def nestF : {m : ℕ} → (Fin m → R) → R → R
  | 0, _, F => F
  | _ + 1, A, F => nestF (fun i => A i.succ) (cm (A 0) F)

theorem nestF_succ {m : ℕ} (A : Fin (m + 1) → R) (F : R) :
    nestF A F = nestF (fun i => A i.succ) (cm (A 0) F) := rfl

/-- `nestF` is the left fold over the list of the shells. -/
theorem nestF_eq_foldl : ∀ {m : ℕ} (A : Fin m → R) (F : R),
    nestF A F = (List.ofFn A).foldl (fun Y B => cm B Y) F
  | 0, _, _ => by simp [nestF]
  | m + 1, A, F => by
    rw [nestF_succ, nestF_eq_foldl, List.ofFn_succ, List.foldl_cons]

/-- **The majorant of a word**: `‖nest‖ ≤ 2^m · M₀ · ∏ M i`. -/
theorem norm_nestF_le : ∀ {m : ℕ} (A : Fin m → R) (F : R) (M : Fin m → ℝ) (M0 : ℝ),
    (∀ i, ‖A i‖ ≤ M i) → ‖F‖ ≤ M0 → ‖nestF A F‖ ≤ 2 ^ m * M0 * ∏ i, M i
  | 0, _, F, _, M0, _, hF => by simpa [nestF] using hF
  | m + 1, A, F, M, M0, hA, hF => by
    have hM0 : 0 ≤ M0 := (norm_nonneg _).trans hF
    have hc : ‖cm (A 0) F‖ ≤ 2 * M 0 * M0 := by
      refine (norm_cm_le _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA 0) zero_le_two) hF (norm_nonneg _)
        (mul_nonneg zero_le_two ((norm_nonneg _).trans (hA 0)))
    have ih := norm_nestF_le (fun i => A i.succ) (cm (A 0) F) (fun i => M i.succ) (2 * M 0 * M0)
      (fun i => hA i.succ) hc
    rw [nestF_succ, Fin.prod_univ_succ]
    refine ih.trans (le_of_eq ?_)
    ring

/-- **A word moves by `(η₀ + m η)` times its majorant** when its seed moves by `η₀ ×` its majorant and
every shell by `η ×` its majorant. -/
theorem norm_nestF_sub_le : ∀ {m : ℕ} (A A' : Fin m → R) (F F' : R) (M : Fin m → ℝ) (M0 η η0 : ℝ),
    (∀ i, ‖A i‖ ≤ M i) → (∀ i, ‖A' i‖ ≤ M i) → (∀ i, ‖A' i - A i‖ ≤ η * M i) →
    ‖F‖ ≤ M0 → ‖F'‖ ≤ M0 → ‖F' - F‖ ≤ η0 * M0 →
    ‖nestF A' F' - nestF A F‖ ≤ (η0 + m * η) * (2 ^ m * M0 * ∏ i, M i)
  | 0, _, _, F, F', _, M0, η, η0, _, _, _, _, _, hd => by
    simpa [nestF] using hd
  | m + 1, A, A', F, F', M, M0, η, η0, hA, hA', hd, hF, hF', hd0 => by
    have hM0 : 0 ≤ M0 := (norm_nonneg _).trans hF
    have hMi : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hA i)
    have hc : ‖cm (A 0) F‖ ≤ 2 * M 0 * M0 := by
      refine (norm_cm_le _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA 0) zero_le_two) hF (norm_nonneg _)
        (mul_nonneg zero_le_two (hMi 0))
    have hc' : ‖cm (A' 0) F'‖ ≤ 2 * M 0 * M0 := by
      refine (norm_cm_le _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA' 0) zero_le_two) hF' (norm_nonneg _)
        (mul_nonneg zero_le_two (hMi 0))
    have hcd : ‖cm (A' 0) F' - cm (A 0) F‖ ≤ (η0 + η) * (2 * M 0 * M0) := by
      refine (norm_cm_sub_le _ _ _ _).trans ?_
      have h1 : 2 * ‖A' 0 - A 0‖ * ‖F'‖ ≤ 2 * (η * M 0) * M0 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hd 0) zero_le_two) hF' (norm_nonneg _)
          (mul_nonneg zero_le_two ((norm_nonneg _).trans (hd 0)))
      have h2 : 2 * ‖A 0‖ * ‖F' - F‖ ≤ 2 * M 0 * (η0 * M0) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hA 0) zero_le_two) hd0 (norm_nonneg _)
          (mul_nonneg zero_le_two (hMi 0))
      calc 2 * ‖A' 0 - A 0‖ * ‖F'‖ + 2 * ‖A 0‖ * ‖F' - F‖
          ≤ 2 * (η * M 0) * M0 + 2 * M 0 * (η0 * M0) := add_le_add h1 h2
        _ = (η0 + η) * (2 * M 0 * M0) := by ring
    have ih := norm_nestF_sub_le (fun i => A i.succ) (fun i => A' i.succ) (cm (A 0) F)
      (cm (A' 0) F') (fun i => M i.succ) (2 * M 0 * M0) η (η0 + η) (fun i => hA i.succ)
      (fun i => hA' i.succ) (fun i => hd i.succ) hc hc' hcd
    rw [nestF_succ, nestF_succ, Fin.prod_univ_succ]
    refine ih.trans (le_of_eq ?_)
    push_cast
    ring

end Ring

/-! ## 3. The cap: the radial retraction onto a ball -/

section Radial
variable {E : Type*} [NormedAddCommGroup E]

/-- The cap multiplier of `I1WPass.cap` at a principal that is not crowded: `1` at `A = 0`, else
`min 1 (M / ‖A‖)`. -/
noncomputable def radial (M : ℝ) (A : E) : ℝ := if ‖A‖ = 0 then 1 else min 1 (M / ‖A‖)

theorem radial_of_le {M : ℝ} {A : E} (h : ‖A‖ ≤ M) : radial M A = 1 := by
  unfold radial
  split_ifs with h0
  · rfl
  · have hp : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact min_eq_left ((one_le_div hp).2 h)

theorem radial_of_lt {M : ℝ} {A : E} (h : M < ‖A‖) (hM : 0 ≤ M) : radial M A = M / ‖A‖ := by
  have hp : 0 < ‖A‖ := lt_of_le_of_lt hM h
  unfold radial
  simp only [hp.ne', ↓reduceIte]
  exact min_eq_right ((div_le_one hp).2 h.le)

theorem radial_mem {M : ℝ} (hM : 0 ≤ M) (A : E) : 0 ≤ radial M A ∧ radial M A ≤ 1 := by
  by_cases h : ‖A‖ ≤ M
  · rw [radial_of_le h]
    exact ⟨zero_le_one, le_rfl⟩
  · have h' : M < ‖A‖ := not_le.1 h
    have hp : 0 < ‖A‖ := lt_of_le_of_lt hM h'
    rw [radial_of_lt h' hM]
    exact ⟨div_nonneg hM hp.le, (div_le_one hp).2 h'.le⟩

/-- The capped shell is no larger than the shell, and no larger than the majorant. -/
theorem norm_radial_smul_le [NormedSpace ℝ E] {M : ℝ} (hM : 0 ≤ M) (A : E) :
    ‖radial M A • A‖ ≤ ‖A‖ ∧ ‖radial M A • A‖ ≤ M := by
  by_cases h : ‖A‖ ≤ M
  · rw [radial_of_le h, one_smul]
    exact ⟨le_rfl, h⟩
  · have h' : M < ‖A‖ := not_le.1 h
    have hp : 0 < ‖A‖ := lt_of_le_of_lt hM h'
    rw [radial_of_lt h' hM, norm_smul, Real.norm_of_nonneg (div_nonneg hM hp.le),
      div_mul_cancel₀ _ hp.ne']
    exact ⟨h'.le, le_rfl⟩

private theorem radial_out_in [NormedSpace ℝ E] {M : ℝ} (hM : 0 ≤ M) {A A' : E} (h : ‖A‖ ≤ M) (h' : M < ‖A'‖) :
    ‖radial M A' • A' - radial M A • A‖ ≤ 2 * ‖A' - A‖ := by
  have hp : 0 < ‖A'‖ := lt_of_le_of_lt hM h'
  rw [radial_of_le h, one_smul, radial_of_lt h' hM]
  have e : (M / ‖A'‖) • A' - A = (A' - A) - (1 - M / ‖A'‖) • A' := by
    rw [sub_smul, one_smul]
    abel
  have hc : 0 ≤ 1 - M / ‖A'‖ := sub_nonneg.2 ((div_le_one hp).2 h'.le)
  have hn : ‖(1 - M / ‖A'‖) • A'‖ = ‖A'‖ - M := by
    rw [norm_smul, Real.norm_of_nonneg hc, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  have hrev : ‖A'‖ - ‖A‖ ≤ ‖A' - A‖ := norm_sub_norm_le _ _
  rw [e]
  calc ‖(A' - A) - (1 - M / ‖A'‖) • A'‖ ≤ ‖A' - A‖ + ‖(1 - M / ‖A'‖) • A'‖ := norm_sub_le _ _
    _ = ‖A' - A‖ + (‖A'‖ - M) := by rw [hn]
    _ ≤ 2 * ‖A' - A‖ := by linarith

/-- **The cap is `2`-Lipschitz**: `‖cap(A') A' − cap(A) A‖ ≤ 2 ‖A' − A‖`, for every majorant
`M ≥ 0` (the same on both sides: the majorant of a shell is metadata). -/
theorem norm_radial_smul_sub_le [NormedSpace ℝ E] {M : ℝ} (hM : 0 ≤ M) (A A' : E) :
    ‖radial M A' • A' - radial M A • A‖ ≤ 2 * ‖A' - A‖ := by
  by_cases h : ‖A‖ ≤ M
  · by_cases h' : ‖A'‖ ≤ M
    · rw [radial_of_le h, radial_of_le h', one_smul, one_smul]
      linarith [norm_nonneg (A' - A)]
    · exact radial_out_in hM h (not_le.1 h')
  · have hlt : M < ‖A‖ := not_le.1 h
    by_cases h' : ‖A'‖ ≤ M
    · have := radial_out_in hM h' hlt
      rw [norm_sub_rev, norm_sub_rev A' A]
      exact this
    · have hlt' : M < ‖A'‖ := not_le.1 h'
      have hp : 0 < ‖A‖ := lt_of_le_of_lt hM hlt
      have hp' : 0 < ‖A'‖ := lt_of_le_of_lt hM hlt'
      rw [radial_of_lt hlt hM, radial_of_lt hlt' hM]
      have e : (M / ‖A'‖) • A' - (M / ‖A‖) • A =
          (M / ‖A'‖) • (A' - A) + (M / ‖A'‖ - M / ‖A‖) • A := by
        rw [smul_sub, sub_smul]
        abel
      have h1 : ‖(M / ‖A'‖) • (A' - A)‖ ≤ ‖A' - A‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hM hp'.le)]
        exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hp').2 hlt'.le)
      have h2 : ‖(M / ‖A'‖ - M / ‖A‖) • A‖ ≤ ‖A' - A‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have e2 : (M / ‖A'‖ - M / ‖A‖) * ‖A‖ = (M / ‖A'‖) * (‖A‖ - ‖A'‖) := by
          field_simp
        have hab : |M / ‖A'‖ - M / ‖A‖| * ‖A‖ = |(M / ‖A'‖ - M / ‖A‖) * ‖A‖| := by
          rw [abs_mul, abs_of_pos hp]
        rw [hab, e2, abs_mul, abs_of_nonneg (div_nonneg hM hp'.le)]
        have h3 : |‖A‖ - ‖A'‖| ≤ ‖A' - A‖ := by
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le _ _
        calc M / ‖A'‖ * |‖A‖ - ‖A'‖| ≤ 1 * ‖A' - A‖ :=
              mul_le_mul ((div_le_one hp').2 hlt'.le) h3 (abs_nonneg _) zero_le_one
          _ = ‖A' - A‖ := one_mul _
      rw [e]
      calc ‖(M / ‖A'‖) • (A' - A) + (M / ‖A'‖ - M / ‖A‖) • A‖
          ≤ ‖(M / ‖A'‖) • (A' - A)‖ + ‖(M / ‖A'‖ - M / ‖A‖) • A‖ := norm_add_le _ _
        _ ≤ 2 * ‖A' - A‖ := by linarith

end Radial

/-! ## 4. The weighted two-component ledger -/

/-- **One clock of the weighted ledger.** `a`: the distance of the references (atoms, absolute);
`b`: the distance of the records (relative to their majorants). With a weight `lam > 0`, the single
number `a + lam · b` obeys a one-component inequality whose excess is
`max (α + lam ρ) (σ + β / lam)`. -/
theorem two_comp_step {a b a' b' α β ρ σ ia ib lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam)
    (h1 : a' ≤ (1 + α) * a + β * b + ia) (h2 : b' ≤ ρ * a + (1 + σ) * b + ib) :
    a' + lam * b' ≤ (1 + max (α + lam * ρ) (σ + β / lam)) * (a + lam * b) + (ia + lam * ib) := by
  have hm1 : α + lam * ρ ≤ max (α + lam * ρ) (σ + β / lam) := le_max_left _ _
  have hm2 : σ + β / lam ≤ max (α + lam * ρ) (σ + β / lam) := le_max_right _ _
  have e1 : (1 + (α + lam * ρ)) * a ≤ (1 + max (α + lam * ρ) (σ + β / lam)) * a :=
    mul_le_mul_of_nonneg_right (by linarith) ha
  have e2 : (1 + (σ + β / lam)) * (lam * b) ≤ (1 + max (α + lam * ρ) (σ + β / lam)) * (lam * b) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hlam.le hb)
  have e3 : β / lam * (lam * b) = β * b := by
    field_simp
  have h2' : lam * b' ≤ lam * (ρ * a + (1 + σ) * b + ib) := mul_le_mul_of_nonneg_left h2 hlam.le
  nlinarith [e1, e2, e3, h1, h2']

/-- **The weighted ledger along the clocks**: from the two-component inequalities at every clock, with
nonnegative distances, the weighted distance `a k + lam · b k` obeys the one-component inequality of
`QUP5.LedgerLip.step` with the excess `θ k = max (α k + lam ρ k) (σ k + β k / lam)` and the injection
`ia k + lam · ib k`. -/
theorem two_comp_run {a b α β ρ σ ia ib : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam) (N : ℕ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (h1 : ∀ k < N, a (k + 1) ≤ (1 + α k) * a k + β k * b k + ia k)
    (h2 : ∀ k < N, b (k + 1) ≤ ρ k * a k + (1 + σ k) * b k + ib k) :
    ∀ k < N, a (k + 1) + lam * b (k + 1) ≤
      (1 + max (α k + lam * ρ k) (σ k + β k / lam)) * (a k + lam * b k) + (ia k + lam * ib k) :=
  fun k hk => two_comp_step (ha k) (hb k) hlam (h1 k hk) (h2 k hk)

end QUNearAlg
