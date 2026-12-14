import imbrie.I1BCalc
import imbrie.I1EDD
import imbrie.I1ETr

/-!
# I1EShell: formula (2.2) of Definition S at one coordinate line, and its slope

Round of 2026-12-07, worker B2 (stage B2-1). Source at the tip: `imbrie/i1_bounds.md` (IB) §2.2,
the frame-free form l.273–290:
`Σ_y w(y)𝔰_t[y] = Q̂[𝔎_t(Ŵ)]`, `Q̂[V̂] = Tr_copies((1 ⊗ ϱ̂)V̂)` (2.2), `Ŵ = W ⊗ 1`, `𝔎_t` the six lines
of the pure shells (l.253–258) with the references `Ê(l,r)` lifted and the increments differences
of lifts of the connectors; Definition S l.263–271 (`A_t = antisym(…)`); §2.4 (S3) l.381–396.
LEAN-abs: complex matrices on `n × c` (`n` the configurations, `c` those of the copies).

**The formula.** `shellF K S q δ E Xs ρ W = antisym(pev ρ (adChain Xs (DD K S q δ E (W ⊗ 1))))`:
`DD` is the divided difference of order `q` (IB (2.1), `I1EDD.DD`) in the lifted references
`E_0, E_1, E_2`, `adChain [X_1, …] V = [X_1, [X_2, … V]]` the connector commutators (`ad` of the
increments), `pev ρ` the partial evaluation by the state `ϱ̂` of the copies (`I1NRAux.pev`, IB's `Q̂`),
`antisym V = (V − V^*)/2`. A lift is `ι_U(A) = U(A ⊗ 1)Uᴴ`, `U` a unitary of `n × c` (a permutation
of tensor factors in IB; any unitary here); an increment is `incr s U A = Σ_a s_a ι_{U_a}(A)`,
`|s_a| ≤ 1` (`e_j, b_j, c_j`: two lifts; `m_j`: four).

**The slope** (the product rule of IB l.387–396, at a point `x₀` of one coordinate `x`):
* `slopeLE_DD`: items (a) for the input, (b) for the references, (c) for the window;
* `slopeLE_adChain`: the increments (item (a) for `C_i`), with the bookkeeping `Pc` (product of the
  `2‖X_i‖`) and `Dc` (its derivative);
* **`slopeLE_shellF`**: for `δ`, `E_j`, `ρ` differentiable at `x₀` (`E_j` Hermitian, `ρ(x)` density
  matrices, `δ(x₀) > 0`) and `W`, `X_i` with slopes `s_W`, `s_i`:
  slope `≤ vol·{δ^{−(q+1)}c_q(P·s_W + D·‖W‖ + P·‖W‖·‖ρ′‖₁) + P·‖W‖·δ^{−(q+2)}(2c_{q+1}max_j‖E′_j‖ + k_{q+1}|δ′|)}`;
* `norm_deriv_shellF_le`: the same bound for `‖∂A‖` wherever `A` is differentiable.
-/

set_option autoImplicit false

noncomputable section

namespace I1EShell

open Filter Topology Matrix I1BCalc I1ETr I1EDD
open scoped Matrix.Norms.L2Operator Kronecker

/-! ## 1. Lifts and increments -/

section Lift

variable {n c : Type*} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

/-- The lift `ι_U(A) = U(A ⊗ 1)Uᴴ`. -/
def lift (U : Matrix (n × c) (n × c) ℂ) (A : Matrix n n ℂ) : Matrix (n × c) (n × c) ℂ :=
  U * (A ⊗ₖ (1 : Matrix c c ℂ)) * Uᴴ

theorem norm_lift_le {U : Matrix (n × c) (n × c) ℂ} (hU : U ∈ unitaryGroup (n × c) ℂ)
    (A : Matrix n n ℂ) : ‖lift U A‖ ≤ ‖A‖ := by
  unfold lift
  rw [norm_conj_unitary hU]
  exact I1NRAux.norm_kronecker_one_le A

omit [Fintype n] [Fintype c] in
theorem lift_sub (U : Matrix (n × c) (n × c) ℂ) (A B : Matrix n n ℂ) [Fintype n] [Fintype c] :
    lift U A - lift U B = lift U (A - B) := by
  unfold lift
  rw [← kron_sub]
  noncomm_ring

/-- An increment: a combination `Σ_a s_a ι_{U_a}(A)` of lifts. -/
def incr {L : ℕ} (s : Fin L → ℂ) (U : Fin L → Matrix (n × c) (n × c) ℂ) (A : Matrix n n ℂ) :
    Matrix (n × c) (n × c) ℂ :=
  ∑ a, s a • lift (U a) A

theorem norm_incr_le {L : ℕ} {s : Fin L → ℂ} {U : Fin L → Matrix (n × c) (n × c) ℂ}
    (hs : ∀ a, ‖s a‖ ≤ 1) (hU : ∀ a, U a ∈ unitaryGroup (n × c) ℂ) (A : Matrix n n ℂ) :
    ‖incr s U A‖ ≤ L * ‖A‖ := by
  unfold incr
  calc ‖∑ a, s a • lift (U a) A‖ ≤ ∑ a, ‖s a • lift (U a) A‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin L, ‖A‖ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_smul]
        calc ‖s a‖ * ‖lift (U a) A‖ ≤ 1 * ‖A‖ :=
              mul_le_mul (hs a) (norm_lift_le (hU a) A) (norm_nonneg _) zero_le_one
          _ = ‖A‖ := one_mul _
    _ = L * ‖A‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem incr_sub {L : ℕ} (s : Fin L → ℂ) (U : Fin L → Matrix (n × c) (n × c) ℂ)
    (A B : Matrix n n ℂ) : incr s U A - incr s U B = incr s U (A - B) := by
  unfold incr
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← smul_sub, lift_sub]

theorem slopeLE_incr {L : ℕ} {s : Fin L → ℂ} {U : Fin L → Matrix (n × c) (n × c) ℂ}
    (hs : ∀ a, ‖s a‖ ≤ 1) (hU : ∀ a, U a ∈ unitaryGroup (n × c) ℂ) {A : ℝ → Matrix n n ℂ}
    {x₀ sA : ℝ} (hA : SlopeLE A x₀ sA) : SlopeLE (fun x => incr s U (A x)) x₀ (L * sA) := by
  refine slopeLE_of_le (SmallLE.const_mul (Nat.cast_nonneg L) hA) (Eventually.of_forall fun x => ?_)
  rw [incr_sub]
  exact norm_incr_le hs hU _

end Lift

/-! ## 2. The divided difference at moving inputs -/

section DDslope

variable {k : Type*} [Fintype k] [DecidableEq k]

theorem slopeLE_DD (K : I1EKer.Kern) (S : Splx) {q : ℕ} (hq : q ≤ 2) {x₀ : ℝ}
    {δ : ℝ → ℝ} {δ' : ℝ} (hδ : HasDerivAt δ δ' x₀) (hδ0 : 0 < δ x₀)
    {E : Fin 3 → ℝ → Matrix k k ℂ} {E' : Fin 3 → Matrix k k ℂ}
    (hEh : ∀ j x, (E j x).IsHermitian) (hE : ∀ j, HasDerivAt (E j) (E' j) x₀) {dE : ℝ}
    (hdE : ∀ j, ‖E' j‖ ≤ dE) {V : ℝ → Matrix k k ℂ} {sV : ℝ} (hV : SlopeLE V x₀ sV)
    (hsV : 0 ≤ sV) :
    SlopeLE (fun x => DD K S q (δ x) (fun j => E j x) (V x)) x₀
      (S.vol * (((δ x₀) ^ (q + 1))⁻¹ * K.c q) * sV +
        2 * S.vol * (((δ x₀) ^ (q + 2))⁻¹ * K.c (q + 1)) * ‖V x₀‖ * dE +
        S.vol * (((δ x₀) ^ (q + 2))⁻¹ * K.kd (q + 1)) * ‖V x₀‖ * |δ'|) := by
  set δ₀ := δ x₀ with hδ₀
  have hvol := S.vol_nonneg
  have hcq := K.c_nonneg q
  have hcq1 := K.c_nonneg (q + 1)
  have hkdq := K.kd_nonneg (q + 1)
  have hdE0 : 0 ≤ dE := (norm_nonneg _).trans (hdE 0)
  have hδc : Tendsto δ (𝓝 x₀) (𝓝 δ₀) := hδ.continuousAt.tendsto
  have hpos : ∀ᶠ x in 𝓝 x₀, 0 < δ x := hδc.eventually (lt_mem_nhds hδ0)
  -- the three coefficients and their limits
  have t1 : Tendsto (fun x => S.vol * (((δ x) ^ (q + 1))⁻¹ * K.c q)) (𝓝 x₀)
      (𝓝 (S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q))) :=
    (((hδc.pow (q + 1)).inv₀ (pow_ne_zero _ hδ0.ne')).mul_const _).const_mul _
  have t2 : Tendsto (fun x => 2 * S.vol * (((δ x) ^ (q + 2))⁻¹ * K.c (q + 1)) * ‖V x₀‖) (𝓝 x₀)
      (𝓝 (2 * S.vol * ((δ₀ ^ (q + 2))⁻¹ * K.c (q + 1)) * ‖V x₀‖)) :=
    ((((hδc.pow (q + 2)).inv₀ (pow_ne_zero _ hδ0.ne')).mul_const _).const_mul _).mul_const _
  have hmin : Tendsto (fun x => min δ₀ (δ x)) (𝓝 x₀) (𝓝 δ₀) := by
    simpa only [min_self] using (tendsto_const_nhds (x := δ₀)).min hδc
  have t3 : Tendsto (fun x => S.vol * (((min δ₀ (δ x)) ^ (q + 2))⁻¹ * K.kd (q + 1)) * ‖V x₀‖)
      (𝓝 x₀) (𝓝 (S.vol * ((δ₀ ^ (q + 2))⁻¹ * K.kd (q + 1)) * ‖V x₀‖)) :=
    ((((hmin.pow (q + 2)).inv₀ (pow_ne_zero _ hδ0.ne')).mul_const _).const_mul _).mul_const _
  -- the three small quantities
  set Δ : ℝ → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty fun j => ‖E j x - E j x₀‖
    with hΔ
  have hΔj : ∀ x j, ‖E j x - E j x₀‖ ≤ Δ x := fun x j =>
    Finset.le_sup' (fun j => ‖E j x - E j x₀‖) (Finset.mem_univ j)
  have hΔ0 : ∀ x, 0 ≤ Δ x := fun x => (norm_nonneg _).trans (hΔj x 0)
  have sΔ : SmallLE Δ x₀ dE := by
    intro η hη
    have h3 : ∀ j, ∀ᶠ x in 𝓝 x₀, ‖E j x - E j x₀‖ ≤ (dE + η) * |x - x₀| := by
      intro j
      filter_upwards [slopeLE_of_hasDerivAt (hE j) η hη] with x hx
      exact hx.trans (mul_le_mul_of_nonneg_right (add_le_add (hdE j) le_rfl) (abs_nonneg _))
    filter_upwards [h3 0, h3 1, h3 2] with x h0 h1 h2
    refine Finset.sup'_le _ _ fun j _ => ?_
    match j with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  have sδ : SmallLE (fun x => |δ x - δ₀|) x₀ |δ'| := by
    intro η hη
    filter_upwards [slopeLE_of_hasDerivAt hδ η hη] with x hx
    simpa only [Real.norm_eq_abs] using hx
  have s1 := SmallLE.mul_tendsto hV hsV t1 (by positivity) (fun x => norm_nonneg _)
  have s2 := SmallLE.mul_tendsto sΔ hdE0 t2 (by positivity) hΔ0
  have s3 := SmallLE.mul_tendsto sδ (abs_nonneg _) t3 (by positivity) (fun x => abs_nonneg _)
  refine slopeLE_of_le ((s1.add s2).add s3) ?_
  filter_upwards [hpos] with x hx
  have e : DD K S q (δ x) (fun j => E j x) (V x) - DD K S q δ₀ (fun j => E j x₀) (V x₀) =
      (DD K S q (δ x) (fun j => E j x) (V x) - DD K S q (δ x) (fun j => E j x) (V x₀)) +
      (DD K S q (δ x) (fun j => E j x) (V x₀) - DD K S q (δ x) (fun j => E j x₀) (V x₀)) +
      (DD K S q (δ x) (fun j => E j x₀) (V x₀) - DD K S q δ₀ (fun j => E j x₀) (V x₀)) := by
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact norm_DD_sub_le K S (by omega) hx (fun j => hEh j x) _ _
  · have h := norm_DD_sub_E_le K S hq hx (fun j => hEh j x) (fun j => hEh j x₀) (V x₀)
      (Δ := Δ x) (fun j => hΔj x j)
    calc _ ≤ 2 * S.vol * ((δ x ^ (q + 2))⁻¹ * K.c (q + 1)) * Δ x * ‖V x₀‖ := h
      _ = 2 * S.vol * ((δ x ^ (q + 2))⁻¹ * K.c (q + 1)) * ‖V x₀‖ * Δ x := by ring
  · have h := norm_DD_sub_δ_le K S hq hδ0 hx (fun j => hEh j x₀) (V x₀)
    calc _ ≤ S.vol * (|δ x - δ₀| * ((min δ₀ (δ x) ^ (q + 2))⁻¹ * K.kd (q + 1))) * ‖V x₀‖ := h
      _ = S.vol * ((min δ₀ (δ x) ^ (q + 2))⁻¹ * K.kd (q + 1)) * ‖V x₀‖ * |δ x - δ₀| := by ring

end DDslope

/-! ## 3. The connector commutators -/

section Chain

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- `adChain [X_1, …, X_r] V = [X_1, [X_2, …, [X_r, V]]]`. -/
def adChain (Xs : List (Matrix k k ℂ)) (V : Matrix k k ℂ) : Matrix k k ℂ :=
  Xs.foldr I1Shell.comm V

/-- `Π_i 2‖X_i(x₀)‖` over a list of (increment, slope bound) pairs. -/
def Pc (x₀ : ℝ) (Xs : List ((ℝ → Matrix k k ℂ) × ℝ)) : ℝ := (Xs.map fun p => 2 * ‖p.1 x₀‖).prod

/-- The derivative of `Pc`, with the slope bounds `p.2`. -/
def Dc (x₀ : ℝ) : List ((ℝ → Matrix k k ℂ) × ℝ) → ℝ
  | [] => 0
  | p :: Xs => 2 * p.2 * Pc x₀ Xs + 2 * ‖p.1 x₀‖ * Dc x₀ Xs

theorem Pc_nonneg (x₀ : ℝ) (Xs : List ((ℝ → Matrix k k ℂ) × ℝ)) : 0 ≤ Pc x₀ Xs := by
  unfold Pc
  induction Xs with
  | nil => simp only [List.map_nil, List.prod_nil, zero_le_one]
  | cons X Xs ih =>
    rw [List.map_cons, List.prod_cons]
    positivity

theorem Dc_nonneg (x₀ : ℝ) (Xs : List ((ℝ → Matrix k k ℂ) × ℝ)) (hsl : ∀ p ∈ Xs, 0 ≤ p.2) :
    0 ≤ Dc x₀ Xs := by
  induction Xs with
  | nil => simp only [Dc, le_refl]
  | cons X Xs ih =>
    have h1 := hsl X List.mem_cons_self
    have h2 := ih fun Y hY => hsl Y (List.mem_cons_of_mem X hY)
    have h3 := Pc_nonneg x₀ Xs
    simp only [Dc]
    positivity

theorem norm_adChain_le (x₀ : ℝ) (Xs : List ((ℝ → Matrix k k ℂ) × ℝ)) (V : Matrix k k ℂ) :
    ‖adChain (Xs.map fun p => p.1 x₀) V‖ ≤ Pc x₀ Xs * ‖V‖ := by
  induction Xs with
  | nil => simp only [adChain, Pc, List.map_nil, List.foldr_nil, List.prod_nil, one_mul, le_refl]
  | cons X Xs ih =>
    simp only [adChain, Pc, List.map_cons, List.foldr_cons, List.prod_cons] at ih ⊢
    calc ‖I1Shell.comm (X.1 x₀) (List.foldr I1Shell.comm V (Xs.map fun p => p.1 x₀))‖
        ≤ 2 * ‖X.1 x₀‖ * ‖List.foldr I1Shell.comm V (Xs.map fun p => p.1 x₀)‖ :=
          I1Shell.norm_comm_le _ _
      _ ≤ 2 * ‖X.1 x₀‖ * ((Xs.map fun p => 2 * ‖p.1 x₀‖).prod * ‖V‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by ring

theorem slopeLE_adChain {x₀ : ℝ} (Xs : List ((ℝ → Matrix k k ℂ) × ℝ))
    (hXs : ∀ p ∈ Xs, SlopeLE p.1 x₀ p.2 ∧ 0 ≤ p.2) {V : ℝ → Matrix k k ℂ} {sV : ℝ}
    (hV : SlopeLE V x₀ sV) :
    SlopeLE (fun x => adChain (Xs.map fun p => p.1 x) (V x)) x₀
      (Pc x₀ Xs * sV + Dc x₀ Xs * ‖V x₀‖) := by
  induction Xs with
  | nil =>
    simp only [adChain, Pc, Dc, List.map_nil, List.foldr_nil, List.prod_nil, one_mul, zero_mul,
      add_zero]
    exact hV
  | cons X Xs ih =>
    have hX := (hXs X List.mem_cons_self).1
    have hsX := (hXs X List.mem_cons_self).2
    have hrest : ∀ Y ∈ Xs, SlopeLE Y.1 x₀ Y.2 ∧ 0 ≤ Y.2 := fun Y hY =>
      hXs Y (List.mem_cons_of_mem X hY)
    have hG := ih hrest
    have hc := slopeLE_comm hX hG hsX
    have hnorm := norm_adChain_le x₀ Xs (V x₀)
    have hle : 2 * ‖adChain (Xs.map fun p => p.1 x₀) (V x₀)‖ * X.2 +
        2 * ‖X.1 x₀‖ * (Pc x₀ Xs * sV + Dc x₀ Xs * ‖V x₀‖) ≤
        Pc x₀ (X :: Xs) * sV + Dc x₀ (X :: Xs) * ‖V x₀‖ := by
      have h1 : 2 * ‖adChain (Xs.map fun p => p.1 x₀) (V x₀)‖ * X.2 ≤
          2 * (Pc x₀ Xs * ‖V x₀‖) * X.2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm zero_le_two) hsX
      have h2 : Pc x₀ (X :: Xs) * sV + Dc x₀ (X :: Xs) * ‖V x₀‖ =
          2 * (Pc x₀ Xs * ‖V x₀‖) * X.2 + 2 * ‖X.1 x₀‖ * (Pc x₀ Xs * sV + Dc x₀ Xs * ‖V x₀‖) := by
        simp only [Pc, Dc, List.map_cons, List.prod_cons]
        ring
      linarith only [h1, h2]
    exact SmallLE.mono hc hle (Eventually.of_forall fun x => le_rfl)

end Chain

/-! ## 4. The shell of Definition S, (2.2), and its slope -/

section Shell

variable {n c : Type*} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

/-- **Formula (2.2) of Definition S**: `A = antisym Q̂[ad X_1 ⋯ ad X_r f^{[q]}(ad Ê_0, …)(W ⊗ 1)]`. -/
def shellF (K : I1EKer.Kern) (S : Splx) (q : ℕ) (δ : ℝ) (E : Fin 3 → Matrix (n × c) (n × c) ℂ)
    (Xs : List (Matrix (n × c) (n × c) ℂ)) (ρ : Matrix c c ℂ) (W : Matrix n n ℂ) :
    Matrix n n ℂ :=
  I1Shell.antisym (I1NRAux.pev ρ (adChain Xs (DD K S q δ E (W ⊗ₖ (1 : Matrix c c ℂ)))))

/-- The bound of the slope of the shell (before the constants of (N1) are collected). -/
def bnd (K : I1EKer.Kern) (S : Splx) (q : ℕ) (δ₀ P D sW nW dρ dE dδ : ℝ) : ℝ :=
  S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q * (P * sW + D * nW + P * nW * dρ) +
    P * nW * ((δ₀ ^ (q + 2))⁻¹ * (2 * K.c (q + 1) * dE + K.kd (q + 1) * dδ)))

/-- **(S3), the slope of the shell.** -/
theorem slopeLE_shellF (K : I1EKer.Kern) (S : Splx) {q : ℕ} (hq : q ≤ 2) {x₀ : ℝ}
    {δ : ℝ → ℝ} {δ' : ℝ} (hδ : HasDerivAt δ δ' x₀) (hδ0 : 0 < δ x₀)
    {E : Fin 3 → ℝ → Matrix (n × c) (n × c) ℂ} {E' : Fin 3 → Matrix (n × c) (n × c) ℂ}
    (hEh : ∀ j x, (E j x).IsHermitian) (hE : ∀ j, HasDerivAt (E j) (E' j) x₀) {dE : ℝ}
    (hdE : ∀ j, ‖E' j‖ ≤ dE)
    (Xs : List ((ℝ → Matrix (n × c) (n × c) ℂ) × ℝ))
    (hXs : ∀ p ∈ Xs, SlopeLE p.1 x₀ p.2 ∧ 0 ≤ p.2)
    {ρ : ℝ → Matrix c c ℂ} {ρ' : Matrix c c ℂ} (hρd : ∀ x, I1NRAux.IsDensity (ρ x))
    (hρ : HasDerivAt ρ ρ' x₀) {W : ℝ → Matrix n n ℂ} {sW : ℝ} (hW : SlopeLE W x₀ sW)
    (hsW : 0 ≤ sW) :
    SlopeLE (fun x => shellF K S q (δ x) (fun j => E j x) (Xs.map fun p => p.1 x) (ρ x) (W x)) x₀
      (bnd K S q (δ x₀) (Pc x₀ Xs) (Dc x₀ Xs) sW ‖W x₀‖ (trNm ρ') dE |δ'|) := by
  have hvol := S.vol_nonneg
  have hcq := K.c_nonneg q
  have hcq1 := K.c_nonneg (q + 1)
  have hkdq := K.kd_nonneg (q + 1)
  have hdE0 : 0 ≤ dE := (norm_nonneg _).trans (hdE 0)
  set δ₀ := δ x₀
  have hP := Pc_nonneg x₀ Xs
  have hD := Dc_nonneg x₀ Xs fun X hX => (hXs X hX).2
  -- `W ⊗ 1`
  have hWk : SlopeLE (fun x => W x ⊗ₖ (1 : Matrix c c ℂ)) x₀ sW := slopeLE_kron hW
  have hnW : ‖W x₀ ⊗ₖ (1 : Matrix c c ℂ)‖ ≤ ‖W x₀‖ := I1NRAux.norm_kronecker_one_le _
  -- the divided difference
  have hY := slopeLE_DD K S hq hδ hδ0 hEh hE hdE hWk hsW
  set Y : ℝ → Matrix (n × c) (n × c) ℂ :=
    fun x => DD K S q (δ x) (fun j => E j x) (W x ⊗ₖ (1 : Matrix c c ℂ)) with hYdef
  set sY := S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q) * sW +
    2 * S.vol * ((δ₀ ^ (q + 2))⁻¹ * K.c (q + 1)) * ‖W x₀ ⊗ₖ (1 : Matrix c c ℂ)‖ * dE +
    S.vol * ((δ₀ ^ (q + 2))⁻¹ * K.kd (q + 1)) * ‖W x₀ ⊗ₖ (1 : Matrix c c ℂ)‖ * |δ'| with hsY
  have hY0 : ‖Y x₀‖ ≤ S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q) * ‖W x₀‖ :=
    (norm_DD_le K S (by omega) hδ0 (fun j => hEh j x₀) _).trans
      (mul_le_mul_of_nonneg_left hnW (by positivity))
  -- the commutators
  have hK := slopeLE_adChain Xs hXs hY
  set Kf : ℝ → Matrix (n × c) (n × c) ℂ := fun x => adChain (Xs.map fun p => p.1 x) (Y x)
  have hK0 : ‖Kf x₀‖ ≤ Pc x₀ Xs * ‖Y x₀‖ := norm_adChain_le x₀ Xs (Y x₀)
  -- the state and the antisymmetrisation
  have hA := slopeLE_antisym (slopeLE_pev hρd hρ hK)
  refine SmallLE.mono hA ?_ (Eventually.of_forall fun x => le_rfl)
  -- the arithmetic
  have hρ0 := trNm_nonneg ρ'
  have hsYle : sY ≤ S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q) * sW +
      2 * S.vol * ((δ₀ ^ (q + 2))⁻¹ * K.c (q + 1)) * ‖W x₀‖ * dE +
      S.vol * ((δ₀ ^ (q + 2))⁻¹ * K.kd (q + 1)) * ‖W x₀‖ * |δ'| := by
    simp only [hsY]
    gcongr
  have h1 : ‖Kf x₀‖ * trNm ρ' ≤ Pc x₀ Xs * (S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q) * ‖W x₀‖) *
      trNm ρ' := by
    refine mul_le_mul_of_nonneg_right (hK0.trans ?_) hρ0
    exact mul_le_mul_of_nonneg_left hY0 hP
  have h2 : Pc x₀ Xs * sY ≤ Pc x₀ Xs * (S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q) * sW +
      2 * S.vol * ((δ₀ ^ (q + 2))⁻¹ * K.c (q + 1)) * ‖W x₀‖ * dE +
      S.vol * ((δ₀ ^ (q + 2))⁻¹ * K.kd (q + 1)) * ‖W x₀‖ * |δ'|) :=
    mul_le_mul_of_nonneg_left hsYle hP
  have h3 : Dc x₀ Xs * ‖Y x₀‖ ≤ Dc x₀ Xs * (S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q) * ‖W x₀‖) :=
    mul_le_mul_of_nonneg_left hY0 hD
  calc ‖Kf x₀‖ * trNm ρ' + (Pc x₀ Xs * sY + Dc x₀ Xs * ‖Y x₀‖)
      ≤ Pc x₀ Xs * (S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q) * ‖W x₀‖) * trNm ρ' +
        (Pc x₀ Xs * (S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q) * sW +
          2 * S.vol * ((δ₀ ^ (q + 2))⁻¹ * K.c (q + 1)) * ‖W x₀‖ * dE +
          S.vol * ((δ₀ ^ (q + 2))⁻¹ * K.kd (q + 1)) * ‖W x₀‖ * |δ'|) +
          Dc x₀ Xs * (S.vol * ((δ₀ ^ (q + 1))⁻¹ * K.c q) * ‖W x₀‖)) := by
        linarith only [h1, h2, h3]
    _ = bnd K S q δ₀ (Pc x₀ Xs) (Dc x₀ Xs) sW ‖W x₀‖ (trNm ρ') dE |δ'| := by
        unfold bnd
        ring

/-- **(S3)**, the derivative: wherever the shell is differentiable, `‖∂A‖ ≤ bnd`. -/
theorem norm_deriv_shellF_le (K : I1EKer.Kern) (S : Splx) {q : ℕ} (hq : q ≤ 2) {x₀ : ℝ}
    {δ : ℝ → ℝ} {δ' : ℝ} (hδ : HasDerivAt δ δ' x₀) (hδ0 : 0 < δ x₀)
    {E : Fin 3 → ℝ → Matrix (n × c) (n × c) ℂ} {E' : Fin 3 → Matrix (n × c) (n × c) ℂ}
    (hEh : ∀ j x, (E j x).IsHermitian) (hE : ∀ j, HasDerivAt (E j) (E' j) x₀) {dE : ℝ}
    (hdE : ∀ j, ‖E' j‖ ≤ dE)
    (Xs : List ((ℝ → Matrix (n × c) (n × c) ℂ) × ℝ))
    (hXs : ∀ p ∈ Xs, SlopeLE p.1 x₀ p.2 ∧ 0 ≤ p.2)
    {ρ : ℝ → Matrix c c ℂ} {ρ' : Matrix c c ℂ} (hρd : ∀ x, I1NRAux.IsDensity (ρ x))
    (hρ : HasDerivAt ρ ρ' x₀) {W : ℝ → Matrix n n ℂ} {sW : ℝ} (hW : SlopeLE W x₀ sW)
    (hsW : 0 ≤ sW) {A' : Matrix n n ℂ}
    (hA : HasDerivAt (fun x => shellF K S q (δ x) (fun j => E j x) (Xs.map fun p => p.1 x) (ρ x)
      (W x)) A' x₀) :
    ‖A'‖ ≤ bnd K S q (δ x₀) (Pc x₀ Xs) (Dc x₀ Xs) sW ‖W x₀‖ (trNm ρ') dE |δ'| :=
  norm_le_of_slopeLE hA (slopeLE_shellF K S hq hδ hδ0 hEh hE hdE Xs hXs hρd hρ hW hsW)

end Shell

end I1EShell
