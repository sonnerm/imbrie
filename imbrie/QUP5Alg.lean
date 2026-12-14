import imbrie.ext.bounded_mbl.OrderedHermitianWeyl

/-! # QUP5Alg · P5 (sensitivity `J`): the Lipschitz induction over clocks and the algebraic layers

Round of 2026-12-07 21:00, row `QUP5` (`UP_BRIEF2.md`). Log: `QU_P5_log.md`. The run-level statements
(route B and the run's-tables route, at `F3`) are in `QUP5Sens.lean`.

**1. The induction over clocks (abstract).** `gronwall_births`: a sequence `d k` (the ledger distance of
two frozen runs after clock `k`) with `d 0 ≤ 0` and
`d (k+1) ≤ (1 + θ k) d k + Σ_{b born at clock k} u b` is bounded by
`Σ_{b born before j} u b · ∏_{k ∈ [clk b + 1, j)} (1 + θ k)` (`prop`). `sens_of_ledger`: with a readout
`|Φ p − Φ p'| ≤ Λ · d j` and injections `u b = c b · dist (p b) (p' b)` this is the per-birth sensitivity
bound with the explicit weights `J b = Λ · c b · prop θ (clk b) j`.

**2. The algebraic layers (operator norm, `Matrix.Norms.L2Operator`).**
* a frozen rotation enters by conjugation: `norm_conj_sub_le` (`‖U g U* − U' g U'*‖ ≤ 2‖g‖ ‖U − U'‖`),
  `norm_conj_sub_le'` (both the rotation and the item move);
* products of rotations (the product `Tall` of the cell rotations): `norm_ofFn_prod_sub_le`;
* commutators and nested commutators with fixed shells (`R = goff + [Â, D]`, the words' `nest`):
  `norm_comm_sub_le`, `norm_foldl_comm_sub_le`;
* the readout (`eref`, a real part of a diagonal entry): `norm_entry_le`, `abs_re_entry_sub_le`;
* a diagonal reference under a frame change: `norm_conj_diag_sub_le` (`‖V* Λ V − Λ‖ ≤ 2‖Λ − c‖ ‖V − 1‖`,
  the SPREAD of `Λ`, not its gap);
* the based form (`π x x` against `π x y`): `table_defect`, `table_defect_frames`
  (`‖W* Λ(K') W − K'‖ ≤ 2‖K' − K‖` when `W` diagonalises `K`; Weyl): the matrix motion, no `1/g`.

**3. Two findings in Lean.**
* `spread_sens`: a three-level table `diag(0, d, 1)` (gap `d`, spread `1`) plus a record coupling the
  levels `0, 1`; a frozen frame rotating the levels `0, 2` changes the spectrum of the absorbing slice by
  `16/25` (determinant), for EVERY `d`, `d = 0` included. So `QUGCc.frozen_sens`'s "weight proportional
  to the gap" is the two-level case of "proportional to the spread (or to the carried record's norm)".
* `r3_fails`, `r3_holds`: the closure arithmetic of a carried record of grade `m + 1` (mass `b̃^{m+1}`)
  against a gap and dimension factor `ε^{−(κ + θ_N) m}` and the core budget `b̃^{τ m}`, `b̃ = ε^{1+κ}`:
  it fails for `(κ + θ_N) m > 1 + κ` at `τ = 1`, and holds for every `m` when
  `(1 + κ)(1 − τ) ≥ κ + θ_N`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
open Finset Matrix

namespace QUP5

/-! ## 1. The induction over clocks -/

section Gronwall
variable {ι : Type*} [DecidableEq ι]

/-- **The propagation factor** of an injection made at clock `k0`, read after clock `j - 1`:
`∏_{k ∈ [k0 + 1, j)} (1 + θ k)`. -/
def prop (θ : ℕ → ℝ) (k0 j : ℕ) : ℝ := ∏ k ∈ Finset.Ico (k0 + 1) j, (1 + θ k)

theorem prop_nonneg {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ 1 + θ k) (k0 j : ℕ) : 0 ≤ prop θ k0 j :=
  Finset.prod_nonneg fun k _ => hθ k

theorem prop_succ {θ : ℕ → ℝ} {k0 j : ℕ} (h : k0 < j) :
    prop θ k0 (j + 1) = prop θ k0 j * (1 + θ j) := by
  unfold prop
  exact Finset.prod_Ico_succ_top (by omega) _

theorem prop_self (θ : ℕ → ℝ) (j : ℕ) : prop θ j (j + 1) = 1 := by
  unfold prop
  simp

/-- **Grönwall over clocks with per-birth injections.** -/
theorem gronwall_births (N : ℕ) (I : Finset ι) (clk : ι → ℕ) (θ : ℕ → ℝ) (u : ι → ℝ)
    (d : ℕ → ℝ) (hθ : ∀ k, 0 ≤ 1 + θ k) (h0 : d 0 ≤ 0)
    (hs : ∀ k < N, d (k + 1) ≤ (1 + θ k) * d k + ∑ b ∈ I.filter (fun b => clk b = k), u b) :
    ∀ j ≤ N, d j ≤ ∑ b ∈ I.filter (fun b => clk b < j), u b * prop θ (clk b) j := by
  intro j
  induction j with
  | zero =>
    intro _
    have he : I.filter (fun b => clk b < 0) = ∅ := Finset.filter_false_of_mem fun b _ => by omega
    rw [he, Finset.sum_empty]
    exact h0
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hsplit : I.filter (fun b => clk b < j + 1) =
        I.filter (fun b => clk b < j) ∪ I.filter (fun b => clk b = j) := by
      ext b
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hb, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
        · exact Or.inl ⟨hb, h'⟩
        · exact Or.inr ⟨hb, h'⟩
      · rintro (⟨hb, h⟩ | ⟨hb, h⟩)
        · exact ⟨hb, by omega⟩
        · exact ⟨hb, by omega⟩
    have hdisj : Disjoint (I.filter (fun b => clk b < j)) (I.filter (fun b => clk b = j)) := by
      rw [Finset.disjoint_filter]
      intro b _ h1 h2
      omega
    have e1 : ∑ b ∈ I.filter (fun b => clk b < j), u b * prop θ (clk b) (j + 1) =
        (1 + θ j) * ∑ b ∈ I.filter (fun b => clk b < j), u b * prop θ (clk b) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [prop_succ (Finset.mem_filter.1 hb).2]
      ring
    have e2 : ∑ b ∈ I.filter (fun b => clk b = j), u b * prop θ (clk b) (j + 1) =
        ∑ b ∈ I.filter (fun b => clk b = j), u b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [(Finset.mem_filter.1 hb).2, prop_self, mul_one]
    rw [hsplit, Finset.sum_union hdisj, e1, e2]
    calc d (j + 1) ≤ (1 + θ j) * d j + ∑ b ∈ I.filter (fun b => clk b = j), u b := hs j (by omega)
      _ ≤ (1 + θ j) * ∑ b ∈ I.filter (fun b => clk b < j), u b * prop θ (clk b) j +
          ∑ b ∈ I.filter (fun b => clk b = j), u b :=
        add_le_add (mul_le_mul_of_nonneg_left ih' (hθ j)) le_rfl

/-- **The per-birth sensitivity from a ledger Lipschitz induction** (abstract). Frozen runs `st p k`
of two frame tuples, a ledger distance `sd` with `sd (st p 0) (st p' 0) ≤ 0`, the one-clock bound with
the frame injections of the births of that clock, and the readout `|Φ p − Φ p'| ≤ Λ · sd` at clock
`j`: then `|Φ p − Φ p'| ≤ Σ_b Λ · c b · prop θ (clk b) j · dist (p b) (p' b)`. -/
theorem sens_of_ledger {σ Fm : Type*} [PseudoMetricSpace Fm] (I : Finset ι) (clk : ι → ℕ)
    (j : ℕ) (hI : ∀ b ∈ I, clk b < j) (Φ : (ι → Fm) → ℝ) (st : (ι → Fm) → ℕ → σ)
    (sd : σ → σ → ℝ) (Λ : ℝ) (θ : ℕ → ℝ) (c : ι → ℝ) (p p' : ι → Fm) (hΛ : 0 ≤ Λ)
    (hθ : ∀ k, 0 ≤ 1 + θ k) (h0 : sd (st p 0) (st p' 0) ≤ 0)
    (hs : ∀ k < j, sd (st p (k + 1)) (st p' (k + 1)) ≤
      (1 + θ k) * sd (st p k) (st p' k) +
        ∑ b ∈ I.filter (fun b => clk b = k), c b * dist (p b) (p' b))
    (hr : |Φ p - Φ p'| ≤ Λ * sd (st p j) (st p' j)) :
    |Φ p - Φ p'| ≤ ∑ b ∈ I, Λ * c b * prop θ (clk b) j * dist (p b) (p' b) := by
  have hg := gronwall_births j I clk θ (fun b => c b * dist (p b) (p' b))
    (fun k => sd (st p k) (st p' k)) hθ h0 hs j le_rfl
  have hf : I.filter (fun b => clk b < j) = I := Finset.filter_true_of_mem hI
  rw [hf] at hg
  calc |Φ p - Φ p'| ≤ Λ * sd (st p j) (st p' j) := hr
    _ ≤ Λ * ∑ b ∈ I, c b * dist (p b) (p' b) * prop θ (clk b) j :=
        mul_le_mul_of_nonneg_left hg hΛ
    _ = ∑ b ∈ I, Λ * c b * prop θ (clk b) j * dist (p b) (p' b) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring

/-- **One clock = the frame injection at a fixed state + the Lipschitz bound at fixed frames** (the
triangle inequality of the ledger distance). `step p z` is the clock map of the run with frames `p`. -/
theorem step_of_split {σ : Type*} (sd : σ → σ → ℝ) (tri : ∀ a b c, sd a c ≤ sd a b + sd b c)
    (stepP stepP' : σ → σ) (z z' : σ) (θ inj : ℝ)
    (hinj : sd (stepP z) (stepP' z) ≤ inj) (hlip : sd (stepP' z) (stepP' z') ≤ (1 + θ) * sd z z') :
    sd (stepP z) (stepP' z') ≤ (1 + θ) * sd z z' + inj := by
  have := tri (stepP z) (stepP' z) (stepP' z')
  linarith

end Gronwall

/-! ## 2. The algebraic layers in operator norm -/

section Alg
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem norm_star_eq (A : Matrix n n ℂ) : ‖star A‖ = ‖A‖ := by
  rw [star_eq_conjTranspose]
  exact Matrix.l2_opNorm_conjTranspose A

theorem norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem norm_le_one_of_unitary {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU] at h
  nlinarith [norm_nonneg U, (norm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1)]

/-- **A frozen rotation enters by conjugation**: `‖U g U* − U' g U'*‖ ≤ 2 ‖g‖ ‖U − U'‖` for
contractions `U, U'` (unitaries in particular). -/
theorem norm_conj_sub_le {U U' : Matrix n n ℂ} (g : Matrix n n ℂ) (hU : ‖U‖ ≤ 1)
    (hU' : ‖U'‖ ≤ 1) : ‖U * g * star U - U' * g * star U'‖ ≤ 2 * ‖g‖ * ‖U - U'‖ := by
  have e : U * g * star U - U' * g * star U' = (U - U') * g * star U + U' * g * star (U - U') := by
    rw [star_sub]
    noncomm_ring
  rw [e]
  have h1 : ‖(U - U') * g * star U‖ ≤ ‖U - U'‖ * ‖g‖ := by
    calc ‖(U - U') * g * star U‖ ≤ ‖U - U'‖ * ‖g‖ * ‖star U‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖U - U'‖ * ‖g‖ * 1 := by
          rw [norm_star_eq]
          exact mul_le_mul_of_nonneg_left hU (by positivity)
      _ = ‖U - U'‖ * ‖g‖ := mul_one _
  have h2 : ‖U' * g * star (U - U')‖ ≤ ‖U - U'‖ * ‖g‖ := by
    calc ‖U' * g * star (U - U')‖ ≤ ‖U'‖ * ‖g‖ * ‖star (U - U')‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1 * ‖g‖ * ‖U - U'‖ := by
          rw [norm_star_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU' (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖U - U'‖ * ‖g‖ := by ring
  calc ‖(U - U') * g * star U + U' * g * star (U - U')‖
      ≤ ‖(U - U') * g * star U‖ + ‖U' * g * star (U - U')‖ := norm_add_le _ _
    _ ≤ ‖U - U'‖ * ‖g‖ + ‖U - U'‖ * ‖g‖ := add_le_add h1 h2
    _ = 2 * ‖g‖ * ‖U - U'‖ := by ring

/-- Conjugation by a contraction does not increase the norm. -/
theorem norm_conj_le {U : Matrix n n ℂ} (g : Matrix n n ℂ) (hU : ‖U‖ ≤ 1) :
    ‖U * g * star U‖ ≤ ‖g‖ := by
  calc ‖U * g * star U‖ ≤ ‖U‖ * ‖g‖ * ‖star U‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ‖g‖ * 1 := by
        rw [norm_star_eq]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hU (norm_nonneg _)) hU (norm_nonneg _)
          (by positivity)
    _ = ‖g‖ := by ring

/-- **Both the rotation and the item move**: `‖U g U* − U' g' U'*‖ ≤ ‖g − g'‖ + 2 ‖g‖ ‖U − U'‖`. -/
theorem norm_conj_sub_le' {U U' : Matrix n n ℂ} (g g' : Matrix n n ℂ) (hU : ‖U‖ ≤ 1)
    (hU' : ‖U'‖ ≤ 1) :
    ‖U * g * star U - U' * g' * star U'‖ ≤ ‖g - g'‖ + 2 * ‖g‖ * ‖U - U'‖ := by
  have e : U * g * star U - U' * g' * star U' =
      (U * g * star U - U' * g * star U') + U' * (g - g') * star U' := by noncomm_ring
  rw [e]
  calc ‖(U * g * star U - U' * g * star U') + U' * (g - g') * star U'‖
      ≤ ‖U * g * star U - U' * g * star U'‖ + ‖U' * (g - g') * star U'‖ := norm_add_le _ _
    _ ≤ 2 * ‖g‖ * ‖U - U'‖ + ‖g - g'‖ :=
        add_le_add (norm_conj_sub_le g hU hU') (norm_conj_le _ hU')
    _ = ‖g - g'‖ + 2 * ‖g‖ * ‖U - U'‖ := by ring

theorem norm_ofFn_prod_le : ∀ {k : ℕ} (f : Fin k → Matrix n n ℂ), (∀ i, ‖f i‖ ≤ 1) →
    ‖(List.ofFn f).prod‖ ≤ 1
  | 0, _, _ => by simpa using norm_one_le
  | k + 1, f, hf => by
    rw [List.ofFn_succ, List.prod_cons]
    calc ‖f 0 * (List.ofFn fun i => f i.succ).prod‖
        ≤ ‖f 0‖ * ‖(List.ofFn fun i => f i.succ).prod‖ := norm_mul_le _ _
      _ ≤ 1 * 1 :=
          mul_le_mul (hf 0) (norm_ofFn_prod_le _ fun i => hf i.succ) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- **Products of rotations** (`Tall = ∏_c T_c`): `‖∏ f − ∏ f'‖ ≤ Σ_i ‖f i − f' i‖` for contractions. -/
theorem norm_ofFn_prod_sub_le : ∀ {k : ℕ} (f f' : Fin k → Matrix n n ℂ), (∀ i, ‖f i‖ ≤ 1) →
    (∀ i, ‖f' i‖ ≤ 1) → ‖(List.ofFn f).prod - (List.ofFn f').prod‖ ≤ ∑ i, ‖f i - f' i‖
  | 0, _, _, _, _ => by simp
  | k + 1, f, f', hf, hf' => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ]
    set P := (List.ofFn fun i : Fin k => f i.succ).prod
    set P' := (List.ofFn fun i : Fin k => f' i.succ).prod
    have hP : ‖P‖ ≤ 1 := norm_ofFn_prod_le _ fun i => hf i.succ
    have ih := norm_ofFn_prod_sub_le (fun i : Fin k => f i.succ) (fun i => f' i.succ)
      (fun i => hf i.succ) (fun i => hf' i.succ)
    have e : f 0 * P - f' 0 * P' = (f 0 - f' 0) * P + f' 0 * (P - P') := by noncomm_ring
    rw [e]
    calc ‖(f 0 - f' 0) * P + f' 0 * (P - P')‖
        ≤ ‖(f 0 - f' 0) * P‖ + ‖f' 0 * (P - P')‖ := norm_add_le _ _
      _ ≤ ‖f 0 - f' 0‖ * 1 + 1 * ‖P - P'‖ := by
          refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
          · exact mul_le_mul_of_nonneg_left hP (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_right (hf' 0) (norm_nonneg _)
      _ ≤ ‖f 0 - f' 0‖ + ∑ i : Fin k, ‖f i.succ - f' i.succ‖ := by
          rw [mul_one, one_mul]
          exact add_le_add le_rfl ih

/-- **Commutators** (`comm A B = A B − B A`): `‖[A, B] − [A', B']‖ ≤ 2‖A − A'‖ ‖B‖ + 2‖A'‖ ‖B − B'‖`. -/
theorem norm_comm_sub_le (A A' B B' : Matrix n n ℂ) :
    ‖(A * B - B * A) - (A' * B' - B' * A')‖ ≤ 2 * ‖A - A'‖ * ‖B‖ + 2 * ‖A'‖ * ‖B - B'‖ := by
  have e : (A * B - B * A) - (A' * B' - B' * A') =
      ((A - A') * B - B * (A - A')) + (A' * (B - B') - (B - B') * A') := by noncomm_ring
  rw [e]
  have h1 : ‖(A - A') * B - B * (A - A')‖ ≤ 2 * ‖A - A'‖ * ‖B‖ := by
    calc ‖(A - A') * B - B * (A - A')‖ ≤ ‖(A - A') * B‖ + ‖B * (A - A')‖ := norm_sub_le _ _
      _ ≤ ‖A - A'‖ * ‖B‖ + ‖B‖ * ‖A - A'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖A - A'‖ * ‖B‖ := by ring
  have h2 : ‖A' * (B - B') - (B - B') * A'‖ ≤ 2 * ‖A'‖ * ‖B - B'‖ := by
    calc ‖A' * (B - B') - (B - B') * A'‖ ≤ ‖A' * (B - B')‖ + ‖(B - B') * A'‖ := norm_sub_le _ _
      _ ≤ ‖A'‖ * ‖B - B'‖ + ‖B - B'‖ * ‖A'‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖A'‖ * ‖B - B'‖ := by ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Nested commutators with fixed shells** (the words' `nest`, `Y ↦ [Â_t, Y]` in turn):
`‖nest F − nest F'‖ ≤ (∏_t 2‖Â_t‖) ‖F − F'‖`. -/
theorem norm_foldl_comm_sub_le : ∀ (As : List (Matrix n n ℂ)) (F F' : Matrix n n ℂ),
    ‖As.foldl (fun Y A => A * Y - Y * A) F - As.foldl (fun Y A => A * Y - Y * A) F'‖ ≤
      (As.map fun A => 2 * ‖A‖).prod * ‖F - F'‖
  | [], F, F' => by simp
  | A :: As, F, F' => by
    rw [List.foldl_cons, List.foldl_cons, List.map_cons, List.prod_cons]
    refine (norm_foldl_comm_sub_le As _ _).trans ?_
    have h : ‖(A * F - F * A) - (A * F' - F' * A)‖ ≤ 2 * ‖A‖ * ‖F - F'‖ := by
      have e : (A * F - F * A) - (A * F' - F' * A) = A * (F - F') - (F - F') * A := by noncomm_ring
      rw [e]
      calc ‖A * (F - F') - (F - F') * A‖ ≤ ‖A * (F - F')‖ + ‖(F - F') * A‖ := norm_sub_le _ _
        _ ≤ ‖A‖ * ‖F - F'‖ + ‖F - F'‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖A‖ * ‖F - F'‖ := by ring
    have hp : 0 ≤ (As.map fun A => 2 * ‖A‖).prod :=
      List.prod_nonneg fun x hx => by
        obtain ⟨B, _, rfl⟩ := List.mem_map.1 hx
        positivity
    calc (As.map fun A => 2 * ‖A‖).prod * ‖(A * F - F * A) - (A * F' - F' * A)‖
        ≤ (As.map fun A => 2 * ‖A‖).prod * (2 * ‖A‖ * ‖F - F'‖) :=
          mul_le_mul_of_nonneg_left h hp
      _ = 2 * ‖A‖ * (As.map fun A => 2 * ‖A‖).prod * ‖F - F'‖ := by ring

/-- An entry of a matrix is bounded by its operator norm. -/
theorem norm_entry_le (A : Matrix n n ℂ) (u v : n) : ‖A u v‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single v 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le
    ((EuclideanSpace.equiv n ℂ).symm (A.mulVec (EuclideanSpace.single v (1 : ℂ)).ofLp)) u
  refine le_of_eq_of_le ?_ this
  congr 1
  simp

/-- **The readout** (`eref s = Re D s s`): a real part of a diagonal entry moves by at most the operator
norm of the difference. -/
theorem abs_re_entry_sub_le (A B : Matrix n n ℂ) (s : n) : |(A s s).re - (B s s).re| ≤ ‖A - B‖ := by
  rw [← Complex.sub_re]
  have h : A s s - B s s = (A - B) s s := rfl
  rw [h]
  exact (Complex.abs_re_le_norm _).trans (norm_entry_le _ s s)

/-- **A row value `E(u) − E(v)` read on two references** moves by at most twice the operator norm of
the difference of the references. -/
theorem abs_row_sub_le (A B : Matrix n n ℂ) (u v : n) :
    |((A u u).re - (A v v).re) - ((B u u).re - (B v v).re)| ≤ 2 * ‖A - B‖ := by
  have h1 := abs_re_entry_sub_le A B u
  have h2 := abs_re_entry_sub_le A B v
  have e : ((A u u).re - (A v v).re) - ((B u u).re - (B v v).re) =
      ((A u u).re - (B u u).re) - ((A v v).re - (B v v).re) := by ring
  rw [e]
  calc |((A u u).re - (B u u).re) - ((A v v).re - (B v v).re)|
      ≤ |(A u u).re - (B u u).re| + |(A v v).re - (B v v).re| := abs_sub _ _
    _ ≤ ‖A - B‖ + ‖A - B‖ := add_le_add h1 h2
    _ = 2 * ‖A - B‖ := by ring

/-- **A reference under a frame change: the SPREAD, not the gap.** For a unitary `V` and every scalar
`c`, `‖V* Λ V − Λ‖ ≤ 2 ‖Λ − c·1‖ ‖V − 1‖`; for a diagonal real `Λ` the best `c` is the midpoint of its
entries and `2‖Λ − c‖` is the spread. -/
theorem norm_conj_diag_sub_le {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) (Λ : Matrix n n ℂ)
    (c : ℂ) : ‖star V * Λ * V - Λ‖ ≤ 2 * ‖Λ - c • 1‖ * ‖V - 1‖ := by
  have hVV : star V * V = 1 := mem_unitaryGroup_iff'.1 hV
  have e1 : star V * (c • (1 : Matrix n n ℂ)) * V = c • (1 : Matrix n n ℂ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV]
  have hM : star V * Λ * V - Λ = star V * (Λ - c • 1) * V - (Λ - c • 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, e1]
    abel
  have e2 : ∀ M : Matrix n n ℂ, star V * M * V - M = star V * M * (V - 1) + (star V - 1) * M := by
    intro M
    noncomm_ring
  rw [hM, e2]
  have hs : ‖star V‖ ≤ 1 := by
    rw [norm_star_eq]
    exact norm_le_one_of_unitary hV
  have hs1 : ‖star V - 1‖ = ‖V - 1‖ := by
    rw [← norm_star_eq (V - 1), star_sub, star_one]
  calc ‖star V * (Λ - c • 1) * (V - 1) + (star V - 1) * (Λ - c • 1)‖
      ≤ ‖star V * (Λ - c • 1) * (V - 1)‖ + ‖(star V - 1) * (Λ - c • 1)‖ := norm_add_le _ _
    _ ≤ ‖star V‖ * ‖Λ - c • 1‖ * ‖V - 1‖ + ‖star V - 1‖ * ‖Λ - c • 1‖ := by
        refine add_le_add ((norm_mul_le _ _).trans ?_) (norm_mul_le _ _)
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ‖Λ - c • 1‖ * ‖V - 1‖ + ‖V - 1‖ * ‖Λ - c • 1‖ := by
        rw [hs1]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) (norm_nonneg _)) le_rfl
    _ = 2 * ‖Λ - c • 1‖ * ‖V - 1‖ := by ring

/-- **The based form: the table defect is the matrix motion (Weyl), no `1/g`.** If `W` (unitary)
diagonalises `K` at Mathlib's labels, the canonical table of `K'` read in the frame `W` differs from `K'`
by at most `2 ‖K' − K‖`. (In route B the frozen birth of a later-clock row keeps the frame `W = π x x`
of the base point while its canonical table is that of the point `y`.) -/
theorem table_defect {K K' W : Matrix n n ℂ} (hK : K.IsHermitian) (hK' : K'.IsHermitian)
    (hW : W ∈ unitaryGroup n ℂ)
    (hc : W * K * star W = diagonal (fun a => (hK.eigenvalues a : ℂ))) :
    ‖star W * diagonal (fun a => (hK'.eigenvalues a : ℂ)) * W - K'‖ ≤ 2 * ‖K' - K‖ := by
  have hWW : star W * W = 1 := mem_unitaryGroup_iff'.1 hW
  have hWW' : W * star W = 1 := mem_unitaryGroup_iff.1 hW
  have hK0 : star W * diagonal (fun a => (hK.eigenvalues a : ℂ)) * W = K := by
    rw [← hc]
    calc star W * (W * K * star W) * W = (star W * W) * K * (star W * W) := by noncomm_ring
      _ = K := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
  have e : star W * diagonal (fun a => (hK'.eigenvalues a : ℂ)) * W - K' =
      star W * (diagonal (fun a => ((hK'.eigenvalues a - hK.eigenvalues a : ℝ) : ℂ))) * W +
        (K - K') := by
    have hd : diagonal (fun a => ((hK'.eigenvalues a - hK.eigenvalues a : ℝ) : ℂ)) =
        diagonal (fun a => (hK'.eigenvalues a : ℂ)) - diagonal (fun a => (hK.eigenvalues a : ℂ)) := by
      rw [diagonal_sub]
      congr 1
      funext a
      push_cast
      ring
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, hK0]
    abel
  rw [e]
  have hw : ‖star W‖ ≤ 1 := by
    rw [norm_star_eq]
    exact norm_le_one_of_unitary hW
  have hdiag : ‖diagonal (fun a => ((hK'.eigenvalues a - hK.eigenvalues a : ℝ) : ℂ))‖ ≤ ‖K' - K‖ := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le hK' hK 0 a
    simpa using h
  have hconj : ‖star W * (diagonal (fun a => ((hK'.eigenvalues a - hK.eigenvalues a : ℝ) : ℂ))) * W‖
      ≤ ‖K' - K‖ := by
    have h := norm_conj_le (diagonal (fun a => ((hK'.eigenvalues a - hK.eigenvalues a : ℝ) : ℂ))) hw
    rw [star_star] at h
    exact h.trans hdiag
  have hKK : ‖K - K'‖ = ‖K' - K‖ := norm_sub_rev _ _
  calc ‖star W * (diagonal (fun a => ((hK'.eigenvalues a - hK.eigenvalues a : ℝ) : ℂ))) * W +
        (K - K')‖ ≤ ‖star W * (diagonal (fun a => ((hK'.eigenvalues a - hK.eigenvalues a : ℝ) : ℂ)))
          * W‖ + ‖K - K'‖ := norm_add_le _ _
    _ ≤ ‖K' - K‖ + ‖K' - K‖ := add_le_add hconj hKK.le
    _ = 2 * ‖K' - K‖ := by ring

/-- **The same, in terms of the two frames** (`W` canonical for `K`, `W'` canonical for `K'`,
`V = W' W*`): `‖V* Λ' V − Λ'‖ ≤ 2 ‖K' − K‖`, `Λ'` the canonical table of `K'`. This is the commutator
through which a frozen frame `W = π x x` meets the canonical table at `y` (`W' = π x y`); compare
`norm_conj_diag_sub_le` (spread times frame distance). -/
theorem table_defect_frames {K K' W W' : Matrix n n ℂ} (hK : K.IsHermitian) (hK' : K'.IsHermitian)
    (hW : W ∈ unitaryGroup n ℂ) (hW' : W' ∈ unitaryGroup n ℂ)
    (hc : W * K * star W = diagonal (fun a => (hK.eigenvalues a : ℂ)))
    (hc' : W' * K' * star W' = diagonal (fun a => (hK'.eigenvalues a : ℂ))) :
    ‖star (W' * star W) * diagonal (fun a => (hK'.eigenvalues a : ℂ)) * (W' * star W) -
        diagonal (fun a => (hK'.eigenvalues a : ℂ))‖ ≤ 2 * ‖K' - K‖ := by
  have hWW : star W * W = 1 := mem_unitaryGroup_iff'.1 hW
  have hWW' : W * star W = 1 := mem_unitaryGroup_iff.1 hW
  have hW'W' : star W' * W' = 1 := mem_unitaryGroup_iff'.1 hW'
  have e1 : star (W' * star W) * diagonal (fun a => (hK'.eigenvalues a : ℂ)) * (W' * star W) =
      W * (star W' * diagonal (fun a => (hK'.eigenvalues a : ℂ)) * W') * star W := by
    rw [star_mul, star_star]
    noncomm_ring
  have hK'0 : star W' * diagonal (fun a => (hK'.eigenvalues a : ℂ)) * W' = K' := by
    rw [← hc']
    calc star W' * (W' * K' * star W') * W' = (star W' * W') * K' * (star W' * W') := by
          noncomm_ring
      _ = K' := by rw [hW'W', Matrix.one_mul, Matrix.mul_one]
  have e2 : diagonal (fun a => (hK'.eigenvalues a : ℂ)) =
      W * (star W * diagonal (fun a => (hK'.eigenvalues a : ℂ)) * W) * star W := by
    calc diagonal (fun a => (hK'.eigenvalues a : ℂ))
        = (W * star W) * diagonal (fun a => (hK'.eigenvalues a : ℂ)) * (W * star W) := by
          rw [hWW', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by noncomm_ring
  rw [e1, hK'0]
  conv_lhs => rw [e2]
  have e3 : W * K' * star W - W * (star W * diagonal (fun a => (hK'.eigenvalues a : ℂ)) * W) * star W =
      W * (K' - star W * diagonal (fun a => (hK'.eigenvalues a : ℂ)) * W) * star W := by
    noncomm_ring
  rw [e3]
  have hw : ‖W‖ ≤ 1 := norm_le_one_of_unitary hW
  refine (norm_conj_le _ hw).trans ?_
  rw [← norm_neg, neg_sub]
  exact table_defect hK hK' hW hc

end Alg

/-! ## 3. The spread example: the weight of an absorbing spectrum is not the gap -/

section Spread

/-- A three-level canonical table `diag(0, d, 1)`: gap `d` (levels `0, 1`), spread `1`. -/
def Λ3 (d : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, (d : ℂ), 0; 0, 0, 1]

/-- A carried record coupling the levels `0` and `1` (the near-degenerate pair). -/
def R3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

/-- A frozen frame change rotating the levels `0` and `2` (`cos = 3/5`). -/
def V3 : Matrix (Fin 3) (Fin 3) ℂ := !![3 / 5, 0, -(4 / 5); 0, 1, 0; 4 / 5, 0, 3 / 5]

theorem V3_R3 : V3 * R3 * star V3 = !![0, 3 / 5, 0; 3 / 5, 0, 4 / 5; 0, 4 / 5, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V3, R3, Matrix.mul_apply, Fin.sum_univ_three, star_eq_conjTranspose, map_ofNat]

theorem V3_unitary : star V3 * V3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V3, Matrix.mul_apply, Fin.sum_univ_three, star_eq_conjTranspose, map_ofNat] <;> norm_num

/-- **The spectrum of the absorbing slice moves by `16/25` at every gap `d`** (determinant; the traces
agree): with the record carried through the frozen frame `V3` instead of `1`. At `d = 0` (exact
degeneracy of the near pair) `QUGCc.frozen_sens`'s two-level effect vanishes; this one does not, because
`V3` mixes levels that are the spread apart. -/
theorem spread_sens (d : ℝ) : (Λ3 d + V3 * R3 * star V3).det - (Λ3 d + R3).det = 16 / 25 := by
  rw [V3_R3]
  simp [Λ3, R3, Matrix.det_fin_three]
  ring

theorem spread_trace (d : ℝ) : (Λ3 d + V3 * R3 * star V3).trace = (Λ3 d + R3).trace := by
  rw [V3_R3]
  simp [Λ3, R3, Matrix.trace_fin_three]

end Spread

/-! ## 4. The closure arithmetic of a carried record (risk R3), with the dimension factor -/

section R3

/-- **R3 at `τ = 1` (fails).** `b̃ = ε^{1+κ}`. A carried record of grade `m + 1` (mass `b̃^{m+1}`) times
the gap and dimension factor `ε^{−(κ+θ_N) m}` of the endpoint modulus exceeds the core budget `b̃^m`
as soon as `(κ + θ_N) m > 1 + κ`. -/
theorem r3_fails {ε κ θN : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (m : ℕ) (hm : 1 + κ < (κ + θN) * m) :
    ε ^ ((1 + κ) * (m : ℝ)) < ε ^ ((1 + κ) * ((m : ℝ) + 1)) * ε ^ (-(κ + θN) * (m : ℝ)) := by
  rw [← Real.rpow_add hε0]
  exact Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (by nlinarith)

/-- **R3 at `τ < 1` (holds) when `(1 + κ)(1 − τ) ≥ κ + θ_N`**: then for every tag the carried-record term
is at most `b̃` times the core budget `b̃^{τ m}`. -/
theorem r3_holds {ε κ θN τ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hτ : κ + θN ≤ (1 + κ) * (1 - τ))
    (m : ℕ) :
    ε ^ ((1 + κ) * ((m : ℝ) + 1)) * ε ^ (-(κ + θN) * (m : ℝ)) ≤
      ε ^ (1 + κ) * ε ^ ((1 + κ) * τ * (m : ℝ)) := by
  rw [← Real.rpow_add hε0, ← Real.rpow_add hε0]
  refine Real.rpow_le_rpow_of_exponent_ge hε0 hε1 ?_
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

end R3

end QUP5
