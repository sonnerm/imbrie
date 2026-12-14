import imbrie.ConnectorGradedBounds

/-! # Field slopes in the connector-graded run

A *slope* here is a derivative in one real parameter `x` (in the run: one
longitudinal field `h_y`, see `setField`). Everything is stated with
`HasDerivAt` at one point `x₀`.

## Verdict on the claim of `fables_opinion.md` §91.4

The slope of a label of degree `n` is bounded by `(C ε^(α − cκ))^n`
uniformly in the rotation, but with `c = 6`, not `5`, by the argument
formalized here, and only at points with a neighbourhood in the pass event.

* **Floors per division** (`prod_inv_slope`, `frac_slope`, `shell_slope`).
  A shell is `num · c · ∏_{j<q} D_j⁻¹` with `q = invCount σ ∈ {1,2,2,2,3,3}`
  inverses (base, left, right, bridge, pairA, pairB). Its slope is at most
  `(|num'|·|c| + |num|·|c'|) / f^q + q · |shell| · |D'| / f`.
  The terms in which an inverse is differentiated are a multiple of the
  *tested* shell value and lose one floor. The terms in which the numerator
  or a connector change is differentiated are not multiples of a tested
  quantity and lose `q` floors, up to three. `prod_inv_sharp` shows that `q`
  floors are really lost by the abstract statement.
* **Keys** (`row_slope`, `layer_slope`). A key row is a sum of products of one
  seed row and `p` shell rows; its slope is at most
  `M'(seed) (2u)^G + 4 M(seed) Λ σ^G` if the shells have value `≤ u^grade` and
  slope `≤ Λ σ^grade`, `8u ≤ σ`, `G` the sum of the shell grades. The orderings
  are paid by the BCH weights exactly as for the values; the `p + 1` terms of
  the product rule cost the constant `4`.
* **Recursion on degrees** (`shell_closure`, `key_closure`). A shell of a
  principal of degree `m < hi` loses `(ε^(−3κ))^m`. A key of that rotation has
  a seed of degree `n₀ ≥ lo ≥ hi/2 > m/2`, and the seed row is small:
  `θ^{n₀}` against `σ^{n₀}`. So the loss of the one differentiated shell is paid
  by the seed if `σ ≥ 16 (48 + 3δ) ε^(−6κ) ε^α`: the exponent is
  `c = 2·3 = 6` (number of inverses times `hi/lo ≤ 2`, `cut_double`). The
  invariant `|slope| ≤ σ^degree` then reproduces itself at every rotation
  (`advance_slope`), with no loss growing with the rotation.
* **Where** (`advance_slope`, `run_slope`). The physical snapshot need not be
  differentiable, or even continuous, at a sample of the pass event:
  the tests are only imposed on rows with nonzero numerator, and a numerator
  may vanish at an isolated field value where the divisor is below the floor
  (`not_continuous_example`). The theorems assume the pass event *in a
  neighbourhood* of `x₀` (`∀ᶠ x in 𝓝 x₀`). Then at a row whose numerator is
  not locally zero the floor holds at `x₀` by continuity (`floor_of_frequently`).

## What is assumed

`run_slope` assumes a bound `δ · 2^degree` on the slope of every window
divisor of every accepted principal (`hdw`). It is not derived from the
counting hypothesis here. `dw_slope_le` is the deterministic half: the slope of
a divisor is the bare slope (`±2` or `0`; bonds and transverse amplitudes do
not enter, `bare_hasDerivAt`) plus at most `4 |mask| Kc σ` from the atoms, if
the atom *slopes* read the atom intervals and at most `Kc^d` atoms of degree
`d` with nonzero slope contain a site. To discharge `hdw` in the run one still
needs: (a) the atom slopes read the atom intervals (from `good` at every `x`
and uniqueness of derivatives); (b) the count for atoms with nonzero slope,
which follows from the count of `ConnectorGradedBounds.dw_window_far` if that
holds for all `x` near `x₀` (a slope is nonzero only if the row is nonzero at
some nearby `x`; finitely many atoms); (c) `|mask| ≤ 3·degree` (`linear_reach`,
for principals whose row is not locally zero). Then `δ = 8` serves.
The factor `|mask|` is there because no locality of the rows in the *fields*
is proved: with it, only atoms containing `y` would count and the divisor
slope would be within `4 Kc σ` of the bare slope.

`run_slope_witness` instantiates all hypotheses of `run_slope` (one site, one
rotation, nonzero rows).
-/

noncomputable section
open MBL Finset Filter Topology
namespace ImbrieModel.GraphRotation.ConnectorGraded.Slope
open GraphPhysicalClasses
open GraphRecursion (row out)
open Bounds
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-! ## One division: products of inverses -/

/-- **Abstract one-step lemma.** `S = N · ∏_{j<q} I_j`. If each factor `I_j`
is bounded by `B` and, where `N ≠ 0`, has slope at most `δ B |I_j|` (which is
what `I_j = 1/D_j` gives with `|D_j| ≥ 1/B`, `|D_j'| ≤ δ`), then
`|S'| ≤ |N'| B^q + q |S| δ B`. -/
theorem prod_inv_slope {q : ℕ} (Nf : ℝ → ℝ) (I : Fin q → ℝ → ℝ) (x₀ N' : ℝ) (I' : Fin q → ℝ)
    {B δ : ℝ} (hN : HasDerivAt Nf N' x₀) (hI : ∀ j, HasDerivAt (I j) (I' j) x₀)
    (hB : ∀ j, |I j x₀| ≤ B)
    (hI' : Nf x₀ ≠ 0 → ∀ j, |I' j| ≤ δ * B * |I j x₀|) :
    ∃ S', HasDerivAt (fun x => Nf x * ∏ j, I j x) S' x₀ ∧
      |S'| ≤ |N'| * B ^ q + q * (|Nf x₀ * ∏ j, I j x₀| * (δ * B)) := by
  have hP := HasDerivAt.fun_finsetProd (u := univ) (x := x₀) (f := I) (f' := I')
    (fun j _ => hI j)
  refine ⟨_, hN.mul hP, ?_⟩
  have prodB : |∏ j, I j x₀| ≤ B ^ q := by
    rw [abs_prod]
    calc ∏ j, |I j x₀| ≤ ∏ _j : Fin q, B := by
          gcongr with j _
          exact hB j
      _ = B ^ q := by simp
  have term : ∀ j : Fin q, |Nf x₀ * ((∏ i ∈ univ.erase j, I i x₀) • I' j)| ≤
      |Nf x₀ * ∏ i, I i x₀| * (δ * B) := by
    intro j
    by_cases h0 : Nf x₀ = 0
    · simp [h0]
    rw [← mul_prod_erase univ (fun i => I i x₀) (mem_univ j), smul_eq_mul]
    simp only [abs_mul]
    have := hI' h0 j
    have e0 : 0 ≤ |Nf x₀| * |∏ i ∈ univ.erase j, I i x₀| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc |Nf x₀| * (|∏ i ∈ univ.erase j, I i x₀| * |I' j|)
        = (|Nf x₀| * |∏ i ∈ univ.erase j, I i x₀|) * |I' j| := by ring
      _ ≤ (|Nf x₀| * |∏ i ∈ univ.erase j, I i x₀|) * (δ * B * |I j x₀|) := by gcongr
      _ = _ := by ring
  calc |N' * ∏ j, I j x₀ + Nf x₀ * ∑ j, (∏ i ∈ univ.erase j, I i x₀) • I' j|
      ≤ |N' * ∏ j, I j x₀| + |Nf x₀ * ∑ j, (∏ i ∈ univ.erase j, I i x₀) • I' j| :=
        abs_add_le _ _
    _ ≤ |N'| * B ^ q + ∑ _j : Fin q, |Nf x₀ * ∏ i, I i x₀| * (δ * B) := by
        refine add_le_add ?_ ?_
        · rw [abs_mul]
          gcongr
        · rw [mul_sum]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => term j)
    _ = _ := by simp

/-- **Sharpness.** With constant divisors `D_j = f` and `N = x`, the slope of
`N ∏ D_j⁻¹` is exactly `f^{-q}`: the `q` floors of `prod_inv_slope` are lost. -/
theorem prod_inv_sharp (q : ℕ) (f : ℝ) :
    HasDerivAt (fun x : ℝ => x * ∏ _j : Fin q, f⁻¹) ((f⁻¹) ^ q) 0 := by
  have := (hasDerivAt_id (0:ℝ)).mul_const (∏ _j : Fin q, f⁻¹)
  simpa using this

/-- **One division with physical inverses.** `S = n · c · ∏_{j<q} D_j⁻¹` with
floor `f ≤ |D_j|` and `|D_j'| ≤ δ`: the slope is at most
`(P cV + Mn cT) f^{-q} + q A δ f^{-1}`, where `P, Mn` bound slope and value
of the numerator `n`, `cT, cV` those of the connector factor `c`, and `A`
bounds `|S|` (the amplitude test). -/
theorem frac_slope {q : ℕ} (nf cf : ℝ → ℝ) (D : Fin q → ℝ → ℝ) (x₀ n' c' : ℝ)
    (D' : Fin q → ℝ) {f δ P Mn cV cT A : ℝ}
    (hn : HasDerivAt nf n' x₀) (hc : HasDerivAt cf c' x₀)
    (hD : ∀ j, HasDerivAt (D j) (D' j) x₀)
    (hf : 0 < f) (hδ0 : 0 ≤ δ) (floor : ∀ j, f ≤ |D j x₀|) (hδ : ∀ j, |D' j| ≤ δ)
    (hP : |n'| ≤ P) (hMn : |nf x₀| ≤ Mn) (hcV : |cf x₀| ≤ cV) (hcT : |c'| ≤ cT)
    (hA : |nf x₀ * (cf x₀ * ∏ j, (D j x₀)⁻¹)| ≤ A) :
    ∃ S', HasDerivAt (fun x => nf x * (cf x * ∏ j, (D j x)⁻¹)) S' x₀ ∧
      |S'| ≤ (P * cV + Mn * cT) * (f⁻¹) ^ q + q * (A * (δ * f⁻¹)) := by
  have nz : ∀ j, D j x₀ ≠ 0 := fun j => abs_pos.mp (hf.trans_le (floor j))
  have fi : 0 ≤ f⁻¹ := (inv_pos.mpr hf).le
  have invB : ∀ j, |(D j x₀)⁻¹| ≤ f⁻¹ := fun j => by
    rw [abs_inv]
    exact inv_anti₀ hf (floor j)
  obtain ⟨S', hS, bS⟩ := prod_inv_slope (fun x => nf x * cf x) (fun j x => (D j x)⁻¹) x₀
    (n' * cf x₀ + nf x₀ * c') (fun j => -D' j / D j x₀ ^ 2) (B := f⁻¹) (δ := δ)
    (hn.mul hc) (fun j => (hD j).fun_inv (nz j)) invB (fun _ j => by
      rw [abs_div, abs_neg, abs_pow, div_eq_mul_inv, sq, mul_inv, ← abs_inv]
      have := invB j
      have a0 := abs_nonneg (D j x₀)⁻¹
      calc |D' j| * (|(D j x₀)⁻¹| * |(D j x₀)⁻¹|) ≤ δ * (f⁻¹ * |(D j x₀)⁻¹|) := by
            gcongr
            exact hδ j
        _ = _ := by ring)
  refine ⟨S', hS.congr_of_eventuallyEq (Eventually.of_forall fun x => by ring), ?_⟩
  have e1 : |n' * cf x₀ + nf x₀ * c'| ≤ P * cV + Mn * cT := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul hP hcV (abs_nonneg _) ((abs_nonneg _).trans hP)
    · rw [abs_mul]
      exact mul_le_mul hMn hcT (abs_nonneg _) ((abs_nonneg _).trans hMn)
  have e2 : |nf x₀ * cf x₀ * ∏ j, (D j x₀)⁻¹| ≤ A := by
    rwa [mul_assoc]
  have q0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
  have fq : 0 ≤ (f⁻¹) ^ q := pow_nonneg fi q
  calc |S'| ≤ _ := bS
    _ ≤ (P * cV + Mn * cT) * (f⁻¹) ^ q + q * (A * (δ * f⁻¹)) := by gcongr

/-- The physical quotient is not even continuous at a point where numerator
and divisor vanish together, although all tests of `CPass` at that row are
vacuous there (they are only imposed where the numerator is nonzero). -/
theorem not_continuous_example : ¬ContinuousAt (fun x : ℝ => x / x) 0 := by
  intro h
  have ev : (fun x : ℝ => x / x) =ᶠ[𝓝[≠] 0] fun _ => (1:ℝ) :=
    eventually_nhdsWithin_of_forall fun x hx => div_self hx
  have t1 : Tendsto (fun x : ℝ => x / x) (𝓝[≠] 0) (𝓝 1) := tendsto_const_nhds.congr' ev.symm
  have t0 : Tendsto (fun x : ℝ => x / x) (𝓝[≠] 0) (𝓝 ((0:ℝ) / 0)) :=
    h.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique t1 t0
  norm_num at this

/-- A floor that holds wherever the numerator is nonzero, near `x₀`, holds at
`x₀` if the numerator is not locally zero and the divisor is continuous. -/
theorem floor_of_frequently {nf Df : ℝ → ℝ} {x₀ f : ℝ} (hD : ContinuousAt Df x₀)
    (ev : ∀ᶠ x in 𝓝 x₀, nf x ≠ 0 → f ≤ |Df x|) (fr : ∃ᶠ x in 𝓝 x₀, nf x ≠ 0) :
    f ≤ |Df x₀| :=
  ge_of_tendsto_of_frequently (hD.abs.tendsto) ((fr.and_eventually ev).mono fun _ h => h.2 h.1)

/-! ## The six shells -/

section Shell
variable {C : Type} [Fintype C]

/-- Number of inverse divisors of a shell: base 1; left, right, bridge 2;
pairA, pairB 3. This is the number of floors its slope loses. -/
def invCount {m n : ℕ} : ShellIdx C m n → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 2
  | .inr (.inr (.inr (.inr (.inl _)))) => 3
  | .inr (.inr (.inr (.inr (.inr _)))) => 3

omit [Fintype C] in
theorem invCount_le {m n : ℕ} (σ : ShellIdx C m n) : 1 ≤ invCount σ ∧ invCount σ ≤ 3 := by
  rcases σ with _ | _ | _ | _ | _ | _ <;> simp [invCount]

/-- Bounds `4 B^d`, `8 B^d` on the connector changes that the shells of a
principal with mask `a` and interval `[l₀, r₀]` use at the row `t`. -/
def ConBound (e : C → Config L → ℝ) (a t : Config L) (l₀ r₀ : ℕ) (d : C → ℕ) (B : ℝ) : Prop :=
  ∀ c l r, r₀ ≤ r →
    (l + 1 ≤ l₀ → |lch e a t c l r| ≤ 4 * B ^ d c ∧
      |rch e a t c l r - rch e a t c (l+1) r| ≤ 8 * B ^ d c) ∧
    (l ≤ l₀ → |rch e a t c l r| ≤ 4 * B ^ d c)

omit [Fintype C] in
theorem conBound_of_rows (e : C → Config L → ℝ) (a t : Config L) (l₀ r₀ : ℕ) (d : C → ℕ)
    {B : ℝ} (hM : ∀ c s, |e c s| ≤ B ^ d c) : ConBound e a t l₀ r₀ d B :=
  fun c l r _ => ⟨fun _ => ⟨lch_bound e a t c (hM c) l r, bridge_bound e a t c (hM c) l r⟩,
    fun _ => rch_bound e a t c (hM c) l r⟩

variable (e : ℝ → C → Config L → ℝ) (e' : C → Config L → ℝ) (x₀ : ℝ)

omit [Fintype C] in
/-- Divisors and connector changes are linear in the connector rows, so
their slopes are the same expressions in the slopes of the rows. -/
theorem dc_hasDerivAt (he : ∀ c s, HasDerivAt (fun x => e x c s) (e' c s) x₀)
    (a t : Config L) (c : C) (l r : ℕ) :
    HasDerivAt (fun x => dc (e x) a t c l r) (dc e' a t c l r) x₀ :=
  (he c _).fun_sub (he c _)

theorem dw_hasDerivAt (he : ∀ c s, HasDerivAt (fun x => e x c s) (e' c s) x₀)
    (a t : Config L) (l r : ℕ) :
    HasDerivAt (fun x => dw (e x) a t l r) (dw e' a t l r) x₀ := by
  simp only [dw_eq]
  exact HasDerivAt.fun_sum fun c _ => dc_hasDerivAt e e' x₀ he a t c l r

omit [Fintype C] in
theorem lch_hasDerivAt (he : ∀ c s, HasDerivAt (fun x => e x c s) (e' c s) x₀)
    (a t : Config L) (c : C) (l r : ℕ) :
    HasDerivAt (fun x => lch (e x) a t c l r) (lch e' a t c l r) x₀ :=
  (dc_hasDerivAt e e' x₀ he a t c l r).fun_sub (dc_hasDerivAt e e' x₀ he a t c (l+1) r)

omit [Fintype C] in
theorem rch_hasDerivAt (he : ∀ c s, HasDerivAt (fun x => e x c s) (e' c s) x₀)
    (a t : Config L) (c : C) (l r : ℕ) :
    HasDerivAt (fun x => rch (e x) a t c l r) (rch e' a t c l r) x₀ :=
  (dc_hasDerivAt e e' x₀ he a t c l (r+1)).fun_sub (dc_hasDerivAt e e' x₀ he a t c l r)

private theorem weaken {S P Mn cV cT VV TT Fq Y : ℝ} (h : |S| ≤ (P * cV + Mn * cT) * Fq + Y)
    (hP : 0 ≤ P) (hMn : 0 ≤ Mn) (hF : 0 ≤ Fq) (hV : cV ≤ 16 * VV) (hT : cT ≤ 32 * TT) :
    |S| ≤ (16 * VV * P + 32 * TT * Mn) * Fq + Y := by
  have h1 := mul_le_mul_of_nonneg_left hV hP
  have h2 := mul_le_mul_of_nonneg_left hT hMn
  have h3 : P * cV + Mn * cT ≤ 16 * VV * P + 32 * TT * Mn := by linarith
  linarith [mul_le_mul_of_nonneg_right h3 hF]

private theorem win2 {l₀ r₀ a b c d : ℕ} (h1 : a ≤ l₀) (h2 : r₀ ≤ b) (h3 : c ≤ l₀)
    (h4 : r₀ ≤ d) (j : Fin 2) :
    (![(a, b), (c, d)] j).1 ≤ l₀ ∧ r₀ ≤ (![(a, b), (c, d)] j).2 := by
  fin_cases j
  exacts [⟨h1, h2⟩, ⟨h3, h4⟩]

private theorem win3 {l₀ r₀ a b c d g h : ℕ} (h1 : a ≤ l₀) (h2 : r₀ ≤ b) (h3 : c ≤ l₀)
    (h4 : r₀ ≤ d) (h5 : g ≤ l₀) (h6 : r₀ ≤ h) (j : Fin 3) :
    (![(a, b), (c, d), (g, h)] j).1 ≤ l₀ ∧ r₀ ≤ (![(a, b), (c, d), (g, h)] j).2 := by
  fin_cases j
  exacts [⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩]

/-- One shell written with a list of windows. -/
private theorem window_slope (he : ∀ c s, HasDerivAt (fun x => e x c s) (e' c s) x₀)
    (num : ℝ → Config L → ℝ) (n' : ℝ) (a t : Config L) (l₀ r₀ : ℕ)
    {f δ P Mn cV cT A : ℝ} (hn : HasDerivAt (fun x => num x t) n' x₀)
    (hf : 0 < f) (hδ0 : 0 ≤ δ)
    (floor : ∀ l r, l ≤ l₀ → r₀ ≤ r → f ≤ |dw (e x₀) a t l r|)
    (slope : ∀ l r, l ≤ l₀ → r₀ ≤ r → |dw e' a t l r| ≤ δ)
    (hP : |n'| ≤ P) (hMn : |num x₀ t| ≤ Mn)
    {q : ℕ} (w : Fin q → ℕ × ℕ) (hw : ∀ j, (w j).1 ≤ l₀ ∧ r₀ ≤ (w j).2)
    (cf : ℝ → ℝ) (c' : ℝ) (hc : HasDerivAt cf c' x₀) (hcV : |cf x₀| ≤ cV) (hcT : |c'| ≤ cT)
    (hA : |num x₀ t * (cf x₀ * ∏ j, (dw (e x₀) a t (w j).1 (w j).2)⁻¹)| ≤ A) :
    ∃ S', HasDerivAt (fun x => num x t * (cf x * ∏ j, (dw (e x) a t (w j).1 (w j).2)⁻¹)) S' x₀ ∧
      |S'| ≤ (P * cV + Mn * cT) * (f⁻¹) ^ q + q * (A * (δ * f⁻¹)) :=
  frac_slope (fun x => num x t) cf (fun j x => dw (e x) a t (w j).1 (w j).2) x₀ n' c'
    (fun j => dw e' a t (w j).1 (w j).2) hn hc
    (fun _ => dw_hasDerivAt e e' x₀ he a t _ _) hf hδ0
    (fun j => floor _ _ (hw j).1 (hw j).2) (fun j => slope _ _ (hw j).1 (hw j).2)
    hP hMn hcV hcT hA

/-- **Slope of one shell, all six types.** Hypotheses at the point `x₀`:
the floor `f` in every context window; a bound `δ` on the slope of the window
divisors; connector changes bounded by `4θ^d`, `8θ^d` and their slopes by
`4σ^d`, `8σ^d` (`θ ≤ σ`); numerator value `≤ Mn`, slope `≤ P`; the shell
value `≤ A`. Then the shell has a slope, at most
`(16 θ^D P + 32 σ^D Mn) f^{-q} + q A δ f^{-1}`,
`D` the connector degree and `q = invCount` the number of inverses. -/
theorem shell_slope (he : ∀ c s, HasDerivAt (fun x => e x c s) (e' c s) x₀)
    (num : ℝ → Config L → ℝ) (n' : ℝ) (a t : Config L) (l₀ r₀ : ℕ) (d : C → ℕ)
    {θ σ f δ P Mn A : ℝ} (hn : HasDerivAt (fun x => num x t) n' x₀)
    (hθ : 0 ≤ θ) (hσ : θ ≤ σ) (hf : 0 < f) (hδ0 : 0 ≤ δ)
    (floor : ∀ l r, l ≤ l₀ → r₀ ≤ r → f ≤ |dw (e x₀) a t l r|)
    (slope : ∀ l r, l ≤ l₀ → r₀ ≤ r → |dw e' a t l r| ≤ δ)
    (hV : ConBound (e x₀) a t l₀ r₀ d θ) (hT : ConBound e' a t l₀ r₀ d σ)
    (hP : |n'| ≤ P) (hMn : |num x₀ t| ≤ Mn)
    {n : ℕ} (σi : ShellIdx C l₀ n) (hA : |shell (e x₀) a (num x₀) l₀ r₀ t σi| ≤ A) :
    ∃ S', HasDerivAt (fun x => shell (e x) a (num x) l₀ r₀ t σi) S' x₀ ∧
      |S'| ≤ (16 * θ ^ σi.conDeg d * P + 32 * σ ^ σi.conDeg d * Mn) * (f⁻¹) ^ invCount σi +
        invCount σi * (A * (δ * f⁻¹)) := by
  have P0 : 0 ≤ P := (abs_nonneg _).trans hP
  have M0 : 0 ≤ Mn := (abs_nonneg _).trans hMn
  have σ0 : 0 ≤ σ := hθ.trans hσ
  have fi : 0 ≤ f⁻¹ := (inv_pos.mpr hf).le
  rcases σi with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩
  · -- base
    obtain ⟨S', hS, bS⟩ := window_slope e e' x₀ he num n' a t l₀ r₀ hn hf hδ0 floor slope hP hMn
      (q := 1) ![(l₀, r₀)] (fun j => by fin_cases j; exact ⟨le_rfl, le_rfl⟩)
      (fun _ => 1) 0 (hasDerivAt_const _ _) (cV := 1) (cT := 0) (by simp) (by simp) (A := A)
      (by simpa [shell, coef] using hA)
    refine ⟨S', hS.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [shell, coef]), ?_⟩
    exact weaken bS P0 M0 (pow_nonneg fi _) (by simp [ShellIdx.conDeg])
      (by simp [ShellIdx.conDeg])
  · -- left
    have hx := x.isLt
    obtain ⟨hl, -⟩ := (hV Y x.val r₀ le_rfl).1 (by omega)
    obtain ⟨hl', -⟩ := (hT Y x.val r₀ le_rfl).1 (by omega)
    obtain ⟨S', hS, bS⟩ := window_slope e e' x₀ he num n' a t l₀ r₀ hn hf hδ0 floor slope hP hMn (q := 2)
      ![(x.val, r₀), (x.val+1, r₀)] (win2 (by omega) le_rfl (by omega) le_rfl)
      (fun y => -lch (e y) a t Y x.val r₀) (-lch e' a t Y x.val r₀)
      (lch_hasDerivAt e e' x₀ he a t Y x.val r₀).fun_neg (cV := 4 * θ ^ d Y) (cT := 4 * σ ^ d Y)
      (by rwa [abs_neg]) (by rwa [abs_neg]) (A := A)
      (by
        refine le_of_eq_of_le (congrArg abs ?_) hA
        simp only [shell, coef, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring)
    refine ⟨S', hS.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [shell, coef, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring), ?_⟩
    exact weaken bS P0 M0 (pow_nonneg fi _)
      (by simp only [ShellIdx.conDeg]; nlinarith [pow_nonneg hθ (d Y)])
      (by simp only [ShellIdx.conDeg]; nlinarith [pow_nonneg σ0 (d Y)])
  · -- right
    have hr := (hV Y l₀ (r₀+k.val) (by omega)).2 le_rfl
    have hr' := (hT Y l₀ (r₀+k.val) (by omega)).2 le_rfl
    obtain ⟨S', hS, bS⟩ := window_slope e e' x₀ he num n' a t l₀ r₀ hn hf hδ0 floor slope hP hMn (q := 2) ![(l₀, r₀+k.val+1), (l₀, r₀+k.val)]
      (win2 le_rfl (by omega) le_rfl (by omega))
      (fun y => -rch (e y) a t Y l₀ (r₀+k.val)) (-rch e' a t Y l₀ (r₀+k.val))
      (rch_hasDerivAt e e' x₀ he a t Y l₀ (r₀+k.val)).fun_neg
      (cV := 4 * θ ^ d Y) (cT := 4 * σ ^ d Y)
      (by rwa [abs_neg]) (by rwa [abs_neg]) (A := A)
      (by
        refine le_of_eq_of_le (congrArg abs ?_) hA
        simp only [shell, coef, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring)
    refine ⟨S', hS.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [shell, coef, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring), ?_⟩
    exact weaken bS P0 M0 (pow_nonneg fi _)
      (by simp only [ShellIdx.conDeg]; nlinarith [pow_nonneg hθ (d Y)])
      (by simp only [ShellIdx.conDeg]; nlinarith [pow_nonneg σ0 (d Y)])
  · -- bridge
    have hx := x.isLt
    obtain ⟨-, hb⟩ := (hV Y x.val (r₀+k.val) (by omega)).1 (by omega)
    obtain ⟨-, hb'⟩ := (hT Y x.val (r₀+k.val) (by omega)).1 (by omega)
    obtain ⟨S', hS, bS⟩ := window_slope e e' x₀ he num n' a t l₀ r₀ hn hf hδ0 floor slope hP hMn (q := 2) ![(x.val, r₀+k.val+1), (x.val, r₀+k.val)]
      (win2 (by omega) (by omega) (by omega) (by omega))
      (fun y => -(rch (e y) a t Y x.val (r₀+k.val) - rch (e y) a t Y (x.val+1) (r₀+k.val)))
      (-(rch e' a t Y x.val (r₀+k.val) - rch e' a t Y (x.val+1) (r₀+k.val)))
      ((rch_hasDerivAt e e' x₀ he a t Y x.val (r₀+k.val)).fun_sub
        (rch_hasDerivAt e e' x₀ he a t Y (x.val+1) (r₀+k.val))).fun_neg
      (cV := 8 * θ ^ d Y) (cT := 8 * σ ^ d Y)
      (by rwa [abs_neg]) (by rwa [abs_neg]) (A := A)
      (by
        refine le_of_eq_of_le (congrArg abs ?_) hA
        simp only [shell, coef, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring)
    refine ⟨S', hS.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [shell, coef, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring), ?_⟩
    exact weaken bS P0 M0 (pow_nonneg fi _)
      (by simp only [ShellIdx.conDeg]; nlinarith [pow_nonneg hθ (d Y)])
      (by simp only [ShellIdx.conDeg]; nlinarith [pow_nonneg σ0 (d Y)])
  · -- pairA
    have hx := x.isLt
    obtain ⟨hl, -⟩ := (hV Y x.val (r₀+k.val+1) (by omega)).1 (by omega)
    obtain ⟨hl', -⟩ := (hT Y x.val (r₀+k.val+1) (by omega)).1 (by omega)
    have hr := (hV Y' (x.val+1) (r₀+k.val) (by omega)).2 (by omega)
    have hr' := (hT Y' (x.val+1) (r₀+k.val) (by omega)).2 (by omega)
    have t1 : θ ^ d Y ≤ σ ^ d Y := pow_le_pow_left₀ hθ hσ _
    have t2 : θ ^ d Y' ≤ σ ^ d Y' := pow_le_pow_left₀ hθ hσ _
    have a1 := pow_nonneg hθ (d Y)
    have a2 := pow_nonneg hθ (d Y')
    obtain ⟨S', hS, bS⟩ := window_slope e e' x₀ he num n' a t l₀ r₀ hn hf hδ0 floor slope hP hMn (q := 3)
      ![(x.val, r₀+k.val+1), (x.val+1, r₀+k.val+1), (x.val, r₀+k.val)]
      (win3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun y => lch (e y) a t Y x.val (r₀+k.val+1) * rch (e y) a t Y' (x.val+1) (r₀+k.val))
      (lch e' a t Y x.val (r₀+k.val+1) * rch (e x₀) a t Y' (x.val+1) (r₀+k.val) +
        lch (e x₀) a t Y x.val (r₀+k.val+1) * rch e' a t Y' (x.val+1) (r₀+k.val))
      ((lch_hasDerivAt e e' x₀ he a t Y x.val (r₀+k.val+1)).fun_mul
        (rch_hasDerivAt e e' x₀ he a t Y' (x.val+1) (r₀+k.val)))
      (cV := 4 * θ ^ d Y * (4 * θ ^ d Y'))
      (cT := 4 * σ ^ d Y * (4 * θ ^ d Y') + 4 * θ ^ d Y * (4 * σ ^ d Y'))
      (by rw [abs_mul]; exact mul_le_mul hl hr (abs_nonneg _) (by positivity))
      (by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul hl' hr (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul hl hr' (abs_nonneg _) (by positivity)) (A := A)
      (by
        refine le_of_eq_of_le (congrArg abs ?_) hA
        simp only [shell, coef, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring)
    refine ⟨S', hS.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [shell, coef, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring), ?_⟩
    have h1 : σ ^ d Y * θ ^ d Y' ≤ σ ^ d Y * σ ^ d Y' :=
      mul_le_mul_of_nonneg_left t2 (pow_nonneg σ0 _)
    have h2 : θ ^ d Y * σ ^ d Y' ≤ σ ^ d Y * σ ^ d Y' :=
      mul_le_mul_of_nonneg_right t1 (pow_nonneg σ0 _)
    exact weaken bS P0 M0 (pow_nonneg fi _)
      (by simp only [ShellIdx.conDeg, pow_add]; nlinarith)
      (by simp only [ShellIdx.conDeg, pow_add]; nlinarith)
  · -- pairB
    have hx := x.isLt
    obtain ⟨hl, -⟩ := (hV Y x.val (r₀+k.val) (by omega)).1 (by omega)
    obtain ⟨hl', -⟩ := (hT Y x.val (r₀+k.val) (by omega)).1 (by omega)
    have hr := (hV Y' (x.val+1) (r₀+k.val) (by omega)).2 (by omega)
    have hr' := (hT Y' (x.val+1) (r₀+k.val) (by omega)).2 (by omega)
    have t1 : θ ^ d Y ≤ σ ^ d Y := pow_le_pow_left₀ hθ hσ _
    have t2 : θ ^ d Y' ≤ σ ^ d Y' := pow_le_pow_left₀ hθ hσ _
    have a1 := pow_nonneg hθ (d Y)
    have a2 := pow_nonneg hθ (d Y')
    obtain ⟨S', hS, bS⟩ := window_slope e e' x₀ he num n' a t l₀ r₀ hn hf hδ0 floor slope hP hMn (q := 3)
      ![(x.val+1, r₀+k.val+1), (x.val, r₀+k.val), (x.val+1, r₀+k.val)]
      (win3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun y => lch (e y) a t Y x.val (r₀+k.val) * rch (e y) a t Y' (x.val+1) (r₀+k.val))
      (lch e' a t Y x.val (r₀+k.val) * rch (e x₀) a t Y' (x.val+1) (r₀+k.val) +
        lch (e x₀) a t Y x.val (r₀+k.val) * rch e' a t Y' (x.val+1) (r₀+k.val))
      ((lch_hasDerivAt e e' x₀ he a t Y x.val (r₀+k.val)).fun_mul
        (rch_hasDerivAt e e' x₀ he a t Y' (x.val+1) (r₀+k.val)))
      (cV := 4 * θ ^ d Y * (4 * θ ^ d Y'))
      (cT := 4 * σ ^ d Y * (4 * θ ^ d Y') + 4 * θ ^ d Y * (4 * σ ^ d Y'))
      (by rw [abs_mul]; exact mul_le_mul hl hr (abs_nonneg _) (by positivity))
      (by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul hl' hr (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul hl hr' (abs_nonneg _) (by positivity)) (A := A)
      (by
        refine le_of_eq_of_le (congrArg abs ?_) hA
        simp only [shell, coef, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring)
    refine ⟨S', hS.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [shell, coef, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring), ?_⟩
    have h1 : σ ^ d Y * θ ^ d Y' ≤ σ ^ d Y * σ ^ d Y' :=
      mul_le_mul_of_nonneg_left t2 (pow_nonneg σ0 _)
    have h2 : θ ^ d Y * σ ^ d Y' ≤ σ ^ d Y * σ ^ d Y' :=
      mul_le_mul_of_nonneg_right t1 (pow_nonneg σ0 _)
    exact weaken bS P0 M0 (pow_nonneg fi _)
      (by simp only [ShellIdx.conDeg, pow_add]; nlinarith)
      (by simp only [ShellIdx.conDeg, pow_add]; nlinarith)

end Shell

/-! ## Keys: nested commutator rows -/

theorem out_map {ι : Type} (fl : ι → Config L) (g : ι → Config L → ℝ) (b : Config L)
    (l : List ι) : out b (l.map fun i => (fl i, g i)) = b + (l.map fl).sum := by
  simp [out, List.map_map, Function.comp_def]

/-- **Slope of a nested commutator row.** Colleagues with value `≤ u^d` and
slope `≤ Λ σ^d` (`d ≥ 1`, `8u ≤ σ`), seed with value `≤ M` and slope `≤ M'`:
the slope of the row is at most `M' (2u)^G + 4 M Λ σ^G`, `G = ∑ d`. The first
term is the differentiated seed, the second all terms with one differentiated
colleague. -/
theorem row_slope {ι : Type} (fl : ι → Config L) (g : ℝ → ι → Config L → ℝ)
    (g' : ι → Config L → ℝ) (d : ι → ℕ) (x₀ : ℝ) {u σ Λ M M' : ℝ} (hu : 0 ≤ u)
    (hσ : 8 * u ≤ σ) (hΛ : 0 ≤ Λ) (hd : ∀ i, 1 ≤ d i)
    (hg : ∀ i s, HasDerivAt (fun x => g x i s) (g' i s) x₀)
    (vg : ∀ i s, |g x₀ i s| ≤ u ^ d i) (sg : ∀ i s, |g' i s| ≤ Λ * σ ^ d i)
    (b : Config L) (B : ℝ → Config L → ℝ) (B' : Config L → ℝ)
    (hB : ∀ s, HasDerivAt (fun x => B x s) (B' s) x₀) (vB : ∀ s, |B x₀ s| ≤ M)
    (sB : ∀ s, |B' s| ≤ M') (l : List ι) (s : Config L) :
    ∃ R', HasDerivAt (fun x => row b (B x) (l.map fun i => (fl i, g x i)) s) R' x₀ ∧
      |R'| ≤ M' * (2*u) ^ (l.map d).sum + 4 * M * Λ * σ ^ (l.map d).sum := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (vB s)
  have M0' : 0 ≤ M' := (abs_nonneg _).trans (sB s)
  have σ0 : 0 ≤ σ := by linarith
  induction l generalizing s with
  | nil =>
    refine ⟨B' s, by simpa [row] using hB s, ?_⟩
    have := sB s
    have : 0 ≤ 4 * M * Λ := by positivity
    simp only [List.map_nil, List.sum_nil, pow_zero, mul_one]
    linarith
  | cons i l ih =>
    obtain ⟨R1, h1, b1⟩ := ih (s + fl i)
    obtain ⟨R2, h2, b2⟩ := ih s
    set o := b + (l.map fl).sum
    have hfun : (fun x => row b (B x) ((i :: l).map fun i => (fl i, g x i)) s) =
        fun x => g x i s * row b (B x) (l.map fun i => (fl i, g x i)) (s + fl i) -
          row b (B x) (l.map fun i => (fl i, g x i)) s * g x i (s + o) := by
      funext x
      simp only [List.map_cons, row, out_map]
      rfl
    rw [hfun]
    have v1 := row_bound fl (g x₀) d hu hd vg b (B x₀) vB l (s + fl i)
    have v2 := row_bound fl (g x₀) d hu hd vg b (B x₀) vB l s
    refine ⟨g' i s * row b (B x₀) (l.map fun i => (fl i, g x₀ i)) (s + fl i) + g x₀ i s * R1 -
        (R2 * g x₀ i (s + o) + row b (B x₀) (l.map fun i => (fl i, g x₀ i)) s * g' i (s + o)),
      ((hg i s).fun_mul h1).fun_sub (h2.fun_mul (hg i (s + o))), ?_⟩
    simp only [List.map_cons, List.sum_cons, pow_add]
    set G := (l.map d).sum
    set U := (2*u) ^ G
    set Sg := σ ^ G
    set a := u ^ d i
    set Ad := σ ^ d i
    set T := (2*u) ^ d i
    have a0 : 0 ≤ a := pow_nonneg hu _
    have U0 : 0 ≤ U := pow_nonneg (by linarith) _
    have Sg0 : 0 ≤ Sg := pow_nonneg σ0 _
    have Ad0 : 0 ≤ Ad := pow_nonneg σ0 _
    have e1 : 2 * a ≤ T := by
      simp only [a, T, mul_pow]
      have : (2:ℝ) ≤ 2 ^ d i := by
        calc (2:ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ d i := pow_le_pow_right₀ (by norm_num) (hd i)
      nlinarith
    have e2 : 8 * a ≤ Ad := by
      have h8 : (8:ℝ) ≤ 8 ^ d i := by
        calc (8:ℝ) = 8 ^ 1 := (pow_one 8).symm
          _ ≤ 8 ^ d i := pow_le_pow_right₀ (by norm_num) (hd i)
      calc 8 * a ≤ 8 ^ d i * a := by nlinarith
        _ = (8*u) ^ d i := by simp only [a, mul_pow]
        _ ≤ Ad := pow_le_pow_left₀ (by linarith) hσ _
    have e3 : U ≤ Sg := pow_le_pow_left₀ (by linarith) (by linarith) _
    have g1 := sg i s
    have g2 := sg i (s + o)
    have w1 := vg i s
    have w2 := vg i (s + o)
    have MU0 : 0 ≤ M * U := mul_nonneg M0 U0
    have LA0 : 0 ≤ Λ * Ad := mul_nonneg hΛ Ad0
    have K0 : 0 ≤ M' * U + 4 * M * Λ * Sg := by positivity
    have p1 : |g' i s * row b (B x₀) (l.map fun i => (fl i, g x₀ i)) (s + fl i)| ≤
        (Λ * Ad) * (M * U) := by
      rw [abs_mul]
      exact mul_le_mul g1 v1 (abs_nonneg _) LA0
    have p2 : |g x₀ i s * R1| ≤ a * (M' * U + 4 * M * Λ * Sg) := by
      rw [abs_mul]
      exact mul_le_mul w1 b1 (abs_nonneg _) a0
    have p3 : |R2 * g x₀ i (s + o)| ≤ (M' * U + 4 * M * Λ * Sg) * a := by
      rw [abs_mul]
      exact mul_le_mul b2 w2 (abs_nonneg _) K0
    have p4 : |row b (B x₀) (l.map fun i => (fl i, g x₀ i)) s * g' i (s + o)| ≤
        (M * U) * (Λ * Ad) := by
      rw [abs_mul]
      exact mul_le_mul v2 g2 (abs_nonneg _) MU0
    have q1 : (Λ * Ad) * (M * U) ≤ (Λ * Ad) * (M * Sg) := by gcongr
    have q2 : (2 * a) * (M' * U) ≤ T * (M' * U) :=
      mul_le_mul_of_nonneg_right e1 (mul_nonneg M0' U0)
    have q3 : (8 * a) * (M * Λ * Sg) ≤ Ad * (M * Λ * Sg) :=
      mul_le_mul_of_nonneg_right e2 (by positivity)
    have q4 : 0 ≤ M * Λ * (Ad * Sg) := by positivity
    calc _ ≤ |g' i s * row b (B x₀) (l.map fun i => (fl i, g x₀ i)) (s + fl i) + g x₀ i s * R1| +
          |R2 * g x₀ i (s + o) + row b (B x₀) (l.map fun i => (fl i, g x₀ i)) s * g' i (s + o)| :=
          abs_sub _ _
      _ ≤ (|g' i s * row b (B x₀) (l.map fun i => (fl i, g x₀ i)) (s + fl i)| + |g x₀ i s * R1|) +
          (|R2 * g x₀ i (s + o)| +
            |row b (B x₀) (l.map fun i => (fl i, g x₀ i)) s * g' i (s + o)|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ _ := by linarith

/-- **Slope of a key row** (`layerRows` with seed weights `|α| ≤ 1/p!`): at most
`M'(seed) (2u)^G + 4 M(seed) Λ σ^G`. The orderings are paid by the weights. -/
theorem layer_slope (G F : Family L) (g : ℝ → Rows G) (g' : Rows G) (b : ℝ → Rows F)
    (b' : Rows F) (α : F.Label → ℝ) (M M' : F.Label → ℝ) (x₀ : ℝ) {u σ Λ : ℝ} (hu : 0 ≤ u)
    (hσ : 8 * u ≤ σ) (hΛ : 0 ≤ Λ) (hd : ∀ q, 1 ≤ G.degree q)
    (hg : ∀ q s, HasDerivAt (fun x => g x q s) (g' q s) x₀)
    (vg : ∀ q s, |g x₀ q s| ≤ u ^ G.degree q) (sg : ∀ q s, |g' q s| ≤ Λ * σ ^ G.degree q)
    (hb : ∀ j s, HasDerivAt (fun x => b x j s) (b' j s) x₀)
    (vb : ∀ j s, |b x₀ j s| ≤ M j) (sb : ∀ j s, |b' j s| ≤ M' j) (p : ℕ)
    (hα : ∀ j, (p.factorial : ℝ) * |α j| ≤ 1) (c : (layer G F p).Label) (s : Config L) :
    ∃ R', HasDerivAt (fun x => layerRows G F (g x) (fun j t => α j * b x j t) p c s) R' x₀ ∧
      |R'| ≤ M' c.val.1 * (2*u) ^ (c.val.2.map G.degree).sum +
        4 * M c.val.1 * Λ * σ ^ (c.val.2.map G.degree).sum := by
  set K := M' c.val.1 * (2*u) ^ (c.val.2.map G.degree).sum +
    4 * M c.val.1 * Λ * σ ^ (c.val.2.map G.degree).sum
  have M0 : 0 ≤ M c.val.1 := (abs_nonneg _).trans (vb c.val.1 s)
  have M0' : 0 ≤ M' c.val.1 := (abs_nonneg _).trans (sb c.val.1 s)
  have σ0 : 0 ≤ σ := by linarith
  have K0 : 0 ≤ K := by positivity
  choose R hR bR using fun w : BoundedMBL.Interaction.Word G.Label F.Label p =>
    row_slope G.flip g g' G.degree x₀ hu hσ hΛ hd hg vg sg (F.flip c.val.1)
      (fun x => b x c.val.1) (b' c.val.1) (hb c.val.1) (vb c.val.1) (sb c.val.1) (unpack p w).2 s
  have hfun : (fun x => layerRows G F (g x) (fun j t => α j * b x j t) p c s) =
      fun x => ∑ w ∈ orderings p c.val, α c.val.1 * row (F.flip c.val.1) (b x c.val.1)
        ((unpack p w).2.map fun i => (G.flip i, g x i)) s := by
    funext x
    exact layerRows_eq_ordered G F (g x) (b x) α p c s
  rw [hfun]
  refine ⟨∑ w ∈ orderings p c.val, α c.val.1 * R w,
    HasDerivAt.fun_sum fun w _ => (hR w).const_mul _, ?_⟩
  have term : ∀ w ∈ orderings p c.val, |α c.val.1 * R w| ≤ |α c.val.1| * K := by
    intro w hw
    have labels : ((unpack p w).2 : Multiset G.Label) = c.val.2 :=
      congrArg Prod.snd (mem_filter.mp hw).2
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have := bR w
    simp only [K, ← labels, Multiset.map_coe, Multiset.sum_coe]
    exact this
  have card : ((orderings p c.val).card : ℝ) ≤ p.factorial := by
    exact_mod_cast orderings_card p c.val
  calc _ ≤ ∑ w ∈ orderings p c.val, |α c.val.1 * R w| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ orderings p c.val, |α c.val.1| * K := sum_le_sum term
    _ = (orderings p c.val).card * (|α c.val.1| * K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ p.factorial * (|α c.val.1| * K) := by gcongr
    _ = (p.factorial * |α c.val.1|) * K := by ring
    _ ≤ 1 * K := by gcongr; exact hα _
    _ = K := one_mul K

/-! ## The recursion on degrees -/

/-- **Shell closure.** With numerator value `θ^m`, slope `σ^m`, floor `φ^m`
(`0 < φ ≤ 1`), shell value `u^(m+D)` with `2u ≤ θ ≤ σ` and divisor slope
`≤ δ 2^m`, the bound of `shell_slope` is at most
`(48 + 3δ) (φ⁻³)^m σ^(m+D)`: the loss is three floors of the principal. -/
theorem shell_closure {S θ σ u φ δ : ℝ} {m D q : ℕ} (hu : 0 ≤ u) (hθ : 2 * u ≤ θ)
    (hσ : θ ≤ σ) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (hδ : 0 ≤ δ) (hq : q ≤ 3)
    (h : |S| ≤ (16 * θ ^ D * σ ^ m + 32 * σ ^ D * θ ^ m) * ((φ ^ m)⁻¹) ^ q +
      q * (u ^ (m + D) * (δ * 2 ^ m * (φ ^ m)⁻¹))) :
    |S| ≤ (48 + 3 * δ) * ((φ⁻¹) ^ 3) ^ m * σ ^ (m + D) := by
  have θ0 : 0 ≤ θ := by linarith
  have σ0 : 0 ≤ σ := by linarith
  set Fi := (φ ^ m)⁻¹
  have Fi1 : 1 ≤ Fi := (one_le_inv₀ (pow_pos hφ m)).mpr (pow_le_one₀ hφ.le hφ1)
  have Fi0 : 0 ≤ Fi := by linarith
  have e3 : ((φ⁻¹) ^ 3) ^ m = Fi ^ 3 := by
    simp only [Fi, inv_pow]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have fq : Fi ^ q ≤ Fi ^ 3 := pow_le_pow_right₀ Fi1 hq
  have f1 : Fi ≤ Fi ^ 3 := by
    calc Fi = Fi ^ 1 := (pow_one _).symm
      _ ≤ Fi ^ 3 := pow_le_pow_right₀ Fi1 (by norm_num)
  have tD : θ ^ D ≤ σ ^ D := pow_le_pow_left₀ θ0 hσ _
  have tm : θ ^ m ≤ σ ^ m := pow_le_pow_left₀ θ0 hσ _
  have sm0 : 0 ≤ σ ^ m := pow_nonneg σ0 _
  have sD0 : 0 ≤ σ ^ D := pow_nonneg σ0 _
  have um : u ^ (m + D) * 2 ^ m ≤ σ ^ (m + D) := by
    rw [pow_add, pow_add]
    have h1 : u ^ m * 2 ^ m ≤ σ ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : u ^ D ≤ σ ^ D := pow_le_pow_left₀ hu (by linarith) _
    calc u ^ m * u ^ D * 2 ^ m = (u ^ m * 2 ^ m) * u ^ D := by ring
      _ ≤ σ ^ m * σ ^ D := mul_le_mul h1 h2 (pow_nonneg hu _) sm0
  have sP : 0 ≤ σ ^ (m + D) := pow_nonneg σ0 _
  have first : 16 * θ ^ D * σ ^ m + 32 * σ ^ D * θ ^ m ≤ 48 * σ ^ (m + D) := by
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_right tD sm0, mul_le_mul_of_nonneg_left tm sD0]
  have q3 : (q:ℝ) ≤ 3 := by exact_mod_cast hq
  have second : (q:ℝ) * (u ^ (m + D) * (δ * 2 ^ m * Fi)) ≤ 3 * δ * σ ^ (m + D) * Fi ^ 3 := by
    have a1 : u ^ (m + D) * (δ * 2 ^ m * Fi) = δ * (u ^ (m + D) * 2 ^ m) * Fi := by ring
    rw [a1]
    have a2 : δ * (u ^ (m + D) * 2 ^ m) * Fi ≤ δ * σ ^ (m + D) * Fi ^ 3 := by gcongr
    have a3 : 0 ≤ δ * σ ^ (m + D) * Fi ^ 3 := by positivity
    have a4 : 0 ≤ δ * (u ^ (m + D) * 2 ^ m) * Fi := by positivity
    nlinarith
  have third : (16 * θ ^ D * σ ^ m + 32 * σ ^ D * θ ^ m) * Fi ^ q ≤
      48 * σ ^ (m + D) * Fi ^ 3 :=
    mul_le_mul first fq (pow_nonneg Fi0 _) (by positivity)
  rw [e3]
  calc |S| ≤ _ := h
    _ ≤ 48 * σ ^ (m + D) * Fi ^ 3 + 3 * δ * σ ^ (m + D) * Fi ^ 3 := add_le_add third second
    _ = _ := by ring

/-- **Key closure: the invariant `slope ≤ σ^degree` reproduces itself.** A key
with seed degree `n₀ ≥ 1` and shells of total grade `G ≥ 1`, whose shells lose
at most `K Q^hi` with `hi ≤ 2 n₀`: if `σ ≥ 8 K Q² θ` (`K, Q ≥ 1`), the bound of
`layer_slope` is at most `σ^(n₀ + G)`. The loss `Q^hi` of the one
differentiated shell is paid by the smallness `(θ/σ)^{n₀}` of the seed; this
is where `hi ≤ 2·lo` enters, and why the exponent is twice the loss of one
division. -/
theorem key_closure {R u θ σ K Q : ℝ} {n₀ G hi : ℕ} (hu : 0 ≤ u) (hθ : θ = 2 * u)
    (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hσ : 8 * K * Q ^ 2 * θ ≤ σ) (hn : 1 ≤ n₀) (hG : 1 ≤ G)
    (hhi : hi ≤ 2 * n₀)
    (h : |R| ≤ σ ^ n₀ * (2*u) ^ G + 4 * θ ^ n₀ * (K * Q ^ hi) * σ ^ G) :
    |R| ≤ σ ^ (n₀ + G) := by
  have θ0 : 0 ≤ θ := by rw [hθ]; linarith
  have KQ1 : 1 ≤ K * Q ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hQ]
  have σθ : 8 * θ ≤ σ := by nlinarith
  have σ0 : 0 ≤ σ := by linarith
  have s0 : 0 ≤ σ ^ n₀ := pow_nonneg σ0 _
  have sG : 0 ≤ σ ^ G := pow_nonneg σ0 _
  -- first term
  have t1 : 8 * (2*u) ^ G ≤ σ ^ G := by
    rw [← hθ]
    have h8 : (8:ℝ) ≤ 8 ^ G := by
      calc (8:ℝ) = 8 ^ 1 := (pow_one 8).symm
        _ ≤ 8 ^ G := pow_le_pow_right₀ (by norm_num) hG
    calc 8 * θ ^ G ≤ 8 ^ G * θ ^ G := by nlinarith [pow_nonneg θ0 G]
      _ = (8*θ) ^ G := (mul_pow _ _ _).symm
      _ ≤ σ ^ G := pow_le_pow_left₀ (by linarith) σθ _
  -- second term
  have Qhi : Q ^ hi ≤ (Q ^ 2) ^ n₀ := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hQ hhi
  have t2 : (8 * K) * (θ ^ n₀ * (Q ^ 2) ^ n₀) ≤ σ ^ n₀ := by
    have h8 : 8 * K ≤ (8 * K) ^ n₀ := by
      calc 8 * K = (8 * K) ^ 1 := (pow_one _).symm
        _ ≤ (8 * K) ^ n₀ := pow_le_pow_right₀ (by linarith) hn
    have p0 : 0 ≤ θ ^ n₀ * (Q ^ 2) ^ n₀ := by positivity
    calc (8 * K) * (θ ^ n₀ * (Q ^ 2) ^ n₀) ≤ (8 * K) ^ n₀ * (θ ^ n₀ * (Q ^ 2) ^ n₀) :=
          mul_le_mul_of_nonneg_right h8 p0
      _ = (8 * K * Q ^ 2 * θ) ^ n₀ := by
          rw [← mul_pow, ← mul_pow]
          ring_nf
      _ ≤ σ ^ n₀ := pow_le_pow_left₀ (by positivity) hσ _
  have t3 : θ ^ n₀ * Q ^ hi ≤ θ ^ n₀ * (Q ^ 2) ^ n₀ :=
    mul_le_mul_of_nonneg_left Qhi (pow_nonneg θ0 _)
  have a1 : σ ^ n₀ * (8 * (2*u) ^ G) ≤ σ ^ n₀ * σ ^ G := mul_le_mul_of_nonneg_left t1 s0
  have a2 : (8 * K) * (θ ^ n₀ * Q ^ hi) * σ ^ G ≤ σ ^ n₀ * σ ^ G := by
    refine mul_le_mul_of_nonneg_right ?_ sG
    exact (mul_le_mul_of_nonneg_left t3 (by linarith)).trans t2
  have a3 : 0 ≤ σ ^ n₀ * σ ^ G := mul_nonneg s0 sG
  rw [pow_add]
  calc |R| ≤ _ := h
    _ ≤ σ ^ n₀ * σ ^ G := by nlinarith

/-- The arithmetic of the cutoffs used by `key_closure`: a principal divided
at a rotation with cutoffs `lo`, `hi ≤ 2 lo` has degree `m < hi`, and every
seed has degree `n₀ ≥ lo`, so `m < 2 n₀`. For the run: `cut_double`. -/
theorem principal_lt_two_seed (k m n₀ : ℕ) (hm : m < cut (k+1)) (hn : cut k ≤ n₀) :
    m < 2 * n₀ := by
  have := cut_double k
  omega

/-- A key of arity `p + 1` has total shell grade at least one. -/
theorem grade_pos (G F : Family L) (hd : ∀ q, 1 ≤ G.degree q) (p : ℕ)
    (c : (layer G F (p+1)).Label) : 1 ≤ (c.val.2.map G.degree).sum := by
  obtain ⟨w, _, eq⟩ := Finset.mem_image.mp c.property
  rw [← eq]
  obtain ⟨i, v⟩ := w
  have := hd i
  simp only [key, unpack, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons]
  omega

/-- A hypothesis-level witness for `frac_slope` with a nonzero slope:
`(1+x)/(2+x)` at `0`, floor `2`, divisor slope `1`. The bound is `3/4`, the
slope is `1/4`. -/
theorem frac_slope_witness :
    ∃ S', HasDerivAt (fun x : ℝ => (1 + x) * (1 * ∏ _j : Fin 1, (2 + x)⁻¹)) S' 0 ∧
      |S'| ≤ 3/4 ∧ S' = 1/4 := by
  have hn : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id (0:ℝ)).const_add 1
  have hD : HasDerivAt (fun x : ℝ => 2 + x) 1 0 := (hasDerivAt_id (0:ℝ)).const_add 2
  obtain ⟨S', hS, bS⟩ := frac_slope (q := 1) (fun x : ℝ => 1 + x) (fun _ => 1)
    (fun _ x => 2 + x) 0 1 0 (fun _ => 1) (f := 2) (δ := 1) (P := 1) (Mn := 1) (cV := 1)
    (cT := 0) (A := 1/2) hn (hasDerivAt_const _ _) (fun _ => hD) (by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨S', hS, by norm_num at bS; linarith, ?_⟩
  have direct : HasDerivAt (fun x : ℝ => (1 + x) * (1 * ∏ _j : Fin 1, (2 + x)⁻¹)) (1/4) 0 := by
    have h := hn.fun_mul (hD.fun_inv (by norm_num))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv ?_
    norm_num
  exact hS.unique direct

/-! ## One rotation -/

/-- The slopes of the connectors: bare energy and atoms. -/
def conSlope (F : CFamily L) (bare' : Config L → ℝ) (atoms' : Rows F.atoms) :
    Con F → Config L → ℝ
  | none => bare'
  | some Y => atoms' Y

/-- **One rotation preserves `slope ≤ σ^degree`.** `X x` is a one-parameter
family of states of a family `F` (cutoffs `lo`, `hi ≤ 2 lo`), differentiable at
`x₀` and passing the tests of the rotation for all `x` near `x₀`. Assume at
`x₀`: rows bounded by `(2ε^α)^degree` with slopes `≤ σ^degree`; connector
changes of every accepted principal bounded as in `ConBound`, with `2ε^α` for
the values and `σ` for the slopes; window divisors of a principal of degree `m`
with slope `≤ δ 2^m`. If `σ ≥ 16 (48 + 3δ) (ε^κ)⁻⁶ ε^α` then every row of the
next state has a slope at `x₀`, at most `σ^degree`. -/
theorem advance_slope {F : CFamily L} (lo hi : ℕ) (pos : 1 ≤ lo) (h : Lower F.toFamily lo)
    (room : hi ≤ 2 * lo) (X : ℝ → CState F N) (x₀ : ℝ) (bare' : Config L → ℝ)
    (atoms' : Rows F.atoms) (rows' : Rows F.toFamily) {ε κ α δ σ : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ)
    (hσ : 16 * (48 + 3 * δ) * ((ε ^ κ)⁻¹) ^ 6 * ε ^ α ≤ σ)
    (hbare : ∀ s, HasDerivAt (fun x => (X x).bare s) (bare' s) x₀)
    (hatoms : ∀ Y s, HasDerivAt (fun x => (X x).atomRows Y s) (atoms' Y s) x₀)
    (hrows : ∀ i s, HasDerivAt (fun x => (X x).rows i s) (rows' i s) x₀)
    (pass : ∀ᶠ x in 𝓝 x₀, CPass ε κ α F hi (X x))
    (vrows : ∀ i s, |(X x₀).rows i s| ≤ (2 * ε ^ α) ^ F.degree i)
    (srows : ∀ i s, |rows' i s| ≤ σ ^ F.degree i)
    (conV : ∀ (i : Principal F hi) t, ConBound (X x₀).con (F.flip i.val) t (F.left i.val)
      (F.right i.val) (conDeg F) (2 * ε ^ α))
    (conT : ∀ (i : Principal F hi) t, ConBound (conSlope F bare' atoms') (F.flip i.val) t
      (F.left i.val) (F.right i.val) (conDeg F) σ)
    (dwT : ∀ (i : Principal F hi) t l r, l ≤ F.left i.val → F.right i.val ≤ r →
      |dw (conSlope F bare' atoms') (F.flip i.val) t l r| ≤ δ * 2 ^ F.degree i.val)
    (i : (cnext F hi N).Label) (s : Config L) :
    ∃ R', HasDerivAt (fun x => (cadvance F lo hi pos h (X x)).rows i s) R' x₀ ∧
      |R'| ≤ σ ^ (cnext F hi N).degree i := by
  set u := ε ^ α with hu_def
  set φ := ε ^ κ with hφ_def
  set K := 48 + 3 * δ
  set Q := (φ⁻¹) ^ 3
  have u0 : 0 ≤ u := Real.rpow_nonneg he.le _
  have φ0 : 0 < φ := Real.rpow_pos_of_pos he _
  have φ1 : φ ≤ 1 := Real.rpow_le_one he.le he1 hκ
  have K1 : 1 ≤ K := by simp only [K]; linarith
  have Q1 : 1 ≤ Q := one_le_pow₀ ((one_le_inv₀ φ0).mpr φ1)
  have hσ' : 8 * K * Q ^ 2 * (2 * u) ≤ σ := by
    refine le_of_eq_of_le ?_ hσ
    simp only [Q, K]
    ring
  have KQ : 1 ≤ K * Q ^ 2 := by nlinarith [one_le_pow₀ (n := 2) Q1]
  have σ8 : 8 * (2 * u) ≤ σ := by nlinarith
  have σ0 : 0 ≤ σ := by linarith
  have he' : ∀ c s, HasDerivAt (fun x => (X x).con c s) (conSlope F bare' atoms' c s) x₀ := by
    rintro (_ | Y) s
    · exact hbare s
    · exact hatoms Y s
  have pass0 : CPass ε κ α F hi (X x₀) := pass.self_of_nhds
  -- slopes of the shells
  have shellS : ∀ (q : (shells F hi).Label) (t : Config L), ∃ g',
      HasDerivAt (fun x => shellRows F hi (X x) q t) g' x₀ ∧
        |g'| ≤ (K * Q ^ hi) * σ ^ (shells F hi).degree q := by
    rintro ⟨i, σi⟩ t
    have Λ0 : 0 ≤ (K * Q ^ hi) * σ ^ (shells F hi).degree ⟨i, σi⟩ := by positivity
    by_cases fr : ∃ᶠ x in 𝓝 x₀, (X x).rows i.val t ≠ 0
    · have floor : ∀ l r, l ≤ F.left i.val → F.right i.val ≤ r →
          φ ^ F.degree i.val ≤ |dw (X x₀).con (F.flip i.val) t l r| := by
        intro l r hl hr
        refine floor_of_frequently (nf := fun x => (X x).rows i.val t)
          (Df := fun x => dw (X x).con (F.flip i.val) t l r)
          (dw_hasDerivAt (fun x => (X x).con) _ x₀ he' _ t l r).continuousAt ?_ fr
        refine pass.mono fun x px hx => ?_
        have := (px i t hx).1 l r hl hr
        rwa [rpow_nat he.le] at this
      have amp := shell_bound he.le pass0 ⟨i, σi⟩ t
      obtain ⟨S', hS, bS⟩ := shell_slope (fun x => (X x).con) (conSlope F bare' atoms') x₀ he'
        (fun x => (X x).rows i.val) (rows' i.val t) (F.flip i.val) t (F.left i.val)
        (F.right i.val) (conDeg F) (θ := 2 * u) (σ := σ) (f := φ ^ F.degree i.val)
        (δ := δ * 2 ^ F.degree i.val) (P := σ ^ F.degree i.val)
        (Mn := (2 * u) ^ F.degree i.val)
        (A := u ^ (F.degree i.val + σi.conDeg (conDeg F))) (hrows i.val t) (by linarith)
        (by linarith) (pow_pos φ0 _) (by positivity) floor (dwT i t) (conV i t) (conT i t)
        (srows i.val t) (vrows i.val t) σi amp
      refine ⟨S', hS, ?_⟩
      have cl := shell_closure (S := S') (θ := 2 * u) (σ := σ) (u := u) (φ := φ) (δ := δ)
        (m := F.degree i.val) (D := σi.conDeg (conDeg F)) (q := invCount σi) u0 le_rfl
        (by linarith) φ0 φ1 hδ (invCount_le σi).2 bS
      refine cl.trans ?_
      have mhi : F.degree i.val ≤ hi := i.property.1.le
      have : ((φ⁻¹) ^ 3) ^ F.degree i.val ≤ Q ^ hi := pow_le_pow_right₀ Q1 mhi
      have s0 : 0 ≤ σ ^ (F.degree i.val + σi.conDeg (conDeg F)) := pow_nonneg σ0 _
      have K0 : 0 ≤ K := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this K0) s0
    · have ev : (fun x => shellRows F hi (X x) ⟨i, σi⟩ t) =ᶠ[𝓝 x₀] fun _ => 0 := by
        refine (not_frequently.mp fr).mono fun x hx => ?_
        have z : (X x).rows i.val t = 0 := not_not.mp hx
        simp [shellRows, shell, z]
      exact ⟨0, (hasDerivAt_const x₀ (0:ℝ)).congr_of_eventuallyEq ev, by rwa [abs_zero]⟩
  rcases i with i | ⟨j, c⟩
  · exact ⟨rows' i.val s, hrows i.val s, srows i.val s⟩
  · choose g' hg' bg' using shellS
    have hd : ∀ q, 1 ≤ (shells F hi).degree q := fun q => pos.trans (shells_lower F lo hi h q)
    obtain ⟨R', hR, bR⟩ := layer_slope (shells F hi) F.toFamily
      (fun x => shellRows F hi (X x)) g' (fun x => (X x).rows) rows'
      (fun i => weight (accepted F.toFamily hi i) (j.val+1))
      (fun i => (2 * u) ^ F.degree i) (fun i => σ ^ F.degree i) x₀ (u := u) (σ := σ)
      (Λ := K * Q ^ hi) u0 (by linarith) (by positivity) hd hg'
      (shell_bound he.le pass0) bg' hrows vrows srows (j.val+1) (fun i => weight_le _ _) c s
    refine ⟨R', hR, ?_⟩
    have n1 : 1 ≤ F.degree c.val.1 := pos.trans (h _)
    have hhi : hi ≤ 2 * F.degree c.val.1 := room.trans (Nat.mul_le_mul_left 2 (h _))
    exact key_closure (θ := 2 * u) u0 rfl K1 Q1 hσ' n1 (grade_pos _ _ hd j.val c) hhi bR

/-! ## The run -/

/-- The sample with the longitudinal field at `y` replaced by `x`. Transverse
amplitudes and bonds are untouched. -/
def setField (ω : Disorder) (y : ℤ) (x : ℝ) : Disorder := (Function.update ω.1 y x, ω.2)

/-- Slope of the bare energy in the field at `y`: the spin at `y`, if `y` is
in the box. Bonds and transverse amplitudes do not enter. -/
def bareSlope (o y : ℤ) (s : Config L) : ℝ :=
  ∑ i : Fin L, if o + (i.val : ℤ) = y then spinSign (s i) else 0

theorem bare_hasDerivAt (ω : Disorder) (o y : ℤ) (s : Config L) (x₀ : ℝ) :
    HasDerivAt (fun x => bareEnergy (setField ω y x) o s) (bareSlope o y s) x₀ := by
  have h1 : ∀ i : Fin L, HasDerivAt
      (fun x => field (setField ω y x) (o + (i.val : ℤ)) * spinSign (s i))
      (if o + (i.val : ℤ) = y then spinSign (s i) else 0) x₀ := by
    intro i
    by_cases hy : o + (i.val : ℤ) = y
    · simp only [hy, ↓reduceIte, field, setField, Function.update_self]
      simpa using (hasDerivAt_id x₀).mul_const (spinSign (s i))
    · simp only [hy, ↓reduceIte, field, setField, Function.update_of_ne hy]
      exact hasDerivAt_const _ _
  unfold bareEnergy bareSlope
  exact (HasDerivAt.fun_sum (u := univ) fun i _ => h1 i).add_const
    (∑ k : Fin (L+1), bond ω (o + (k.val : ℤ) - 1) * leftSpin s k * rightSpin s k)

theorem bareSlope_le (o y : ℤ) (s : Config L) : |bareSlope o y s| ≤ 1 := by
  unfold bareSlope
  rw [← sum_filter]
  set T := univ.filter fun i : Fin L => o + (i.val : ℤ) = y
  have one : T.card ≤ 1 := card_le_one.mpr fun a ha b hb => Fin.ext (by
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    omega)
  calc |∑ i ∈ T, spinSign (s i)| ≤ ∑ i ∈ T, |spinSign (s i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ T, (1:ℝ) := sum_le_sum fun i _ => by
        unfold spinSign
        split <;> simp
    _ = T.card := by simp
    _ ≤ 1 := by exact_mod_cast one

/-- In a good state the bare energy does not change the divisor of a label
between windows containing its interval, and the atoms change it by at most
`4θ^d`, `8θ^d`. -/
theorem conBound_good {ω : Disorder} {o : ℤ} {F : CFamily L} {X : CState F N}
    (hG : Good ω o F X) (i : F.Label) (t : Config L) {θ : ℝ}
    (hM : ∀ Y s, |X.atomRows Y s| ≤ θ ^ F.atoms.degree Y) :
    ConBound X.con (F.flip i) t (F.left i) (F.right i) (conDeg F) θ := by
  have key : ∀ l r, l ≤ F.left i → F.right i ≤ r →
      dc X.con (F.flip i) t none l r = dc X.con (F.flip i) t none (F.left i) (F.right i) := by
    intro l r hl hr
    change gap X.bare (F.flip i) (reset l r t) = gap X.bare (F.flip i) (reset _ _ t)
    rw [hG.bare]
    refine ((bare_gap_reads ω o (F.flip i)).mono (hG.buffer i)) _ _ fun j hj => ?_
    exact reset_nested hl hr t j (Or.inl hj)
  rintro (_ | Y) l r hr
  · refine ⟨fun hl => ⟨?_, ?_⟩, fun hl => ?_⟩
    · simp [lch, key l r (by omega) hr, key (l+1) r hl hr, conDeg]
    · simp [rch, key l (r+1) (by omega) (by omega), key l r (by omega) hr,
        key (l+1) (r+1) hl (by omega), key (l+1) r hl hr, conDeg]
    · simp [rch, key l (r+1) hl (by omega), key l r hl hr, conDeg]
  · exact ⟨fun _ => ⟨lch_bound X.con _ t (some Y) (hM Y) l r,
      bridge_bound X.con _ t (some Y) (hM Y) l r⟩,
      fun _ => rch_bound X.con _ t (some Y) (hM Y) l r⟩

/-- **Slope of a window divisor against the bare slope.** The slope of a
divisor is the bare slope (`gap` of `bareSlope`: `±2` if the field site is in
the mask, `0` otherwise, no bond or transverse term) plus the slopes of the
atoms. If the atom slopes read the atom intervals, are bounded by `σ^degree`,
and at most `Kc^d` atoms of degree `d` with *nonzero slope* contain a given
site, with `Kc σ ≤ 1/2`, the atoms contribute at most `4 |mask| Kc σ`. -/
theorem dw_slope_le (F : CFamily L) (bare' : Config L → ℝ) (atoms' : Rows F.atoms)
    (a t : Config L) (l r : ℕ) {σ Kc : ℝ}
    (reads : ∀ Y, IntervalGraded.Reads (seg (F.atomLeft Y) (F.atomRight Y)) (atoms' Y))
    (sat : ∀ Y s, |atoms' Y s| ≤ σ ^ F.atoms.degree Y) (pos : ∀ Y, 1 ≤ F.atoms.degree Y)
    (hσ : 0 ≤ σ) (hK : 0 ≤ Kc) (small : Kc * σ ≤ 1/2)
    (hcount : ∀ (d : ℕ) (x : Fin L), ((univ.filter fun Y => F.atoms.degree Y = d ∧
      (∃ s, atoms' Y s ≠ 0) ∧ F.atomLeft Y ≤ x.val ∧ x.val ≤ F.atomRight Y).card : ℝ) ≤
        Kc ^ d) :
    |dw (conSlope F bare' atoms') a t l r - gap bare' a (reset l r t)| ≤
      4 * (maskSites a).card * (Kc * σ) := by
  rw [dw_eq, Fintype.sum_option]
  have e0 : dc (conSlope F bare' atoms') a t none l r = gap bare' a (reset l r t) := rfl
  rw [e0, add_sub_cancel_left]
  let pred : Fin L → F.atoms.Label → Prop := fun m Y => 1 ≤ F.atoms.degree Y ∧
    (∃ s, atoms' Y s ≠ 0) ∧ F.atomLeft Y ≤ m.val ∧ m.val ≤ F.atomRight Y
  have each : ∀ Y, |dc (conSlope F bare' atoms') a t (some Y) l r| ≤
      ∑ m ∈ maskSites a, if pred m Y then 2 * σ ^ F.atoms.degree Y else 0 := by
    intro Y
    have nn : 0 ≤ ∑ m ∈ maskSites a, if pred m Y then 2 * σ ^ F.atoms.degree Y else 0 :=
      sum_nonneg fun m _ => by positivity
    by_cases hz : ∃ s, atoms' Y s ≠ 0
    · by_cases hm : ∃ m ∈ maskSites a, F.atomLeft Y ≤ m.val ∧ m.val ≤ F.atomRight Y
      · obtain ⟨m, hm, ml, mr⟩ := hm
        have pm : pred m Y := ⟨pos Y, hz, ml, mr⟩
        calc _ ≤ 2 * σ ^ F.atoms.degree Y :=
              dc_bound (conSlope F bare' atoms') a t (some Y) (sat Y) l r
          _ = if pred m Y then 2 * σ ^ F.atoms.degree Y else 0 := by
              simp only [pm, ↓reduceIte]
          _ ≤ _ := single_le_sum
              (f := fun m => if pred m Y then 2 * σ ^ F.atoms.degree Y else 0)
              (fun m _ => by positivity) hm
      · have dis : Disjoint (seg (F.atomLeft Y) (F.atomRight Y) : BoundedMBL.Multiscale.Region L)
            (maskSites a) := by
          rw [disjoint_left]
          intro j hj hjm
          exact hm ⟨j, hjm, mem_seg.mp hj⟩
        have z : dc (conSlope F bare' atoms') a t (some Y) l r = 0 := gap_zero (reads Y) dis _
        rw [z, abs_zero]
        exact nn
    · simp only [ne_eq, not_exists, not_not] at hz
      have z : dc (conSlope F bare' atoms') a t (some Y) l r = 0 := by
        simp [dc, gap, conSlope, hz]
      rw [z, abs_zero]
      exact nn
  have tail : ∀ m : Fin L,
      ∑ Y ∈ univ.filter (pred m), σ ^ F.atoms.degree Y ≤ 2 * (Kc * σ) ^ 1 := by
    intro m
    refine degree_tail F.atoms.degree _ 1 hσ hK small (fun Y hY => (mem_filter.mp hY).2.1)
      fun d => ?_
    refine le_trans ?_ (hcount d m)
    exact_mod_cast card_le_card fun Y hY => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hY
      obtain ⟨_, h3, h4, h5⟩ := (mem_filter.mp h1).2
      exact mem_filter.mpr ⟨mem_univ _, h2, h3, h4, h5⟩
  calc |∑ Y, dc (conSlope F bare' atoms') a t (some Y) l r|
      ≤ ∑ Y, |dc (conSlope F bare' atoms') a t (some Y) l r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ Y, ∑ m ∈ maskSites a, if pred m Y then 2 * σ ^ F.atoms.degree Y else 0 :=
        sum_le_sum fun Y _ => each Y
    _ = ∑ m ∈ maskSites a, ∑ Y, if pred m Y then 2 * σ ^ F.atoms.degree Y else 0 := sum_comm
    _ = ∑ m ∈ maskSites a, 2 * ∑ Y ∈ univ.filter (pred m), σ ^ F.atoms.degree Y := by
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum, sum_filter]
    _ ≤ ∑ _m ∈ maskSites a, 2 * (2 * (Kc * σ) ^ 1) :=
        sum_le_sum fun m _ => by have := tail m; linarith
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, pow_one]
        ring

theorem sigma_eq {ε : ℝ} (he : 0 < ε) (κ α : ℝ) :
    ((ε ^ κ)⁻¹) ^ 6 * ε ^ α = ε ^ (α - 6 * κ) := by
  have h6 : (6:ℝ) * κ = κ * ((6:ℕ):ℝ) := by push_cast; ring
  rw [Real.rpow_sub he, h6, rpow_nat he.le, inv_pow, div_eq_mul_inv, mul_comm]

section Run
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- **Field slopes in the run, uniformly in the rotation.** Vary the field at
one site `y`. Assume the pass event of the first `k` rotations for all values
`x` near `x₀`, `ε ≤ 1`, `κ ≥ 0`, `|γ| ≤ 2ε^α`, `|transverse| ≤ 1`, and (`hdw`)
that at every earlier rotation the window divisors of an accepted principal of
degree `m` have slope at most `δ 2^m`. Then every label row of the snapshot of
rotation `k` has a slope in `x` at `x₀`, at most `(16 (48 + 3δ) ε^(α−6κ))^degree`,
and so does every atom. Nothing depends on `k`, `L`, `N`, `o`, `y`. -/
theorem run_slope {ε κ α δ : ℝ} (y : ℤ) (x₀ : ℝ) (he : 0 < ε) (he1 : ε ≤ 1) (hκ : 0 ≤ κ)
    (hδ : 0 ≤ δ) (hγ : |γ| ≤ 2 * ε ^ α) (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ)
    (pass : ∀ᶠ x in 𝓝 x₀, cpassing γ (setField ω y x) o L N ε κ α k)
    (hdw : ∀ j, j < k → ∀ (i : Principal (cfamily L N j) (cut (j+1))) (t : Config L) (l r : ℕ),
      l ≤ (cfamily L N j).left i.val → (cfamily L N j).right i.val ≤ r → ∀ D',
      HasDerivAt (fun x => dw (csnapshot γ (setField ω y x) o L N j).con
        ((cfamily L N j).flip i.val) t l r) D' x₀ →
      |D'| ≤ δ * 2 ^ (cfamily L N j).degree i.val) :
    (∀ (i : (cfamily L N k).Label) (t : Config L), ∃ R',
      HasDerivAt (fun x => (csnapshot γ (setField ω y x) o L N k).rows i t) R' x₀ ∧
        |R'| ≤ (16 * (48 + 3 * δ) * ε ^ (α - 6 * κ)) ^ (cfamily L N k).degree i) ∧
    (∀ (Y : (cfamily L N k).atoms.Label) (t : Config L), ∃ A',
      HasDerivAt (fun x => (csnapshot γ (setField ω y x) o L N k).atomRows Y t) A' x₀ ∧
        |A'| ≤ (16 * (48 + 3 * δ) * ε ^ (α - 6 * κ)) ^ (cfamily L N k).atoms.degree Y) := by
  set σ := 16 * (48 + 3 * δ) * ε ^ (α - 6 * κ) with hσ_def
  have σ0 : 0 ≤ σ := by
    have := Real.rpow_nonneg he.le (α - 6 * κ)
    positivity
  have hσ : 16 * (48 + 3 * δ) * ((ε ^ κ)⁻¹) ^ 6 * ε ^ α ≤ σ := by
    rw [hσ_def, ← sigma_eq he κ α]
    exact le_of_eq (by ring)
  induction k with
  | zero =>
    refine ⟨fun i t => ⟨0, ?_, ?_⟩, fun Y _ => Empty.elim Y⟩
    · exact hasDerivAt_const x₀ (γ * transverse ω (o + ((i : Fin L).val : ℤ)))
    rw [abs_zero]
    exact pow_nonneg σ0 _
  | succ k ih =>
    obtain ⟨ihr, iha⟩ := ih (pass.mono fun _ hp => hp.1)
      (fun j hj => hdw j (Nat.lt_succ_of_lt hj))
    choose rows' hrows srows using ihr
    choose atoms' hatoms satoms using iha
    have pass0 := pass.self_of_nhds
    have hG := good γ (setField ω y x₀) o L N k
    have atomsV := atoms_bound_two γ (setField ω y x₀) o L N he.le hγ (fun z => hω z) k pass0.1
    have hbare : ∀ s, HasDerivAt (fun x => (csnapshot γ (setField ω y x) o L N k).bare s)
        (bareSlope o y s) x₀ := fun s =>
      (bare_hasDerivAt ω o y s x₀).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        change (csnapshot γ (setField ω y x) o L N k).bare s = _
        rw [(good γ (setField ω y x) o L N k).bare])
    have he' : ∀ c s, HasDerivAt (fun x => (csnapshot γ (setField ω y x) o L N k).con c s)
        (conSlope (cfamily L N k) (bareSlope o y) atoms' c s) x₀ := by
      rintro (_ | Y) s
      · exact hbare s
      · exact hatoms Y s
    have conT : ∀ c s, |conSlope (cfamily L N k) (bareSlope o y) atoms' c s| ≤
        σ ^ conDeg (cfamily L N k) c := by
      rintro (_ | Y) s
      · simpa [conSlope, conDeg] using bareSlope_le o y s
      · exact satoms Y s
    have step := fun i s => advance_slope (N := N) (cut k) (cut (k+1)) (cut_pos k)
      (clower L N k) (cut_double k) (fun x => csnapshot γ (setField ω y x) o L N k) x₀
      (bareSlope o y) atoms' rows' he he1 hκ hδ hσ hbare hatoms hrows
      (pass.mono fun _ hp => hp.2)
      (rows_bound_two γ (setField ω y x₀) o L N he.le hγ (fun z => hω z) k pass0.1) srows
      (fun i t => conBound_good hG i.val t atomsV)
      (fun i t => conBound_of_rows _ _ t _ _ _ conT)
      (fun i t l r hl hr => hdw k (Nat.lt_succ_self k) i t l r hl hr _
        (dw_hasDerivAt (fun x => (csnapshot γ (setField ω y x) o L N k).con) _ x₀ he' _ t l r))
      i s
    refine ⟨fun i t => step i t, ?_⟩
    rintro (Y | i) t
    · exact ⟨atoms' Y t, hatoms Y t, satoms Y t⟩
    · exact ⟨rows' i.val t, hrows i.val t, srows i.val t⟩

end Run

/-! ## Witness: the hypotheses of `run_slope` hold in a small case

One site, one rotation, `γ = 1/2`, field `x` near `1`, transverse amplitude
`1`, bonds `0`, `ε = 1/2`, `κ = α = 0`, `δ = 1`. The row of the flip is `1/2`
(not zero), the divisor is `±2x`, so the tests are not vacuous. -/

/-- Fields `1`, transverse amplitudes `1`, bonds `0`. -/
def wω : Disorder := (fun _ => 1, (fun _ => 1, fun _ => 0))

theorem witness_dw (γ x : ℝ) (N : ℕ) (i : Fin 1) (t : Config 1) (l r : ℕ) :
    |dw (cinitial γ (setField wω 0 x) 0 1 N).con ((cinitialFamily 1).flip i) t l r| =
      2 * |x| := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have en : ∀ s : Config 1, energyOf (cinitial γ (setField wω 0 x) 0 1 N).con s =
      x * spinSign (s 0) := by
    intro s
    have : IsEmpty (cinitialFamily 1).atoms.Label := inferInstanceAs (IsEmpty Empty)
    simp only [energyOf, Fintype.sum_option]
    rw [Fintype.sum_empty, add_zero]
    change bareEnergy (setField wω 0 x) 0 s = _
    simp [bareEnergy, field, bond, setField, wω]
  unfold dw gap
  rw [en, en]
  generalize reset l r t = u
  have flip0 : (u + (cinitialFamily 1).flip (0 : Fin 1)) 0 = u 0 + 1 := by
    simp [cinitialFamily, bareFamily]
  rw [flip0, ← mul_sub, abs_mul, mul_comm]
  congr 1
  generalize u 0 = b
  fin_cases b <;> norm_num [spinSign]

theorem witness_pass (N : ℕ) :
    ∀ᶠ x in 𝓝 (1:ℝ), cpassing (1/2) (setField wω 0 x) 0 1 N (1/2) 0 0 1 := by
  have near : ∀ᶠ x in 𝓝 (1:ℝ), (1/2 : ℝ) < x := lt_mem_nhds (by norm_num)
  refine near.mono fun x hx => ⟨trivial, ?_⟩
  have ax : (1/2 : ℝ) < |x| := hx.trans_le (le_abs_self x)
  rintro ⟨i, hi⟩ t -
  have i0 : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst i0
  refine ⟨fun l r _ _ => ?_, fun σ => ?_⟩
  · have := witness_dw (1/2) x N 0 t l r
    simp only [zero_mul, Real.rpow_zero]
    change 1 ≤ |dw (cinitial (1/2) (setField wω 0 x) 0 1 N).con
      ((cinitialFamily 1).flip (0 : Fin 1)) t l r|
    rw [this]
    linarith
  · simp only [zero_mul, Real.rpow_zero]
    rcases σ with _ | ⟨y, _⟩ | ⟨y, _⟩ | ⟨y, _⟩ | ⟨y, _⟩ | ⟨y, _⟩
    · have dwv := witness_dw (1/2) x N 0 t 0 0
      change |(1/2 : ℝ) * transverse (setField wω 0 x) (0 + ((0 : Fin 1).val : ℤ)) *
        (dw (cinitial (1/2) (setField wω 0 x) 0 1 N).con
          ((cinitialFamily 1).flip (0 : Fin 1)) t 0 0)⁻¹| ≤ 1
      rw [abs_mul, abs_inv, dwv]
      have tv : transverse (setField wω 0 x) (0 + ((0 : Fin 1).val : ℤ)) = 1 := rfl
      rw [tv, mul_one, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      have p : (0:ℝ) < 2 * |x| := by linarith
      rw [← div_eq_mul_inv, div_le_one p]
      linarith
    all_goals exact y.elim0

theorem witness_hdw (N : ℕ) (i : Principal (cfamily 1 N 0) (cut 1)) (t : Config 1) (l r : ℕ)
    (D' : ℝ) (hD : HasDerivAt (fun x => dw (csnapshot (1/2) (setField wω 0 x) 0 1 N 0).con
      ((cfamily 1 N 0).flip i.val) t l r) D' 1) :
    |D'| ≤ 1 * 2 ^ (cfamily 1 N 0).degree i.val := by
  have he' : ∀ (c : Con (cfamily 1 N 0)) s,
      HasDerivAt (fun x => (csnapshot (1/2) (setField wω 0 x) 0 1 N 0).con c s)
        (conSlope (cfamily 1 N 0) (bareSlope 0 0) (fun Y => Empty.elim Y) c s) 1 := by
    rintro (_ | Y) s
    · exact bare_hasDerivAt wω 0 0 s 1
    · exact Empty.elim Y
  have eq := hD.unique (dw_hasDerivAt
    (fun x => (csnapshot (1/2) (setField wω 0 x) 0 1 N 0).con) _ 1 he' _ t l r)
  rw [eq, dw_eq, Fintype.sum_option]
  have : IsEmpty (cfamily 1 N 0).atoms.Label := inferInstanceAs (IsEmpty Empty)
  rw [Fintype.sum_empty, add_zero]
  have := dc_bound (conSlope (cfamily 1 N 0) (bareSlope 0 0) (fun Y => Empty.elim Y))
    ((cfamily 1 N 0).flip i.val) t none (M := 1) (fun s => bareSlope_le 0 0 s) l r
  change _ ≤ 1 * 2 ^ 1
  linarith

/-- **The hypotheses of `run_slope` are satisfiable with nonzero rows**, and
its conclusion in that case. -/
theorem run_slope_witness (N : ℕ) (i : (cfamily 1 N 1).Label) (t : Config 1) :
    ∃ R', HasDerivAt (fun x => (csnapshot (1/2) (setField wω 0 x) 0 1 N 1).rows i t) R' 1 ∧
      |R'| ≤ (16 * (48 + 3 * 1) * (1/2 : ℝ) ^ ((0:ℝ) - 6 * 0)) ^ (cfamily 1 N 1).degree i :=
  (run_slope (1/2) wω 0 1 N (ε := 1/2) (κ := 0) (α := 0) (δ := 1) 0 1 (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num [abs_of_pos]) (fun _ => by
      simp [transverse, wω]) 1 (witness_pass N)
    (fun j hj i t l r _ _ D' hD => by
      have j0 : j = 0 := by omega
      subst j0
      exact witness_hdw N i t l r D' hD)).1 i t

end ImbrieModel.GraphRotation.ConnectorGraded.Slope
