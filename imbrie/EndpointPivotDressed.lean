import imbrie.EndpointPivotMoment

/-! # Endpoint pivots: dressed rows (bare row + small remainder)

Source: `imbrie-log-moment/pointwise_exponential_lioms.tex`, "A usable weighted
triangular criterion" ((62), lines 4714–4722), the "finite Jacobian
implication" paragraph (line 4726) and (63).

A dressed row is `bareRow (I h) (σ h) (off h) ω + rem h ω`. The remainder may
depend on every pivot field of its group, so the Jacobian of a group in its
pivot fields is `A + E` with `A` the bare triangular matrix
(`pivotJacobian`, diagonal `±2`, off-diagonal entries `±2` or `0`) and `E` a
full matrix of remainder slopes. `A⁻¹` is not bounded uniformly in the number
of rows, so `law_column_budget_rectangle` (column sums of `A⁻¹E`) is not
usable. What is proved here instead:

* `volume_window_le_of_weighted_rows`, `law_weighted_rows_rectangle`: a
  differentiable map whose derivative is **row diagonally dominant after
  conjugation by positive weights**, with margin `γ > 0`
  (`γ + ∑_{k≠v} |∂_k F_v| wt_k / wt_v ≤ sign_v ∂_v F_v`), is injective, has
  `|det| ≥ γ^m`, and satisfies the rectangle bound `∏ 2ρ₀ r_v / γ`. The
  weights do not enter the conclusion. This is the manuscript's "finite
  Jacobian implication" for everywhere-differentiable maps.
* `HasSlopes S f κ`: on every fiber of the fields in `S`, `f` is
  differentiable with `|∂f/∂h_w| ≤ κ w`. `WeightedDominance`: the weighted row
  sum of bare off-diagonal entries plus the kernel `κ` is at most `η`.
* `law_dressed_group_rectangle` (target 1): one group of dressed rows with
  distinct pivots, `HasSlopes` and `WeightedDominance` with `η < 2` satisfies
  `P(|g_h| ≤ r_h ∀ h ∈ T) ≤ ∏ (2ρ₀/(2-η)) r_h`.
* `weightedDominance_of_geometric` (target 2, positive): if the pivot is at
  the end `side` of the flip set, `|σ| ≤ 1`, all slopes are at most `ε₁`, and
  slopes in fields at distance `n ≥ 1` beyond the pivot are at most `ε₂ θⁿ`,
  then for every `lam` with `θ < lam < 1` the weights `lam^{∓y}` give
  `WeightedDominance` with `η = ε₁ + (2+ε₁) lam/(1-lam) + ε₂ θ/(lam-θ)`.
  No dependence on the number of rows. `η < 2` forces `lam < 1/2`, hence
  `θ < 1/2`.
* `slow_decay_counterexample` (target 2, negative): for every `ε > 0` and
  every `1/2 < θ ≤ 1` there is a right group of `n + 2` rows (flip sets
  `[0, i]`, pivots `i`, unit signs) and remainders with slopes at most `ε`
  everywhere and at most `ε θ^{dist}` beyond the pivot whose dressed rows are
  linearly dependent identically in `ω`. So the decay rate `1/2` per site is
  sharp for this mechanism: uniformly small, geometrically decaying slopes
  with rate above `1/2` do not suffice.
* `law_dressed_endpoint_pivot_moment` (target 3): the joint moment for dressed
  rows; `dyadic_dressed_moment` is the explicit witness (dyadic family, every
  row dressed by `c · h_{b}` with `b` the site just beyond its right end,
  `|c| ≤ 1/16`).
-/

noncomputable section
open MBL Finset Matrix MeasureTheory
open BoundedMBL.DressedWindowMoment
open scoped ENNReal BigOperators

namespace ImbrieModel.EndpointPivot.Dressed

open Multiscale.JointWindow

section Volume

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem clm_apply_eq_sum (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (d : ι → ℝ) (v : ι) :
    L d v = ∑ k, d k * L (Pi.single k 1) v := by
  have decomp : d = ∑ k, d k • (Pi.single k (1 : ℝ) : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [decomp]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]

/-- **Injectivity from weighted row dominance.** -/
theorem injective_of_weighted_rows (F : (ι → ℝ) → (ι → ℝ))
    (F' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (ι → ℝ))) (hF' : ∀ x, HasFDerivAt F (F' x) x)
    (sign wt : ι → ℝ) (hsign : ∀ v, |sign v| = 1) (hwt : ∀ v, 0 < wt v) {γ : ℝ} (hγ : 0 < γ)
    (hrow : ∀ x v, γ + ∑ k ∈ univ.erase v, |F' x (Pi.single k 1) v| * (wt k / wt v) ≤
      sign v * F' x (Pi.single v 1) v) : Function.Injective F := by
  intro x y hxy
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  set δ : ι → ℝ := x - y
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image univ (fun k => |δ k| / wt k) ⟨j, mem_univ j⟩
  have hδj : 0 < |δ j| := abs_pos.mpr (sub_ne_zero.mpr hj)
  have hδv : 0 < |δ v| := by
    have h1 := hv j (mem_univ j)
    have h2 : 0 < |δ j| / wt j := div_pos hδj (hwt j)
    have h3 : 0 < |δ v| / wt v := h2.trans_le h1
    by_contra hc
    have : |δ v| = 0 := le_antisymm (not_lt.mp hc) (abs_nonneg _)
    rw [this, zero_div] at h3
    exact lt_irrefl _ h3
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ => y + t • δ) δ t := by
    simpa using ((hasDerivAt_id t).smul_const δ).const_add y
  have hφ (t : ℝ) : HasDerivAt (fun t : ℝ => F (y + t • δ) v) (F' (y + t • δ) δ v) t :=
    hasDerivAt_pi.mp ((hF' _).comp_hasDerivAt t (hline t)) v
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => F (y + t • δ) v)
    (fun t => F' (y + t • δ) δ v) zero_lt_one
    (fun t _ => (hφ t).continuousAt.continuousWithinAt) (fun t _ => hφ t)
  have e1 : y + (1 : ℝ) • δ = x := by simp [δ]
  have e0 : y + (0 : ℝ) • δ = y := by simp
  simp only [e1, e0, hxy, sub_self, zero_div] at ht
  set z := y + t • δ
  set M : ι → ℝ := fun k => F' z (Pi.single k 1) v
  have expand : δ v * M v + ∑ k ∈ univ.erase v, δ k * M k = 0 := by
    rw [Finset.add_sum_erase univ (fun k => δ k * M k) (mem_univ v), ← ht]
    exact (clm_apply_eq_sum (F' z) δ v).symm
  have hk (k : ι) : |δ k| ≤ wt k / wt v * |δ v| := by
    have := hv k (mem_univ k)
    rw [div_le_iff₀ (hwt k)] at this
    calc |δ k| ≤ |δ v| / wt v * wt k := this
      _ = wt k / wt v * |δ v| := by ring
  have off : |δ v * M v| ≤ (∑ k ∈ univ.erase v, |M k| * (wt k / wt v)) * |δ v| := by
    have : δ v * M v = -∑ k ∈ univ.erase v, δ k * M k := by linarith
    rw [this, abs_neg, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    calc |δ k| * |M k| ≤ wt k / wt v * |δ v| * |M k| :=
          mul_le_mul_of_nonneg_right (hk k) (abs_nonneg _)
      _ = |M k| * (wt k / wt v) * |δ v| := by ring
  have diag : sign v * M v ≤ |M v| := by
    calc sign v * M v ≤ |sign v * M v| := le_abs_self _
      _ = |M v| := by rw [abs_mul, hsign v, one_mul]
  have row := hrow z v
  rw [abs_mul] at off
  have : |δ v| * (γ + ∑ k ∈ univ.erase v, |M k| * (wt k / wt v)) ≤ |δ v| * |M v| :=
    mul_le_mul_of_nonneg_left (row.trans diag) hδv.le
  nlinarith [mul_pos hδv hγ]

/-- **Lebesgue volume of a window under weighted row dominance.** The weights
`wt` do not enter the bound. -/
theorem volume_window_le_of_weighted_rows (F : (ι → ℝ) → (ι → ℝ))
    (F' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (ι → ℝ))) (hF' : ∀ x, HasFDerivAt F (F' x) x)
    (sign wt : ι → ℝ) (hsign : ∀ v, |sign v| = 1) (hwt : ∀ v, 0 < wt v) {γ : ℝ} (hγ : 0 < γ)
    (hrow : ∀ x v, γ + ∑ k ∈ univ.erase v, |F' x (Pi.single k 1) v| * (wt k / wt v) ≤
      sign v * F' x (Pi.single v 1) v)
    {B : Set (ι → ℝ)} (hB : MeasurableSet B) (c r : ι → ℝ) (hr : ∀ v, 0 ≤ r v) :
    volume {x ∈ B | ∀ v, |F x v - c v| ≤ r v} ≤ ∏ v : ι, ENNReal.ofReal (2 * r v / γ) := by
  have hF_diff : Differentiable ℝ F := fun x => (hF' x).differentiableAt
  have hF_cont : Continuous F := hF_diff.continuous
  have hF_inj : Function.Injective F :=
    injective_of_weighted_rows F F' hF' sign wt hsign hwt hγ hrow
  have hdet_lower (x : ι → ℝ) : γ ^ Fintype.card ι ≤ |(F' x).det| := by
    let M : Matrix ι ι ℝ := LinearMap.toMatrix' (F' x).toLinearMap
    have hM (j k : ι) : M j k = F' x (Pi.single k 1) j := by
      simp [M, LinearMap.toMatrix'_apply]
    let N : Matrix ι ι ℝ := (diagonal fun j => (wt j)⁻¹) * M * diagonal wt
    have hN (j k : ι) : N j k = (wt j)⁻¹ * M j k * wt k := by
      simp [N, diagonal_mul, mul_diagonal, mul_assoc]
    have detN : N.det = M.det := by
      have hp : ∏ j, wt j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (hwt j).ne'
      simp only [N, det_mul, det_diagonal, Finset.prod_inv_distrib]
      field_simp
    have margin (k : ι) : γ + ∑ j ∈ univ.erase k, |Nᵀ j k| ≤ |Nᵀ k k| := by
      have hkk : |Nᵀ k k| = |M k k| := by
        rw [transpose_apply, hN]
        congr 1
        have := (hwt k).ne'
        field_simp
      have hjk (j : ι) : |Nᵀ j k| = |F' x (Pi.single j 1) k| * (wt j / wt k) := by
        rw [transpose_apply, hN, hM, abs_mul, abs_mul, abs_inv, abs_of_pos (hwt k),
          abs_of_pos (hwt j)]
        ring
      rw [hkk, Finset.sum_congr rfl fun j _ => hjk j, hM]
      refine (hrow x k).trans ?_
      calc sign k * F' x (Pi.single k 1) k ≤ |sign k * F' x (Pi.single k 1) k| := le_abs_self _
        _ = |F' x (Pi.single k 1) k| := by rw [abs_mul, hsign k, one_mul]
    have h := BoundedMBL.det_lower_of_column_margin Nᵀ hγ.le margin
    rw [det_transpose, detN, LinearMap.det_toMatrix'] at h
    exact h
  let S : Set (ι → ℝ) := B ∩ ⋂ v : ι, {x : ι → ℝ | |F x v - c v| ≤ r v}
  have hS_eq : {x ∈ B | ∀ v, |F x v - c v| ≤ r v} = S := by
    ext x; simp [S]
  rw [hS_eq]
  have hS_meas : MeasurableSet S := hB.inter (MeasurableSet.iInter fun v =>
    measurableSet_le ((((continuous_apply v).comp hF_cont).sub continuous_const).abs.measurable)
      measurable_const)
  have himg_sub : F '' S ⊆ Set.Icc (c - r) (c + r) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxv (v : ι) : |F x v - c v| ≤ r v := (Set.mem_iInter.mp hx.2) v
    refine ⟨fun v => ?_, fun v => ?_⟩
    · change c v - r v ≤ F x v
      linarith [(abs_le.mp (hxv v)).1]
    · change F x v ≤ c v + r v
      linarith [(abs_le.mp (hxv v)).2]
  have hjac := lintegral_abs_det_fderiv_le_addHaar_image (μ := (volume : Measure (ι → ℝ)))
    hS_meas (fun x _ => (hF' x).hasFDerivWithinAt) hF_inj.injOn
  let gpow : ℝ := γ ^ Fintype.card ι
  have hgpow_pos : 0 < gpow := pow_pos hγ _
  have hconst_le : ENNReal.ofReal gpow * volume S ≤ volume (Set.Icc (c - r) (c + r)) := by
    calc
      ENNReal.ofReal gpow * volume S =
          ∫⁻ _ in S, ENNReal.ofReal gpow ∂volume := (setLIntegral_const S _).symm
      _ ≤ ∫⁻ x in S, ENNReal.ofReal |(F' x).det| ∂volume :=
        setLIntegral_mono' hS_meas fun x _ => ENNReal.ofReal_le_ofReal (hdet_lower x)
      _ ≤ volume (F '' S) := hjac
      _ ≤ volume (Set.Icc (c - r) (c + r)) := measure_mono himg_sub
  have hbox : volume (Set.Icc (c - r) (c + r)) = ∏ v : ι, ENNReal.ofReal (2 * r v) := by
    rw [Real.volume_Icc_pi]
    apply Finset.prod_congr rfl
    intro v _
    congr 1
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hbox] at hconst_le
  have hne0 : ENNReal.ofReal gpow ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hgpow_pos
  have hnetop : ENNReal.ofReal gpow ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv : volume S ≤ (∏ v : ι, ENNReal.ofReal (2 * r v)) / ENNReal.ofReal gpow := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), mul_comm]
    exact hconst_le
  have hprod_eq : ∏ v : ι, ENNReal.ofReal (2 * r v) ≤
      (∏ v : ι, ENNReal.ofReal (2 * r v / γ)) * ENNReal.ofReal gpow := by
    apply le_of_eq
    symm
    have hpow_prod : ENNReal.ofReal gpow = ∏ _v : ι, ENNReal.ofReal γ := by
      dsimp [gpow]
      rw [ENNReal.ofReal_pow hγ.le, Finset.prod_const, Finset.card_univ]
    rw [hpow_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith [hr v]) hγ.le),
      div_mul_cancel₀ _ hγ.ne']
  exact hdiv.trans ((ENNReal.div_le_iff_le_mul (Or.inl hne0) (Or.inl hnetop)).mpr hprod_eq)

end Volume

private theorem pi_unif_le_volume {τ : Type*} [Fintype τ] :
    Measure.pi (fun _ : τ => WeakLink.unif) ≤
      ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card τ • (volume : Measure (τ → ℝ)) := by
  have eq_rest : Measure.pi (fun _ : τ => WeakLink.unif) =
      ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card τ •
        (volume : Measure (τ → ℝ)).restrict (Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1) := by
    apply Measure.pi_eq
    intro s hs
    have hinter : (Set.univ.pi s) ∩ (Set.univ.pi fun _ : τ => Set.Icc (-1 : ℝ) 1) =
        Set.univ.pi fun j => s j ∩ Set.Icc (-1 : ℝ) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ_pi, forall_and]
    rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.pi (Set.to_countable _) fun j _ => hs j),
      hinter, show (volume : Measure (τ → ℝ)) = Measure.pi fun _ => volume from rfl,
      Measure.pi_pi]
    have hprod : (∏ i : τ, WeakLink.unif (s i)) =
        ((2 : ℝ≥0∞)⁻¹) ^ Fintype.card τ * ∏ i : τ, volume (s i ∩ Set.Icc (-1) 1) := by
      have each (i : τ) : WeakLink.unif (s i) = (2 : ℝ≥0∞)⁻¹ * volume (s i ∩ Set.Icc (-1) 1) := by
        simp [WeakLink.unif, Measure.smul_apply, Measure.restrict_apply (hs i), smul_eq_mul]
      simp_rw [each]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    simpa only [smul_eq_mul] using hprod.symm
  rw [eq_rest]
  intro E
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self E) _

/-- **Disorder-law rectangle bound from fiberwise weighted row dominance.** On
every fiber of the fields in `S` the map `F ω` is differentiable and its
derivative is row diagonally dominant with margin `γ` after conjugation by the
positive weights `wt`. -/
theorem law_weighted_rows_rectangle (P : DisorderLaw) (S : Finset ℤ)
    (G : Set Disorder) (mG : MeasurableSet G) (F : Disorder → (S → ℝ) → (S → ℝ))
    (sign wt : S → ℝ) (hsign : ∀ v, |sign v| = 1) (hwt : ∀ v, 0 < wt v) {γ : ℝ} (hγ : 0 < γ)
    (c r : S → ℝ) (hr : ∀ v, 0 ≤ r v)
    (hF : ∀ ω, ∃ F' : (S → ℝ) → ((S → ℝ) →L[ℝ] (S → ℝ)), ∀ x, HasFDerivAt (F ω) (F' x) x ∧
      ∀ v, γ + ∑ k ∈ univ.erase v, |F' x (Pi.single k 1) v| * (wt k / wt v) ≤
        sign v * F' x (Pi.single v 1) v)
    (hwin : ∀ ω x, replacePivots S ω x ∈ G → ∀ v, |F ω x v - c v| ≤ r v) :
    law P G ≤ ∏ v : S, ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (r v / γ)) := by
  apply law_le_of_fibers P S G mG
  intro ω
  obtain ⟨F', hF'⟩ := hF ω
  let B := replacePivots S ω ⁻¹' G
  have hjoin_meas : Measurable (replacePivots S ω) := by
    apply Measurable.prodMk _ measurable_const
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ S
    · simp only [Function.updateFinset, hj, ↓reduceDIte]; fun_prop
    · simp only [Function.updateFinset, hj, ↓reduceDIte]; fun_prop
  have mB : MeasurableSet B := hjoin_meas mG
  have hsub : B ⊆ {x ∈ B | ∀ v, |F ω x v - c v| ≤ r v} := fun x hx => ⟨hx, hwin ω x hx⟩
  have hvol := volume_window_le_of_weighted_rows (F ω) F' (fun x => (hF' x).1) sign wt hsign hwt
    hγ (fun x v => (hF' x).2 v) mB c r hr
  have cmp1 := finite_marginals_le_uniform P (fun j : S => (j.val, 0))
  have cmp2 := pi_unif_le_volume (τ := S)
  calc
    (Measure.pi fun j : S => P.marginal (j.val, 0)) B ≤
        (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card S *
          (Measure.pi fun _ : S => WeakLink.unif) B := by
      simpa [Measure.smul_apply, smul_eq_mul] using cmp1 B
    _ ≤ (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card S *
          (((2 : ℝ≥0∞)⁻¹) ^ Fintype.card S * volume B) := by
      apply mul_le_mul_right
      simpa [Measure.smul_apply, smul_eq_mul] using cmp2 B
    _ ≤ (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card S *
          (((2 : ℝ≥0∞)⁻¹) ^ Fintype.card S *
            ∏ v : S, ENNReal.ofReal (2 * r v / γ)) := by
      gcongr
      exact (measure_mono hsub).trans hvol
    _ = (P.densityBound : ℝ≥0∞) ^ Fintype.card S *
          ∏ v : S, ENNReal.ofReal (2 * r v / γ) := by
      rw [← mul_assoc, mul_pow, mul_assoc (2 ^ Fintype.card S),
        mul_comm ((P.densityBound : ℝ≥0∞) ^ Fintype.card S), ← mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
    _ = ∏ v : S, ((2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (r v / γ)) := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v _
      rw [mul_div_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, ← mul_assoc, mul_comm (P.densityBound : ℝ≥0∞) 2]

/-! ## One group of dressed rows -/

/-- On every fiber of the fields in `S`, `f` is differentiable in those fields
and its partial derivative in the field at `w ∈ S` is at most `κ w` in absolute
value. -/
def HasSlopes (S : Finset ℤ) (f : Disorder → ℝ) (κ : ℤ → ℝ) : Prop :=
  ∀ ω : Disorder, ∃ f' : (S → ℝ) → ((S → ℝ) →L[ℝ] ℝ), ∀ x,
    HasFDerivAt (fun x => f (replacePivots S ω x)) (f' x) x ∧
      ∀ w : S, |f' x (Pi.single w 1)| ≤ κ w

/-- Weighted row sum of one dressed row with flip set `I`, signs `σ`, slope
kernel `κ` and pivot `p`, over the pivot set `S`: the remainder slope at the
pivot plus, for every other pivot `w`, (bare entry `2|σ w|` if `w ∈ I`, plus
`κ w`) times `wt w / wt p`, is at most `η`. -/
def WeightedDominance (S I : Finset ℤ) (σ κ wt : ℤ → ℝ) (p : ℤ) (η : ℝ) : Prop :=
  κ p + ∑ w ∈ S.erase p, ((if w ∈ I then 2 * |σ w| else 0) + κ w) * (wt w / wt p) ≤ η

/-- Rectangle constant per dressed pivot: `2ρ₀/(2-η)`. -/
def dressedK (P : DisorderLaw) (η : ℝ) : ℝ≥0∞ :=
  (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1 / (2 - η))

/-- **Rectangle bound for one group of dressed rows.** Distinct pivots, pivot
in the flip set with unit sign, remainders with slope kernels `κ h` on the
fibers of the pivot fields, and weighted row dominance with `η < 2` for some
positive weights. The constant `2ρ₀/(2-η)` per row does not depend on the
weights or on the number of rows. -/
theorem law_dressed_group_rectangle (P : DisorderLaw) {ι : Type*} (T : Finset ι)
    (I : ι → Finset ℤ) (σ : ι → ℤ → ℝ) (off : ι → Stream × Stream → ℝ)
    (moff : ∀ h, Measurable (off h)) (rem : ι → Disorder → ℝ) (mrem : ∀ h, Measurable (rem h))
    (piv : ι → ℤ) (inj : Set.InjOn piv T)
    (mem : ∀ h ∈ T, piv h ∈ I h) (unit : ∀ h ∈ T, |σ h (piv h)| = 1)
    (κ : ι → ℤ → ℝ) (slopes : ∀ h ∈ T, HasSlopes (T.image piv) (rem h) (κ h))
    (wt : ℤ → ℝ) (wpos : ∀ y, 0 < wt y) {η : ℝ} (hη : η < 2)
    (dom : ∀ h ∈ T, WeightedDominance (T.image piv) (I h) (σ h) (κ h) wt (piv h) η)
    (r : ι → ℝ) (hr : ∀ h ∈ T, 0 ≤ r h) :
    law P {ω | ∀ h ∈ T, |bareRow (I h) (σ h) (off h) ω + rem h ω| ≤ r h} ≤
      ∏ h ∈ T, dressedK P η * ENNReal.ofReal (r h) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨h0, -⟩
  · simp
  have : Nonempty ι := ⟨h0⟩
  set S := T.image piv
  let hv : ℤ → ι := Function.invFunOn piv T
  have hex (v : S) : ∃ h ∈ (T : Set ι), piv h = v := by
    obtain ⟨h, hh, e⟩ := mem_image.mp v.2
    exact ⟨h, hh, e⟩
  have hvT (v : S) : hv v ∈ T := Function.invFunOn_mem (hex v)
  have hvpiv (v : S) : piv (hv v) = v := Function.invFunOn_eq (hex v)
  have hvleft (h) (hh : h ∈ T) : hv (piv h) = h := inj.leftInvOn_invFunOn hh
  let I' : S → Finset ℤ := fun v => I (hv v)
  let σ' : S → ℤ → ℝ := fun v => σ (hv v)
  let off' : S → Stream × Stream → ℝ := fun v => off (hv v)
  let A := pivotJacobian S I' σ'
  let AL : (S → ℝ) →L[ℝ] (S → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have mem' : ∀ v : S, (v : ℤ) ∈ I' v := fun v => by
    have := mem (hv v) (hvT v); rwa [hvpiv v] at this
  have unit' : ∀ v : S, |σ' v v| = 1 := fun v => by
    have := unit (hv v) (hvT v); rwa [hvpiv v] at this
  let c0 : Disorder → S → ℝ := fun ω v => bareRow ((I' v).filter (· ∉ S)) (σ' v) (off' v) ω
  let G : Set Disorder := {ω | ∀ h ∈ T, |bareRow (I h) (σ h) (off h) ω + rem h ω| ≤ r h}
  have mG : MeasurableSet G := by
    have : G = ⋂ h ∈ T, {ω | |bareRow (I h) (σ h) (off h) ω + rem h ω| ≤ r h} := by
      ext; simp [G]
    rw [this]
    exact Finset.measurableSet_biInter T fun h _ =>
      measurableSet_le ((measurable_bareRow _ _ (moff h)).add (mrem h)).abs measurable_const
  let F : Disorder → (S → ℝ) → (S → ℝ) := fun ω x v =>
    bareRow (I' v) (σ' v) (off' v) (replacePivots S ω x) + rem (hv v) (replacePivots S ω x)
  have conv (v : S) (g : ℤ → ℝ) :
      ∑ k ∈ (univ : Finset S).erase v, g k = ∑ w ∈ S.erase v, g w := by
    have h1 := Finset.add_sum_erase (univ : Finset S) (fun k => g k) (mem_univ v)
    have h2 := Finset.add_sum_erase S g v.2
    have h3 : ∑ k : S, g k = ∑ w ∈ S, g w := Finset.sum_coe_sort S g
    linarith
  have key := law_weighted_rows_rectangle P S G mG F (fun v => σ' v v) (fun v => wt v) unit'
    (fun v => wpos v) (γ := 2 - η) (by linarith) 0 (fun v => r (hv v)) (fun v => hr _ (hvT v))
    (fun ω => ?_) (fun ω x hx v => by
      have := hx (hv v) (hvT v)
      simpa [F] using this)
  · refine key.trans (le_of_eq ?_)
    rw [Finset.prod_coe_sort S
      (fun v => (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (r (hv v) / (2 - η))),
      prod_image inj]
    refine prod_congr rfl fun h hh => ?_
    have e : r h / (2 - η) = 1 / (2 - η) * r h := by ring
    have pos : (0 : ℝ) ≤ 1 / (2 - η) := by
      have : (0 : ℝ) < 2 - η := by linarith
      positivity
    rw [hvleft h hh, dressedK, e, ENNReal.ofReal_mul pos]
    ring
  -- the derivative on the fiber of `ω`
  choose rem' hrem' using fun v : S => slopes (hv v) (hvT v) ω
  refine ⟨fun x => AL + ContinuousLinearMap.pi fun v => rem' v x, fun x => ⟨?_, fun v => ?_⟩⟩
  · have Feq : F ω = fun x => (AL x + c0 ω) + fun v : S => rem (hv v) (replacePivots S ω x) := by
      funext x v
      simp only [F]
      rw [bareRow_replacePivots]
      rfl
    rw [Feq]
    exact (AL.hasFDerivAt.add_const _).add (hasFDerivAt_pi.mpr fun v => (hrem' v x).1)
  · have entry (k : S) : (AL + ContinuousLinearMap.pi fun v => rem' v x) (Pi.single k 1) v =
        A v k + rem' v x (Pi.single k 1) := by
      simp [AL, Matrix.toLin'_apply]
    have bare (k : S) : |A v k| = if (k : ℤ) ∈ I (hv v) then 2 * |σ (hv v) k| else 0 := by
      simp only [A, pivotJacobian, I', σ']
      split_ifs
      · rw [abs_mul, abs_two]
      · exact abs_zero
    have sq : σ' v v * σ' v v = 1 := by
      have := abs_mul_abs_self (σ' v v)
      rw [unit' v] at this
      linarith
    have Avv : A v v = 2 * σ' v v := by simp [A, pivotJacobian, mem' v]
    have d := dom (hv v) (hvT v)
    rw [WeightedDominance, hvpiv v] at d
    have e2 := (hrem' v x).2
    have lower : 2 - κ (hv v) v ≤ σ' v v * (A v v + rem' v x (Pi.single v 1)) := by
      have h1 : -(|rem' v x (Pi.single v 1)|) ≤ σ' v v * rem' v x (Pi.single v 1) := by
        have := neg_abs_le (σ' v v * rem' v x (Pi.single v 1))
        rwa [abs_mul, unit' v, one_mul] at this
      have h2 := e2 v
      rw [Avv, mul_add]
      nlinarith
    have upper : ∑ k ∈ (univ : Finset S).erase v,
        |A v k + rem' v x (Pi.single k 1)| * (wt k / wt v) ≤
        ∑ w ∈ S.erase v, ((if w ∈ I (hv v) then 2 * |σ (hv v) w| else 0) + κ (hv v) w) *
          (wt w / wt v) := by
      rw [← conv v (fun w => ((if w ∈ I (hv v) then 2 * |σ (hv v) w| else 0) + κ (hv v) w) *
          (wt w / wt v))]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_
        (div_nonneg (wpos _).le (wpos _).le)
      calc |A v k + rem' v x (Pi.single k 1)| ≤ |A v k| + |rem' v x (Pi.single k 1)| :=
            abs_add_le _ _
        _ ≤ _ := by rw [bare k]; exact add_le_add le_rfl (e2 k)
    simp only [entry]
    linarith

/-! ## Geometric decay beyond the pivot gives weighted dominance -/

/-- Signed distance of `y` beyond the pivot `p`: positive iff `y` lies strictly
outside the flip set on the pivot's side (`side = true`: to the right). -/
def beyond (side : Bool) (p y : ℤ) : ℤ := cond side (y - p) (p - y)

private theorem geom_sum_le {α : Type*} (s : Finset α) (f : α → ℕ) (inj : Set.InjOn f s)
    (pos : ∀ w ∈ s, 1 ≤ f w) {t : ℝ} (t0 : 0 ≤ t) (t1 : t < 1) :
    ∑ w ∈ s, t ^ f w ≤ t / (1 - t) := by
  classical
  rw [← Finset.sum_image (f := fun n => t ^ n) inj]
  have h0 : 0 ∉ s.image f := by
    intro h
    obtain ⟨w, hw, e⟩ := mem_image.mp h
    have := pos w hw
    omega
  have h := (summable_geometric_of_lt_one t0 t1).sum_le_tsum (insert 0 (s.image f))
    (fun n _ => pow_nonneg t0 n)
  rw [tsum_geometric_of_lt_one t0 t1, sum_insert h0, pow_zero] at h
  have e : t / (1 - t) = (1 - t)⁻¹ - 1 := by
    have : (1 - t) ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- **Target 2, positive direction.** Pivot `p` at the end `side` of the flip
set `I`, `|σ| ≤ 1` on `I`, slope kernel `κ ≤ ε₁` everywhere and
`κ y ≤ ε₂ θ^n` at distance `n ≥ 1` beyond the pivot. Then for every `lam` with
`θ < lam < 1` the weights `lam^{-y}` (right) / `lam^{y}` (left) give weighted
dominance with `η = ε₁ + (2 + ε₁) lam/(1-lam) + ε₂ θ/(lam-θ)`, for every pivot
set `S`. -/
theorem weightedDominance_of_geometric (S I : Finset ℤ) (σ κ : ℤ → ℝ) (side : Bool) (p : ℤ)
    (hend : ∀ y ∈ I, AtEnd side p y) (hσ : ∀ y ∈ I, |σ y| ≤ 1)
    {lam θ ε₁ ε₂ η : ℝ} (hθ : 0 < θ) (hθl : θ < lam) (hl : lam < 1) (h1 : 0 ≤ ε₁)
    (h2 : 0 ≤ ε₂) (near : ∀ y, κ y ≤ ε₁)
    (far : ∀ y, 0 < beyond side p y → κ y ≤ ε₂ * θ ^ (beyond side p y).natAbs)
    (hη : ε₁ + (2 + ε₁) * (lam / (1 - lam)) + ε₂ * (θ / (lam - θ)) ≤ η) :
    WeightedDominance S I σ κ (fun y => lam ^ (cond side (-y) y)) p η := by
  classical
  have lpos : 0 < lam := hθ.trans hθl
  set d : ℤ → ℤ := fun w => beyond side p w
  set n : ℤ → ℕ := fun w => (d w).natAbs
  have ratio (w : ℤ) : lam ^ (cond side (-w) w) / lam ^ (cond side (-p) p) = lam ^ (-(d w)) := by
    rw [← zpow_sub₀ lpos.ne']
    congr 1
    cases side <;> simp only [d, beyond, cond] <;> ring
  have rneg (w : ℤ) (hw : d w < 0) : lam ^ (-(d w)) = lam ^ n w := by
    have : -(d w) = ((n w : ℕ) : ℤ) := by simp only [n]; omega
    rw [this, zpow_natCast]
  have rpos (w : ℤ) (hw : 0 < d w) : lam ^ (-(d w)) = (lam⁻¹) ^ n w := by
    have : d w = ((n w : ℕ) : ℤ) := by simp only [n]; omega
    rw [_root_.zpow_neg, this, zpow_natCast, inv_pow]
  have tq : θ / lam < 1 := (div_lt_one lpos).mpr hθl
  have tq0 : 0 ≤ θ / lam := (div_pos hθ lpos).le
  have term (w : ℤ) (hw : w ∈ S.erase p) :
      ((if w ∈ I then 2 * |σ w| else 0) + κ w) * (lam ^ (cond side (-w) w) / lam ^ (cond side (-p) p)) ≤
        (2 + ε₁) * (if d w < 0 then lam ^ n w else 0) +
          ε₂ * (if 0 < d w then (θ / lam) ^ n w else 0) := by
    have hne : d w ≠ 0 := by
      have := (mem_erase.mp hw).1
      cases side <;> simp only [d, beyond, cond] <;> omega
    rw [ratio w]
    rcases lt_or_gt_of_ne hne with neg | pos
    · have bare : (if w ∈ I then 2 * |σ w| else 0) ≤ 2 := by
        split_ifs with hI
        · linarith [hσ w hI]
        · norm_num
      rw [rneg w neg]
      simp only [neg, ↓reduceIte, not_lt.mpr neg.le, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (add_le_add bare (near w)) (pow_nonneg lpos.le _)
    · have hI : w ∉ I := by
        intro hI
        have := hend w hI
        cases side <;> simp only [AtEnd, d, beyond, cond] at this pos <;> omega
      rw [rpos w pos]
      simp only [hI, ↓reduceIte, pos, not_lt.mpr pos.le, mul_zero, zero_add]
      calc κ w * lam⁻¹ ^ n w ≤ ε₂ * θ ^ n w * lam⁻¹ ^ n w :=
            mul_le_mul_of_nonneg_right (far w pos) (pow_nonneg (inv_nonneg.mpr lpos.le) _)
        _ = ε₂ * (θ / lam) ^ n w := by rw [div_eq_mul_inv, mul_pow]; ring
  have injn (s : Finset ℤ) (same : ∀ w ∈ s, ∀ w' ∈ s, (d w < 0 ↔ d w' < 0)) :
      Set.InjOn n s := by
    intro w hw w' hw' e
    have hs := same w (mem_coe.mp hw) w' (mem_coe.mp hw')
    simp only [n] at e
    cases side <;> simp only [d, beyond, cond] at hs e <;> omega
  have sumNear : ∑ w ∈ S.erase p, (if d w < 0 then lam ^ n w else 0) ≤ lam / (1 - lam) := by
    rw [← Finset.sum_filter]
    refine geom_sum_le _ n (injn _ fun w hw w' hw' => ?_) (fun w hw => ?_) lpos.le hl
    · exact iff_of_true (mem_filter.mp hw).2 (mem_filter.mp hw').2
    · have := (mem_filter.mp hw).2
      simp only [n]
      omega
  have sumFar : ∑ w ∈ S.erase p, (if 0 < d w then (θ / lam) ^ n w else 0) ≤ θ / (lam - θ) := by
    rw [← Finset.sum_filter]
    have e : θ / (lam - θ) = (θ / lam) / (1 - θ / lam) := by
      have : lam - θ ≠ 0 := by linarith
      field_simp
    rw [e]
    refine geom_sum_le _ n (injn _ fun w hw w' hw' => ?_) (fun w hw => ?_) tq0 tq
    · exact iff_of_false (not_lt.mpr (mem_filter.mp hw).2.le)
        (not_lt.mpr (mem_filter.mp hw').2.le)
    · have := (mem_filter.mp hw).2
      simp only [n]
      omega
  unfold WeightedDominance
  calc κ p + ∑ w ∈ S.erase p, ((if w ∈ I then 2 * |σ w| else 0) + κ w) *
        (lam ^ (cond side (-w) w) / lam ^ (cond side (-p) p))
      ≤ ε₁ + ∑ w ∈ S.erase p, ((2 + ε₁) * (if d w < 0 then lam ^ n w else 0) +
          ε₂ * (if 0 < d w then (θ / lam) ^ n w else 0)) :=
        add_le_add (near p) (Finset.sum_le_sum term)
    _ = ε₁ + ((2 + ε₁) * ∑ w ∈ S.erase p, (if d w < 0 then lam ^ n w else 0) +
          ε₂ * ∑ w ∈ S.erase p, (if 0 < d w then (θ / lam) ^ n w else 0)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ε₁ + ((2 + ε₁) * (lam / (1 - lam)) + ε₂ * (θ / (lam - θ))) := by
        gcongr
    _ ≤ η := by linarith

/-- **Rectangle bound for one group with geometrically decaying slopes.** -/
theorem law_dressed_group_rectangle_geometric (P : DisorderLaw) {ι : Type*} (T : Finset ι)
    (I : ι → Finset ℤ) (σ : ι → ℤ → ℝ) (off : ι → Stream × Stream → ℝ)
    (moff : ∀ h, Measurable (off h)) (rem : ι → Disorder → ℝ) (mrem : ∀ h, Measurable (rem h))
    (piv : ι → ℤ) (inj : Set.InjOn piv T)
    (mem : ∀ h ∈ T, piv h ∈ I h) (unit : ∀ h ∈ T, |σ h (piv h)| = 1) (side : Bool)
    (hend : ∀ h ∈ T, ∀ y ∈ I h, AtEnd side (piv h) y) (hσ : ∀ h ∈ T, ∀ y ∈ I h, |σ h y| ≤ 1)
    (κ : ι → ℤ → ℝ) (slopes : ∀ h ∈ T, HasSlopes (T.image piv) (rem h) (κ h))
    {lam θ ε₁ ε₂ η : ℝ} (hθ : 0 < θ) (hθl : θ < lam) (hl : lam < 1) (h1 : 0 ≤ ε₁)
    (h2 : 0 ≤ ε₂) (near : ∀ h ∈ T, ∀ y, κ h y ≤ ε₁)
    (far : ∀ h ∈ T, ∀ y, 0 < beyond side (piv h) y →
      κ h y ≤ ε₂ * θ ^ (beyond side (piv h) y).natAbs)
    (hη : ε₁ + (2 + ε₁) * (lam / (1 - lam)) + ε₂ * (θ / (lam - θ)) ≤ η) (hη2 : η < 2)
    (r : ι → ℝ) (hr : ∀ h ∈ T, 0 ≤ r h) :
    law P {ω | ∀ h ∈ T, |bareRow (I h) (σ h) (off h) ω + rem h ω| ≤ r h} ≤
      ∏ h ∈ T, dressedK P η * ENNReal.ofReal (r h) :=
  law_dressed_group_rectangle P T I σ off moff rem mrem piv inj mem unit κ slopes
    (fun y => lam ^ (cond side (-y) y)) (fun _ => zpow_pos (hθ.trans hθl) _) hη2
    (fun h hh => weightedDominance_of_geometric _ (I h) (σ h) (κ h) side (piv h) (hend h hh)
      (hσ h hh) hθ hθl hl h1 h2 (near h hh) (far h hh) hη) r hr

/-! ## Dressed joint moment -/

/-- **Endpoint-pivot joint moment for dressed rows.** As
`law_endpoint_pivot_moment`, with each row dressed by a remainder `rem h` whose
slopes in every field are at most `ε₁` and, at distance `n ≥ 1` outside the
hull `[a h, b h)`, at most `ε₂ θⁿ`; `θ < lam < 1` and
`η = ε₁ + (2+ε₁) lam/(1-lam) + ε₂ θ/(lam-θ) < 2`. The cost per row is
`(1 + cost (2ρ₀/(2-η)) p)^{1/(2D)}`. -/
theorem law_dressed_endpoint_pivot_moment (P : DisorderLaw) {ι : Type*} [Fintype ι]
    (I : ι → Finset ℤ) (a b : ι → ℤ) (hull : ∀ h, I h ⊆ Ico (a h) (b h))
    (leftMem : ∀ h, a h ∈ I h) (rightMem : ∀ h, b h - 1 ∈ I h)
    (σ : ι → ℤ → ℝ) (unitL : ∀ h, |σ h (a h)| = 1) (unitR : ∀ h, |σ h (b h - 1)| = 1)
    (hσ : ∀ h, ∀ y ∈ I h, |σ h y| ≤ 1)
    (off : ι → Stream × Stream → ℝ) (moff : ∀ h, Measurable (off h))
    (rem : ι → Disorder → ℝ) (mrem : ∀ h, Measurable (rem h))
    (κ : ι → ℤ → ℝ) (slopes : ∀ h (S : Finset ℤ), HasSlopes S (rem h) (κ h))
    {lam θ ε₁ ε₂ η : ℝ} (hθ : 0 < θ) (hθl : θ < lam) (hl : lam < 1) (h1 : 0 ≤ ε₁)
    (h2 : 0 ≤ ε₂) (near : ∀ h y, κ h y ≤ ε₁)
    (farL : ∀ h y, y < a h → κ h y ≤ ε₂ * θ ^ (a h - y).natAbs)
    (farR : ∀ h y, b h ≤ y → κ h y ≤ ε₂ * θ ^ (y - (b h - 1)).natAbs)
    (hη : ε₁ + (2 + ε₁) * (lam / (1 - lam)) + ε₂ * (θ / (lam - θ)) ≤ η) (hη2 : η < 2)
    (Pply D : ℕ) (ply : BinPly a b Pply) (hD : 4 * Pply ≤ D) (hD0 : 0 < D)
    (b₀ : ℕ) (m : ι → ℕ) (hm : ∀ h, m h ≤ b₀) {s p : ℝ} (hs : 0 ≤ s) (hp0 : 0 < p)
    (hp1 : p < 1) (hsG : (2 * D : ℝ) * s * b₀ ≤ p) (F : Set Disorder) :
    ∫⁻ ω in F, ∏ h, ENNReal.ofReal
        ((|bareRow (I h) (σ h) (off h) ω + rem h ω|⁻¹) ^ (s * m h)) ∂law P ≤
      ((1 + cost (dressedK P η) p) ^ ((2 * D : ℝ)⁻¹)) ^ Fintype.card ι := by
  classical
  have pos (h : ι) : a h < b h := by
    have := mem_Ico.mp (hull h (leftMem h))
    omega
  obtain ⟨side, slot, sep⟩ := exists_endpoint_assignment a b pos Pply D ply hD
  let g (h : ι) : Disorder → ℝ := fun ω => bareRow (I h) (σ h) (off h) ω + rem h ω
  have mg (h : ι) : Measurable (g h) := (measurable_bareRow _ _ (moff h)).add (mrem h)
  let grp (h : ι) : Bool × Fin D := (side h, slot h)
  have cardκ : Fintype.card (Bool × Fin D) = 2 * D := by simp
  have cardR : ((Fintype.card (Bool × Fin D) : ℕ) : ℝ) = 2 * D := by rw [cardκ]; push_cast; ring
  let X (h : ι) (ω : Disorder) := ENNReal.ofReal ((|g h ω|⁻¹) ^ (s * m h))
  have mX (h : ι) : Measurable (X h) :=
    ENNReal.measurable_ofReal.comp ((mg h).abs.inv.pow_const _)
  have main := holder_groups (law P) F X mX grp (by rw [cardκ]; omega) (1 + cost (dressedK P η) p)
    (fun j => ?_)
  · rw [cardR] at main
    exact main
  obtain ⟨js, jsl⟩ := j
  set Tj : Finset ι := univ.filter (grp · = (js, jsl))
  let q (h : ι) : ℝ := (2 * D : ℝ) * (s * m h)
  have pow_eq (h : ι) (ω : Disorder) :
      X h ω ^ ((Fintype.card (Bool × Fin D) : ℕ) : ℝ) = ENNReal.ofReal ((|g h ω|⁻¹) ^ q h) := by
    rw [cardR, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul
      (inv_nonneg.mpr (abs_nonneg _))]
    congr 2
    ring
  simp_rw [pow_eq]
  have sideT (h : ι) (hh : h ∈ Tj) : side h = js ∧ slot h = jsl := by
    have := (mem_filter.mp hh).2
    simp only [grp] at this
    exact Prod.mk.inj this
  let piv (h : ι) : ℤ := cond js (b h - 1) (a h)
  have bill : RectangleBound (law P) g F 1 (dressedK P η) Tj := by
    intro T' hT' r
    by_cases hr : ∀ h ∈ T', 0 ≤ r h
    · rw [one_mul]
      refine (measure_mono Set.inter_subset_right).trans ?_
      refine law_dressed_group_rectangle_geometric P T' I σ off moff rem mrem piv ?_ ?_ ?_ js ?_
        (fun h _ => hσ h) κ (fun h _ => slopes h _) hθ hθl hl h1 h2 (fun h _ => near h) ?_
        hη hη2 r hr
      · intro h hh h' hh' e
        obtain ⟨s1, s2⟩ := sideT h (hT' hh)
        obtain ⟨s1', s2'⟩ := sideT h' (hT' hh')
        refine sep h h' (s1.trans s1'.symm) (s2.trans s2'.symm) ?_
        rw [s1, s1']
        cases js <;> simp only [piv, endOf, cond] at e ⊢ <;> omega
      · intro h _
        cases js
        · exact leftMem h
        · exact rightMem h
      · intro h _
        cases js
        · exact unitL h
        · exact unitR h
      · intro h _ y hy
        have := mem_Ico.mp (hull h hy)
        cases js
        · exact this.1
        · show y ≤ b h - 1; omega
      · intro h _ y hy
        cases js
        · exact farL h y (by have : 0 < a h - y := hy; omega)
        · exact farR h y (by have : 0 < y - (b h - 1) := hy; omega)
    · obtain ⟨h, hh, hneg⟩ : ∃ h ∈ T', r h < 0 := by
        by_contra hc
        exact hr fun h hh => le_of_not_gt fun hlt => hc ⟨h, hh, hlt⟩
      have empty : F ∩ {ω | ∀ i ∈ T', |g i ω| ≤ r i} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro _ hall
        have := hall h hh
        linarith [abs_nonneg (g h ω)]
      rw [empty, measure_empty]
      exact bot_le
  refine moment_exponents_of_rectangle (law P) g mg Tj F (dressedK P η) bill hp0 hp1 q
    (fun h _ => by positivity) (fun h _ => ?_)
  have : (s * m h) ≤ s * b₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast hm h) hs
  calc q h = (2 * D : ℝ) * (s * m h) := rfl
    _ ≤ (2 * D : ℝ) * (s * b₀) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = (2 * D : ℝ) * s * b₀ := by ring
    _ ≤ p := hsG

/-! ## Witness: a remainder that reads a field beyond the hull -/

/-- A linear remainder `c · h_{y₀}` has slope `|c|` in the field at `y₀` and
zero in all other fields, on every pivot set. -/
theorem hasSlopes_field (S : Finset ℤ) (c : ℝ) (y0 : ℤ) :
    HasSlopes S (fun ω => c * field ω y0) (fun y => if y = y0 then |c| else 0) := by
  intro ω
  by_cases hb : y0 ∈ S
  · let L : (S → ℝ) →L[ℝ] ℝ :=
      c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) ⟨y0, hb⟩
    refine ⟨fun _ => L, fun x => ⟨?_, fun w => ?_⟩⟩
    · have e : (fun x : S → ℝ => c * field (replacePivots S ω x) y0) = fun x => L x := by
        funext x
        simp [L, field, replacePivots, Function.updateFinset, hb]
      rw [e]
      exact L.hasFDerivAt
    · by_cases hw : w = ⟨y0, hb⟩
      · subst hw
        simp [L]
      · have h1 : (w : ℤ) ≠ y0 := fun h => hw (Subtype.ext h)
        have h2 : (⟨y0, hb⟩ : S) ≠ w := fun h => hw h.symm
        simp [L, h1, h2]
  · refine ⟨fun _ => 0, fun x => ⟨?_, fun w => ?_⟩⟩
    · have e : (fun x : S → ℝ => c * field (replacePivots S ω x) y0) =
          fun _ => c * field ω y0 := by
        funext x
        simp [field, replacePivots, Function.updateFinset, hb]
      rw [e]
      exact hasFDerivAt_const _ _
    · simp only [_root_.zero_apply, abs_zero]
      split_ifs
      · exact abs_nonneg c
      · exact le_rfl

/-- **Non-vacuity.** The full dyadic family of depth `K` (parents are sums of
their children), every row dressed by `c h · h_{b}` where `b = dyB K h` is the
site just beyond the row's right end and `|c h| ≤ 1/16`. The remainder of a row
depends on fields that are pivots of other rows of its group, on the far side
of its own pivot, so the group Jacobians are not triangular. Parameters
`lam = 1/4`, `θ = 1/16`, `ε₁ = 1/16`, `ε₂ = 1`, `η = 3/2`. -/
theorem dyadic_dressed_moment (P : DisorderLaw) (K : ℕ)
    (σ : Fin (K + 1) × Fin (2 ^ K) → ℤ → ℝ) (unit : ∀ h y, |σ h y| = 1)
    (off : Fin (K + 1) × Fin (2 ^ K) → Stream × Stream → ℝ) (moff : ∀ h, Measurable (off h))
    (c : Fin (K + 1) × Fin (2 ^ K) → ℝ) (hc : ∀ h, |c h| ≤ 1 / 16)
    (b₀ : ℕ) (m : Fin (K + 1) × Fin (2 ^ K) → ℕ) (hm : ∀ h, m h ≤ b₀) {s p : ℝ} (hs : 0 ≤ s)
    (hp0 : 0 < p) (hp1 : p < 1) (hsG : 8 * s * b₀ ≤ p) (F : Set Disorder) :
    ∫⁻ ω in F, ∏ h, ENNReal.ofReal
        ((|bareRow (Ico (dyA K h) (dyB K h)) (σ h) (off h) ω + c h * field ω (dyB K h)|⁻¹) ^
          (s * m h)) ∂law P ≤
      ((1 + cost (dressedK P (3 / 2)) p) ^ ((2 * (4 : ℕ) : ℝ)⁻¹)) ^ ((K + 1) * 2 ^ K) := by
  have hab := dyA_lt_dyB K
  have mrem (h : Fin (K + 1) × Fin (2 ^ K)) : Measurable fun ω : Disorder => c h * field ω (dyB K h) := by
    unfold field
    exact measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)
  have main := law_dressed_endpoint_pivot_moment P (fun h => Ico (dyA K h) (dyB K h)) (dyA K)
    (dyB K) (fun _ => subset_rfl) (fun h => mem_Ico.mpr ⟨le_rfl, hab h⟩)
    (fun h => mem_Ico.mpr ⟨by have := hab h; omega, by omega⟩) σ (fun h => unit h _)
    (fun h => unit h _) (fun h y _ => (unit h y).le) off moff
    (fun h ω => c h * field ω (dyB K h)) mrem
    (fun h y => if y = dyB K h then |c h| else 0) (fun h S => hasSlopes_field S (c h) (dyB K h))
    (lam := 1 / 4) (θ := 1 / 16) (ε₁ := 1 / 16) (ε₂ := 1) (η := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun h y => by
      split_ifs
      · exact hc h
      · norm_num)
    (fun h y hy => by
      have : y ≠ dyB K h := by have := hab h; omega
      simp only [this, ↓reduceIte]
      positivity)
    (fun h y hy => by
      split_ifs with e
      · subst e
        have : (dyB K h - (dyB K h - 1)).natAbs = 1 := by omega
        rw [this]
        linarith [hc h]
      · positivity)
    (by norm_num) (by norm_num) 1 4 (dyadic_binPly K) le_rfl (by norm_num) b₀ m hm hs hp0 hp1
    (by push_cast; linarith) F
  simpa using main

/-! ## Sharpness: decay rate above `1/2` per site does not suffice -/

section Counterexample

/-- Flip set of row `i`: the sites `0, …, i`. -/
def cexI (i : ℕ) : Finset ℤ := (Finset.range (i + 1)).map Nat.castEmbedding

/-- Signs of row `i`: `+1` at the pivot `i`, `-1` elsewhere. -/
def cexσ (i : ℕ) (y : ℤ) : ℝ := if y = (i : ℤ) then 1 else -1

/-- Only row `0` is dressed: by `-2 · 2^{-n} · h_{n+1}`. -/
def cexRem (n i : ℕ) (ω : Disorder) : ℝ :=
  if i = 0 then -(2 * (1 / 2 : ℝ) ^ n) * field ω ((n + 1 : ℕ) : ℤ) else 0

/-- Slope kernel of `cexRem`. -/
def cexκ (n i : ℕ) (y : ℤ) : ℝ :=
  if i = 0 ∧ y = ((n + 1 : ℕ) : ℤ) then 2 * (1 / 2 : ℝ) ^ n else 0

/-- Dressed row `i` of the counterexample. -/
def cexRow (n i : ℕ) (ω : Disorder) : ℝ := bareRow (cexI i) (cexσ i) 0 ω + cexRem n i ω

theorem cex_bareRow (i : ℕ) (ω : Disorder) :
    bareRow (cexI i) (cexσ i) 0 ω = 2 * (field ω i - ∑ y ∈ range i, field ω y) := by
  have inner : ∑ y ∈ range i, cexσ i (y : ℤ) * field ω y = -∑ y ∈ range i, field ω y := by
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun y hy => ?_
    have : ((y : ℕ) : ℤ) ≠ i := by have := mem_range.mp hy; omega
    simp [cexσ, this]
  simp only [bareRow, cexI, sum_map, Nat.castEmbedding_apply, sum_range_succ, inner]
  simp [cexσ]
  ring

private theorem cex_partial (h : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), (2 : ℝ) ^ (n - i) * (h i - ∑ y ∈ range i, h y) =
      ∑ y ∈ range (n + 1), h y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : ∑ i ∈ range (n + 1), (2 : ℝ) ^ (n + 1 - i) * (h i - ∑ y ∈ range i, h y) =
        2 * ∑ i ∈ range (n + 1), (2 : ℝ) ^ (n - i) * (h i - ∑ y ∈ range i, h y) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have : n + 1 - i = (n - i) + 1 := by have := mem_range.mp hi; omega
      rw [this, pow_succ]
      ring
    rw [sum_range_succ, step, ih, Nat.sub_self, pow_zero, one_mul,
      sum_range_succ (fun y => h y) (n + 1)]
    ring

/-- **The dressed rows are linearly dependent**, identically in `ω`. -/
theorem cex_dependent (n : ℕ) (ω : Disorder) :
    ∑ i ∈ range (n + 1), (2 : ℝ) ^ (n - i) * cexRow n i ω + cexRow n (n + 1) ω = 0 := by
  have remsum : ∑ i ∈ range (n + 1), (2 : ℝ) ^ (n - i) * cexRem n i ω =
      -2 * field ω ((n + 1 : ℕ) : ℤ) := by
    rw [sum_eq_single 0 (fun i _ hi => by simp [cexRem, hi])
      (fun h => absurd (mem_range.mpr (Nat.succ_pos n)) h)]
    simp only [cexRem, ↓reduceIte, Nat.sub_zero]
    have : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-2 * field ω ((n + 1 : ℕ) : ℤ)) * this
  have last : cexRem n (n + 1) ω = 0 := by simp [cexRem]
  have part := cex_partial (fun y => field ω y) n
  have e : ∑ i ∈ range (n + 1), (2 : ℝ) ^ (n - i) *
      (2 * (field ω i - ∑ y ∈ range i, field ω y)) = 2 * ∑ y ∈ range (n + 1), field ω y := by
    rw [← part, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [cexRow, mul_add, sum_add_distrib, remsum, last, cex_bareRow, e]
  ring

theorem cex_hasSlopes (n i : ℕ) (S : Finset ℤ) : HasSlopes S (cexRem n i) (cexκ n i) := by
  by_cases hi : i = 0
  · subst hi
    have key := hasSlopes_field S (-(2 * (1 / 2 : ℝ) ^ n)) ((n + 1 : ℕ) : ℤ)
    have e1 : cexRem n 0 = fun ω => -(2 * (1 / 2 : ℝ) ^ n) * field ω ((n + 1 : ℕ) : ℤ) := by
      funext ω
      simp only [cexRem, ↓reduceIte]
    have e2 : cexκ n 0 = fun y => if y = ((n + 1 : ℕ) : ℤ) then |(-(2 * (1 / 2 : ℝ) ^ n))| else 0 := by
      funext y
      have : |(-(2 * (1 / 2 : ℝ) ^ n))| = 2 * (1 / 2 : ℝ) ^ n := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
      simp only [cexκ, this, true_and]
    rw [e1, e2]
    exact key
  · intro ω
    refine ⟨fun _ => 0, fun x => ⟨?_, fun w => ?_⟩⟩
    · simp only [cexRem, hi, ↓reduceIte]
      exact hasFDerivAt_const _ _
    · simp [cexκ, hi]

private theorem exists_slow {ε θ : ℝ} (hε : 0 < ε) (hθ : 1 / 2 < θ) :
    ∃ n : ℕ, 2 * (1 / 2 : ℝ) ^ n ≤ ε * θ ^ (n + 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 / ε) (by linarith : (1 : ℝ) < 2 * θ)
  refine ⟨n, ?_⟩
  have h2 : (2 * θ) ^ n ≤ (2 * θ) ^ (n + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ n)
  have h3 : 4 < ε * (2 * θ) ^ (n + 1) := by
    have := hn.trans_le h2
    rwa [div_lt_iff₀ hε, mul_comm] at this
  have h4 : (2 * θ) ^ (n + 1) = 2 ^ (n + 1) * θ ^ (n + 1) := mul_pow _ _ _
  have h5 : (1 / 2 : ℝ) ^ n * 2 ^ (n + 1) = 2 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have pos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  calc 2 * (1 / 2 : ℝ) ^ n * 2 ^ (n + 1) = 4 := by rw [mul_assoc, h5]; norm_num
    _ ≤ ε * (2 * θ) ^ (n + 1) := h3.le
    _ = ε * θ ^ (n + 1) * 2 ^ (n + 1) := by rw [h4]; ring

/-- **Target 2, negative direction.** For every `ε > 0` and every decay rate
`1/2 < θ ≤ 1` there is `n` and a right group of `n + 2` rows (row `i` has flip
set `{0,…,i}`, pivot `i` at its right end, signs of modulus one) with
remainders whose slopes are at most `ε` in every field and at most
`ε θ^{dist}` in fields at distance `dist ≥ 1` beyond the pivot, such that the
dressed rows satisfy a nontrivial linear relation identically in `ω`
(coefficient `1` on the last row). All hypotheses of
`law_dressed_group_rectangle_geometric` other than `θ < lam < 1`, `η < 2` hold
with `ε₁ = ε₂ = ε`. -/
theorem slow_decay_counterexample {ε θ : ℝ} (hε : 0 < ε) (hθ : 1 / 2 < θ) (hθ1 : θ ≤ 1) :
    ∃ n : ℕ,
      (∀ i : ℕ, (i : ℤ) ∈ cexI i ∧ (∀ y ∈ cexI i, AtEnd true i y) ∧ ∀ y, |cexσ i y| = 1) ∧
      (∀ (i : ℕ) (S : Finset ℤ), HasSlopes S (cexRem n i) (cexκ n i)) ∧
      (∀ (i : ℕ) (y : ℤ), cexκ n i y ≤ ε) ∧
      (∀ (i : ℕ) (y : ℤ), 0 < beyond true i y →
        cexκ n i y ≤ ε * θ ^ (beyond true i y).natAbs) ∧
      ∀ ω, ∑ i ∈ range (n + 1), (2 : ℝ) ^ (n - i) * cexRow n i ω + cexRow n (n + 1) ω = 0 := by
  obtain ⟨n, hn⟩ := exists_slow hε hθ
  have θ0 : 0 ≤ θ := by linarith
  refine ⟨n, fun i => ⟨?_, fun y hy => ?_, fun y => ?_⟩, cex_hasSlopes n, fun i y => ?_,
    fun i y _ => ?_, cex_dependent n⟩
  · exact mem_map.mpr ⟨i, mem_range.mpr (Nat.lt_succ_self i), rfl⟩
  · obtain ⟨k, hk, rfl⟩ := mem_map.mp hy
    have := mem_range.mp hk
    show ((k : ℕ) : ℤ) ≤ i
    omega
  · unfold cexσ
    split_ifs <;> simp
  · unfold cexκ
    split_ifs
    · exact hn.trans (mul_le_of_le_one_right hε.le (pow_le_one₀ θ0 hθ1))
    · exact hε.le
  · unfold cexκ
    split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc
      have : (beyond true ((0 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by
        simp only [beyond, cond]
        omega
      rw [this]
      exact hn
    · exact mul_nonneg hε.le (pow_nonneg θ0 _)

end Counterexample

end ImbrieModel.EndpointPivot.Dressed
