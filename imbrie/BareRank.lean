import imbrie.Model
import imbrie.ext.bounded_mbl.GapRankFraction

/-! # Rank-fraction moments on finitely many Imbrie fields

Condition on the non-field parameters so that the affine intercepts are fixed.
Integrating just the active sites costs a density factor per selected site.
-/

noncomputable section
open MBL MeasureTheory Matrix
open scoped ENNReal NNReal
namespace ImbrieModel
open BoundedMBL.BareJointGaps

theorem marginal_le_uniform (P : DisorderLaw) (k : ℤ × Fin 3) :
    P.marginal k ≤ (2 * (P.densityBound : ℝ≥0∞)) • WeakLink.unif := by
  have hs : ∀ᵐ x ∂P.marginal k, x ∈ Set.Icc (-1 : ℝ) 1 :=
    (P.supported k).mono fun _ h => abs_le.mp h
  have h := Measure.restrict_mono_measure (P.dominated k) (Set.Icc (-1 : ℝ) 1)
  rw [Measure.restrict_eq_self_of_ae_mem hs, Measure.restrict_smul] at h
  rw [WeakLink.unif, smul_smul, mul_comm 2, mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  exact h

private theorem pi_mono {τ : Type*} [Fintype τ] (μ ν : τ → Measure ℝ)
    (h : ∀ j, μ j ≤ ν j) : Measure.pi μ ≤ Measure.pi ν := by
  apply Measure.le_iff.mpr
  intro s hs
  simp only [Measure.pi, toMeasure_apply _ _ hs]
  apply OuterMeasure.le_pi.mpr _ s
  intro sets _
  exact (OuterMeasure.pi_pi_le ..).trans
    (Finset.prod_le_prod fun j _ => h j (sets j))

/-- Comparison on any finite choice of coordinates. For a subset of sites
take `τ` to be its subtype and `coord j = (j,0)`. -/
theorem finite_marginals_le_uniform (P : DisorderLaw) {τ : Type*} [Fintype τ]
    (coord : τ → ℤ × Fin 3) :
    Measure.pi (fun j => P.marginal (coord j)) ≤
      (2 * (P.densityBound : ℝ≥0∞)) ^ Fintype.card τ •
        Measure.pi (fun _ : τ => WeakLink.unif) := by
  let c := 2 * (P.densityBound : ℝ≥0∞)
  have : IsFiniteMeasure (c • WeakLink.unif) := ⟨by
    simp only [c, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top⟩
  refine (pi_mono _ (fun _ : τ => c • WeakLink.unif) (fun j => marginal_le_uniform P (coord j))).trans_eq ?_
  apply Measure.pi_eq
  intro sets _
  simp [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, c]

/-- The rank-fraction moment of integer affine forms in the indicated
longitudinal fields. The shifts `c` are arbitrary fixed reals. -/
theorem bare_rank_moment (P : DisorderLaw) (S : Finset ℤ) {ι : Type*} [Fintype ι]
    (A : Matrix ι S ℤ) (c : ι → ℝ) {b t : ℝ}
    (rank : RankFraction (fun i j => (A i j : ℝ)) b) (hb : 0 ≤ b)
    (ht : 0 < t) (ht1 : t < 1) :
    (∫⁻ h : Stream, ∏ i, ENNReal.ofReal
      (((2 * |c i + ∑ j : S, (A i j : ℝ) * h j|)⁻¹) ^ (b*t)) ∂streamLaw P 0) ≤
      (2 * (P.densityBound : ℝ≥0∞)) ^ S.card *
        (2 * max 1 (ENNReal.ofReal (((1/2 : ℝ)^t)/(1-t)))) ^ Fintype.card ι := by
  let f (x : S → ℝ) := ∏ i, ENNReal.ofReal
    (((2 * |c i + ∑ j, (A i j : ℝ) * x j|)⁻¹) ^ (b*t))
  have hf : Measurable f := by
    dsimp only [f]
    fun_prop (disch := measurability)
  change (∫⁻ h : Stream, f (S.restrict h) ∂Measure.infinitePi (fun x : ℤ => P.marginal (x, 0))) ≤ _
  rw [lintegral_restrict_infinitePi _ hf]
  have cmp := finite_marginals_le_uniform P (fun j : S => (j.val, 0))
  rw [Fintype.card_coe] at cmp
  refine (lintegral_mono' cmp (fun _ => le_rfl)).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul_right (rank_fraction_moment A c rank hb ht ht1) _

/-- Integer row for a physical pair of spin configurations, indexed by
absolute site. It vanishes outside the box and at agreeing spins. -/
def gapRow {L : ℕ} (o : ℤ) (s t : Config L) (x : ℤ) : ℤ :=
  ∑ j : Fin L, if o + (j.val : ℤ) = x then BoundedMBL.bareGapCoefficient s t j else 0

private theorem spinSign_eq (a : Fin 2) : spinSign a = (Anderson.zsign a).re := by
  fin_cases a <;> norm_num [spinSign, Anderson.zsign]

/-- With the bonds fixed, the entire field dependence of a bare gap lies
on any finite set containing the flipped spins. -/
theorem bare_gap_on {L : ℕ} (o : ℤ) (S : Finset ℤ) (s t : Config L)
    (cover : ∀ j : Fin L, s j ≠ t j → o + (j.val : ℤ) ∈ S)
    (h : Stream) (y : Stream × Stream) :
    bareEnergy (h,y) o s - bareEnergy (h,y) o t =
      bareEnergy (0,y) o s - bareEnergy (0,y) o t +
        2 * ∑ x : S, (gapRow o s t x : ℝ) * h x := by
  have sumrow : (∑ x : S, (gapRow o s t x : ℝ) * h x) =
      ∑ j : Fin L, (BoundedMBL.bareGapCoefficient s t j : ℝ) * h (o + (j.val : ℤ)) := by
    simp only [gapRow, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hm : o + (j.val : ℤ) ∈ S
    · let x : S := ⟨_,hm⟩
      rw [Finset.sum_eq_single x]
      · simp [x]
      · intro k _ hk
        have hne : o + (j.val : ℤ) ≠ k.val := fun he => hk (Subtype.ext he.symm)
        simp [hne]
      · simp
    · have he := not_imp_comm.mp (cover j) hm
      simp [BoundedMBL.bareGapCoefficient, he]
  rw [sumrow, Finset.mul_sum]
  have fieldDiff : (∑ j : Fin L, h (o + (j.val : ℤ)) * spinSign (s j)) -
      (∑ j : Fin L, h (o + (j.val : ℤ)) * spinSign (t j)) =
        ∑ j : Fin L, 2 * ((BoundedMBL.bareGapCoefficient s t j : ℝ) * h (o + (j.val : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, BoundedMBL.bareGapCoefficient_twice, spinSign_eq, spinSign_eq]
    ring
  simp only [bareEnergy, field, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, bond]
  linarith only [fieldDiff]

/-- Fractional moment for the actual gaps between fixed spin pairs, with
arbitrary fixed bonds, transverse variables and energy shifts. -/
theorem physical_bare_rank_moment (P : DisorderLaw) {L : ℕ} (o : ℤ) (S : Finset ℤ)
    {ι : Type*} [Fintype ι] (s u : ι → Config L) (center : ι → ℝ)
    (cover : ∀ i (j : Fin L), s i j ≠ u i j → o + (j.val : ℤ) ∈ S)
    (y : Stream × Stream) {b t : ℝ}
    (rank : RankFraction (fun i (x : S) => (gapRow o (s i) (u i) x : ℝ)) b)
    (hb : 0 ≤ b) (ht : 0 < t) (ht1 : t < 1) :
    (∫⁻ h : Stream, ∏ i, ENNReal.ofReal
      ((|bareEnergy (h,y) o (s i) - bareEnergy (h,y) o (u i) - center i|⁻¹) ^ (b*t))
        ∂streamLaw P 0) ≤
      (2 * (P.densityBound : ℝ≥0∞)) ^ S.card *
        (2 * max 1 (ENNReal.ofReal (((1/2 : ℝ)^t)/(1-t)))) ^ Fintype.card ι := by
  let c i := (bareEnergy (0,y) o (s i) - bareEnergy (0,y) o (u i) - center i)/2
  have e (h : Stream) (i : ι) :
      bareEnergy (h,y) o (s i) - bareEnergy (h,y) o (u i) - center i =
      2 * (c i + ∑ x : S, (gapRow o (s i) (u i) x : ℝ) * h x) := by
    rw [bare_gap_on o S _ _ (cover i)]
    dsimp only [c]
    ring
  simp_rw [e, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact bare_rank_moment P S _ c rank hb ht ht1

/-- Averaging the conditional bound allows shifts depending measurably
on the entire transverse and bond disorder. -/
theorem law_physical_bare_rank_moment (P : DisorderLaw) {L : ℕ} (o : ℤ) (S : Finset ℤ)
    {ι : Type*} [Fintype ι] (s u : ι → Config L) (center : ι → Stream × Stream → ℝ)
    (mc : ∀ i, Measurable (center i))
    (cover : ∀ i (j : Fin L), s i j ≠ u i j → o + (j.val : ℤ) ∈ S)
    {b t : ℝ} (rank : RankFraction (fun i (x : S) => (gapRow o (s i) (u i) x : ℝ)) b)
    (hb : 0 ≤ b) (ht : 0 < t) (ht1 : t < 1) :
    (∫⁻ ω : Disorder, ∏ i, ENNReal.ofReal
      ((|bareEnergy ω o (s i) - bareEnergy ω o (u i) - center i ω.2|⁻¹) ^ (b*t))
        ∂law P) ≤
      (2 * (P.densityBound : ℝ≥0∞)) ^ S.card *
        (2 * max 1 (ENNReal.ofReal (((1/2 : ℝ)^t)/(1-t)))) ^ Fintype.card ι := by
  let f (ω : Disorder) := ∏ i, ENNReal.ofReal
    ((|bareEnergy ω o (s i) - bareEnergy ω o (u i) - center i ω.2|⁻¹) ^ (b*t))
  have me (v : Config L) : Measurable fun ω : Disorder => bareEnergy ω o v := by
    unfold bareEnergy field bond
    fun_prop
  have mf : Measurable f := by
    dsimp only [f]
    apply Finset.measurable_prod
    intro i _
    have mg := ((me (s i)).sub (me (u i))).sub ((mc i).comp measurable_snd)
    exact (mg.abs.inv.pow_const _).ennreal_ofReal
  change (∫⁻ ω : Disorder, f ω ∂(streamLaw P 0).prod ((streamLaw P 1).prod (streamLaw P 2))) ≤ _
  rw [lintegral_prod_symm' f mf]
  exact (lintegral_mono (fun y => physical_bare_rank_moment P o S s u (fun i => center i y)
    cover y rank hb ht ht1)).trans_eq (by simp)

end ImbrieModel
