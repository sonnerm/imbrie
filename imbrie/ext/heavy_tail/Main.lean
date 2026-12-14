import imbrie.ext.heavy_tail.TreeNode
import imbrie.ext.heavy_tail.Gap
import imbrie.ext.heavy_tail.Frame

/-!
# Ensemble stretched-exponential localization of the heavy-tailed Ising chain

`HeavyTail.isPLIOMLocalized : IsPLIOMLocalized law hamiltonian (3/4)`, with stretching exponent
`3/4`, length `16` and probability exponent `1`.
-/

noncomputable section

open MeasureTheory MBL Matrix Real

open scoped ENNReal Matrix.Norms.L2Operator

namespace HeavyTail

variable [Site]

open WeakLink (Disorder law field bondVar Bounded ae_bounded)

omit [Site] in
/-- Transfer the interval diagonalizer through any product frame taking the physical
Hamiltonian to the full interval operator. -/
theorem interval_frame_spec {bad : ℕ → ℕ → Set Disorder} (L : ℕ) (ω : Disorder)
    (H : Op L) {K : Op L} {mark : ℕ → Prop} (R : Matrix.unitaryGroup (Config L) ℂ)
    (hR : (R : Op L) * H * star (R : Op L) = K)
    (hRs : ∀ (y : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ), ∃ P',
      (R : Op L) * siteOp y P * star (R : Op L) = siteOp y P')
    (V : Matrix.unitaryGroup (Config L) ℂ)
    (hV : IntervalBasis bad ω 0 L K mark (fun r => err r L) V) :
      (∀ i, Commute H (lbit (V * R) i 2)) ∧
      ∀ (i : Fin L) (a : Fin 3) (r : ℕ), ClearFor bad ω L i.val r →
        tail (V * R) i a r ≤ 6 * (1 / 2 : ℝ) ^ r := by
  obtain ⟨⟨d, hd⟩, -, ha⟩ := hV
  have hRR : (R : Op L) * star (R : Op L) = 1 := Unitary.coe_mul_star_self R
  have hRR' : star (R : Op L) * (R : Op L) = 1 := Unitary.coe_star_mul_self R
  have hUc : ((V * R : Matrix.unitaryGroup (Config L) ℂ) : Op L) = (V : Op L) * (R : Op L) := rfl
  have hUs : star ((V : Op L) * (R : Op L)) = star (R : Op L) * star (V : Op L) := star_mul _ _
  have hdiag : ((V * R : Matrix.unitaryGroup (Config L) ℂ) : Op L) * H *
      star ((V * R : Matrix.unitaryGroup (Config L) ℂ) : Op L) = Matrix.diagonal d := by
    rw [hUc, hUs, ← hd, ← hR]
    simp only [mul_assoc]
  refine ⟨fun i => ?_, fun i a r hc => ?_⟩
  · exact Anderson.commute_lbit_of_diagonal (V * R) _ (hdiag ▸ Matrix.isDiag_diagonal d) i
  · obtain ⟨A, hA, hAe⟩ := ha i a r (by simpa using hc)
    have hl : lbit (V * R) i a = star (R : Op L) * lbit V i a * (R : Op L) := by
      unfold lbit
      rw [hUc, hUs]
      simp only [mul_assoc]
    have hs : ∀ y, y ∉ ball i r → ∀ Q : Matrix (Fin 2) (Fin 2) ℂ,
        Commute (star (R : Op L) * A * (R : Op L)) (siteOp y Q) := by
      intro y hy Q
      obtain ⟨Q', hQ'⟩ := hRs y Q
      have hq : siteOp y Q = star (R : Op L) * siteOp y Q' * (R : Op L) := by
        rw [← hQ']
        calc siteOp y Q = star (R : Op L) * (R : Op L) * siteOp y Q *
              (star (R : Op L) * (R : Op L)) := by rw [hRR', one_mul, mul_one]
          _ = _ := by simp only [mul_assoc]
      have h1 : star (R : Op L) * A * (R : Op L) * (star (R : Op L) * siteOp y Q' * (R : Op L)) =
          star (R : Op L) * (A * siteOp y Q') * (R : Op L) := by
        calc _ = star (R : Op L) * (A * ((R : Op L) * star (R : Op L)) * siteOp y Q') *
              (R : Op L) := by simp only [mul_assoc]
          _ = _ := by rw [hRR, mul_one]
      have h2 : star (R : Op L) * siteOp y Q' * (R : Op L) * (star (R : Op L) * A * (R : Op L)) =
          star (R : Op L) * (siteOp y Q' * A) * (R : Op L) := by
        calc _ = star (R : Op L) * (siteOp y Q' * ((R : Op L) * star (R : Op L)) * A) *
              (R : Op L) := by simp only [mul_assoc]
          _ = _ := by rw [hRR, mul_one]
      change star (R : Op L) * A * (R : Op L) * siteOp y Q =
        siteOp y Q * (star (R : Op L) * A * (R : Op L))
      rw [hq, h1, h2, (hA y hy Q').eq]
    have hnR : ‖(R : Op L)‖ ≤ 1 := WeakLink.norm_unitary_le_one R
    have hnR' : ‖star (R : Op L)‖ ≤ 1 := by rw [norm_star]; exact hnR
    have hnorm : ‖lbit (V * R) i a - star (R : Op L) * A * (R : Op L)‖ ≤ ‖lbit V i a - A‖ := by
      have e : lbit (V * R) i a - star (R : Op L) * A * (R : Op L) =
          star (R : Op L) * (lbit V i a - A) * (R : Op L) := by
        rw [hl]; noncomm_ring
      rw [e]
      have h1 := norm_mul_le (star (R : Op L) * (lbit V i a - A)) (R : Op L)
      have h2 := norm_mul_le (star (R : Op L)) (lbit V i a - A)
      have h0 := norm_nonneg (lbit V i a - A)
      have h3 := norm_nonneg (star (R : Op L) * (lbit V i a - A))
      nlinarith [norm_nonneg (R : Op L), norm_nonneg (star (R : Op L))]
    have hfix := WeakLink.localize_eq_of_commute (star (R : Op L) * A * (R : Op L)) (ball i r) hs
    have he : lbit (V * R) i a - localize (ball i r) (lbit (V * R) i a) =
        (lbit (V * R) i a - star (R : Op L) * A * (R : Op L)) -
          localize (ball i r) (lbit (V * R) i a - star (R : Op L) * A * (R : Op L)) := by
      rw [Anderson.localize_sub, hfix]; abel
    rw [tail, MFI.opNorm_eq, he]
    have h1 := WeakLink.norm_sub_localize_le (ball i r)
      (lbit (V * R) i a - star (R : Op L) * A * (R : Op L))
    have h2 : wt i * err r L ≤ 3 * (1 / 2 : ℝ) ^ r := by
      have hw := wt_le_three i
      have hw1 := one_le_wt i
      have he0 := err_nonneg r L
      have he1 : err r L ≤ (1 / 2 : ℝ) ^ r := by
        unfold err
        have : (0 : ℝ) ≤ (1 / 2) ^ max r L := by positivity
        linarith
      nlinarith
    have hAe' : ‖lbit V i a - A‖ ≤ wt i * err r L := hAe
    linarith

omit [Site] in
theorem basis_of_interval_frame {bad : ℕ → ℕ → Set Disorder} (L : ℕ) (ω : Disorder)
    (H : Op L) {K : Op L} {mark : ℕ → Prop} (R : Matrix.unitaryGroup (Config L) ℂ)
    (hR : (R : Op L) * H * star (R : Op L) = K)
    (hRs : ∀ (y : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ), ∃ P',
      (R : Op L) * siteOp y P * star (R : Op L) = siteOp y P')
    (V : Matrix.unitaryGroup (Config L) ℂ)
    (hV : IntervalBasis bad ω 0 L K mark (fun r => err r L) V) :
    ∃ U : Matrix.unitaryGroup (Config L) ℂ,
      (∀ i, Commute H (lbit U i 2)) ∧
      ∀ (i : Fin L) (a : Fin 3) (r : ℕ), ClearFor bad ω L i.val r →
        tail U i a r ≤ 6 * (1 / 2 : ℝ) ^ r :=
  ⟨V * R, interval_frame_spec L ω H R hR hRs V hV⟩

/-- Transfer the interval diagonalizer through any product frame taking the physical
Hamiltonian to the full interval operator. -/
theorem basis_of_good_frame {bad : ℕ → ℕ → Set Disorder} (L : ℕ) (ω : Disorder)
    (H : Op L) (R : Matrix.unitaryGroup (Config L) ℂ)
    (hR : (R : Op L) * H * star (R : Op L) = hamI ω 0 L false false 0)
    (hRs : ∀ (y : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ), ∃ P',
      (R : Op L) * siteOp y P * star (R : Op L) = siteOp y P')
    (V : Matrix.unitaryGroup (Config L) ℂ)
    (hV : GoodEFor bad ω 0 L false false 0 (fun r => err r L) V) :
    ∃ U : Matrix.unitaryGroup (Config L) ℂ,
      (∀ i, Commute H (lbit U i 2)) ∧
      ∀ (i : Fin L) (a : Fin 3) (r : ℕ), ClearFor bad ω L i.val r →
        tail U i a r ≤ 6 * (1 / 2 : ℝ) ^ r :=
  basis_of_interval_frame L ω H R hR hRs V hV

theorem exists_basis_of_frame (hRst : Restorable) (L : ℕ) (ω : Disorder) (hb : Bounded ω)
    (H : Op L) (R : Matrix.unitaryGroup (Config L) ℂ)
    (hR : (R : Op L) * H * star (R : Op L) = hamI ω 0 L false false 0)
    (hRs : ∀ (y : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ), ∃ P',
      (R : Op L) * siteOp y P * star (R : Op L) = siteOp y P') :
    ∃ U : Matrix.unitaryGroup (Config L) ℂ,
      (∀ i, Commute H (lbit U i 2)) ∧
      ∀ (i : Fin L) (a : Fin 3) (r : ℕ), clearAbove ω L i.val r →
        tail U i a r ≤ 6 * (1 / 2 : ℝ) ^ r := by
  obtain ⟨V,hV⟩ := exists_good hRst ω hb L 0 false false 0 (Or.inl rfl)
  exact basis_of_good_frame L ω H R hR hRs V hV

/-- On the whole chain at scale zero no Ising terms are projected out. -/
theorem isingI_full (ω : Disorder) (L : ℕ) : isingI ω 0 L false false 0 =
    chain L (mag ω) (fun k => ca (bondVar ω k)) (fun k => cb (bondVar ω k)) := by
  unfold isingI
  refine chain_congr L (fun k _ => ?_) (fun k _ => ?_) (fun k _ => ?_)
  · unfold Fd
    simp
  · unfold Ad
    rw [zero_add]
  · have hz : ¬ Fz ω 0 L false false 0 k := by
      rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
      · cases h
      · cases h
      · exact absurd h.1 (by omega)
    rw [Bd_of_not_Fz hz, zero_add]

/-- One exactly conserving unitary for the constant-coupling chain controls all tails past
the largest failed interval through the site. -/
theorem exists_basis (hR : Restorable) (L : ℕ) (ω : Disorder) (hb : Bounded ω) :
    ∃ U : Matrix.unitaryGroup (Config L) ℂ,
      (∀ i, Commute (hamiltonian L ω) (lbit U i 2)) ∧
      ∀ (i : Fin L) (a : Fin 3) (r : ℕ), clearAbove ω L i.val r →
        tail U i a r ≤ 6 * (1 / 2 : ℝ) ^ r := by
  let R := (exists_field_frame L ω).choose
  have hising := (exists_field_frame L ω).choose_spec.1
  change (R : Op L) * isingHamiltonian L ω * star (R : Op L) = _ at hising
  have hRs (y : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ) : ∃ P',
      (R : Op L) * siteOp y P * star (R : Op L) = siteOp y P' :=
    ⟨_,(exists_field_frame L ω).choose_spec.2 y P⟩
  have hframe : (R : Op L) * hamiltonian L ω * star (R : Op L) = hamI ω 0 L false false 0 := by
    change (R : Op L) * (isingHamiltonian L ω + star (R : Op L) * _ * (R : Op L)) *
      star (R : Op L) = _
    rw [mul_add, add_mul, hamI, isingI_full, ← hising]
    congr 1
    have hu : (R : Op L) * star (R : Op L) = 1 := Unitary.coe_mul_star_self R
    rw [← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
  exact exists_basis_of_frame hR L ω hb _ R hframe hRs

private def weight (r : ℕ) := exp ((r : ℝ) ^ (3 / 4 : ℝ) / 8)

omit [Site] in
private theorem weight_eq (r : ℕ) : exp (((r : ℝ) / 16) ^ (3 / 4 : ℝ)) = weight r := by
  rw [Real.div_rpow (by positivity) (by norm_num)]
  have h : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h, weight]

omit [Site] in
private theorem pow_le_width (n : ℕ) : (n : ℝ) ^ (3 / 4 : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  simpa using Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ n by exact_mod_cast hn) (by norm_num : (3 / 4 : ℝ) ≤ 1)

omit [Site] in
private theorem half_pow_eq (n : ℕ) : (1 / 2 : ℝ) ^ n = exp (-(n * log 2)) := by
  rw [exp_neg, exp_nat_mul, exp_log (by norm_num), one_div, inv_pow]

omit [Site] in
private theorem weight_clear (r : ℕ) : weight r * (1 / 2 : ℝ) ^ r ≤ 1 := by
  rw [weight, half_pow_eq, ← Real.exp_add, Real.exp_le_one_iff]
  nlinarith only [pow_le_width r, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) r), Nat.cast_nonneg (α := ℝ) r]

omit [Site] in
private theorem weight_small {r : ℕ} (hr : r ≤ 1) : weight r ≤ 3 := by
  unfold weight
  have h1 : (r : ℝ) ^ (3 / 4 : ℝ) / 8 ≤ 1 := by
    have := pow_le_width r
    have : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    linarith
  exact (Real.exp_le_exp.mpr h1).trans (by linarith [Real.exp_one_lt_d9])

private def C : ℝ := 4 * 24 ^ 5

omit [Site] in
/-- After counting the intervals through one site and weighting by their spatial decay
prefactor, the failure probabilities are summable uniformly in volume. -/
private theorem width_cost (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) * (2 * weight n) * (exp (-((n : ℝ) ^ (3 / 4 : ℝ)) / 6) + (1 / 2 : ℝ) ^ n)
      ≤ C * ((n : ℝ) ^ 2)⁻¹ := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let x := (n : ℝ) ^ (3 / 4 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg hn0.le _
  have hh : (1 / 2 : ℝ) ^ n ≤ exp (-x / 6) := by
    rw [half_pow_eq, Real.exp_le_exp]
    dsimp [x]
    nlinarith only [pow_le_width n, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn0.le, hn0.le]
  have hp : x ^ 4 = (n : ℝ) ^ 3 := by
    dsimp [x]
    rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  have ht := Real.pow_div_factorial_le_exp (x / 24) (by positivity) 4
  norm_num [div_pow, hp] at ht
  change (n : ℝ) * (2 * exp (x / 8)) * (exp (-x / 6) + _) ≤ _
  calc
    _ ≤ (n : ℝ) * (2 * exp (x / 8)) * (exp (-x / 6) + exp (-x / 6)) := by gcongr
    _ = 4 * n * exp (-(x / 24)) := by
      rw [show -(x / 24) = x / 8 + -x / 6 by ring, Real.exp_add]; ring
    _ ≤ _ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      unfold C
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith

open Classical in
private def witnessU (hR : Restorable) (n : ℕ) (ω : Disorder) :
    Matrix.unitaryGroup (Config n) ℂ :=
  if hb : Bounded ω then (exists_basis hR n ω hb).choose else 1

private theorem witness_spec (hR : Restorable) (n : ℕ) (ω : Disorder) (hb : Bounded ω) :
    (∀ i, Commute (hamiltonian n ω) (lbit (witnessU hR n ω) i 2)) ∧
    ∀ (i : Fin n) (a : Fin 3) (r : ℕ), clearAbove ω n i.val r →
      tail (witnessU hR n ω) i a r ≤ 6 * (1 / 2 : ℝ) ^ r := by
  simpa [witnessU, hb] using (exists_basis hR n ω hb).choose_spec

private def envelope (n : ℕ) : ℝ := C * ((n : ℝ) ^ 2)⁻¹

omit [Site] in
private theorem envelope_sum : Summable envelope :=
  (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C

omit [Site] in
/-- Uniform `K/M` bound for the same exact diagonalizer at every site. -/
private theorem law_weighted_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (sample : Ω → Disorder) (model : Ω → Site) (start : ℕ)
    (U : (n : ℕ) → Ω → Matrix.unitaryGroup (Config n) ℂ)
    (L : ℕ) (hc : ∀ᵐ x ∂μ, ∀ (i : Fin L) a r, @clearAbove (model x) (sample x) L i.val r →
      tail (U L x) i a r ≤ 6 * (1 / 2 : ℝ)^r)
    (hf : ∀ o n, 3 ≤ n → start ≤ n → μ {x | sample x ∈ @fail (model x) o n} ≤
      ENNReal.ofReal (exp (-((n : ℝ) ^ (3 / 4 : ℝ)) / 6) + (1 / 2 : ℝ)^n))
    (i : Fin L) (M : ℝ) (hM : 0 < M) :
    μ {x | ∃ a r, M < weight r * tail (U L x) i a r} ≤
      ENNReal.ofReal ((6 + 2 * weight start + ∑' n, envelope n) / M) := by
  classical
  have hp n : 0 ≤ envelope n := by unfold envelope C; positivity
  have htotal : 0 ≤ ∑' n, envelope n := tsum_nonneg hp
  have hwpos : 0 ≤ weight start := (exp_pos _).le
  by_cases hM6 : M ≤ 6 + 2 * weight start
  · exact (prob_le_one.trans (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hM).mpr (by linarith))))
  let F (n k : ℕ) : Set Ω :=
    if 3 ≤ n ∧ M < 2 * weight n then {x | sample x ∈ @fail (model x) (i.val-k) n} else ∅
  have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ a r, M < weight r * tail (U L ω) i a r} →
      ω ∈ ⋃ n ∈ Finset.range (L + 1), ⋃ k ∈ Finset.range n, F n k := by
    filter_upwards [hc] with ω hclear
    rintro ⟨a, r, hr⟩
    have hw : 0 ≤ weight r := (exp_pos _).le
    have hwr : M < 2 * weight r := hr.trans_le ((mul_le_mul_of_nonneg_left
      (WeakLink.tail_le_two (U L ω) i a r) hw).trans_eq (mul_comm _ _))
    have hr2 : 2 ≤ r := by
      by_contra! h
      have := weight_small (show r ≤ 1 by omega)
      linarith
    have hnc : ¬ @clearAbove (model ω) (sample ω) L i.val r := fun hc => by
      have := mul_le_mul_of_nonneg_left (hclear i a r hc) hw
      nlinarith only [this, hr, weight_clear r, lt_of_not_ge hM6, hwpos]
    simp only [clearAbove, ClearFor, not_forall, not_not, exists_prop] at hnc
    obtain ⟨n, hn, o, ho, hi, hrn, hbad⟩ := hnc
    have hn3 : 3 ≤ n := by omega
    have hbig : M < 2 * weight n := hwr.trans_le (by
      unfold weight
      gcongr)
    refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (by omega), Set.mem_iUnion₂.mpr
      ⟨i.val - o, Finset.mem_range.mpr (by omega), ?_⟩⟩
    simpa [F, hn3, hbig, Nat.sub_sub_self ho] using hbad
  refine (measure_mono_ae hsub).trans ((measure_biUnion_finset_le ..).trans ?_)
  have hwidth (n : ℕ) :
      μ (⋃ k ∈ Finset.range n, F n k) ≤ ENNReal.ofReal (envelope n / M) := by
    by_cases ht : 3 ≤ n ∧ M < 2 * weight n
    · let q := exp (-((n : ℝ) ^ (3 / 4 : ℝ)) / 6) + (1 / 2 : ℝ) ^ n
      have hq : 0 ≤ q := by dsimp [q]; positivity
      have hwide : start ≤ n := by
        by_contra! h
        have hw : weight n ≤ weight start := by unfold weight; gcongr
        linarith [ht.2]
      have hpr k : μ (F n k) ≤ ENNReal.ofReal q := by
        simpa [F, ht.1, ht.2, q] using hf (i.val - k) n ht.1 hwide
      calc
        _ ≤ ∑ k ∈ Finset.range n, μ (F n k) := measure_biUnion_finset_le ..
        _ ≤ ∑ _k ∈ Finset.range n, ENNReal.ofReal q := Finset.sum_le_sum fun k _ => hpr k
        _ = ENNReal.ofReal ((n : ℝ) * q) := by simp [ENNReal.ofReal_mul]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          apply (le_div_iff₀ hM).mpr
          exact (show (n : ℝ) * q * M ≤ n * (2 * weight n) * q by
            nlinarith only [mul_le_mul_of_nonneg_left ht.2.le
              (mul_nonneg (Nat.cast_nonneg n) hq)]).trans (width_cost n ht.1)
    · simp [F, ht]
  calc
    _ ≤ ∑ n ∈ Finset.range (L + 1), ENNReal.ofReal (envelope n / M) :=
      Finset.sum_le_sum fun n _ => hwidth n
    _ = ENNReal.ofReal ((∑ n ∈ Finset.range (L + 1), envelope n) / M) := by
      rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun n _ => div_nonneg (hp n) hM.le)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by linarith [envelope_sum.sum_le_tsum (Finset.range (L + 1)) (fun n _ => hp n)]) hM.le)

omit [Site] in
/-- Assemble exact bases controlled by the same clear-interval events, in any local frame. -/
def witnessOfBases {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (model : ℕ → Ω → Site) (sample : Ω → Disorder) (start : ℕ) (H : (L : ℕ) → Ω → Op L)
    (U : (L : ℕ) → Ω → Matrix.unitaryGroup (Config L) ℂ)
    (hc : ∀ L, ∀ᵐ x ∂μ, (∀ i, Commute (H L x) (lbit (U L x) i 2)) ∧
      ∀ i a r, @clearAbove (model L x) (sample x) L i.val r →
        tail (U L x) i a r ≤ 6 * (1 / 2 : ℝ)^r)
    (hf : ∀ L o n, 3 ≤ n → start ≤ n → μ {x | sample x ∈ @fail (model L x) o n} ≤
      ENNReal.ofReal (exp (-((n : ℝ) ^ (3 / 4 : ℝ)) / 6) + (1 / 2 : ℝ)^n)) :
    PLIOMWitness μ H := by
  refine {
    ξ := 16
    K := 6 + 2 * weight start + ∑' n, envelope n
    α := 1
    β := 3 / 4
    ξ_pos := by norm_num
    α_pos := by norm_num
    β_pos := by norm_num
    β_le_one := by norm_num
    U := U
    conserved := fun L => (hc L).mono fun _ h => h.1
    tail_bound := ?_ }
  intro L i M hM
  simp_rw [weight_eq]
  simpa only [Real.rpow_neg_one, div_eq_mul_inv] using law_weighted_tail μ sample (model L) start U L
    ((hc L).mono fun _ h => h.2) (hf L) i M hM

omit [Site] in
/-- Assemble the recursive bases under any law with the interval failure bound. -/
def witnessOfIntervals {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (model : ℕ → Ω → Site) (sample : Ω → Disorder) (start : ℕ)
    (restore : ∀ L x, @Restorable (model L x)) (hb : ∀ᵐ x ∂μ, Bounded (sample x))
    (hf : ∀ L o n, 3 ≤ n → start ≤ n → μ {x | sample x ∈ @fail (model L x) o n} ≤
      ENNReal.ofReal (exp (-((n : ℝ) ^ (3 / 4 : ℝ)) / 6) + (1 / 2 : ℝ)^n)) :
    PLIOMWitness μ (fun L x => @hamiltonian (model L x) L (sample x)) := by
  exact witnessOfBases μ model sample start _ _ (fun L => hb.mono fun x hx =>
    @witness_spec (model L x) (restore L x) L (sample x) hx) hf

def ensembleWitness (hR : Restorable) : PLIOMWitness law hamiltonian :=
  witnessOfIntervals law (fun _ _ => inferInstance) id initialWidth (fun _ _ => hR) ae_bounded
    (fun _ => law_fail_le)

/-- **A constant-coupling Ising chain whose frozen sites can be restored is ensemble PLIOM
localized.** -/
theorem isPLIOMLocalized (hR : Restorable) : MBL.IsPLIOMLocalized law hamiltonian (3/4) :=
  ⟨ensembleWitness hR, rfl⟩

end HeavyTail
