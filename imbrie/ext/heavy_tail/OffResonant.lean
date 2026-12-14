import imbrie.ext.weak_link.Perturbation

/-!
# Removing an off-resonant perturbation to first order

If `H₀` is diagonal in the frame `U₀` with diagonal `e`, and the Hermitian perturbation `V`
only connects levels separated by at least `Δ`, then a unitary `S` within `2 n ‖V‖ / Δ` of
the identity conjugates `H₀ + V` into `H₀ + W` with `‖W‖ ≤ 5 n ‖V‖² / Δ`
(`HeavyTail.exists_rotation`).  The unitary is the Cayley transform of the anti-Hermitian
generator `T s t = V s t / (2 (e s - e t))`.
-/

namespace HeavyTail
open Matrix
open scoped Matrix.Norms.L2Operator

/-- A matrix entry is bounded by the operator norm. -/
private theorem norm_entry_le' {q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix q q ℂ) (i j : q) : ‖M i j‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j (1 : ℂ))
  have hsingle : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  rw [hsingle, mul_one] at h
  refine le_trans ?_ h
  have h2 := PiLp.norm_apply_le
    ((EuclideanSpace.equiv q ℂ).symm (M.mulVec (EuclideanSpace.single j (1 : ℂ)))) i
  simpa using h2

private theorem norm_one_le_one {q : Type*} [Fintype q] [DecidableEq q] :
    ‖(1 : Matrix q q ℂ)‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix q q ℂ)‖ * ‖(1 : Matrix q q ℂ)‖ = ‖(1 : Matrix q q ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_one, one_mul]
  have h : ‖(1 : Matrix q q ℂ)‖ * (‖(1 : Matrix q q ℂ)‖ - 1) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.1 h with h | h <;> linarith

/-- An isometry has operator norm at most one. -/
private theorem norm_le_one_of_star_mul {q : Type*} [Fintype q] [DecidableEq q]
    (U : Matrix q q ℂ) (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h : ‖U‖ * ‖U‖ = ‖(1 : Matrix q q ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, hU]
  nlinarith [norm_nonneg U, norm_one_le_one (q := q)]

private theorem norm_mul_mul_le' {q : Type*} [Fintype q] [DecidableEq q]
    (A B C : Matrix q q ℂ) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- A column of a matrix has `ℓ²` norm at most the operator norm. -/
private theorem col_sq_le {q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix q q ℂ) (a : q) : ∑ j, ‖M j a‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have h2 : (star M * M) a a = ((∑ j, ‖M j a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.conj_mul']
    rfl
  have h3 := norm_entry_le' (star M * M) a a
  rw [h2, Complex.norm_real, CStarRing.norm_star_mul_self, Real.norm_eq_abs] at h3
  calc ∑ j, ‖M j a‖ ^ 2 ≤ |∑ j, ‖M j a‖ ^ 2| := le_abs_self _
    _ ≤ ‖M‖ * ‖M‖ := h3
    _ = ‖M‖ ^ 2 := by ring

/-- The Cayley rotation for a first-order commutator equation preserves every
operator commuting with its generator. The estimates depend only on its norm
and the size of the perturbation. -/
theorem exists_cayley_rotation {q : Type*} [Fintype q] [DecidableEq q]
    (K T V : Matrix q q ℂ) (hC : (K*T - T*K) + (K*T - T*K) = V)
    (hT2 : star T = -T) {τ v : ℝ} (hTnorm : ‖T‖ ≤ τ) (hτhalf : τ ≤ 1/2)
    (hv : ‖V‖ ≤ v) :
    ∃ S : Matrix q q ℂ, star S * S = 1 ∧ S * star S = 1 ∧ ‖S - 1‖ ≤ 4*τ ∧
      (∀ F, Commute F T → Commute F S) ∧ ‖star S * (K + V) * S - K‖ ≤ 10*τ*v := by
  have ht0 := norm_nonneg T
  have hw0 := norm_nonneg V
  have hτ0 := ht0.trans hTnorm
  have hv0 := hw0.trans hv
  -- the inverse of `1 + T`
  have : CompleteSpace (Matrix q q ℂ) := FiniteDimensional.complete ℂ _
  obtain ⟨Ai, hPA, hAP⟩ : ∃ Ai : Matrix q q ℂ, (1 + T) * Ai = 1 ∧ Ai * (1 + T) = 1 := by
    have hlt : ‖-T‖ < 1 := by rw [norm_neg]; linarith
    have ha : ((Units.oneSub (-T) hlt : (Matrix q q ℂ)ˣ) : Matrix q q ℂ) = 1 + T := by
      rw [Units.val_oneSub, sub_neg_eq_add]
    refine ⟨((Units.oneSub (-T) hlt)⁻¹ : (Matrix q q ℂ)ˣ), ?_, ?_⟩
    · rw [← ha]; exact Units.mul_inv _
    · rw [← ha]; exact Units.inv_mul _
  have hsP : star (1 + T) = 1 - T := by rw [star_add, star_one, hT2, sub_eq_add_neg]
  have hsM : star (1 - T) = 1 + T := by rw [star_sub, star_one, hT2, sub_neg_eq_add]
  have hsA1 : star Ai * (1 - T) = 1 := by
    have h := congrArg star hPA
    rwa [star_mul, star_one, hsP] at h
  have hsA2 : (1 - T) * star Ai = 1 := by
    have h := congrArg star hAP
    rwa [star_mul, star_one, hsP] at h
  have hMP : (1 - T) * (1 + T) = (1 + T) * (1 - T) := by noncomm_ring
  have hMA : (1 - T) * Ai = Ai * (1 - T) := by
    calc (1 - T) * Ai = Ai * (1 + T) * ((1 - T) * Ai) := by rw [hAP, one_mul]
      _ = Ai * ((1 + T) * (1 - T)) * Ai := by simp only [mul_assoc]
      _ = Ai * ((1 - T) * (1 + T)) * Ai := by rw [hMP]
      _ = Ai * (1 - T) * ((1 + T) * Ai) := by simp only [mul_assoc]
      _ = Ai * (1 - T) := by rw [hPA, mul_one]
  obtain ⟨S, hSdef⟩ : ∃ S : Matrix q q ℂ, S = (1 - T) * Ai := ⟨_, rfl⟩
  have hsS : star S = star Ai * (1 + T) := by rw [hSdef, star_mul, hsM]
  have hS2 : S * star S = 1 := by
    calc S * star S = Ai * (1 - T) * (star Ai * (1 + T)) := by rw [hsS, hSdef, hMA]
      _ = Ai * ((1 - T) * star Ai) * (1 + T) := by simp only [mul_assoc]
      _ = 1 := by rw [hsA2, mul_one, hAP]
  have hS1 : star S * S = 1 := by
    calc star S * S = star Ai * ((1 + T) * (1 - T)) * Ai := by
          rw [hsS, hSdef]; simp only [mul_assoc]
      _ = star Ai * ((1 - T) * (1 + T)) * Ai := by rw [hMP]
      _ = star Ai * (1 - T) * ((1 + T) * Ai) := by simp only [mul_assoc]
      _ = 1 := by rw [hPA, mul_one, hsA1]
  have hPS : (1 + T) * S = 1 - T := by
    rw [hSdef, ← mul_assoc, ← hMP, mul_assoc, hPA, mul_one]
  have hSP : S * (1 + T) = 1 - T := by
    rw [hSdef, mul_assoc, hAP, mul_one]
  -- norm of the inverse
  have hAi : ‖Ai‖ ≤ 2 := by
    have h1 : Ai = 1 - T * Ai := by
      rw [eq_sub_iff_add_eq, ← hPA]; noncomm_ring
    have h2 : ‖Ai‖ ≤ 1 + 1 / 2 * ‖Ai‖ := by
      calc ‖Ai‖ = ‖1 - T * Ai‖ := by rw [← h1]
        _ ≤ ‖(1 : Matrix q q ℂ)‖ + ‖T * Ai‖ := norm_sub_le _ _
        _ ≤ 1 + ‖T‖ * ‖Ai‖ := add_le_add norm_one_le_one (norm_mul_le _ _)
        _ ≤ 1 + 1 / 2 * ‖Ai‖ := by
            have : ‖T‖ ≤ 1 / 2 := hTnorm.trans hτhalf
            gcongr
    linarith
  have hAi0 : 0 ≤ ‖Ai‖ := norm_nonneg Ai
  -- distance to the identity
  have hSone : ‖S - 1‖ ≤ 4 * τ := by
    have h1 : S - 1 = -(T + T) * Ai := by
      calc S - 1 = (1 - T) * Ai - (1 + T) * Ai := by rw [hSdef, hPA]
        _ = -(T + T) * Ai := by noncomm_ring
    have h2 : ‖-(T + T)‖ ≤ 2 * τ := by
      rw [norm_neg]
      exact (norm_add_le _ _).trans (by linarith)
    calc ‖S - 1‖ ≤ ‖-(T + T)‖ * ‖Ai‖ := by rw [h1]; exact norm_mul_le _ _
      _ ≤ 2 * τ * 2 := mul_le_mul h2 hAi hAi0 (by positivity)
      _ = 4 * τ := by ring
  have hcomm (F : Matrix q q ℂ) (h : Commute F T) : Commute F S := by
    have hp : Commute F (1 + T) := (Commute.one_right F).add_right h
    have hi : Commute F Ai := by
      change F * Ai = Ai * F
      calc F * Ai = Ai * (1 + T) * (F * Ai) := by rw [hAP, one_mul]
        _ = Ai * (F * (1 + T)) * Ai := by rw [hp.eq]; simp only [mul_assoc]
        _ = Ai * F := by rw [mul_assoc, mul_assoc, hPA, mul_one]
    rw [hSdef]
    exact ((Commute.one_right F).sub_right h).mul_right hi
  refine ⟨S, hS1, hS2, hSone, hcomm, ?_⟩
  -- the remainder
  have hX : (1 + T) * (K + V) * (1 - T) - (1 - T) * K * (1 + T) =
      T * V - V * T - T * V * T := by
    have h1 : (1 + T) * (K + V) * (1 - T) - (1 - T) * K * (1 + T) =
        V - ((K * T - T * K) + (K * T - T * K)) + T * V - V * T - T * V * T := by
      noncomm_ring
    rw [h1, hC]
    noncomm_ring
  have hR : (K + V) * S - S * K =
      Ai * (T * V - V * T - T * V * T) * Ai := by
    have h1 : (1 + T) * ((K + V) * S - S * K) * (1 + T) =
        (1 + T) * (K + V) * (S * (1 + T)) - (1 + T) * S * K * (1 + T) := by
      noncomm_ring
    rw [hSP, hPS, hX] at h1
    calc (K + V) * S - S * K
        = Ai * (1 + T) * ((K + V) * S - S * K) * ((1 + T) * Ai) := by
          rw [hAP, hPA, one_mul, mul_one]
      _ = Ai * ((1 + T) * ((K + V) * S - S * K) * (1 + T)) * Ai := by
          simp only [mul_assoc]
      _ = Ai * (T * V - V * T - T * V * T) * Ai := by rw [h1]
  have hXn : ‖T * V - V * T - T * V * T‖ ≤ 5 / 2 * (τ * v) := by
    have ht : ‖T‖ ≤ 1 / 2 := hTnorm.trans hτhalf
    have h1 : ‖T * V‖ ≤ τ * v :=
      (norm_mul_le _ _).trans (mul_le_mul hTnorm hv hw0 hτ0)
    have h2 : ‖V * T‖ ≤ τ * v := by
      refine (norm_mul_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul hTnorm hv hw0 hτ0
    have h3 : ‖T * V * T‖ ≤ τ * v * (1 / 2) :=
      (norm_mul_le _ _).trans (mul_le_mul h1 ht ht0 (by positivity))
    calc ‖T * V - V * T - T * V * T‖ ≤ ‖T * V - V * T‖ + ‖T * V * T‖ := norm_sub_le _ _
      _ ≤ ‖T * V‖ + ‖V * T‖ + ‖T * V * T‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 5 / 2 * (τ * v) := by linarith
  have hRn : ‖(K + V) * S - S * K‖ ≤ 10 * τ * v := by
    rw [hR]
    calc ‖Ai * (T * V - V * T - T * V * T) * Ai‖
        ≤ ‖Ai‖ * ‖T * V - V * T - T * V * T‖ * ‖Ai‖ := norm_mul_mul_le' _ _ _
      _ ≤ 2 * (5 / 2 * (τ * v)) * 2 := by
          have h0 : (0 : ℝ) ≤ 5 / 2 * (τ * v) := by positivity
          exact mul_le_mul (mul_le_mul hAi hXn (norm_nonneg _) (by norm_num)) hAi hAi0
            (by positivity)
      _ = 10 * τ * v := by ring
  have hW : star S * (K + V) * S - K = star S * ((K + V) * S - S * K) := by
    calc star S * (K + V) * S - K = star S * (K + V) * S - star S * S * K := by
          rw [hS1, one_mul]
      _ = star S * ((K + V) * S - S * K) := by noncomm_ring
  rw [hW]
  have hsSn : ‖star S‖ ≤ 1 := by
    rw [norm_star]; exact norm_le_one_of_star_mul S hS1
  calc ‖star S * ((K + V) * S - S * K)‖ ≤ ‖star S‖ * ‖(K + V) * S - S * K‖ := norm_mul_le _ _
    _ ≤ 1 * ‖(K + V) * S - S * K‖ := by gcongr
    _ ≤ 10 * τ * v := by rw [one_mul]; exact hRn

/-- The diagonal-frame version of `exists_rotation`. -/
theorem exists_rotation_diag {q : Type*} [Fintype q] [DecidableEq q]
    (e : q → ℝ) (V : Matrix q q ℂ) (hV : V.IsHermitian) (Δ v : ℝ) (hΔ : 0 < Δ)
    (hoff : ∀ s t, V s t ≠ 0 → Δ ≤ |e s - e t|)
    (hv : ‖V‖ ≤ v) (hsmall : (Fintype.card q : ℝ) * v ≤ Δ) :
    ∃ S : Matrix q q ℂ, star S * S = 1 ∧ S * star S = 1 ∧
      ‖S - 1‖ ≤ 2 * (Fintype.card q : ℝ) * v / Δ ∧
      ‖star S * (Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)) + V) * S -
          Matrix.diagonal (fun k => ((e k : ℝ) : ℂ))‖ ≤
        5 * (Fintype.card q : ℝ) * v ^ 2 / Δ := by
  have hw0 : 0 ≤ ‖V‖ := norm_nonneg V
  have hv0 : 0 ≤ v := hw0.trans hv
  have hN0 : (0 : ℝ) ≤ (Fintype.card q : ℝ) := Nat.cast_nonneg _
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = (Fintype.card q : ℝ) * v / (2 * Δ) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτdef]; positivity
  have hτhalf : τ ≤ 1 / 2 := by
    rw [hτdef, div_le_iff₀ (by positivity)]
    linarith
  -- the generator
  obtain ⟨T, hTdef⟩ : ∃ T : Matrix q q ℂ,
      T = Matrix.of fun s t => V s t / (2 * ((e s : ℂ) - (e t : ℂ))) := ⟨_, rfl⟩
  have hTapp : ∀ s t, T s t = V s t / (2 * ((e s : ℂ) - (e t : ℂ))) := by
    intro s t; rw [hTdef]; rfl
  have hC : (Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)) * T -
        T * Matrix.diagonal (fun k => ((e k : ℝ) : ℂ))) +
      (Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)) * T -
        T * Matrix.diagonal (fun k => ((e k : ℝ) : ℂ))) = V := by
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      hTapp]
    by_cases hz : V s t = 0
    · simp [hz]
    · have hgap := hoff s t hz
      have hne : (e s : ℂ) - (e t : ℂ) ≠ 0 := by
        intro h0
        have h1 : e s - e t = 0 := by exact_mod_cast h0
        rw [h1, abs_zero] at hgap
        linarith
      field_simp
      ring
  have hT2 : star T = -T := by
    ext s t
    rw [Matrix.star_apply, Matrix.neg_apply, hTapp, hTapp, star_div₀, hV.apply s t]
    have h1 : star (2 * ((e t : ℂ) - (e s : ℂ))) = -(2 * ((e s : ℂ) - (e t : ℂ))) := by
      simp only [star_mul', star_sub, Complex.star_def, Complex.conj_ofReal, map_ofNat]
      ring
    rw [h1, div_neg]
  have hTentry : ∀ s t, ‖T s t‖ ≤ ‖V s t‖ / (2 * Δ) := by
    intro s t
    by_cases hz : V s t = 0
    · rw [hTapp, hz]; simp
    · have hgap := hoff s t hz
      have hn : ‖(2 : ℂ) * ((e s : ℂ) - (e t : ℂ))‖ = 2 * |e s - e t| := by
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        simp
      rw [hTapp, norm_div, hn]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)
  have hTnorm : ‖T‖ ≤ τ := by
    have h := WeakLink.norm_le_card_mul_of_col T (v / (2 * Δ)) (by positivity) (by
      intro a
      calc ∑ j, ‖T j a‖ ^ 2 ≤ ∑ j, (‖V j a‖ / (2 * Δ)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have := hTentry j a
            gcongr
        _ = (∑ j, ‖V j a‖ ^ 2) / (2 * Δ) ^ 2 := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ => div_pow _ _ _
        _ ≤ v ^ 2 / (2 * Δ) ^ 2 := by
            have h1 := col_sq_le V a
            have h2 : ‖V‖ ^ 2 ≤ v ^ 2 := by gcongr
            gcongr
            exact h1.trans h2
        _ = (v / (2 * Δ)) ^ 2 := (div_pow _ _ _).symm)
    rw [hτdef]
    calc ‖T‖ ≤ (Fintype.card q : ℝ) * (v / (2 * Δ)) := h
      _ = (Fintype.card q : ℝ) * v / (2 * Δ) := by ring
  obtain ⟨K, hKdef⟩ : ∃ K : Matrix q q ℂ, K = Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)) :=
    ⟨_, rfl⟩
  rw [← hKdef] at hC ⊢
  obtain ⟨S, hS₁, hS₂, hSn, _, hW⟩ := exists_cayley_rotation K T V hC hT2 hTnorm hτhalf hv
  refine ⟨S, hS₁, hS₂, hSn.trans_eq ?_, hW.trans_eq ?_⟩ <;> rw [hτdef] <;> ring

/-- Off-resonant perturbations are removed to first order by a unitary close to one. -/
theorem exists_rotation {q : Type*} [Fintype q] [DecidableEq q]
    (H₀ V : Matrix q q ℂ) (_hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (U₀ : Matrix.unitaryGroup q ℂ) (e : q → ℝ)
    (hdiag : (U₀ : Matrix q q ℂ) * H₀ * star (U₀ : Matrix q q ℂ) =
      Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)))
    (Δ v : ℝ) (hΔ : 0 < Δ)
    (hoff : ∀ s t, ((U₀ : Matrix q q ℂ) * V * star (U₀ : Matrix q q ℂ)) s t ≠ 0 →
      Δ ≤ |e s - e t|)
    (hv : ‖V‖ ≤ v) (hsmall : (Fintype.card q : ℝ) * v ≤ Δ) :
    ∃ (S : Matrix.unitaryGroup q ℂ) (W : Matrix q q ℂ), W.IsHermitian ∧
      (H₀ + V) * (S : Matrix q q ℂ) = (S : Matrix q q ℂ) * (H₀ + W) ∧
      ‖W‖ ≤ 5 * (Fintype.card q : ℝ) * v ^ 2 / Δ ∧
      ‖(S : Matrix q q ℂ) - 1‖ ≤ 2 * (Fintype.card q : ℝ) * v / Δ := by
  have huu : star (U₀ : Matrix q q ℂ) * (U₀ : Matrix q q ℂ) = 1 := Unitary.coe_star_mul_self U₀
  have huu' : (U₀ : Matrix q q ℂ) * star (U₀ : Matrix q q ℂ) = 1 :=
    Unitary.coe_mul_star_self U₀
  obtain ⟨u, hu⟩ : ∃ u : Matrix q q ℂ, u = (U₀ : Matrix q q ℂ) := ⟨_, rfl⟩
  rw [← hu] at huu huu' hdiag hoff
  have hun : ‖u‖ ≤ 1 := norm_le_one_of_star_mul u huu
  have husn : ‖star u‖ ≤ 1 := by rw [norm_star]; exact hun
  obtain ⟨V', hV'def⟩ : ∃ V' : Matrix q q ℂ, V' = u * V * star u := ⟨_, rfl⟩
  rw [← hV'def] at hoff
  obtain ⟨K, hKdef⟩ : ∃ K : Matrix q q ℂ, K = Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)) :=
    ⟨_, rfl⟩
  have hVstar : star V = V := hV
  have hV'star : star V' = V' := by
    rw [hV'def, star_mul, star_mul, star_star, hVstar, mul_assoc]
  have hV'herm : V'.IsHermitian := hV'star
  have hKstar : star K = K := by
    rw [hKdef, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    ext k
    simp
  have hV'n : ‖V'‖ ≤ v := by
    rw [hV'def]
    calc ‖u * V * star u‖ ≤ ‖u‖ * ‖V‖ * ‖star u‖ := norm_mul_mul_le' _ _ _
      _ ≤ 1 * v * 1 :=
          mul_le_mul (mul_le_mul hun hv (norm_nonneg _) zero_le_one) husn (norm_nonneg _)
            (by nlinarith [norm_nonneg V])
      _ = v := by ring
  obtain ⟨S', hS1, hS2, hSone, hWn⟩ :=
    exists_rotation_diag e V' hV'herm Δ v hΔ hoff hV'n hsmall
  rw [← hKdef] at hWn hdiag
  obtain ⟨W', hW'def⟩ : ∃ W' : Matrix q q ℂ, W' = star S' * (K + V') * S' - K := ⟨_, rfl⟩
  rw [← hW'def] at hWn
  have hH : H₀ = star u * K * u := by
    calc H₀ = star u * u * H₀ * (star u * u) := by rw [huu, one_mul, mul_one]
      _ = star u * (u * H₀ * star u) * u := by simp only [mul_assoc]
      _ = star u * K * u := by rw [hdiag]
  have hVV : V = star u * V' * u := by
    calc V = star u * u * V * (star u * u) := by rw [huu, one_mul, mul_one]
      _ = star u * (u * V * star u) * u := by simp only [mul_assoc]
      _ = star u * V' * u := by rw [hV'def]
  have hSmem : star u * S' * u ∈ Matrix.unitaryGroup q ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    calc star u * S' * u * star (star u * S' * u)
        = star u * S' * (u * star u) * star S' * u := by
          rw [star_mul, star_mul, star_star]; simp only [mul_assoc]
      _ = star u * (S' * star S') * u := by rw [huu', mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hS2, mul_one, huu]
  have hkey : S' * (K + W') = (K + V') * S' := by
    calc S' * (K + W') = S' * star S' * (K + V') * S' := by rw [hW'def]; noncomm_ring
      _ = (K + V') * S' := by rw [hS2, one_mul]
  have hHV : H₀ + V = star u * (K + V') * u := by
    rw [mul_add, add_mul, ← hH, ← hVV]
  have hHW : H₀ + star u * W' * u = star u * (K + W') * u := by
    rw [mul_add, add_mul, ← hH]
  refine ⟨⟨star u * S' * u, hSmem⟩, star u * W' * u, ?_, ?_, ?_, ?_⟩
  · have hW'star : star W' = W' := by
      rw [hW'def, star_sub, star_mul, star_mul, star_star, star_add, hKstar, hV'star,
        mul_assoc]
    have h : star (star u * W' * u) = star u * W' * u := by
      rw [star_mul, star_mul, star_star, hW'star, mul_assoc]
    exact h
  · show (H₀ + V) * (star u * S' * u) = star u * S' * u * (H₀ + star u * W' * u)
    rw [hHV, hHW]
    calc star u * (K + V') * u * (star u * S' * u)
        = star u * (K + V') * (u * star u) * S' * u := by simp only [mul_assoc]
      _ = star u * ((K + V') * S') * u := by rw [huu', mul_one]; simp only [mul_assoc]
      _ = star u * (S' * (K + W')) * u := by rw [hkey]
      _ = star u * S' * (u * star u) * (K + W') * u := by
          rw [huu', mul_one]; simp only [mul_assoc]
      _ = star u * S' * u * (star u * (K + W') * u) := by simp only [mul_assoc]
  · calc ‖star u * W' * u‖ ≤ ‖star u‖ * ‖W'‖ * ‖u‖ := norm_mul_mul_le' _ _ _
      _ ≤ 1 * ‖W'‖ * 1 :=
          mul_le_mul (mul_le_mul husn le_rfl (norm_nonneg _) zero_le_one) hun (norm_nonneg _)
            (by nlinarith [norm_nonneg W'])
      _ ≤ 5 * (Fintype.card q : ℝ) * v ^ 2 / Δ := by rw [one_mul, mul_one]; exact hWn
  · show ‖star u * S' * u - 1‖ ≤ 2 * (Fintype.card q : ℝ) * v / Δ
    have h : star u * S' * u - 1 = star u * (S' - 1) * u := by
      rw [mul_sub, sub_mul, mul_one, huu]
    rw [h]
    calc ‖star u * (S' - 1) * u‖ ≤ ‖star u‖ * ‖S' - 1‖ * ‖u‖ := norm_mul_mul_le' _ _ _
      _ ≤ 1 * ‖S' - 1‖ * 1 :=
          mul_le_mul (mul_le_mul husn le_rfl (norm_nonneg _) zero_le_one) hun (norm_nonneg _)
            (by nlinarith [norm_nonneg (S' - 1)])
      _ ≤ 2 * (Fintype.card q : ℝ) * v / Δ := by rw [one_mul, mul_one]; exact hSone

end HeavyTail
