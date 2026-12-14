import imbrie.ext.properties.light_cone.Defs
import imbrie.ext.weak_link.Locality

/-!
# Checks on the operator-growth predicates

* `MBL.norm_commutator_evolve_le`: `spread` controls commutators with operators outside
  the ball, `‖[σ^a_i(t), B_j]‖ ≤ 2 ‖B_j‖ * spread`, the usual Lieb–Robinson form.
* `MBL.isGrowthLocalized_fieldHam`, `MBL.isGrowthLocalizedSample_fieldHam`: decoupled
  spins in arbitrary fields, `H = ∑ h_j Z_j`, satisfy both predicates (with `q = 0`).
* `MBL.isLIOMLocalized_endLink`, `MBL.not_isGrowthLocalized_endLink`,
  `MBL.not_isGrowthLocalizedSample_endLink`: the Hamiltonian `Z_0 Z_{L-1}` coupling the
  two ends of the chain satisfies the LIOM predicate (it is diagonal, so `U = 1` works)
  but neither growth predicate: at `t = π/4` it maps `X_0` to `-Y_0 Z_{L-1}`. The LIOM
  predicates do not see that this `H` is not a local Hamiltonian; the growth predicates do.
-/

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace MBL

/-! ### Heisenberg evolution -/

theorem evolve_zero_time {L : ℕ} (H A : Op L) : evolve H 0 A = A := by
  simp [evolve]

theorem exp_smul_mul_exp_neg_smul {L : ℕ} (c : ℂ) (H : Op L) :
    NormedSpace.exp (c • H) * NormedSpace.exp ((-c) • H) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left c).smul_right (-c)),
    neg_smul, add_neg_cancel, NormedSpace.exp_zero]

/-- A commuting term of the Hamiltonian that also commutes with the observable drops out
of the evolution. -/
theorem evolve_add_of_commute {L : ℕ} {H₁ H₂ A : Op L} (h : Commute H₁ H₂)
    (hA : Commute H₂ A) (t : ℝ) : evolve (H₁ + H₂) t A = evolve H₁ t A := by
  unfold evolve
  generalize ((t : ℂ) * Complex.I) = c
  have h1 : NormedSpace.exp (c • (H₁ + H₂)) =
      NormedSpace.exp (c • H₁) * NormedSpace.exp (c • H₂) := by
    rw [smul_add]
    exact Matrix.exp_add_of_commute _ _ ((h.smul_left c).smul_right c)
  have h2 : NormedSpace.exp ((-c) • (H₁ + H₂)) =
      NormedSpace.exp ((-c) • H₂) * NormedSpace.exp ((-c) • H₁) := by
    rw [smul_add, add_comm]
    exact Matrix.exp_add_of_commute _ _ ((h.symm.smul_left (-c)).smul_right (-c))
  have h3 : NormedSpace.exp (c • H₂) * A = A * NormedSpace.exp (c • H₂) :=
    ((hA.smul_left c).exp_left).eq
  rw [h1, h2]
  calc
    _ = NormedSpace.exp (c • H₁) * (NormedSpace.exp (c • H₂) * A) *
          NormedSpace.exp ((-c) • H₂) * NormedSpace.exp ((-c) • H₁) := by
      simp only [mul_assoc]
    _ = NormedSpace.exp (c • H₁) * A *
          (NormedSpace.exp (c • H₂) * NormedSpace.exp ((-c) • H₂)) *
          NormedSpace.exp ((-c) • H₁) := by
      rw [h3]
      simp only [mul_assoc]
    _ = _ := by rw [exp_smul_mul_exp_neg_smul, mul_one]

/-- What commutes with the Hamiltonian and with the observable commutes with the evolved
observable. -/
theorem commute_evolve {L : ℕ} {B H A : Op L} (hH : Commute B H) (hA : Commute B A)
    (t : ℝ) : Commute B (evolve H t A) := by
  unfold evolve
  exact (((hH.smul_right _).exp_right).mul_right hA).mul_right ((hH.smul_right _).exp_right)

/-! ### Lieb–Robinson form -/

/-- The distance of `A` from its localization on `S` controls its commutators with
single-site operators outside `S`. -/
theorem norm_commutator_le {L : ℕ} (S : Finset (Fin L)) (A : Op L) {j : Fin L}
    (hj : j ∉ S) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A * siteOp j Q - siteOp j Q * A‖ ≤ 2 * ‖siteOp j Q‖ * opNorm (A - localize S A) := by
  have hc : siteOp j Q * localize S A = localize S A * siteOp j Q :=
    (MFI.supportedOn_localize S A j hj Q).eq
  have hsplit : A * siteOp j Q - siteOp j Q * A =
      (A - localize S A) * siteOp j Q - siteOp j Q * (A - localize S A) := by
    rw [sub_mul, mul_sub, hc]
    abel
  rw [hsplit, MFI.opNorm_eq]
  calc
    _ ≤ ‖(A - localize S A) * siteOp j Q‖ + ‖siteOp j Q * (A - localize S A)‖ :=
      norm_sub_le _ _
    _ ≤ ‖A - localize S A‖ * ‖siteOp j Q‖ + ‖siteOp j Q‖ * ‖A - localize S A‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

/-- `spread` bounds the commutator of `σ^a_i(t)` with any single-site operator at
distance more than `r` from `i`. -/
theorem norm_commutator_evolve_le {L : ℕ} (H : Op L) (i : Fin L) (a : Fin 3) (t : ℝ)
    (r : ℕ) {j : Fin L} (hj : j ∉ ball i r) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖evolve H t (siteOp i (pauli a)) * siteOp j Q -
        siteOp j Q * evolve H t (siteOp i (pauli a))‖ ≤
      2 * ‖siteOp j Q‖ * spread H i a t r :=
  norm_commutator_le (ball i r) _ hj Q

theorem spread_nonneg {L : ℕ} (H : Op L) (i : Fin L) (a : Fin 3) (t : ℝ) (r : ℕ) :
    0 ≤ spread H i a t r :=
  norm_nonneg _

/-! ### Decoupled spins are localized -/

/-- Decoupled spins in the fields `h`. -/
def fieldHam {L : ℕ} (h : Fin L → ℝ) : Op L := ∑ j, (h j : ℂ) • siteOp j (pauli 2)

theorem spread_fieldHam {L : ℕ} (h : Fin L → ℝ) (i : Fin L) (a : Fin 3) (t : ℝ) (r : ℕ) :
    spread (fieldHam h) i a t r = 0 := by
  have hsplit : fieldHam h = (h i : ℂ) • siteOp i (pauli 2) +
      ∑ j ∈ Finset.univ.erase i, (h j : ℂ) • siteOp j (pauli 2) := by
    exact (Finset.add_sum_erase Finset.univ (fun j => (h j : ℂ) • siteOp j (pauli 2))
      (Finset.mem_univ i)).symm
  have hrest : ∀ P, Commute (∑ j ∈ Finset.univ.erase i, (h j : ℂ) • siteOp j (pauli 2))
      (siteOp i P) := fun P =>
    Commute.sum_left _ _ _ fun j hj =>
      (show Commute (siteOp j (pauli 2)) (siteOp i P) from
        Anderson.siteOp_commute (Finset.ne_of_mem_erase hj) _ _).smul_left _
  have hev : evolve (fieldHam h) t (siteOp i (pauli a)) =
      evolve ((h i : ℂ) • siteOp i (pauli 2)) t (siteOp i (pauli a)) := by
    rw [hsplit]
    exact evolve_add_of_commute ((hrest _).symm.smul_left _) (hrest _) t
  have hloc : localize (ball i r) (evolve ((h i : ℂ) • siteOp i (pauli 2)) t
      (siteOp i (pauli a))) = evolve ((h i : ℂ) • siteOp i (pauli 2)) t
      (siteOp i (pauli a)) := by
    refine WeakLink.localize_eq_of_commute _ _ fun y hy Q => ?_
    have hyi : y ≠ i := by
      rintro rfl
      exact hy (by simp [ball])
    have hc : ∀ P, Commute (siteOp y Q) (siteOp i P) := fun P =>
      Anderson.siteOp_commute hyi _ _
    exact (commute_evolve ((hc _).smul_right _) (hc _) t).symm
  rw [spread, hev, hloc, sub_self]
  exact (MFI.opNorm_eq _).trans norm_zero

variable {Ω : Type*} [MeasurableSpace Ω]

theorem isGrowthLocalized_fieldHam (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : (L : ℕ) → Ω → Fin L → ℝ) : IsGrowthLocalized μ fun L ω => fieldHam (h L ω) :=
  ⟨{ ξ := 1, K := 0, α := 1, q := 0, ξ_pos := one_pos, α_pos := one_pos
     tail_bound := by
      intro L i M hM
      refine le_trans (measure_mono (t := ∅) ?_) (by simp)
      rintro ω ⟨a, r, t, hlt⟩
      rw [spread_fieldHam, mul_zero, pow_zero, mul_one] at hlt
      exact absurd hlt (not_lt.mpr hM.le) }⟩

theorem isGrowthLocalizedSample_fieldHam (h : (L : ℕ) → Fin L → ℝ) :
    IsGrowthLocalizedSample fun L => fieldHam (h L) :=
  ⟨{ ξ := 1, K := 0, p := 0, q := 0, ξ_pos := one_pos
     tail_bound := by
      intro L i a r t
      rw [spread_fieldHam]
      simp }⟩

/-! ### A non-local Hamiltonian with trivial l-bits -/

/-- `Z_0 Z_{L-1}`: one bond between the two ends of the chain. -/
def endLink (L : ℕ) : Op L :=
  if h : 2 ≤ L then
    siteOp ⟨0, by omega⟩ (pauli 2) * siteOp ⟨L - 1, by omega⟩ (pauli 2)
  else 0

theorem localize_ball_siteOp {L : ℕ} (i : Fin L) (r : ℕ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    localize (ball i r) (siteOp i P) = siteOp i P := by
  refine WeakLink.localize_eq_of_commute _ _ fun y hy Q => ?_
  have hyi : i ≠ y := by
    rintro rfl
    exact hy (by simp [ball])
  exact Anderson.siteOp_commute hyi _ _

theorem tail_one {L : ℕ} (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail (1 : Matrix.unitaryGroup (Config L) ℂ) i a r = 0 := by
  have h : lbit (1 : Matrix.unitaryGroup (Config L) ℂ) i a = siteOp i (pauli a) := by
    simp [lbit]
  rw [tail, h, localize_ball_siteOp, sub_self]
  exact (MFI.opNorm_eq _).trans norm_zero

theorem commute_endLink_siteOp {L : ℕ} (i : Fin L) :
    Commute (endLink L) (siteOp i (pauli 2)) := by
  unfold endLink
  split_ifs with h
  · simp only [Anderson.siteOp_pauli_two]
    exact ((Matrix.commute_diagonal _ _).mul_left (Matrix.commute_diagonal _ _))
  · exact Commute.zero_left _

theorem isLIOMLocalized_endLink (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsLIOMLocalized μ fun L (_ : Ω) => endLink L :=
  ⟨{ ξ := 1, K := 0, α := 1, ξ_pos := one_pos, α_pos := one_pos
     U := fun _ _ => 1
     conserved := fun L => Filter.Eventually.of_forall fun _ i => by
      have h : lbit (1 : Matrix.unitaryGroup (Config L) ℂ) i 2 = siteOp i (pauli 2) := by
        simp [lbit]
      rw [h]
      exact commute_endLink_siteOp i
     tail_bound := by
      intro L i M hM
      refine le_trans (measure_mono (t := ∅) ?_) (by simp)
      rintro ω ⟨a, r, hlt⟩
      rw [tail_one, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr hM.le) }⟩

theorem pauli_anticomm : pauli 0 * pauli 2 = (-1 : ℂ) • (pauli 2 * pauli 0) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem norm_mul_le_one {L : ℕ} {A B : Op L} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖A * B‖ ≤ 1 :=
  (norm_mul_le A B).trans
    ((mul_le_mul hA hB (norm_nonneg _) zero_le_one).trans (one_mul 1).le)

private theorem exp_quarter (z : ℂ) (hz : z = 1 ∨ z = -1) :
    Complex.exp ((Real.pi / 4 : ℝ) * Complex.I * z) *
      Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I) * -z) = Complex.I * z := by
  have hI : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) *
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) = Complex.I := by
    rw [← Complex.exp_add]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  rcases hz with rfl | rfl
  · simpa using hI
  · have h2 : -((Real.pi / 4 : ℝ) * Complex.I) * -(-1 : ℂ) =
        -((Real.pi / 4 : ℝ) * Complex.I) := by ring
    have h3 : ((Real.pi / 4 : ℝ) : ℂ) * Complex.I * (-1) =
        -((Real.pi / 4 : ℝ) * Complex.I) := by ring
    rw [h2, h3, Complex.exp_neg, ← mul_inv, hI, Complex.inv_I]
    ring

/-- At `t = π/4` the end bond maps `X_0` to `i Z_0 Z_{L-1} X_0 = -Y_0 Z_{L-1}`. -/
theorem evolve_endLink {L : ℕ} (hL : 2 ≤ L) :
    evolve (endLink L) (Real.pi / 4) (siteOp ⟨0, by omega⟩ (pauli 0)) =
      Complex.I • (siteOp ⟨0, by omega⟩ (pauli 2) * siteOp ⟨L - 1, by omega⟩ (pauli 2) *
        siteOp ⟨0, by omega⟩ (pauli 0)) := by
  obtain ⟨i0, hi0⟩ : ∃ i : Fin L, i = ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨iL, hiL⟩ : ∃ i : Fin L, i = ⟨L - 1, by omega⟩ := ⟨_, rfl⟩
  have hne : iL ≠ i0 := by
    rw [hi0, hiL, Ne, Fin.mk.injEq]
    omega
  obtain ⟨w, hw⟩ : ∃ w : Config L → ℂ,
      w = fun s => Anderson.zsign (s i0) * Anderson.zsign (s iL) := ⟨_, rfl⟩
  have hZZ : siteOp i0 (pauli 2) * siteOp iL (pauli 2) = Matrix.diagonal w := by
    rw [hw, Anderson.siteOp_pauli_two, Anderson.siteOp_pauli_two,
      Matrix.diagonal_mul_diagonal]
  have hW : endLink L = Matrix.diagonal w := by
    simp only [endLink, hL, ↓reduceDIte]
    rw [← hi0, ← hiL, hZZ]
  have hexp : ∀ c : ℂ, NormedSpace.exp (c • endLink L) =
      Matrix.diagonal fun s => Complex.exp (c * w s) := by
    intro c
    rw [hW, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext s
    simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [← hi0, ← hiL]
  unfold evolve
  rw [hexp, hexp, hZZ]
  ext s t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.diagonal_mul,
    smul_eq_mul]
  by_cases hag : ∀ j, j ≠ i0 → s j = t j
  · have htL : t iL = s iL := (hag iL hne).symm
    by_cases hst : s i0 = t i0
    · have h0 : siteOp i0 (pauli 0) s t = 0 := by
        simp only [siteOp, Matrix.of_apply, eq_true hag, ↓reduceIte, hst]
        generalize t i0 = b
        fin_cases b <;> simp [pauli]
      rw [h0]
      ring
    · have hwt : w t = -w s := by
        have hz : Anderson.zsign (t i0) = -Anderson.zsign (s i0) := by
          generalize s i0 = a, t i0 = b at hst
          fin_cases a <;> fin_cases b <;> simp [Anderson.zsign] at hst ⊢
        simp only [hw, htL, hz]
        ring
      have hws : w s = 1 ∨ w s = -1 := by
        simp only [hw]
        generalize s i0 = a, s iL = b
        fin_cases a <;> fin_cases b <;> simp [Anderson.zsign]
      have key := exp_quarter (w s) hws
      rw [hwt]
      linear_combination (siteOp i0 (pauli 0) s t) * key
  · have h0 : siteOp i0 (pauli 0) s t = 0 := by
      simp only [siteOp, Matrix.of_apply, eq_false hag, ↓reduceIte]
    rw [h0]
    ring

/-- At `t = π/4` the evolved `X_0` has weight one at the far end of the chain. -/
theorem one_le_spread_endLink {L : ℕ} (hL : 2 ≤ L) :
    1 ≤ spread (endLink L) ⟨0, by omega⟩ 0 (Real.pi / 4) (L - 2) := by
  have hev := evolve_endLink hL
  obtain ⟨i0, hi0⟩ : ∃ i : Fin L, i = ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨iL, hiL⟩ : ∃ i : Fin L, i = ⟨L - 1, by omega⟩ := ⟨_, rfl⟩
  have hne : iL ≠ i0 := by
    rw [hi0, hiL, Ne, Fin.mk.injEq]
    omega
  have hout : iL ∉ ball i0 (L - 2) := by
    rw [hi0, hiL]
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [← hi0, ← hiL] at hev
  rw [← hi0]
  have hcomm := norm_commutator_evolve_le (endLink L) i0 0 (Real.pi / 4) (L - 2) hout
    (pauli 0)
  rw [hev] at hcomm
  have hs := spread_nonneg (endLink L) i0 0 (Real.pi / 4) (L - 2)
  generalize spread (endLink L) i0 0 (Real.pi / 4) (L - 2) = σ at hcomm hs ⊢
  obtain ⟨Z0, hZ0⟩ : ∃ A : Op L, A = siteOp i0 (pauli 2) := ⟨_, rfl⟩
  obtain ⟨ZL, hZL⟩ : ∃ A : Op L, A = siteOp iL (pauli 2) := ⟨_, rfl⟩
  obtain ⟨X0, hX0⟩ : ∃ A : Op L, A = siteOp i0 (pauli 0) := ⟨_, rfl⟩
  obtain ⟨XL, hXL⟩ : ∃ A : Op L, A = siteOp iL (pauli 0) := ⟨_, rfl⟩
  rw [← hZ0, ← hZL, ← hX0, ← hXL] at hcomm
  have sq : ∀ (i : Fin L) (a : Fin 3), siteOp i (pauli a) * siteOp i (pauli a) = 1 :=
    fun i a => by rw [MFI.siteOp_mul_siteOp, Anderson.pauli_mul_self, MFI.siteOp_one]
  have nle : ∀ (i : Fin L) (a : Fin 3), ‖siteOp i (pauli a)‖ ≤ 1 :=
    Anderson.norm_siteOp_pauli_le
  have h1 : XL * Z0 = Z0 * XL := by
    rw [hXL, hZ0]
    exact Anderson.siteOp_commute hne _ _
  have h3 : XL * X0 = X0 * XL := by
    rw [hXL, hX0]
    exact Anderson.siteOp_commute hne _ _
  have h2 : XL * ZL = -(ZL * XL) := by
    rw [hXL, hZL, MFI.siteOp_mul_siteOp, MFI.siteOp_mul_siteOp, pauli_anticomm,
      Anderson.siteOp_smul, neg_one_smul]
  have hanti : XL * (Z0 * ZL * X0) = -(Z0 * ZL * X0 * XL) := by
    calc
      XL * (Z0 * ZL * X0) = (XL * Z0) * ZL * X0 := by simp only [mul_assoc]
      _ = Z0 * (XL * ZL) * X0 := by
        rw [h1]
        simp only [mul_assoc]
      _ = -(Z0 * ZL * (XL * X0)) := by
        rw [h2]
        simp only [mul_assoc, mul_neg, neg_mul]
      _ = _ := by
        rw [h3]
        simp only [mul_assoc]
  have hcommN : Complex.I • (Z0 * ZL * X0) * XL - XL * Complex.I • (Z0 * ZL * X0) =
      (2 * Complex.I) • (Z0 * ZL * X0 * XL) := by
    rw [mul_smul_comm, hanti, smul_mul_assoc, smul_neg, sub_neg_eq_add, ← add_smul]
    congr 1
    ring
  have hNM : (Z0 * ZL * X0 * XL) * (XL * X0 * ZL * Z0) = 1 := by
    calc
      (Z0 * ZL * X0 * XL) * (XL * X0 * ZL * Z0)
          = Z0 * (ZL * (X0 * (XL * XL) * X0) * ZL) * Z0 := by simp only [mul_assoc]
      _ = 1 := by
        simp only [hXL, hX0, hZL, hZ0, sq, mul_one]
  have hM : ‖XL * X0 * ZL * Z0‖ ≤ 1 := by
    rw [hXL, hX0, hZL, hZ0]
    exact norm_mul_le_one (norm_mul_le_one (norm_mul_le_one (nle _ _) (nle _ _)) (nle _ _))
      (nle _ _)
  have hN : 1 ≤ ‖Z0 * ZL * X0 * XL‖ := by
    have h := norm_mul_le (Z0 * ZL * X0 * XL) (XL * X0 * ZL * Z0)
    rw [hNM, norm_one] at h
    nlinarith [norm_nonneg (Z0 * ZL * X0 * XL)]
  have hXLn : ‖XL‖ ≤ 1 := by
    rw [hXL]
    exact nle _ _
  rw [hcommN, norm_smul] at hcomm
  have h2I : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
  rw [h2I] at hcomm
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The end bond is not localized in the sense of operator growth, as an ensemble. -/
theorem not_isGrowthLocalized_endLink (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ IsGrowthLocalized μ fun L (_ : Ω) => endLink L := by
  rintro ⟨w⟩
  have hξ := w.ξ_pos
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ w.K * M ^ (-w.α) < 1 := by
    have ht : Tendsto (fun M : ℝ => w.K * M ^ (-w.α)) atTop (𝓝 (w.K * 0)) :=
      (tendsto_rpow_neg_atTop w.α_pos).const_mul _
    rw [mul_zero] at ht
    obtain ⟨M, hM1, hM2⟩ :=
      (((tendsto_order.1 ht).2 1 one_pos).and (eventually_gt_atTop 0)).exists
    exact ⟨M, hM2, hM1⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (w.ξ * (M * (1 + |Real.pi / 4|) ^ w.q))
  have hb := w.tail_bound (n + 2) ⟨0, by omega⟩ M hM0
  have huniv : {ω : Ω | ∃ (a : Fin 3) (r : ℕ) (t : ℝ), M * (1 + |t|) ^ w.q <
      Real.exp ((r : ℝ) / w.ξ) * spread (endLink (n + 2)) ⟨0, by omega⟩ a t r} =
      Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ⟨0, n, Real.pi / 4, ?_⟩
    have hs := one_le_spread_endLink (L := n + 2) (by omega)
    rw [Nat.add_sub_cancel] at hs
    have h1 : M * (1 + |Real.pi / 4|) ^ w.q < (n : ℝ) / w.ξ := by
      rw [lt_div_iff₀ hξ]
      linarith
    have h2 : (n : ℝ) / w.ξ < Real.exp ((n : ℝ) / w.ξ) := by
      linarith [Real.add_one_le_exp ((n : ℝ) / w.ξ)]
    have h3 : Real.exp ((n : ℝ) / w.ξ) ≤ Real.exp ((n : ℝ) / w.ξ) *
        spread (endLink (n + 2)) ⟨0, by omega⟩ 0 (Real.pi / 4) n :=
      le_mul_of_one_le_right (Real.exp_pos _).le hs
    linarith
  rw [huniv, measure_univ, ENNReal.one_le_ofReal] at hb
  linarith

/-- The end bond is not localized in the sense of operator growth, as a sample. -/
theorem not_isGrowthLocalizedSample_endLink : ¬ IsGrowthLocalizedSample endLink := by
  rintro ⟨w⟩
  have hξ := w.ξ_pos
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / w.ξ := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (1 + |Real.pi / 4|) ^ w.q := ⟨_, rfl⟩
  have key : ∀ n : ℕ, Real.exp (c * n) ≤ w.K * ((n : ℝ) + 2) ^ w.p * D := by
    intro n
    have hb := w.tail_bound (n + 2) ⟨0, by omega⟩ 0 (n + 2 - 2) (Real.pi / 4)
    have hs := one_le_spread_endLink (L := n + 2) (by omega)
    rw [Nat.add_sub_cancel] at hb hs
    have h3 : Real.exp ((n : ℝ) / w.ξ) ≤ Real.exp ((n : ℝ) / w.ξ) *
        spread (endLink (n + 2)) ⟨0, by omega⟩ 0 (Real.pi / 4) n :=
      le_mul_of_one_le_right (Real.exp_pos _).le hs
    have e : c * (n : ℝ) = (n : ℝ) / w.ξ := by
      rw [hcdef]
      ring
    push_cast at hb
    rw [e, hDdef]
    linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Real.exp (2 * c) * w.K * D * c⁻¹ ^ w.p := ⟨_, rfl⟩
  have ht : Tendsto (fun n : ℕ => C * ((c * ((n : ℝ) + 2)) ^ w.p *
      Real.exp (-(c * ((n : ℝ) + 2))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => c * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).const_mul_atTop hc
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero w.p).comp h1).const_mul C
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 1 one_pos).exists
  have hk := key n
  have ha : Real.exp (2 * c) * Real.exp (-(2 * c)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hb : c⁻¹ ^ w.p * c ^ w.p = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
  have hd : Real.exp (c * n) * Real.exp (-(c * n)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e1 : (c * ((n : ℝ) + 2)) ^ w.p = c ^ w.p * ((n : ℝ) + 2) ^ w.p := mul_pow _ _ _
  have e2 : Real.exp (-(c * ((n : ℝ) + 2))) = Real.exp (-(c * n)) * Real.exp (-(2 * c)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hge : 1 ≤ C * ((c * ((n : ℝ) + 2)) ^ w.p * Real.exp (-(c * ((n : ℝ) + 2)))) := by
    calc
      (1 : ℝ) = Real.exp (c * n) * Real.exp (-(c * n)) := hd.symm
      _ ≤ w.K * ((n : ℝ) + 2) ^ w.p * D * Real.exp (-(c * n)) :=
        mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = _ := by
        rw [e1, e2, hCdef]
        linear_combination
          (-(w.K * ((n : ℝ) + 2) ^ w.p * D * Real.exp (-(c * n)) * (c⁻¹ ^ w.p * c ^ w.p))) * ha
            - (w.K * ((n : ℝ) + 2) ^ w.p * D * Real.exp (-(c * n))) * hb
  linarith

end MBL
