import imbrie.I1BCalc
import imbrie.I1Shell
import imbrie.I1NRAux

/-!
# I1ETr: the product rule at one point — slopes with moving coefficients, and the partial
# evaluation by a state with the trace norm

Round of 2026-12-07, worker B2 (stage B2-1). Source at the tip: `imbrie/i1_bounds.md` (IB) §2.4,
the proof of (S3) l.387–397: "differentiate (2.2) by the product rule", item (d)
`‖Tr((1 ⊗ ∂ϱ̂)V̂)‖ ≤ ‖∂ϱ̂‖_1‖V̂‖`, "`∂ antisym = antisym ∂`". LEAN-abs: complex matrices.

Derivatives are handled through local slopes (`I1BCalc.SlopeLE`, `SmallLE`, worker B1): the
statements hold at every point where the shell is differentiable, which is how the interface
`I1BRun.Run` states (S3) (`gen_hA`, `gen_S3`).

* `SmallLE.mul_tendsto`: a small quantity times a coefficient that converges is small with the
  limit coefficient; `SlopeLE.tendsto` (a slope bound gives continuity); `slopeLE_comm` (the
  commutator `[X, V]`, both moving), `slopeLE_antisym`, `slopeLE_kron` (`W ↦ W ⊗ 1`).
* `trNm A = I1LipAux.trN (toEuclideanCLM A)`, the trace norm of a matrix (by duality, as in
  `I1LipAux`); `trace_eq_tr`, `trNm_le_card`, `trNm_sub_smul_le`.
* **`norm_pev_le_trNm`** (item (d)): for a Hermitian `D` (the derivative of a family of states),
  `‖pev D Y‖ ≤ ‖D‖₁‖Y‖` (`pev` = `I1NRAux.pev`, the `Q̂` of IB (2.2)); through
  `sum_abs_eig_le_trNm`: `Σ|λ_c(D)| ≤ ‖D‖₁`.
* `smallLE_trNm`: `x ↦ ‖ρ(x) − ρ(x₀)‖₁` has slope `‖ρ′‖₁` at a point of differentiability.
* **`slopeLE_pev`**: `x ↦ pev (ρ x) (Y x)`, `ρ(x)` density matrices with `ρ′` at `x₀`, has slope
  `≤ ‖ρ′‖₁‖Y(x₀)‖ + s_Y`.
-/

set_option autoImplicit false

noncomputable section

namespace I1ETr

open Filter Topology Matrix I1BCalc
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## 1. Slopes with moving coefficients -/

section Slopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SmallLE.mul_tendsto {e a : ℝ → ℝ} {x₀ s a₀ : ℝ} (h : SmallLE e x₀ s) (hs : 0 ≤ s)
    (ha : Tendsto a (𝓝 x₀) (𝓝 a₀)) (ha₀ : 0 ≤ a₀) (he0 : ∀ x, 0 ≤ e x) :
    SmallLE (fun x => a x * e x) x₀ (a₀ * s) := by
  intro η hη
  set η₁ := min 1 (η / (a₀ + s + 2)) with hη₁
  have hη₁0 : 0 < η₁ := lt_min one_pos (by positivity)
  have hη₁1 : η₁ ≤ 1 := min_le_left _ _
  have hη₁2 : η₁ * (a₀ + s + 2) ≤ η := by
    have := min_le_right 1 (η / (a₀ + s + 2))
    rw [← hη₁] at this
    calc η₁ * (a₀ + s + 2) ≤ η / (a₀ + s + 2) * (a₀ + s + 2) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = η := div_mul_cancel₀ η (by positivity)
  have hlt : a₀ < a₀ + η₁ := by linarith only [hη₁0]
  filter_upwards [h η₁ hη₁0, ha.eventually (ge_mem_nhds hlt)] with x hx hax
  have hx0 := abs_nonneg (x - x₀)
  calc a x * e x ≤ (a₀ + η₁) * ((s + η₁) * |x - x₀|) :=
        mul_le_mul hax hx (he0 x) (by linarith only [ha₀, hη₁0])
    _ = (a₀ * s + η₁ * (a₀ + s + η₁)) * |x - x₀| := by ring
    _ ≤ (a₀ * s + η) * |x - x₀| := by
        refine mul_le_mul_of_nonneg_right ?_ hx0
        have hle : η₁ * (a₀ + s + η₁) ≤ η₁ * (a₀ + s + 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hη₁1]) hη₁0.le
        linarith only [hle, hη₁2]

omit [NormedSpace ℝ E] in
theorem tendsto_of_slopeLE {f : ℝ → E} {x₀ s : ℝ} (h : SlopeLE f x₀ s) :
    Tendsto f (𝓝 x₀) (𝓝 (f x₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg : Tendsto (fun x => (s + 1) * |x - x₀|) (𝓝 x₀) (𝓝 0) := by
    have h1 : Continuous fun x : ℝ => (s + 1) * |x - x₀| :=
      continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
    simpa only [sub_self, abs_zero, mul_zero] using h1.tendsto x₀
  exact squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) (h 1 one_pos) hg

omit [NormedSpace ℝ E] in
theorem tendsto_norm_of_slopeLE {f : ℝ → E} {x₀ s : ℝ} (h : SlopeLE f x₀ s) :
    Tendsto (fun x => ‖f x‖) (𝓝 x₀) (𝓝 ‖f x₀‖) :=
  (continuous_norm.tendsto _).comp (tendsto_of_slopeLE h)

omit [NormedSpace ℝ E] in
theorem slopeLE_of_le {f : ℝ → E} {e : ℝ → ℝ} {x₀ s : ℝ} (he : SmallLE e x₀ s)
    (h : ∀ᶠ x in 𝓝 x₀, ‖f x - f x₀‖ ≤ e x) : SlopeLE f x₀ s := by
  intro η hη
  filter_upwards [he η hη, h] with x h1 h2
  exact h2.trans h1

end Slopes

/-! ## 2. Slopes of the operations of (2.2) -/

section Ops

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- **Product rule for `[X, V]`**: slope `≤ 2‖V(x₀)‖s_X + 2‖X(x₀)‖s_V`. -/
theorem slopeLE_comm {X V : ℝ → Matrix k k ℂ} {x₀ sX sV : ℝ} (hX : SlopeLE X x₀ sX)
    (hV : SlopeLE V x₀ sV) (hsX : 0 ≤ sX) :
    SlopeLE (fun x => I1Shell.comm (X x) (V x)) x₀
      (2 * ‖V x₀‖ * sX + 2 * ‖X x₀‖ * sV) := by
  have h1 : SmallLE (fun x => (2 * ‖V x‖) * ‖X x - X x₀‖) x₀ (2 * ‖V x₀‖ * sX) :=
    SmallLE.mul_tendsto hX hsX ((tendsto_norm_of_slopeLE hV).const_mul 2) (by positivity)
      (fun x => norm_nonneg _)
  have h2 : SmallLE (fun x => (2 * ‖X x₀‖) * ‖V x - V x₀‖) x₀ (2 * ‖X x₀‖ * sV) :=
    SmallLE.const_mul (by positivity) hV
  refine slopeLE_of_le (h1.add h2) (Eventually.of_forall fun x => ?_)
  have e : I1Shell.comm (X x) (V x) - I1Shell.comm (X x₀) (V x₀) =
      I1Shell.comm (X x - X x₀) (V x) + I1Shell.comm (X x₀) (V x - V x₀) := by
    simp only [I1Shell.comm, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hcomm := I1Shell.norm_comm_le (X x - X x₀) (V x)
    have hmul : 2 * ‖X x - X x₀‖ * ‖V x‖ = 2 * ‖V x‖ * ‖X x - X x₀‖ := by ring
    rwa [hmul] at hcomm
  · exact I1Shell.norm_comm_le _ _

theorem slopeLE_antisym {V : ℝ → Matrix k k ℂ} {x₀ s : ℝ} (h : SlopeLE V x₀ s) :
    SlopeLE (fun x => I1Shell.antisym (V x)) x₀ s := by
  refine slopeLE_of_le h (Eventually.of_forall fun x => ?_)
  have e : I1Shell.antisym (V x) - I1Shell.antisym (V x₀) = I1Shell.antisym (V x - V x₀) := by
    simp only [I1Shell.antisym, conjTranspose_sub]
    rw [← smul_sub]
    congr 1
    abel
  rw [e]
  exact I1Shell.norm_antisym_le _

variable {c : Type*} [Fintype c] [DecidableEq c]

omit [Fintype k] [DecidableEq k] [Fintype c] in
theorem kron_sub (A B : Matrix k k ℂ) :
    A ⊗ₖ (1 : Matrix c c ℂ) - B ⊗ₖ (1 : Matrix c c ℂ) = (A - B) ⊗ₖ (1 : Matrix c c ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sub_apply, kroneckerMap_apply, sub_mul]

theorem slopeLE_kron {W : ℝ → Matrix k k ℂ} {x₀ s : ℝ} (h : SlopeLE W x₀ s) :
    SlopeLE (fun x => W x ⊗ₖ (1 : Matrix c c ℂ)) x₀ s := by
  refine slopeLE_of_le h (Eventually.of_forall fun x => ?_)
  rw [kron_sub]
  exact I1NRAux.norm_kronecker_one_le _

end Ops

/-! ## 3. The trace norm of a matrix and the partial evaluation -/

section Trace

variable {c : Type*} [Fintype c] [DecidableEq c]

/-- **The trace norm** of a matrix: `‖A‖₁ = sup{|tr(AX)| : ‖X‖ ≤ 1}` (`I1LipAux.trN`). -/
def trNm (A : Matrix c c ℂ) : ℝ := I1LipAux.trN (toEuclideanCLM (n := c) (𝕜 := ℂ) A)

theorem trNm_nonneg (A : Matrix c c ℂ) : 0 ≤ trNm A := I1LipAux.trN_nonneg _

theorem trace_eq_tr (A : Matrix c c ℂ) :
    I1LipAux.tr (toEuclideanCLM (n := c) (𝕜 := ℂ) A) = A.trace := by
  rw [I1LipAux.tr_apply, coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanLin_eq_toLin_orthonormal,
    Matrix.trace_toLin_eq]

theorem trNm_add_le (A B : Matrix c c ℂ) : trNm (A + B) ≤ trNm A + trNm B := by
  unfold trNm
  rw [map_add (toEuclideanCLM (n := c) (𝕜 := ℂ)) A B]
  exact I1LipAux.trN_add_le _ _

theorem trNm_le_card (A : Matrix c c ℂ) : trNm A ≤ Fintype.card c * ‖A‖ := by
  unfold trNm
  have h := I1LipAux.trN_le_finrank_mul (toEuclideanCLM (n := c) (𝕜 := ℂ) A)
  rwa [finrank_euclideanSpace, l2_opNorm_toEuclideanCLM] at h

theorem trNm_real_smul_le (r : ℝ) (A : Matrix c c ℂ) : trNm (r • A) ≤ |r| * trNm A := by
  unfold trNm
  have e : toEuclideanCLM (n := c) (𝕜 := ℂ) (r • A) = (r : ℂ) • toEuclideanCLM (n := c) (𝕜 := ℂ) A := by
    rw [← map_smul (toEuclideanCLM (n := c) (𝕜 := ℂ)) (r : ℂ) A]
    congr 1
  rw [e]
  refine (I1LipAux.trN_smul_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem norm_conj_unitary {U : Matrix c c ℂ} (hU : U ∈ unitaryGroup c ℂ) (M : Matrix c c ℂ) :
    ‖U * M * Uᴴ‖ = ‖M‖ := by
  have hU' : Uᴴ ∈ unitaryGroup c ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have h := I1NRAux.norm_unitary_conj hU' M
  rwa [conjTranspose_conjTranspose] at h

/-- `Σ_c |λ_c(D)| ≤ ‖D‖₁` for a Hermitian `D`. -/
theorem sum_abs_eig_le_trNm {D : Matrix c c ℂ} (hD : D.IsHermitian) :
    ∑ i, |hD.eigenvalues i| ≤ trNm D := by
  set U : Matrix c c ℂ := (hD.eigenvectorUnitary : Matrix c c ℂ) with hUdef
  have hU : U ∈ unitaryGroup c ℂ := hD.eigenvectorUnitary.2
  set w := hD.eigenvalues
  have hspec : D = U * diagonal (fun i => (w i : ℂ)) * Uᴴ := by
    have h := hD.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  set sg : c → ℝ := fun i => if 0 ≤ w i then 1 else -1
  have hsg : ∀ i, w i * sg i = |w i| := by
    intro i
    simp only [sg]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
  have hsg1 : ∀ i, |sg i| ≤ 1 := by
    intro i
    simp only [sg]
    split_ifs <;> simp only [abs_one, abs_neg, le_refl]
  set X : Matrix c c ℂ := U * diagonal (fun i => (sg i : ℂ)) * Uᴴ
  have hX : ‖X‖ ≤ 1 := by
    rw [norm_conj_unitary hU, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hsg1 i
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have htr : (D * X).trace = ((∑ i, |w i| : ℝ) : ℂ) := by
    rw [hspec]
    have e : U * diagonal (fun i => (w i : ℂ)) * Uᴴ * (U * diagonal (fun i => (sg i : ℂ)) * Uᴴ) =
        U * (diagonal (fun i => ((w i * sg i : ℝ) : ℂ)) * Uᴴ) := by
      have e2 : U * diagonal (fun i => (w i : ℂ)) * Uᴴ * (U * diagonal (fun i => (sg i : ℂ)) * Uᴴ) =
          U * diagonal (fun i => (w i : ℂ)) * (Uᴴ * U) * diagonal (fun i => (sg i : ℂ)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [e2, hUU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal, Matrix.mul_assoc]
      congr 3
      funext i
      push_cast
      ring
    rw [e, trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one, trace_diagonal]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, hsg]
  have h := I1LipAux.le_trN (toEuclideanCLM (n := c) (𝕜 := ℂ) D)
    (X := toEuclideanCLM (n := c) (𝕜 := ℂ) X) (by rwa [l2_opNorm_toEuclideanCLM])
  rw [← map_mul (toEuclideanCLM (n := c) (𝕜 := ℂ)) D X, trace_eq_tr, htr, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)] at h
  exact h

/-- **Item (d) of the proof of (S3)**: `‖pev D Y‖ ≤ ‖D‖₁‖Y‖` for a Hermitian `D`. -/
theorem norm_pev_le_trNm {m : Type*} [Fintype m] [DecidableEq m] {D : Matrix c c ℂ}
    (hD : D.IsHermitian) (Y : Matrix (m × c) (m × c) ℂ) :
    ‖I1NRAux.pev D Y‖ ≤ trNm D * ‖Y‖ := by
  set U : Matrix c c ℂ := (hD.eigenvectorUnitary : Matrix c c ℂ)
  have hU : U ∈ unitaryGroup c ℂ := hD.eigenvectorUnitary.2
  have hspec : D = U * diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hD.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hp := I1NRAux.pev_eq_sum U (fun i => (hD.eigenvalues i : ℂ)) Y
  rw [← hspec] at hp
  rw [hp]
  calc ‖∑ i, (hD.eigenvalues i : ℂ) • I1NRAux.pevVec (fun a => U a i) Y‖
      ≤ ∑ i, ‖(hD.eigenvalues i : ℂ) • I1NRAux.pevVec (fun a => U a i) Y‖ := norm_sum_le _ _
    _ ≤ ∑ i, |hD.eigenvalues i| * ‖Y‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (I1NRAux.norm_pevVec_le (I1NRAux.col_unit hU i) Y)
          (abs_nonneg _)
    _ = (∑ i, |hD.eigenvalues i|) * ‖Y‖ := by rw [Finset.sum_mul]
    _ ≤ trNm D * ‖Y‖ := mul_le_mul_of_nonneg_right (sum_abs_eig_le_trNm hD) (norm_nonneg _)

/-- `x ↦ ‖ρ(x) − ρ(x₀)‖₁` has slope `‖ρ′‖₁` where `ρ` is differentiable. -/
theorem smallLE_trNm {ρ : ℝ → Matrix c c ℂ} {ρ' : Matrix c c ℂ} {x₀ : ℝ}
    (hρ : HasDerivAt ρ ρ' x₀) : SmallLE (fun x => trNm (ρ x - ρ x₀)) x₀ (trNm ρ') := by
  intro η hη
  have hc : (0 : ℝ) < Fintype.card c + 1 := by positivity
  have h := (hasDerivAt_iff_isLittleO.mp hρ).def (div_pos hη hc)
  filter_upwards [h] with x hx
  have e : ρ x - ρ x₀ = (x - x₀) • ρ' + (ρ x - ρ x₀ - (x - x₀) • ρ') := by abel
  rw [e]
  refine (trNm_add_le _ _).trans ?_
  have h1 := trNm_real_smul_le (x - x₀) ρ'
  have h2 := trNm_le_card (ρ x - ρ x₀ - (x - x₀) • ρ')
  rw [Real.norm_eq_abs] at hx
  have h3 : (Fintype.card c : ℝ) * ‖ρ x - ρ x₀ - (x - x₀) • ρ'‖ ≤ η * |x - x₀| := by
    calc (Fintype.card c : ℝ) * ‖ρ x - ρ x₀ - (x - x₀) • ρ'‖
        ≤ (Fintype.card c + 1) * (η / (Fintype.card c + 1) * |x - x₀|) := by
          gcongr
          linarith
      _ = η * |x - x₀| := by field_simp
  have hexp : (trNm ρ' + η) * |x - x₀| = |x - x₀| * trNm ρ' + η * |x - x₀| := by ring
  linarith only [h1, h2, h3, hexp]

/-- **The partial evaluation by a moving state**: slope `≤ ‖ρ′‖₁‖Y(x₀)‖ + s_Y`. -/
theorem slopeLE_pev {m : Type*} [Fintype m] [DecidableEq m] {ρ : ℝ → Matrix c c ℂ}
    {ρ' : Matrix c c ℂ} {Y : ℝ → Matrix (m × c) (m × c) ℂ} {x₀ sY : ℝ}
    (hρd : ∀ x, I1NRAux.IsDensity (ρ x)) (hρ : HasDerivAt ρ ρ' x₀) (hY : SlopeLE Y x₀ sY) :
    SlopeLE (fun x => I1NRAux.pev (ρ x) (Y x)) x₀ (‖Y x₀‖ * trNm ρ' + sY) := by
  have h1 : SmallLE (fun x => ‖Y x‖ * trNm (ρ x - ρ x₀)) x₀ (‖Y x₀‖ * trNm ρ') :=
    SmallLE.mul_tendsto (smallLE_trNm hρ) (trNm_nonneg _) (tendsto_norm_of_slopeLE hY)
      (norm_nonneg _) (fun x => trNm_nonneg _)
  refine slopeLE_of_le (h1.add hY) (Eventually.of_forall fun x => ?_)
  have hH : ∀ x, (ρ x - ρ x₀).IsHermitian := fun x =>
    ((hρd x).1.isHermitian).sub (hρd x₀).1.isHermitian
  have e : I1NRAux.pev (ρ x) (Y x) - I1NRAux.pev (ρ x₀) (Y x₀) =
      I1NRAux.pev (ρ x - ρ x₀) (Y x) + I1NRAux.pev (ρ x₀) (Y x - Y x₀) := by
    ext i j
    simp only [I1NRAux.pev, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (I1NRAux.norm_pev_le (hρd x₀) _))
  rw [mul_comm]
  exact norm_pev_le_trNm (hH x) _

end Trace

end I1ETr
