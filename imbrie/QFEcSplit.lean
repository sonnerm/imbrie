import imbrie.QFEcPassW
import imbrie.I1RLDefs
import imbrie.I1WRun
import imbrie.QULocNF
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvItem
import imbrie.QUNvNF
import imbrie.QUNvRun

/-! # QFEcSplit · the split of the completed pass is a contraction on moves (round four, `engcore`, task ec4-split)

QA workflow, round four, track `engcore`, truth-check of the `split` field of `QPS2.PassMod` inside
`QFEcPassW.PRes`. New file; no existing file edited.

**Question.** In the frozen engine (`QFEcFrz.Inv`) atoms and records share ONE envelope constant `W`. A short
principal `i` is promoted to an atom with operator `π.gd i = I1WTRun.splitT par X F gt (operator of record i)`
(`I1WTRun.compPrimT_gd`). Does the linear part of the split expand moves?

**Answer: no.** `splitT par X F gt` is linear (`splitT_add`, `splitT_sub`, `splitT_smul`) and a contraction in
operator norm (`norm_splitT_le`, `norm_splitT_sub_le`) under two hypotheses:
* `PsiPD par.ψ`: `ψ` is a positive-definite function (every matrix `ψ(a_i − a_j)` is positive semidefinite);
* `GateRange F gt`: every stored gate `χ_B` lies in `[0, 1]`.
Both hold for the parameters of the top theorem: `psiPD_fpT` (`QPConstEx.fpT.ψ = I1FInst.psi0`, the triangle
`max(0, 1 − |x|)`, is the overlap length of two unit windows, a Gram matrix in `L²(ℝ)`), `fpT_gate`
(`ϑ = I1GateDer.cutoff` has values in `[0, 1]`), and `gateAll_rA`, `gateAll_rB` (the gates along a provider run
are `(1, 0)` at the start and values of `ϑ` afterwards). No hypothesis on the tables is needed (`adFun K = 0`
for a table that is not Hermitian).

* §1 matrices: `schur_gram_le` (a Schur multiplier by a Gram matrix with unit diagonal is a contraction: it is
  `V^* (W ⊗ 1) V` with `V` an isometry), `schur_psd_le`.
* §2 `PsiPD`, `calcR_colQ` (the calculus of `ad K` is a Schur multiplier in the eigenframe; proof as in
  `QBPsi.calcR_colQ`, which is not compiled in this tree), **`norm_adFun_le`**.
* §3 **`psiPD_psi0`**, `psiPD_fpT`.
* §4 `norm_pinch_le` (the partial pinching `I1FTens.pinch F`; `PX.NormR.norm_pinch_le` is the FULL diagonal
  pinching `PX.pinch`, a different map), `norm_tau_le`.
* §5 linearity and the bound: `Tcore_add/smul/sub`, `Tlist_add/smul/sub`, `TmapL_add/smul/sub`,
  `splitT_add/smul/sub`; `norm_Tcore_le`, `norm_Tlist_le`, `norm_TmapL_le`, **`norm_splitT_le`**,
  **`norm_splitT_sub_le`**.
* §6 gates: `GateRange`, `GateAll`, `gateAll_setGates`, `gateAll_rA`, `gateAll_rB`, `fpT_gate`.
* §7 the split field: `splitPar` (the parameter term: the SAME operator through the two splits), `gd_sub_le`,
  `splitPar_eq_zero` (equal frames and equal cores), **`split_field`**, `split_field_bds` (the `split` field of
  `QPS2.PassMod` at the columns of `QFEcPassW.PRes` with `cd = uo + pt`), `twoRun_split`, `env_add`,
  `cd_le_env` (the promoted atom's coefficient fits the envelope at `W + δ` when the parameter column fits
  the envelope at `δ`: the split costs NO multiplicative constant).
* §8 locality: `Tlist_id`, `Tlist_filter` (only the cores whose guard meets a saturated support act).
* §9 `ParSplit`, `splitT_of_parSplit`: at equal state and register the split reads the sample only through
  `ψ` and the gates `(χ_B, g_B)` of the register cores meeting `Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator ComplexOrder Kronecker
open Finset

namespace QFEcSplit

open MBL Matrix ImbrieModel PX.PW I1RLDefs I1WRun QUNear QUNv QULocNF

/-! ## 1. Schur multipliers by Gram matrices -/

section Mat
variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

theorem norm_one_le_one : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg (1 : Matrix n n ℂ)]

/-- A matrix with `V^* V = 1` has operator norm at most one (rectangular). -/
theorem norm_le_one_of_isometry {m : Type*} [Fintype m] [DecidableEq m] (V : Matrix m n ℂ)
    (h : Vᴴ * V = 1) : ‖V‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self V
  rw [h] at h1
  have h2 := norm_one_le_one (n := n)
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg V]

/-- `‖V^* A V‖ ≤ ‖A‖` for `‖V‖ ≤ 1` (rectangular). -/
theorem norm_sandwich_le {m : Type*} [Fintype m] [DecidableEq m] {V : Matrix m n ℂ} (hV : ‖V‖ ≤ 1)
    (A : Matrix m m ℂ) : ‖Vᴴ * A * V‖ ≤ ‖A‖ := by
  have h1 : ‖Vᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hV
  have h2 : ‖Vᴴ * A‖ ≤ ‖A‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc ‖Vᴴ‖ * ‖A‖ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖A‖ := one_mul _
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  calc ‖Vᴴ * A‖ * ‖V‖ ≤ ‖A‖ * 1 := mul_le_mul h2 hV (norm_nonneg _) (norm_nonneg _)
    _ = ‖A‖ := mul_one _

/-- Conjugation by a unitary does not increase the norm (both orders). -/
theorem norm_unitary_conj {V : Matrix n n ℂ} (h : star V * V = 1) (h' : V * star V = 1)
    (A : Matrix n n ℂ) : ‖star V * A * V‖ ≤ ‖A‖ ∧ ‖V * A * star V‖ ≤ ‖A‖ := by
  rw [star_eq_conjTranspose] at h h' ⊢
  refine ⟨norm_sandwich_le (norm_le_one_of_isometry V h) A, ?_⟩
  have h3 : ‖Vᴴ‖ ≤ 1 :=
    norm_le_one_of_isometry Vᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact h')
  have h4 := norm_sandwich_le h3 A
  rwa [Matrix.conjTranspose_conjTranspose] at h4

/-- The isometry of a Gram family: `e_j ↦ e_j ⊗ conj (B · j)`. -/
def gramV (B : κ → n → ℂ) : Matrix (n × κ) n ℂ :=
  Matrix.of fun p j => if p.1 = j then star (B p.2 j) else 0

theorem gramV_isometry (B : κ → n → ℂ) (h1 : ∀ j, ∑ k, B k j * star (B k j) = 1) :
    (gramV B)ᴴ * gramV B = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, ← h1 i]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, gramV, Matrix.of_apply, ite_true, star_star]
    · rw [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [gramV, Matrix.of_apply, ite_eq_right hij, mul_zero]
  · intro a _ ha
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, gramV, Matrix.of_apply, ite_eq_right ha, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem gramV_conj (B : κ → n → ℂ) (W : Matrix n n ℂ) :
    (gramV B)ᴴ * (W ⊗ₖ (1 : Matrix κ κ ℂ)) * gramV B =
      Matrix.of fun i j => (∑ k, B k i * star (B k j)) * W i j := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single l]
      · simp only [Matrix.conjTranspose_apply, gramV, Matrix.of_apply, ite_true, star_star,
          Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
        ring
      · intro k _ hk
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ l) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, gramV, Matrix.of_apply, ite_eq_right ha, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [gramV, Matrix.of_apply, ite_eq_right hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **A Schur multiplier by a Gram matrix with unit diagonal is a contraction in operator norm**:
`M ∘ W = V^* (W ⊗ 1) V` with `V` an isometry. -/
theorem schur_gram_le (B : κ → n → ℂ) (h1 : ∀ j, ∑ k, B k j * star (B k j) = 1) (W : Matrix n n ℂ) :
    ‖(Matrix.of fun i j => (∑ k, B k i * star (B k j)) * W i j : Matrix n n ℂ)‖ ≤ ‖W‖ := by
  rw [← gramV_conj]
  exact (norm_sandwich_le (norm_le_one_of_isometry _ (gramV_isometry B h1)) _).trans
    (TC.norm_kronOne_le W)

end Mat

/-- A Schur multiplier by a positive semidefinite matrix with unit diagonal is a contraction. -/
theorem schur_psd_le {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.PosSemidef)
    (h1 : ∀ i, M i i = 1) (W : Matrix n n ℂ) :
    ‖(Matrix.of fun i j => M i j * W i j : Matrix n n ℂ)‖ ≤ ‖W‖ := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
  have hM' : ∀ i j, M i j = ∑ k, v k i * star (v k j) := by
    intro i j
    rw [hv, Matrix.sum_apply]
    rfl
  have hB : ∀ j, ∑ k, v k j * star (v k j) = 1 := fun j => by rw [← hM', h1]
  have e : (Matrix.of fun i j => M i j * W i j : Matrix n n ℂ) =
      Matrix.of fun i j => (∑ k, v k i * star (v k j)) * W i j := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, hM' i j]
  rw [e]
  exact schur_gram_le v hB W

/-! ## 2. Positive-definite `ψ` and the calculus of `ad K` -/

/-- **`ψ` is a positive-definite function**: every matrix `ψ(a_i − a_j)` is positive semidefinite. (The
characteristic function of a finite positive measure has this property; for a continuous `ψ` it is equivalent
to it, Bochner.) -/
def PsiPD (ψ : ℝ → ℝ) : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (a : n → ℝ),
    (Matrix.of fun i j => ((ψ (a i - a j) : ℝ) : ℂ) : Matrix n n ℂ).PosSemidef

section Calc
variable {n : Type} [Fintype n] [DecidableEq n]

theorem colQ_eq (V : Matrix n n ℂ) (i : n) :
    I1FCalc.colQ V i = V * Matrix.single i i 1 * star V := by
  rw [Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.mulVec_single_one, Matrix.single_one_vecMul]
  rfl

/-- The calculus `φ(ad K)` in the frame of `v` is a Schur multiplier in that frame (the proof of
`QBPsi.calcR_colQ`, restated here because `QBPsi` is not compiled in this tree). -/
theorem calcR_colQ (v : Matrix n n ℂ) (lam : n → ℝ) (φ : ℝ → ℂ) (W : Matrix n n ℂ) :
    I1FCalc.calcR (I1FCalc.colQ v) lam φ W =
      v * (Matrix.of fun i j => φ (lam i - lam j) * (star v * W * v) i j) * star v := by
  have key : ∀ i j, I1FCalc.colQ v i * W * I1FCalc.colQ v j =
      v * Matrix.single i j ((star v * W * v) i j) * star v := by
    intro i j
    rw [colQ_eq, colQ_eq]
    have h : v * single i i 1 * star v * W * (v * single j j 1 * star v) =
        v * (single i i 1 * (star v * W * v) * single j j 1) * star v := by
      simp only [Matrix.mul_assoc]
    rw [h, Matrix.single_mul_mul_single, one_mul, mul_one]
  unfold I1FCalc.calcR
  simp only [key]
  conv_rhs => rw [Matrix.matrix_eq_sum_single
    (Matrix.of fun i j => φ (lam i - lam j) * (star v * W * v) i j)]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : single i j (φ (lam i - lam j) * (star v * W * v) i j) =
      φ (lam i - lam j) • single i j ((star v * W * v) i j) := by
    rw [Matrix.smul_single, smul_eq_mul]
  rw [hs, Matrix.mul_smul, Matrix.smul_mul]

/-- **`ψ(ad K / g)` is a contraction in operator norm for a positive-definite `ψ` with `ψ 0 = 1`**: every
`K` (for a `K` that is not Hermitian `adFun` is `0`), every `g` (`g = 0` included: the identity). -/
theorem norm_adFun_le {ψ : ℝ → ℝ} (hψ : PsiPD ψ) (h0 : ψ 0 = 1) (K : Matrix n n ℂ) (g : ℝ)
    (X : Matrix n n ℂ) : ‖I1FCalc.adFun K (fun x => ((ψ (x / g) : ℝ) : ℂ)) X‖ ≤ ‖X‖ := by
  by_cases hK : K.IsHermitian
  · have hA : I1FCalc.adFun K (fun x => ((ψ (x / g) : ℝ) : ℂ)) X =
        I1FCalc.calcR (I1FCalc.colQ (hK.eigenvectorUnitary : Matrix n n ℂ)) hK.eigenvalues
          (fun x => ((ψ (x / g) : ℝ) : ℂ)) X := by
      simp only [I1FCalc.adFun, hK, ↓reduceDIte]
      rfl
    have hvv : star (hK.eigenvectorUnitary : Matrix n n ℂ) * (hK.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_star_mul_self hK.eigenvectorUnitary
    have hvv' : (hK.eigenvectorUnitary : Matrix n n ℂ) * star (hK.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Unitary.coe_mul_star_self hK.eigenvectorUnitary
    have hS : ‖(Matrix.of fun i j => (fun x : ℝ => ((ψ (x / g) : ℝ) : ℂ))
          (hK.eigenvalues i - hK.eigenvalues j) *
          (star (hK.eigenvectorUnitary : Matrix n n ℂ) * X * (hK.eigenvectorUnitary : Matrix n n ℂ)) i j :
          Matrix n n ℂ)‖ ≤
        ‖star (hK.eigenvectorUnitary : Matrix n n ℂ) * X * (hK.eigenvectorUnitary : Matrix n n ℂ)‖ := by
      have e : (Matrix.of fun i j => (fun x : ℝ => ((ψ (x / g) : ℝ) : ℂ))
          (hK.eigenvalues i - hK.eigenvalues j) *
          (star (hK.eigenvectorUnitary : Matrix n n ℂ) * X * (hK.eigenvectorUnitary : Matrix n n ℂ)) i j :
          Matrix n n ℂ) =
          Matrix.of fun i j =>
            (Matrix.of fun i j => ((ψ (hK.eigenvalues i / g - hK.eigenvalues j / g) : ℝ) : ℂ) :
              Matrix n n ℂ) i j *
            (star (hK.eigenvectorUnitary : Matrix n n ℂ) * X * (hK.eigenvectorUnitary : Matrix n n ℂ)) i j := by
        ext i j
        simp only [Matrix.of_apply, sub_div]
      rw [e]
      refine schur_psd_le (hψ n fun i => hK.eigenvalues i / g) (fun i => ?_) _
      rw [Matrix.of_apply, sub_self, h0, Complex.ofReal_one]
    rw [hA, calcR_colQ]
    exact ((norm_unitary_conj hvv hvv' _).2.trans hS).trans (norm_unitary_conj hvv hvv' X).1
  · have h0' : I1FCalc.adFun K (fun x => ((ψ (x / g) : ℝ) : ℂ)) X = 0 := by
      simp only [I1FCalc.adFun, hK, ↓reduceDIte]
    rw [h0', norm_zero]
    exact norm_nonneg _

end Calc

/-! ## 3. The triangle `ψ` of the top theorem is positive definite -/

/-- The triangle is the overlap length of two unit windows. -/
theorem psi0_eq_vol (a b : ℝ) :
    I1FInst.psi0 (a - b) = MeasureTheory.volume.real (Set.Ioc a (a + 1) ∩ Set.Ioc b (b + 1)) := by
  rw [Set.Ioc_inter_Ioc, Real.volume_real_Ioc]
  unfold I1FInst.psi0
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left (by linarith : a + 1 ≤ b + 1), abs_of_nonpos (by linarith),
      max_comm]
    congr 1
    ring
  · rw [max_eq_left h, min_eq_right (by linarith : b + 1 ≤ a + 1), abs_of_nonneg (by linarith),
      max_comm]
    congr 1
    ring

/-- **The triangle `ψ(x) = max(0, 1 − |x|)` is positive definite**: `ψ(a_i − a_j)` is the Gram matrix in
`L²(ℝ)` of the indicators of the unit windows `(a_i, a_i + 1]`. -/
theorem psiPD_psi0 : PsiPD I1FInst.psi0 := by
  intro n _ _ a
  have hm : ∀ i, MeasurableSet (Set.Ioc (a i) (a i + 1)) := fun i => measurableSet_Ioc
  have hf : ∀ i, MeasureTheory.volume (Set.Ioc (a i) (a i + 1)) ≠ ⊤ := fun i => by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have h := Matrix.posSemidef_gram ℂ
    (fun i => MeasureTheory.indicatorConstLp 2 (hm i) (hf i) (1 : ℂ))
  have e : (Matrix.of fun i j => ((I1FInst.psi0 (a i - a j) : ℝ) : ℂ) : Matrix n n ℂ) =
      Matrix.gram ℂ (fun i => MeasureTheory.indicatorConstLp 2 (hm i) (hf i) (1 : ℂ)) := by
    ext i j
    rw [Matrix.gram_apply,
      MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one (hm i) (hm j) (hf i) (hf j),
      Matrix.of_apply, psi0_eq_vol]
    rfl
  rw [e]
  exact h

/-- **The `ψ` of the top theorem's filter parameters is positive definite** (`QPConstEx.fpT.ψ` is
`I1FInst.psi0`; `QUConst.qStar.par1 = QPConstEx.fpT`). -/
theorem psiPD_fpT : PsiPD QPConstEx.fpT.ψ := psiPD_psi0

/-! ## 4. The pinching and the conditional expectation -/

section Op
variable {L : ℕ}

/-- The restriction of a configuration to `F` (`0` off `F`). -/
def projF (F : Finset (Fin L)) (s : Config L) : Config L := fun j => if j ∈ F then s j else 0

theorem projF_eq_iff (F : Finset (Fin L)) (s t : Config L) :
    projF F s = projF F t ↔ ∀ j ∈ F, s j = t j := by
  constructor
  · intro h j hj
    have h1 := congrFun h j
    unfold projF at h1
    rwa [ite_eq_left hj, ite_eq_left hj] at h1
  · intro h
    funext j
    unfold projF
    by_cases hj : j ∈ F
    · rw [ite_eq_left hj, ite_eq_left hj]
      exact h j hj
    · rw [ite_eq_right hj, ite_eq_right hj]

/-- The Gram family of the pinching: `B c s = 1` iff `c` is the restriction of `s` to `F`. -/
def pinB (F : Finset (Fin L)) : Config L → Config L → ℂ := fun c s => if c = projF F s then 1 else 0

theorem pinB_sum (F : Finset (Fin L)) (s t : Config L) :
    ∑ c, pinB F c s * star (pinB F c t) = if projF F s = projF F t then 1 else 0 := by
  rw [Finset.sum_eq_single (projF F s)]
  · unfold pinB
    rw [ite_eq_left rfl, one_mul]
    by_cases h : projF F s = projF F t
    · rw [ite_eq_left h, star_one]
    · rw [ite_eq_right h, star_zero]
  · intro c _ hc
    unfold pinB
    rw [ite_eq_right hc, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem pinch_eq_gram (F : Finset (Fin L)) (A : Op L) :
    I1FTens.pinch F A =
      Matrix.of fun s t => (∑ c, pinB F c s * star (pinB F c t)) * A s t := by
  ext s t
  rw [I1FTens.pinch_apply, Matrix.of_apply, pinB_sum]
  by_cases h : ∀ j ∈ F, s j = t j
  · rw [ite_eq_left h, ite_eq_left ((projF_eq_iff F s t).mpr h), one_mul]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((projF_eq_iff F s t).mp h')), zero_mul]

/-- **The partial pinching `𝒵_F` is a contraction in operator norm.** -/
theorem norm_pinch_le (F : Finset (Fin L)) (A : Op L) : ‖I1FTens.pinch F A‖ ≤ ‖A‖ := by
  rw [pinch_eq_gram]
  refine schur_gram_le (pinB F) (fun t => ?_) A
  rw [pinB_sum, ite_eq_left rfl]

/-- **`τ_X` is a contraction in operator norm** (`Anderson.norm_localize_compl_le`). -/
theorem norm_tau_le (X : Finset (Fin L)) (A : Op L) : ‖I1FTens.tau X A‖ ≤ ‖A‖ :=
  Anderson.norm_localize_compl_le X A

/-! ## 5. Linearity and the norm of the split -/

theorem adFun_add (K : Op L) (φ : ℝ → ℂ) (X Y : Op L) :
    I1FCalc.adFun K φ (X + Y) = I1FCalc.adFun K φ X + I1FCalc.adFun K φ Y := by
  unfold I1FCalc.adFun
  split_ifs with hK
  · exact I1FCalc.calcR_add _ φ X Y
  · rw [add_zero]

theorem adFun_smul (K : Op L) (φ : ℝ → ℂ) (c : ℂ) (X : Op L) :
    I1FCalc.adFun K φ (c • X) = c • I1FCalc.adFun K φ X := by
  unfold I1FCalc.adFun
  split_ifs with hK
  · exact I1FCalc.calcR_smul _ φ c X
  · rw [smul_zero]

variable (par : I1FRun.Params)

/-- `T_B` is additive (`adFun_add`: `I1FCalc.calcR_add`; `I1FTens.tau_add`). -/
theorem Tcore_add (P : I1FRun.Core L) (X Y : Op L) :
    I1FRun.Tcore par P (X + Y) = I1FRun.Tcore par P X + I1FRun.Tcore par P Y := by
  unfold I1FRun.Tcore
  rw [adFun_add, I1FTens.tau_add, smul_add, smul_add]
  abel

theorem Tcore_smul (P : I1FRun.Core L) (c : ℂ) (X : Op L) :
    I1FRun.Tcore par P (c • X) = c • I1FRun.Tcore par P X := by
  unfold I1FRun.Tcore
  rw [adFun_smul, I1FTens.tau_smul, smul_add, smul_comm (P.χ : ℂ) c, smul_comm ((1 - P.χ : ℝ) : ℂ) c]

theorem Tcore_sub (P : I1FRun.Core L) (X Y : Op L) :
    I1FRun.Tcore par P (X - Y) = I1FRun.Tcore par P X - I1FRun.Tcore par P Y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y, Tcore_add, Tcore_smul, neg_one_smul, ← sub_eq_add_neg]

theorem Tlist_add : ∀ (cl : List (I1FRun.Core L)) (X Y : Op L),
    I1FRun.Tlist par cl (X + Y) = I1FRun.Tlist par cl X + I1FRun.Tlist par cl Y
  | [], _, _ => rfl
  | P :: Ps, X, Y => by
    show I1FRun.Tlist par Ps (I1FRun.Tcore par P (X + Y)) = _
    rw [Tcore_add]
    exact Tlist_add Ps _ _

theorem Tlist_smul : ∀ (cl : List (I1FRun.Core L)) (c : ℂ) (X : Op L),
    I1FRun.Tlist par cl (c • X) = c • I1FRun.Tlist par cl X
  | [], _, _ => rfl
  | P :: Ps, c, X => by
    show I1FRun.Tlist par Ps (I1FRun.Tcore par P (c • X)) = _
    rw [Tcore_smul]
    exact Tlist_smul Ps _ _

theorem Tlist_sub : ∀ (cl : List (I1FRun.Core L)) (X Y : Op L),
    I1FRun.Tlist par cl (X - Y) = I1FRun.Tlist par cl X - I1FRun.Tlist par cl Y
  | [], _, _ => rfl
  | P :: Ps, X, Y => by
    show I1FRun.Tlist par Ps (I1FRun.Tcore par P (X - Y)) = _
    rw [Tcore_sub]
    exact Tlist_sub Ps _ _

theorem TmapL_add (cl : List (I1FRun.Core L)) (X Y : Op L) :
    I1TCover.TmapL par cl (X + Y) = I1TCover.TmapL par cl X + I1TCover.TmapL par cl Y := by
  unfold I1TCover.TmapL
  rw [I1FTens.pinch_add, Tlist_add]

theorem TmapL_smul (cl : List (I1FRun.Core L)) (c : ℂ) (X : Op L) :
    I1TCover.TmapL par cl (c • X) = c • I1TCover.TmapL par cl X := by
  unfold I1TCover.TmapL
  rw [I1FTens.pinch_smul, Tlist_smul]

theorem TmapL_sub (cl : List (I1FRun.Core L)) (X Y : Op L) :
    I1TCover.TmapL par cl (X - Y) = I1TCover.TmapL par cl X - I1TCover.TmapL par cl Y := by
  unfold I1TCover.TmapL
  rw [I1FTens.pinch_sub, Tlist_sub]

/-- **The split is additive in the operator.** -/
theorem splitT_add (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (V V' : Op L) :
    I1WTRun.splitT par X F gt (V + V') =
      I1WTRun.splitT par X F gt V + I1WTRun.splitT par X F gt V' := by
  unfold I1WTRun.splitT I1OpPhys.phys
  rw [mul_add, add_mul, TmapL_add, mul_add, add_mul]

theorem splitT_smul (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (c : ℂ) (V : Op L) :
    I1WTRun.splitT par X F gt (c • V) = c • I1WTRun.splitT par X F gt V := by
  unfold I1WTRun.splitT I1OpPhys.phys
  rw [Matrix.mul_smul, Matrix.smul_mul, TmapL_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The split commutes with subtraction in the operator**: at fixed frame, cores and gates the move of
the split is the split of the move. -/
theorem splitT_sub (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (V V' : Op L) :
    I1WTRun.splitT par X F gt (V - V') =
      I1WTRun.splitT par X F gt V - I1WTRun.splitT par X F gt V' := by
  unfold I1WTRun.splitT I1OpPhys.phys
  rw [mul_sub, sub_mul, TmapL_sub, mul_sub, sub_mul]

variable {par}

/-- **`T_B = χ_B ψ(ad K/g) + (1 − χ_B) τ_B` is a contraction** for a positive-definite `ψ` and a gate in
`[0, 1]` (no hypothesis on the table). -/
theorem norm_Tcore_le (hψ : PsiPD par.ψ) (P : I1FRun.Core L) (hχ : 0 ≤ P.χ ∧ P.χ ≤ 1) (W : Op L) :
    ‖I1FRun.Tcore par P W‖ ≤ ‖W‖ := by
  have h1 := norm_adFun_le hψ par.ψ_zero P.K P.g W
  have h2 := norm_tau_le P.B W
  have a1 : ‖(P.χ : ℂ) • I1FCalc.adFun P.K (fun x => ((par.ψ (x / P.g) : ℝ) : ℂ)) W‖ ≤ P.χ * ‖W‖ := by
    rw [TC.norm_ofReal_smul, abs_of_nonneg hχ.1]
    exact mul_le_mul_of_nonneg_left h1 hχ.1
  have a2 : ‖((1 - P.χ : ℝ) : ℂ) • I1FTens.tau P.B W‖ ≤ (1 - P.χ) * ‖W‖ := by
    rw [TC.norm_ofReal_smul, abs_of_nonneg (by linarith [hχ.2])]
    exact mul_le_mul_of_nonneg_left h2 (by linarith [hχ.2])
  have a3 := norm_add_le ((P.χ : ℂ) • I1FCalc.adFun P.K (fun x => ((par.ψ (x / P.g) : ℝ) : ℂ)) W)
    (((1 - P.χ : ℝ) : ℂ) • I1FTens.tau P.B W)
  show ‖(P.χ : ℂ) • I1FCalc.adFun P.K (fun x => ((par.ψ (x / P.g) : ℝ) : ℂ)) W +
    ((1 - P.χ : ℝ) : ℂ) • I1FTens.tau P.B W‖ ≤ ‖W‖
  linarith

theorem norm_Tlist_le (hψ : PsiPD par.ψ) : ∀ (cl : List (I1FRun.Core L)),
    (∀ P ∈ cl, 0 ≤ P.χ ∧ P.χ ≤ 1) → ∀ W : Op L, ‖I1FRun.Tlist par cl W‖ ≤ ‖W‖
  | [], _, W => le_rfl
  | P :: Ps, h, W => by
    show ‖I1FRun.Tlist par Ps (I1FRun.Tcore par P W)‖ ≤ ‖W‖
    exact (norm_Tlist_le hψ Ps (fun Q hQ => h Q (List.mem_cons_of_mem P hQ)) _).trans
      (norm_Tcore_le hψ P (h P List.mem_cons_self) W)

theorem norm_TmapL_le (hψ : PsiPD par.ψ) (cl : List (I1FRun.Core L))
    (h : ∀ P ∈ cl, 0 ≤ P.χ ∧ P.χ ≤ 1) (W : Op L) : ‖I1TCover.TmapL par cl W‖ ≤ ‖W‖ := by
  unfold I1TCover.TmapL
  exact (norm_Tlist_le hψ cl h _).trans (norm_pinch_le _ W)

/-! ## 6. Gates -/

/-- The stored gates of the register's cores lie in `[0, 1]`. -/
def GateRange (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) : Prop :=
  ∀ Pc ∈ F.cores, 0 ≤ (gt Pc.iv).1 ∧ (gt Pc.iv).1 ≤ 1

/-- Every stored gate lies in `[0, 1]`. -/
def GateAll (gt : PP.Iv → ℝ × ℝ) : Prop := ∀ iv, 0 ≤ (gt iv).1 ∧ (gt iv).1 ≤ 1

theorem GateAll.range {gt : PP.Iv → ℝ × ℝ} (h : GateAll gt) (F : PP.Reg) : GateRange F gt :=
  fun Pc _ => h Pc.iv

theorem coreList_gate {X : PX.State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} (h : GateRange F gt) :
    ∀ P ∈ I1TCover.coreList X F gt, 0 ≤ P.χ ∧ P.χ ≤ 1 := by
  intro P hP
  unfold I1TCover.coreList at hP
  obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.mp hP
  exact h Pc (I1TCover.mem_regIn.mp hPc).1

/-- **HEADLINE. The split of the completed pass is a contraction in operator norm**: positive-definite `ψ`,
gates in `[0, 1]`; every state, register and operator. -/
theorem norm_splitT_le (hψ : PsiPD par.ψ) (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (hg : GateRange F gt) (V : Op L) : ‖I1WTRun.splitT par X F gt V‖ ≤ ‖V‖ := by
  have hS := norm_unitary_conj (I1VFrame.S_star_mul X) (I1VFrame.S_mul_star X)
  have hp : ‖I1OpPhys.phys X V‖ ≤ ‖V‖ := (hS V).1
  unfold I1WTRun.splitT
  exact ((hS _).2.trans (norm_TmapL_le hψ _ (coreList_gate hg) _)).trans hp

/-- **HEADLINE. The split is `1`-Lipschitz in the operator** at fixed frame, cores and gates. -/
theorem norm_splitT_sub_le (hψ : PsiPD par.ψ) (X : PX.State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (hg : GateRange F gt) (V V' : Op L) :
    ‖I1WTRun.splitT par X F gt V' - I1WTRun.splitT par X F gt V‖ ≤ ‖V' - V‖ := by
  rw [← splitT_sub]
  exact norm_splitT_le hψ X F gt hg _

theorem gateAll_setGates {W : WPar} (hϑ : ∀ s, 0 ≤ W.ϑ s ∧ W.ϑ s ≤ 1) (ω : Disorder) (o : ℤ)
    (Z : GState L) : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (gt : PP.Iv → ℝ × ℝ), GateAll gt →
      GateAll (I1WRun.setGates W ω o Z gt bs)
  | [], _, h => h
  | q :: bs, gt, h => by
    show GateAll (I1WRun.setGates W ω o Z (Function.update gt q.2.1 (I1WRun.birthGate W ω o Z q)) bs)
    refine gateAll_setGates hϑ ω o Z bs _ (fun iv => ?_)
    by_cases hiv : iv = q.2.1
    · rw [hiv, Function.update_self]
      exact hϑ _
    · rw [Function.update_of_ne hiv]
      exact h iv

/-- The gates of the first provider run lie in `[0, 1]` when the gate function does. -/
theorem gateAll_rA (T : TwoRun L) (hϑ : ∀ s, 0 ≤ T.W.ϑ s ∧ T.W.ϑ s ≤ 1) (j : ℕ) :
    GateAll (T.rA j).gt := by
  induction j with
  | zero => exact fun _ => ⟨zero_le_one, le_rfl⟩
  | succ j ih => exact gateAll_setGates hϑ _ _ _ _ _ ih

/-- The gates of the second provider run lie in `[0, 1]` when the gate function does. -/
theorem gateAll_rB (T : TwoRun L) (hϑ : ∀ s, 0 ≤ T.W'.ϑ s ∧ T.W'.ϑ s ≤ 1) (j : ℕ) :
    GateAll (T.rB j).gt := by
  induction j with
  | zero => exact fun _ => ⟨zero_le_one, le_rfl⟩
  | succ j ih => exact gateAll_setGates hϑ _ _ _ _ _ ih

/-- The gate function of the top theorem's filter parameters has values in `[0, 1]`. -/
theorem fpT_gate (s : ℝ) : 0 ≤ QPConstEx.fpT.ϑ s ∧ QPConstEx.fpT.ϑ s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-! ## 7. The split field of the pass residual -/

/-- **The parameter term of the split**: the SAME operator `V` through the two splits (frames, tables,
registers, gates and `ψ` of the two runs). It vanishes at equal frames and equal cores
(`splitPar_eq_zero`). -/
def splitPar (par par' : I1FRun.Params) (X X' : PX.State L) (F F' : PP.Reg) (gt gt' : PP.Iv → ℝ × ℝ)
    (V : Op L) : ℝ :=
  ‖I1WTRun.splitT par' X' F' gt' V - I1WTRun.splitT par X F gt V‖

theorem splitPar_eq_zero (par : I1FRun.Params) {X X' : PX.State L} {F F' : PP.Reg}
    {gt gt' : PP.Iv → ℝ × ℝ} (hS : (X'.S : Op L) = (X.S : Op L))
    (hc : I1TCover.coreList X' F' gt' = I1TCover.coreList X F gt) (V : Op L) :
    splitPar par par X X' F F' gt gt' V = 0 := by
  unfold splitPar I1WTRun.splitT I1OpPhys.phys
  rw [hS, hc, sub_self, norm_zero]

/-- **The move of a promoted atom**: the move of its record (the split is a contraction: no constant) plus
the parameter term of the split at the FIRST run's record. -/
theorem gd_sub_le {par par' : I1FRun.Params} (hψ : PsiPD par'.ψ) (P P' : PX.Params) {X X' : PX.State L}
    {F F' : PP.Reg} {gt gt' : PP.Iv → ℝ × ℝ} (hg : GateRange F' gt') (i : X.ord.idx)
    (i' : X'.ord.idx) :
    ‖(I1WTRun.compPrimT par' P' F' gt' X').gd i' - (I1WTRun.compPrimT par P F gt X).gd i‖ ≤
      ‖(X'.ord.entry i').op - (X.ord.entry i).op‖ +
        splitPar par par' X X' F F' gt gt' (X.ord.entry i).op := by
  rw [I1WTRun.compPrimT_gd, I1WTRun.compPrimT_gd]
  have e : I1WTRun.splitT par' X' F' gt' (X'.ord.entry i').op -
        I1WTRun.splitT par X F gt (X.ord.entry i).op =
      I1WTRun.splitT par' X' F' gt' ((X'.ord.entry i').op - (X.ord.entry i).op) +
        (I1WTRun.splitT par' X' F' gt' (X.ord.entry i).op -
          I1WTRun.splitT par X F gt (X.ord.entry i).op) := by
    rw [splitT_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_splitT_le hψ X' F' gt' hg _) le_rfl)

section Field
variable {Y Y' : GState L} {P P' : PX.Params}

/-- **The split field of the pass residual in column form**: with the invariant's record columns `uo` and
columns `pt` for the parameter term, the split modulus holds with the split column `cd = uo + pt`. -/
theorem split_field (c : PCtx P P' Y Y') {par par' : I1FRun.Params} (hψ : PsiPD par'.ψ)
    {F F' : PP.Reg} {gt gt' : PP.Iv → ℝ × ℝ} (hg : GateRange F' gt') {κ : Type} (S : Finset κ)
    (dv : κ → ℝ) (uo pt : κ → Y.st.ord.idx → ℝ)
    (hO : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op‖ ≤ ∑ k ∈ S, uo k i * dv k)
    (hpt : ∀ i, i ∈ shortN P Y.st (lF P Y) →
      splitPar par par' Y.st Y'.st F F' gt gt' (Y.st.ord.entry i).op ≤ ∑ k ∈ S, pt k i * dv k) :
    ∀ i, i ∈ shortN P Y.st (lF P Y) →
      ‖(I1WTRun.compPrimT par' P' F' gt' Y'.st).gd (eoU c.e i) -
          (I1WTRun.compPrimT par P F gt Y.st).gd i‖ ≤ ∑ k ∈ S, (uo k i + pt k i) * dv k := by
  intro i hi
  refine (gd_sub_le hψ P P' hg i (eoU c.e i)).trans ?_
  have e : ∑ k ∈ S, (uo k i + pt k i) * dv k = ∑ k ∈ S, uo k i * dv k + ∑ k ∈ S, pt k i * dv k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => add_mul _ _ _
  rw [e]
  exact add_le_add (hO i) (hpt i hi)

/-- **Consumer check**: `split_field` is the `split` field of `QPS2.PassMod` at the bounds of
`QFEcPassW.PRes` (columns `QFEcPassW.colU` with the split column `cd = uo + pt`, any sizes). -/
theorem split_field_bds (c : PCtx P P' Y Y') {par par' : I1FRun.Params} (hψ : PsiPD par'.ψ)
    {F F' : PP.Reg} {gt gt' : PP.Iv → ℝ × ℝ} (hg : GateRange F' gt') {κ : Type} (S : Finset κ)
    (dv : κ → ℝ) (ua : κ → Y.st.aIdx → ℝ) (uo pt : κ → Y.st.ord.idx → ℝ)
    (upU : κ → Y.st.pend.idx → ℝ) (cr : κ → AccN P Y.st (lF P Y) → ℝ) (cR : κ → Y.st.ord.idx → ℝ)
    (Sz : QPS2.PSz P Y)
    (hO : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op‖ ≤ ∑ k ∈ S, uo k i * dv k)
    (hpt : ∀ i, i ∈ shortN P Y.st (lF P Y) →
      splitPar par par' Y.st Y'.st F F' gt gt' (Y.st.ord.entry i).op ≤ ∑ k ∈ S, pt k i * dv k) :
    ∀ i, i ∈ shortN P Y.st (lF P Y) →
      ‖(I1WTRun.compPrimT par' P' F' gt' Y'.st).gd (eoU c.e i) -
          (I1WTRun.compPrimT par P F gt Y.st).gd i‖ ≤
        ((QPS2.PCol.lin S dv
          (QFEcPassW.colU ua uo upU (fun k i => uo k i + pt k i) cr cR)).bds Sz).ηd i :=
  split_field c hψ hg S dv uo pt hO hpt

end Field

/-- **The split modulus of a two-run at one clock**: for the primitives `T.πA j`, `T.πB j` of
`QFEcPassW.PRes`, positive-definite `ψ` of the second run and a gate function with values in `[0, 1]`. -/
theorem twoRun_split (T : TwoRun L) (hψ : PsiPD T.par'.ψ) (hϑ : ∀ s, 0 ≤ T.W'.ϑ s ∧ T.W'.ϑ s ≤ 1)
    (j : ℕ) (e : LocIso (UL L) (T.rA j).Y (T.rB j).Y) (i : (T.rA j).Y.st.ord.idx) :
    ‖(T.πB j).gd (eoU e i) - (T.πA j).gd i‖ ≤
      ‖((T.rB j).Y.st.ord.entry (eoU e i)).op - ((T.rA j).Y.st.ord.entry i).op‖ +
        splitPar T.par T.par' (T.rA j).Y.st (T.rB j).Y.st (T.rA j).F (T.rB j).F (T.rA j).gt
          (T.rB j).gt ((T.rA j).Y.st.ord.entry i).op :=
  gd_sub_le hψ _ _ ((gateAll_rB T hϑ j).range _) i (eoU e i)

/-- The envelope is additive in its constant. -/
theorem env_add (W δ ε us α : ℝ) (p : ℕ) (f : ℝ) :
    QPS2.env W ε us α p 0 f + QPS2.env δ ε us α p 0 f = QPS2.env (W + δ) ε us α p 0 f := by
  unfold QPS2.env
  ring

/-- **The constant of a promoted atom**: a record coefficient inside the envelope at `W` and a parameter
column inside the envelope at `δ` give the split column `cd = uo + pt` inside the envelope at `W + δ`. No
multiplicative constant: with `pt = 0` (equal frames and cores) the promoted atom keeps `W`. -/
theorem cd_le_env {W δ ε us α : ℝ} {p : ℕ} {f uo pt : ℝ} (h1 : uo ≤ QPS2.env W ε us α p 0 f)
    (h2 : pt ≤ QPS2.env δ ε us α p 0 f) : uo + pt ≤ QPS2.env (W + δ) ε us α p 0 f := by
  rw [← env_add]
  exact add_le_add h1 h2

/-! ## 8. Locality -/

/-- A list of cores whose guards miss `X` acts as the identity on operators supported in `X`
(`I1FSplit.Tcore_id` along the list). -/
theorem Tlist_id (par : I1FRun.Params) : ∀ (cl : List (I1FRun.Core L)) (X : Finset (Fin L)),
    (∀ P ∈ cl, P.K.IsHermitian ∧ I1FTens.Loc P.S P.K ∧ P.B ⊆ P.S ∧ Disjoint P.S X) →
    ∀ {W : Op L}, I1FTens.Loc X W → I1FRun.Tlist par cl W = W
  | [], _, _, _, _ => rfl
  | P :: Ps, X, h, W, hW => by
    obtain ⟨h1, h2, h3, h4⟩ := h P List.mem_cons_self
    show I1FRun.Tlist par Ps (I1FRun.Tcore par P W) = W
    rw [I1FSplit.Tcore_id par P h1 h2 h3 h4 hW]
    exact Tlist_id par Ps X (fun Q hQ => h Q (List.mem_cons_of_mem P hQ)) hW

/-- **Only the cores whose guard meets the support act.** If `Z` contains the guard of every core of the
list whose guard meets it, then on operators supported in `Z` the composite over the list is the composite
over the cores whose guard meets `Z`, and the result is supported in `Z`. -/
theorem Tlist_filter (par : I1FRun.Params) (Z : Finset (Fin L)) : ∀ (cl : List (I1FRun.Core L)),
    (∀ P ∈ cl, P.K.IsHermitian ∧ I1FTens.Loc P.S P.K ∧ P.B ⊆ P.S ∧ (¬ Disjoint P.S Z → P.S ⊆ Z)) →
    ∀ {W : Op L}, I1FTens.Loc Z W →
      I1FRun.Tlist par cl W = I1FRun.Tlist par (cl.filter fun P => decide (¬ Disjoint P.S Z)) W ∧
        I1FTens.Loc Z (I1FRun.Tlist par cl W)
  | [], _, W, hW => ⟨rfl, hW⟩
  | P :: Ps, h, W, hW => by
    obtain ⟨h1, h2, h3, h4⟩ := h P List.mem_cons_self
    have hPs : ∀ Q ∈ Ps, Q.K.IsHermitian ∧ I1FTens.Loc Q.S Q.K ∧ Q.B ⊆ Q.S ∧
        (¬ Disjoint Q.S Z → Q.S ⊆ Z) := fun Q hQ => h Q (List.mem_cons_of_mem P hQ)
    by_cases hd : Disjoint P.S Z
    · have e : I1FRun.Tcore par P W = W := I1FSplit.Tcore_id par P h1 h2 h3 hd hW
      have hf : (P :: Ps).filter (fun P => decide (¬ Disjoint P.S Z)) =
          Ps.filter (fun P => decide (¬ Disjoint P.S Z)) :=
        List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact not_not.mpr hd)
      rw [hf]
      show I1FRun.Tlist par Ps (I1FRun.Tcore par P W) = _ ∧
        I1FTens.Loc Z (I1FRun.Tlist par Ps (I1FRun.Tcore par P W))
      rw [e]
      exact Tlist_filter par Z Ps hPs hW
    · have hloc : I1FTens.Loc Z (I1FRun.Tcore par P W) :=
        I1FSplit.Tcore_loc par P (h2.mono (h4 hd)) hW
      have hf : (P :: Ps).filter (fun P => decide (¬ Disjoint P.S Z)) =
          P :: Ps.filter (fun P => decide (¬ Disjoint P.S Z)) :=
        List.filter_cons_of_pos (decide_eq_true hd)
      rw [hf]
      exact Tlist_filter par Z Ps hPs hloc

/-! ## 9. What the split reads of the sample at equal state and register -/

/-- **`ParSplit`**: the two parameter sets of a split at ONE state `X` and ONE register `F` agree in what
`splitT` reads: the function `ψ`, and the stored pair `(χ_B, g_B)` of every register core meeting `Λ`.
(The frame `X.S`, the physical tables `I1TCover.tabSum X`, the sets `B ∩ Λ` and the free sites are functions
of the state and the register; `PX.Params`, `cut` and `ϑ` are not read by `splitT`.) -/
def ParSplit (L : ℕ) (par par' : I1FRun.Params) (F : PP.Reg) (gt gt' : PP.Iv → ℝ × ℝ) : Prop :=
  par'.ψ = par.ψ ∧ ∀ Pc ∈ I1TCover.regIn (L := L) F, gt' Pc.iv = gt Pc.iv

theorem Tlist_congr_ψ {par par' : I1FRun.Params} (h : par'.ψ = par.ψ) :
    ∀ (cl : List (I1FRun.Core L)) (W : Op L), I1FRun.Tlist par' cl W = I1FRun.Tlist par cl W
  | [], _ => rfl
  | P :: Ps, W => by
    show I1FRun.Tlist par' Ps (I1FRun.Tcore par' P W) = I1FRun.Tlist par Ps (I1FRun.Tcore par P W)
    have e : I1FRun.Tcore par' P W = I1FRun.Tcore par P W := by
      unfold I1FRun.Tcore
      rw [h]
    rw [e]
    exact Tlist_congr_ψ h Ps _

theorem coreList_congr (X : PX.State L) {F : PP.Reg} {gt gt' : PP.Iv → ℝ × ℝ}
    (h : ∀ Pc ∈ I1TCover.regIn (L := L) F, gt' Pc.iv = gt Pc.iv) :
    I1TCover.coreList X F gt' = I1TCover.coreList X F gt := by
  unfold I1TCover.coreList
  refine List.map_congr_left fun Pc hPc => ?_
  unfold I1TCover.coreOfReg
  rw [h Pc hPc]

/-- **At equal state and register the split reads the sample only through `ParSplit`.** -/
theorem splitT_of_parSplit {par par' : I1FRun.Params} {F : PP.Reg} {gt gt' : PP.Iv → ℝ × ℝ}
    (h : ParSplit L par par' F gt gt') (X : PX.State L) (V : Op L) :
    I1WTRun.splitT par' X F gt' V = I1WTRun.splitT par X F gt V := by
  unfold I1WTRun.splitT I1TCover.TmapL
  rw [coreList_congr X h.2, Tlist_congr_ψ h.1]

end Op

end QFEcSplit
