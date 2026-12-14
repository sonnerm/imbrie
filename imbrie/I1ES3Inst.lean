import imbrie.I1EDD
import imbrie.I1EShell
import imbrie.I1ES3
import imbrie.I1BModel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# I1ES3Inst: non-degenerate instances of the headlines of stage B2-1

Round of 2026-12-07, worker B2. Instances of `I1EKer.Kern`, (N1), `I1EShell.slopeLE_shellF` and
`I1ES3.S3`:

* `gauss`: the Gaussian kernel `k(u) = e^{−u²}` (`k'` everywhere), all moments finite;
  `gauss_c0 : c_0 = √π`; `N1 gauss (Cχg)` with `Cχg` the maximum of (N1).
* `inst_slope`: `slopeLE_shellF` with **every input moving**: one site and one copy qubit
  (`n = c = Fin 2`), window `δ(x) = 1 + x²`, references `E_j(x) = x(σ_z ⊗ 1)`, the state of the
  copies `ϱ̂(x) = ½ + ½ sin x σ_z` (density matrices), the principal `W(x) = xσ_x`, one increment
  `ι_1(x²σ_z) − ι_{σ_x⊗1}(x²σ_z)` (two lifts), the divided difference of order 1 on `Δ_1`.
* `shellF_smul`: (2.2) is linear in the principal; `inst_S3`: `S3` for the kind `oneL` at a shell
  that is differentiable (the principal `xσ_x` moves, the rest is fixed): the derivative is the shell
  at `W = σ_x`, and `S3` bounds it.
-/

set_option autoImplicit false

noncomputable section

namespace I1ES3Inst

open Filter Matrix MeasureTheory I1EDD I1EShell I1ES3
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## The Gaussian kernel and (N1) -/

theorem integrable_abs_pow_gauss (j : ℕ) :
    Integrable (fun u : ℝ => |u| ^ j * Real.exp (-u ^ 2)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (s := (j : ℝ)) (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith)).norm
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Real.rpow_natCast, neg_mul, one_mul, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (Real.exp_pos _)]

/-- The Gaussian kernel `k(u) = e^{−u²}`. -/
def gauss : I1EKer.Kern where
  k := fun u => ((Real.exp (-u ^ 2) : ℝ) : ℂ)
  k' := fun u => ((-2 * u * Real.exp (-u ^ 2) : ℝ) : ℂ)
  meas := by fun_prop
  cont' := by fun_prop
  hd := fun u _ => by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2)) (Real.exp (-u ^ 2) * (-(2 * u))) u := by
      have := ((hasDerivAt_pow 2 u).neg).exp
      simpa using this
    have h2 := h1.ofReal_comp
    convert h2 using 1
    push_cast
    ring
  mom := fun j _ => by
    refine (integrable_abs_pow_gauss j).congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  mom' := fun j _ => by
    refine ((integrable_abs_pow_gauss (j + 1)).const_mul 2).congr
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_two,
      abs_of_pos (Real.exp_pos _), pow_succ]
    ring

theorem gauss_c0 : gauss.c 0 = Real.sqrt Real.pi := by
  have h := integral_gaussian 1
  simp only [I1EKer.Kern.c, gauss, pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  simpa using h

/-- The least `C_χ` allowed by (N1) for the Gaussian kernel. -/
def Cχg : ℝ := max (Ksh gauss) (max (16 * gauss.c 2) (max (16 * gauss.c 3)
  (max (gauss.kd 1) (max (8 * gauss.kd 2) (8 * gauss.kd 3)))))

theorem N1_gauss : N1 gauss Cχg := le_refl _

/-! ## The data of the instances (one site, one copy qubit) -/

abbrev Q := I1BModel.Q
abbrev σx := I1BModel.σx
abbrev σz := I1BModel.σz

theorem σz_herm : σz.IsHermitian := I1BModel.σz_star

/-- The references `E_j(x) = x(σ_z ⊗ 1)`. -/
def Ex (_ : Fin 3) (x : ℝ) : Matrix (Q × Q) (Q × Q) ℂ := x • (σz ⊗ₖ (1 : Matrix Q Q ℂ))

theorem Ex_herm (j : Fin 3) (x : ℝ) : (Ex j x).IsHermitian := by
  unfold Ex Matrix.IsHermitian
  rw [conjTranspose_smul, star_trivial, conjTranspose_kronecker, conjTranspose_one, σz_herm.eq]

theorem Ex_deriv (j : Fin 3) (x₀ : ℝ) :
    HasDerivAt (Ex j) (σz ⊗ₖ (1 : Matrix Q Q ℂ)) x₀ := by
  have h := (hasDerivAt_id x₀).smul_const (σz ⊗ₖ (1 : Matrix Q Q ℂ))
  rw [one_smul] at h
  exact h

/-- The state of the copies `ϱ̂(x) = ½ + ½ sin x σ_z`. -/
def ρx (x : ℝ) : Matrix Q Q ℂ := (1 / 2 : ℝ) • (1 : Matrix Q Q ℂ) + (Real.sin x / 2) • σz

theorem ρx_eq (x : ℝ) : ρx x = diagonal fun i : Q =>
    (((if i = 0 then 1 + Real.sin x else 1 - Real.sin x) / 2 : ℝ) : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ρx, σz, I1BModel.σz] <;> ring

theorem ρx_density (x : ℝ) : I1NRAux.IsDensity (ρx x) := by
  have hs := Real.neg_one_le_sin x
  have hs' := Real.sin_le_one x
  refine ⟨?_, ?_⟩
  · rw [ρx_eq]
    refine PosSemidef.diagonal fun i => ?_
    simp only [Pi.zero_apply]
    refine Complex.zero_le_real.2 ?_
    split_ifs <;> linarith
  · rw [ρx_eq, trace_diagonal, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    push_cast
    ring

theorem ρx_deriv (x₀ : ℝ) : HasDerivAt ρx ((Real.cos x₀ / 2) • σz) x₀ := by
  have h := ((Real.hasDerivAt_sin x₀).div_const 2).smul_const σz
  have h2 := (hasDerivAt_const x₀ ((1 / 2 : ℝ) • (1 : Matrix Q Q ℂ))).add h
  rw [zero_add] at h2
  exact h2

theorem σx1_unitary : σx ⊗ₖ (1 : Matrix Q Q ℂ) ∈ unitaryGroup (Q × Q) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← star_eq_conjTranspose, I1BModel.σx_star, ← mul_kronecker_mul, I1BModel.σx_mul_σx,
    Matrix.mul_one, one_kronecker_one]

/-- The increment `ι_1(C) − ι_{σ_x⊗1}(C)` (two lifts, coefficients `±1`). -/
def sl2 : Slot Q Q 2 where
  s := fun a => if a = 0 then 1 else -1
  U := fun a => if a = 0 then 1 else σx ⊗ₖ (1 : Matrix Q Q ℂ)
  hs := fun a => by split_ifs <;> simp
  hU := fun a => by
    split_ifs
    · exact one_mem _
    · exact σx1_unitary

/-! ## Instance of the slope theorem, every input moving -/

/-- **`slopeLE_shellF` with every input moving**: window, references, state, principal and the
connector of the increment all depend on `x`. -/
theorem inst_slope (x₀ : ℝ) :
    I1BCalc.SlopeLE (fun x => shellF gauss splx1 1 (1 + x ^ 2) (fun j => Ex j x)
        ([((fun x => incr sl2.s sl2.U ((x ^ 2) • σz)), (2 : ℝ) * ‖(2 * x₀) • σz‖)].map
          fun p => p.1 x) (ρx x) (x • σx)) x₀
      (bnd gauss splx1 1 (1 + x₀ ^ 2)
        (Pc x₀ [((fun x => incr sl2.s sl2.U ((x ^ 2) • σz)), (2 : ℝ) * ‖(2 * x₀) • σz‖)])
        (Dc x₀ [((fun x => incr sl2.s sl2.U ((x ^ 2) • σz)), (2 : ℝ) * ‖(2 * x₀) • σz‖)])
        ‖σx‖ ‖x₀ • σx‖ (I1ETr.trNm ((Real.cos x₀ / 2) • σz)) ‖σz ⊗ₖ (1 : Matrix Q Q ℂ)‖ |2 * x₀|) := by
  have hδ : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x₀) x₀ := by
    simpa using ((hasDerivAt_pow 2 x₀).const_add 1)
  have hC : HasDerivAt (fun x : ℝ => (x ^ 2) • σz) ((2 * x₀) • σz) x₀ := by
    simpa using (hasDerivAt_pow 2 x₀).smul_const σz
  have hW : HasDerivAt (fun x : ℝ => x • σx) σx x₀ := by
    simpa using (hasDerivAt_id x₀).smul_const σx
  refine slopeLE_shellF gauss splx1 (q := 1) (by norm_num) hδ (by positivity) Ex_herm
    (fun j => Ex_deriv j x₀) (fun j => le_rfl) _ ?_ ρx_density (ρx_deriv x₀)
    (I1BCalc.slopeLE_of_hasDerivAt hW) (norm_nonneg _)
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact ⟨(slot_facts sl2 hC).1, (slot_facts sl2 hC).2.1⟩

/-! ## Instance of `S3`: a differentiable shell -/

section Linear

variable {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

omit [Fintype c] [DecidableEq c] in
theorem G_smul (S : Splx) (E : Fin 3 → Matrix n n ℂ) (v : ℝ)
    (r : ℂ) (V : Matrix n n ℂ) : G S E v (r • V) = r • G S E v V := by
  unfold G
  rw [← integral_smul]
  congr 1
  ext1 σ
  simp only [TC.conj, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype c] [DecidableEq c] in
theorem DD_smul (K : I1EKer.Kern) (S : Splx) (q : ℕ) (δ : ℝ) (E : Fin 3 → Matrix n n ℂ)
    (r : ℂ) (V : Matrix n n ℂ) :
    DD K S q δ E (r • V) = r • DD K S q δ E V := by
  unfold DD
  rw [← integral_smul]
  congr 1
  ext1 v
  rw [G_smul S E, smul_comm]

omit [DecidableEq n] [Fintype c] [DecidableEq c] in
theorem adChain_smul (Xs : List (Matrix n n ℂ)) (r : ℂ) (V : Matrix n n ℂ) :
    adChain Xs (r • V) = r • adChain Xs V := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    simp only [adChain, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [I1Shell.comm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- (2.2) is linear in the principal. -/
theorem shellF_smul (K : I1EKer.Kern) (S : Splx) (q : ℕ) (δ : ℝ)
    (E : Fin 3 → Matrix (n × c) (n × c) ℂ)
    (Xs : List (Matrix (n × c) (n × c) ℂ)) (ρ : Matrix c c ℂ) (r : ℝ) (W : Matrix n n ℂ) :
    shellF K S q δ E Xs ρ ((r : ℂ) • W) = (r : ℂ) • shellF K S q δ E Xs ρ W := by
  unfold shellF
  rw [smul_kronecker, DD_smul K S q δ E, adChain_smul, I1NRAux.pev_smul,
    I1Shell.antisym_real_smul]

end Linear

/-- The constant connector `σ_z` of the instance of `S3`, and the absent second connector. -/
def cz : Option (ℝ → Matrix Q Q ℂ) := some fun _ => σz

def c0 : Option (ℝ → Matrix Q Q ℂ) := none

/-- The empty slot (no lift). -/
def sl0 : Slot Q Q 0 where
  s := Fin.elim0
  U := Fin.elim0
  hs := fun a => a.elim0
  hU := fun a => a.elim0

theorem trNm_zero : I1ETr.trNm (0 : Matrix Q Q ℂ) = 0 := by
  unfold I1ETr.trNm
  rw [map_zero, I1LipAux.trN_zero]

/-- The shell of the kind `oneL` with the fixed window `1`, references `σ_z ⊗ 1`, state `½`, the
constant connector `σ_z`, and the principal `W`. -/
def A1 (W : Matrix Q Q ℂ) : Matrix Q Q ℂ :=
  shellF gauss Kind.oneL.splx Kind.oneL.q 1 (fun _ => σz ⊗ₖ (1 : Matrix Q Q ℂ))
    ((slotP (sl2 : Slot Q Q Kind.oneL.L1) cz ‖(0 : Matrix Q Q ℂ)‖ ++
        slotP (sl0 : Slot Q Q Kind.oneL.L2) c0 ‖(0 : Matrix Q Q ℂ)‖).map fun p => p.1 0)
    (ρx 0) W

theorem E1_herm (j : Fin 3) : (fun _ : Fin 3 => σz ⊗ₖ (1 : Matrix Q Q ℂ)) j |>.IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_kronecker, conjTranspose_one, σz_herm.eq]

/-- **`S3` at a differentiable shell** (kind `oneL`, `r = 2`): the shell `x ↦ A(xσ_x)` has the
derivative `A(σ_x)`, and `S3` bounds it by `C_χ‖σ_x‖‖σ_z‖` (the window, references and state are
fixed, so only the first term remains). -/
theorem inst_S3 (x₀ : ℝ) : ‖A1 σx‖ ≤ Cχg * (‖σx‖ * ‖σz‖) := by
  have hlin : (fun x : ℝ => shellF gauss Kind.oneL.splx Kind.oneL.q ((fun _ : ℝ => (1 : ℝ)) x)
      (fun j => (fun (_ : Fin 3) (_ : ℝ) => σz ⊗ₖ (1 : Matrix Q Q ℂ)) j x)
      ((slotP (sl2 : Slot Q Q Kind.oneL.L1) cz ‖(0 : Matrix Q Q ℂ)‖ ++
        slotP (sl0 : Slot Q Q Kind.oneL.L2) c0 ‖(0 : Matrix Q Q ℂ)‖).map fun p => p.1 x)
      ((fun _ : ℝ => ρx 0) x) ((fun x : ℝ => (x : ℂ) • σx) x)) = fun x : ℝ => (x : ℂ) • A1 σx := by
    funext x
    simp only [cz, c0, slotP, Option.map_some, Option.map_none, Option.toList_some,
      Option.toList_none, List.append_nil, List.map_cons, List.map_nil]
    rw [shellF_smul]
    rfl
  have hA : HasDerivAt (fun x : ℝ => (x : ℂ) • A1 σx) (A1 σx) x₀ := by
    have h := (hasDerivAt_id x₀).smul_const (A1 σx)
    simp only [id, one_smul] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) x (A1 σx)).symm
  rw [← hlin] at hA
  have hW : HasDerivAt (fun x : ℝ => (x : ℂ) • σx) σx x₀ := by
    have h := (hasDerivAt_id x₀).smul_const σx
    simp only [id, one_smul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun x =>
      (RCLike.real_smul_eq_coe_smul (K := ℂ) x σx).symm)
  have h := S3 gauss N1_gauss Kind.oneL (x₀ := x₀) (δ := fun _ => 1) (δ' := 0)
    (hasDerivAt_const x₀ 1) one_pos (E := fun _ _ => σz ⊗ₖ (1 : Matrix Q Q ℂ)) (E' := fun _ => 0)
    (fun j _ => E1_herm j) (fun j => hasDerivAt_const x₀ _) (dE := 0) (fun j => by simp)
    sl2 sl0 cz c0 rfl rfl (C₁' := 0) (C₂' := 0)
    (fun f hf => by
      simp only [cz, Option.some.injEq] at hf
      subst hf
      exact hasDerivAt_const x₀ σz)
    (fun f hf => by simp [c0] at hf)
    (ρ := fun _ => ρx 0) (ρ' := 0) (fun _ => ρx_density 0) (hasDerivAt_const x₀ _) hW hA
  simpa [cnO, cdO, cz, c0, trNm_zero, Kind.q] using h

end I1ES3Inst
