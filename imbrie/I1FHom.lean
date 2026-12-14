import imbrie.I1FRun
import imbrie.I1FCalc

/-!
# I1FHom: scaling of cores, functional calculus, and the split map

Source: `imbrie/i1_structure.md` (IS) §2 W9 (l.110–117), proof §6 (l.833–864).
`scaleCore`, `adFun_smul` (degree zero of `f(ad K/g)` in `(K, g)`), `Tcore_scale`, `Tlist_scale`
(degree one of the split map in `(K, g, W)`).
-/

set_option autoImplicit false

noncomputable section

namespace I1FHom

open Matrix MBL I1FCalc I1FRun

variable {L : ℕ}

/-! ## Scaling -/

def scaleCore (u : ℝ) (P : Core L) : Core L := ⟨P.B, P.S, (u : ℂ) • P.K, u * P.g, P.χ⟩

/-! ## Degree zero of the functional calculus -/

theorem isHermitian_of_smul {K : Op L} {u : ℝ} (hu : u ≠ 0) (h : ((u : ℂ) • K).IsHermitian) :
    K.IsHermitian := by
  have h1 : (u : ℂ) • Kᴴ = (u : ℂ) • K := by
    have := h.eq
    rwa [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at this
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hu) h1

/-- `φ(ad (uK)) = (φ ∘ u)(ad K)`. -/
theorem adFun_smul {K : Op L} {u : ℝ} (hu : u ≠ 0) (φ : ℝ → ℂ) (X : Op L) :
    adFun ((u : ℂ) • K) φ X = adFun K (fun x => φ (u * x)) X := by
  by_cases hK : K.IsHermitian
  · have hres := canQ_isRes hK
    have hstar : ∀ a, star (canQ hK a) = canQ hK a := fun a => colQ_star _ a
    have hKu : (u : ℂ) • K = resOp (canQ hK) (fun a => u * hK.eigenvalues a) := by
      conv_lhs => rw [← resOp_canQ hK]
      rw [resOp, resOp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul, Complex.ofReal_mul]
    rw [adFun_eq hres hstar _ hKu, calcR_scale, adFun_eq hres hstar _ (resOp_canQ hK).symm]
  · have hK' : ¬ ((u : ℂ) • K).IsHermitian := fun h => hK (isHermitian_of_smul hu h)
    simp only [adFun, hK, hK', ↓reduceDIte]

theorem adFun_smul_arg (K : Op L) (φ : ℝ → ℂ) (c : ℂ) (X : Op L) :
    adFun K φ (c • X) = c • adFun K φ X := by
  unfold adFun
  split_ifs with hK
  · exact calcR_smul _ _ _ _
  · rw [smul_zero]

/-! ## The constructors -/

theorem Tcore_scale (par : Params) (P : Core L) {u : ℝ} (hu : u ≠ 0) (W : Op L) :
    Tcore par (scaleCore u P) ((u : ℂ) • W) = (u : ℂ) • Tcore par P W := by
  unfold Tcore scaleCore
  simp only
  have hf : (fun x => (par.ψ (u * x / (u * P.g)) : ℂ)) = fun x => (par.ψ (x / P.g) : ℂ) := by
    funext x
    rw [mul_div_mul_left _ _ hu]
  rw [adFun_smul hu, hf, adFun_smul_arg, I1FTens.tau_smul, smul_add, smul_comm (u : ℂ) (P.χ : ℂ),
    smul_comm (u : ℂ) ((1 - P.χ : ℝ) : ℂ)]

theorem Tlist_scale (par : Params) (Ps : List (Core L)) {u : ℝ} (hu : u ≠ 0) (W : Op L) :
    Tlist par (Ps.map (scaleCore u)) ((u : ℂ) • W) = (u : ℂ) • Tlist par Ps W := by
  induction Ps generalizing W with
  | nil => rfl
  | cons P Ps ih =>
    show Tlist par (Ps.map (scaleCore u)) (Tcore par (scaleCore u P) ((u : ℂ) • W)) = _
    rw [Tcore_scale par P hu, ih]
    rfl

end I1FHom
