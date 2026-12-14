import imbrie.QUDRBirth
import imbrie.QPDRSplit
import imbrie.QPDRAe

/-!
# Extending one spectral difference along positive rays

For a row on a domain D, the normalized point need not belong to D. Choose
one point of D on each ray meeting D. Transport its matrix to the normalized
point, then extend homogeneously. Only the two-label eigenvalue difference
needs to scale between points of D. No spectral assumption at the normalized
point or on any other pair of labels is needed.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel ImbrieModel.SLPolar QPDR QUDRBirth

namespace QARay

variable {κ : Type*} [DecidableEq κ] {d : ℕ}

def OnRays (S : Finset κ) (D : Set (κ → ℝ)) (f : (κ → ℝ) → ℝ) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → f (dil S u x) = u * f x

variable (S : Finset κ) (D : Set (κ → ℝ)) (N : (κ → ℝ) → ℝ)
  (K : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)

/-- Representative matrix at unit radius. Zero on rays missing the domain. -/
def atUnit (y : κ → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  if h : ∃ z ∈ D, dil S (N z)⁻¹ z = y then
    (((N h.choose)⁻¹ : ℝ) : ℂ) • K h.choose
  else 0

variable {S D N K}

theorem atUnit_herm (hK : ∀ z ∈ D, (K z).IsHermitian) (y : κ → ℝ) :
    (atUnit S D N K y).IsHermitian := by
  unfold atUnit
  split_ifs with h
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, (hK h.choose h.choose_spec.1).eq]
    simp only [Complex.star_def, Complex.conj_ofReal]
  · exact Matrix.isHermitian_zero

theorem same_ray {x z : κ → ℝ} (hz : 0 < N z)
    (he : dil S (N z)⁻¹ z = dil S (N x)⁻¹ x) :
    z = dil S (N z * (N x)⁻¹) x := by
  have he' := congrArg (dil S (N z)) he
  rwa [SLRadial.dil_dil, SLRadial.dil_dil, mul_inv_cancel₀ hz.ne', QPDRAe.dil_one] at he'

theorem atUnit_gap {a b : Fin d} (hK : ∀ z ∈ D, (K z).IsHermitian)
    (hp : ∀ z ∈ D, 0 < N z) (hr : OnRays S D (eigΛ K a b))
    {x : κ → ℝ} (hx : x ∈ D) :
    eigΛ (atUnit S D N K) a b (dil S (N x)⁻¹ x) = (N x)⁻¹ * eigΛ K a b x := by
  have h : ∃ z ∈ D, dil S (N z)⁻¹ z = dil S (N x)⁻¹ x := ⟨x, hx, rfl⟩
  have hz := h.choose_spec.1
  have hz₀ := hp _ hz
  have he := same_ray hz₀ h.choose_spec.2
  have hg := hr x hx _ (mul_pos hz₀ (inv_pos.mpr (hp x hx))) (by rw [← he]; exact hz)
  rw [← he] at hg
  have hn : eigΛ (atUnit S D N K) a b (dil S (N x)⁻¹ x) =
      (N h.choose)⁻¹ * eigΛ K a b h.choose := by
    unfold eigΛ atUnit
    rw [dite_eq_left h, SmoothGate.lam_smul (hK _ hz) (inv_pos.mpr hz₀),
      SmoothGate.lam_smul (hK _ hz) (inv_pos.mpr hz₀), mul_sub]
  rw [hn, hg, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hz₀.ne', one_mul]

/-- A homogeneous Hermitian matrix with the prescribed gap on D and
the lower bound at the normalized points of D. -/
theorem extend {a b : Fin d} {g : ℝ} (hK : ∀ z ∈ D, (K z).IsHermitian)
    (hp : ∀ z ∈ D, 0 < N z) (hN : ∀ x, ∀ u : ℝ, 0 < u → N (dil S u x) = u * N x)
    (hr : OnRays S D (eigΛ K a b)) (hg : ∀ x ∈ D, N x * g ≤ |eigΛ K a b x|) :
    ∃ A : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ,
      (∀ x, (A x).IsHermitian) ∧
      (∀ x, ∀ u : ℝ, 0 < u → A (dil S u x) = (u : ℂ) • A x) ∧
      (∀ x ∈ D, eigΛ A a b x = eigΛ K a b x) ∧
      ∀ x ∈ D, g ≤ |eigΛ A a b (dil S (N x)⁻¹ x)| := by
  have hu : ∀ x, 0 < N x → (atUnit S D N K (dil S (N x)⁻¹ x)).IsHermitian :=
    fun _ _ => atUnit_herm hK _
  refine ⟨radExt S N (atUnit S D N K), radExt_herm hu, radExt_hom hN, ?_, ?_⟩
  · intro x hx
    rw [eigΛ_radExt hu (hp x hx), atUnit_gap hK hp hr hx, ← mul_assoc,
      mul_inv_cancel₀ (hp x hx).ne', one_mul]
  · intro x hx
    have h1 : eigΛ (radExt S N (atUnit S D N K)) a b (dil S (N x)⁻¹ x) =
        eigΛ (atUnit S D N K) a b (dil S (N x)⁻¹ x) := by
      unfold eigΛ
      rw [radExt_normal hN (hp x hx)]
    rw [h1, atUnit_gap hK hp hr hx, abs_mul, abs_inv, abs_of_pos (hp x hx),
      le_inv_mul_iff₀ (hp x hx)]
    exact hg x hx

end QARay
