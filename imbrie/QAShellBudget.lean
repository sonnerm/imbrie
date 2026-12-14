import imbrie.QAShellKernel

/-! # Scalar comparison after the two product estimates -/
set_option autoImplicit false
noncomputable section

namespace QAShell
variable {R C K D E M U x y s B F : ℝ}

theorem spend (hC : 0 ≤ C) (hK : C ≤ K) (hD : 0 ≤ D) (hE : D ≤ E)
    (hM : 0 ≤ M) (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ B) (ht : s ≤ 1)
    (hx' : x ≤ 2048 * B * s) (hy' : y ≤ 4096 * B * E)
    (hm : M * s ≤ E) (hu : U * s ≤ 1)
    (hr : ∀ m : ℕ, 3 ≤ m → m ≤ 5 → R^m ≤ F) :
    budget C K R D M U x y ≤ 16384 * K * F * B * E := by
  have hk := hC.trans hK
  have he := hD.trans hE
  have h3 := hr 3 le_rfl (by decide)
  have h4 := hr 4 (by decide) (by decide)
  have h5 := hr 5 (by decide) le_rfl
  have hf := (pow_nonneg hR 3).trans h3
  have hx1 := hx'.trans (mul_le_of_le_one_right (by positivity) ht)
  have hmx : M*x ≤ 2048*B*E := calc
    _ ≤ M*(2048*B*s) := mul_le_mul_of_nonneg_left hx' hM
    _ = 2048*B*(M*s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have hux : U*x ≤ 2048*B := calc
    _ ≤ U*(2048*B*s) := mul_le_mul_of_nonneg_left hx' hU
    _ = 2048*B*(U*s) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hu
  have ha : C * (R^3*y + 3*R^4*D*x) ≤ K * (F*(4096*B*E) + 3*F*E*(2048*B)) := by gcongr
  have hb' : K * (R^4*(M*x) + R^5*D*(U*x)) ≤ K * (F*(2048*B*E) + F*E*(2048*B)) := by
    gcongr
  unfold budget
  rw [show K * (R*M + R^2*D*U) * (R^3*x) = K * (R^4*(M*x) + R^5*D*(U*x)) by ring]
  linarith only [ha,hb',show 0 ≤ K * F * B * E by positivity]

end QAShell
