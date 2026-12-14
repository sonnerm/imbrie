import imbrie.InstalledResponse
import imbrie.LogSquaredErrorTransport

/-! # Response of transported spatially weighted errors -/

noncomputable section

open MBL Matrix BoundedMBL BoundedMBL.Multiscale MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FiniteOrder.BankResponse

open Interaction ClearDiagonalField
variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The response of one infinite Lie tail uses the ordinary local mass
of the source, and the grouped field responses of both inputs. -/
theorem lieTail {o : ℤ} {paid : Disorder → Hulls L}
    {A : Disorder → Interaction L ι} {X : Disorder → Interaction L κ}
    {μ ν a b d r : ℝ}
    (ga : BankResponse o paid A μ (d*a)) (hx : BankResponse o paid X μ r)
    (ν0 : 0 ≤ ν) (loss : ν < μ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (ab : ∀ ω i, Clear (paid ω) i → (A ω).Bounded μ a)
    (xb : ∀ ω i, Clear (paid ω) i → (X ω).Bounded μ b)
    (small : 4*Real.exp 1*a/(μ-ν)<1) (c : ℕ → ℝ) (c0 : c 0 = 0)
    (coeff : ∀ j, |c j| ≤ (j.factorial:ℝ)⁻¹) :
    let q := 4*Real.exp 1*a/(μ-ν)
    BankResponse o paid (fun ω => Interaction.lieTail (A ω) (X ω) c) ν
      ((d*b)*(q/(1-q)^2)+r*q/(1-q)) := by
  intro q
  refine ⟨ga.measurable_bank.lieTail hx.measurable_bank c, ?_⟩
  intro ω i x y atH cx cy
  have dg : responseMass μ (A (atH x)) (A (atH y)) ≤ (d*|x-y|)*a :=
    (ga.secant ω i x y cx cy).trans_eq (by ring)
  have tail := lieTail_response_of_responseMass (A (atH x)) (A (atH y))
    (X (atH x)) (X (atH y)) ν0 loss a0 b0 (mul_nonneg d0 (abs_nonneg _))
    (ab _ _ cx) (ab _ _ cy) dg (xb _ _ cx) small c c0 coeff
  have q0 : 0 ≤ q := div_nonneg (by positivity) (sub_nonneg.mpr loss.le)
  exact tail.trans ((add_le_add le_rfl (show responseMass μ (X (atH x)) (X (atH y))*q/(1-q) ≤
       (r*|x-y|)*q/(1-q) from
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hx.secant ω i x y cx cy) q0)
          (sub_nonneg.mpr small.le))).trans_eq (by ring))

/-- The exact transported error consists of the old error and its
positive-order Lie tail. The whole bank is measurable on all samples. -/
theorem errorTransport {o : ℤ} {paid : Disorder → Hulls L}
    {A : Disorder → Interaction L ι} {X : Disorder → Interaction L κ}
    {μ ν a b d r : ℝ}
    (ga : BankResponse o paid A μ (d*a)) (hx : BankResponse o paid X μ r)
    (ν0 : 0 ≤ ν) (loss : ν < μ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (ab : ∀ ω i, Clear (paid ω) i → (A ω).Bounded μ a)
    (xb : ∀ ω i, Clear (paid ω) i → (X ω).Bounded μ b)
    (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    BankResponse o paid (fun ω => LogSquaredSweep.errorTransport (A ω) (X ω)) ν
      (r+((d*b)*(q/(1-q)^2)+r*q/(1-q))) := by
  intro q
  exact (hx.weaken_weight loss.le).append
    (ga.lieTail hx ν0 loss a0 b0 d0 ab xb small transportCoeff (by simp [transportCoeff])
      (fun j => by simpa only [abs_of_nonneg (transportCoeff_bounds j).1] using
        (transportCoeff_bounds j).2))

end ImbrieModel.Multiscale.FiniteOrder.BankResponse
