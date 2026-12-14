import imbrie.ext.bounded_mbl.InitialScale
import imbrie.ext.bounded_mbl.BareJointGaps

/-! # Full-rank bare XXZ gap moments under the original disorder law -/

open MBL Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- An integer half-coefficient of a bare spin-label gap. A change from the
up spin in `s` to the down spin in `t` contributes `1`. -/
def bareGapCoefficient (s t : Config L) (j : Fin L) : ℤ :=
  if s j=t j then 0 else if s j=0 then 1 else -1

theorem bareGapCoefficient_values (s t : Config L) (j : Fin L) :
    bareGapCoefficient s t j = -1 ∨ bareGapCoefficient s t j = 0 ∨ bareGapCoefficient s t j = 1 := by
  unfold bareGapCoefficient
  split_ifs <;> simp

/-- Rows indexed by arbitrary pairs of fixed spin labels in the same box. -/
def bareGapRows {ι : Type*} (s t : ι → Config L) : Matrix ι (Fin L) ℤ :=
  fun a j => bareGapCoefficient (s a) (t a) j

theorem bareGapCoefficient_twice (s t : Config L) (j : Fin L) :
    2*(bareGapCoefficient s t j : ℝ) = (Anderson.zsign (s j)).re - (Anderson.zsign (t j)).re := by
  unfold bareGapCoefficient
  generalize s j=a
  generalize t j=b
  fin_cases a <;> fin_cases b <;> norm_num [bareGapCoefficient,Anderson.zsign]

private theorem bareEnergy_fields (Δ : ℝ) (ω : Disorder) (o : ℕ) (s : Config L) :
    bareEnergy Δ ω o L s - bareEnergy Δ 0 o L s =
      ∑ j : Fin L, ω (o+j.val)*(Anderson.zsign (s j)).re := by
  unfold bareEnergy boxHam chainHam
  simp only [Matrix.sum_apply, Complex.re_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.add_apply,Matrix.smul_apply,Anderson.siteOp_pauli_two,Complex.mul_re]

/-- The Ising contribution is exactly the zero-field intercept. The divisor
of two therefore leaves integer field coefficients, even at the ends. -/
theorem bareEnergy_gap_affine (Δ : ℝ) (ω : Disorder) (o : ℕ) (s t : Config L) :
    bareEnergy Δ ω o L s - bareEnergy Δ ω o L t =
      2*((bareEnergy Δ 0 o L s - bareEnergy Δ 0 o L t)/2 +
        ∑ j : Fin L, (bareGapCoefficient s t j : ℝ)*ω (o+j.val)) := by
  have es := bareEnergy_fields Δ ω o s
  have et := bareEnergy_fields Δ ω o t
  have coef : (∑ j : Fin L, ω (o+j.val)*(Anderson.zsign (s j)).re) -
      (∑ j : Fin L, ω (o+j.val)*(Anderson.zsign (t j)).re) =
      2*(∑ j : Fin L, (bareGapCoefficient s t j : ℝ)*ω (o+j.val)) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,bareGapCoefficient_twice]
    ring
  linarith only [es,et,coef]

/-- The field vector in an arbitrary physical box has the uncomplicated
finite iid marginal under the common infinite product law. -/
theorem box_fields_law (o L : ℕ) :
    law.map (fun (ω : Disorder) (j : Fin L) => ω (o+j.val)) =
      Measure.pi (fun _ : Fin L => WeakLink.unif) := by
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (fun a b h => Fin.ext (Nat.add_left_cancel h))

/-- A full-real-row-rank collection of fixed physical bare gaps has the
product moment bound with one constant per row. Neither the box length
nor the size of an integer minor appears in that constant. -/
theorem bare_rank_joint_moment {ι : Type*} [Fintype ι]
    (Δ : ℝ) (o : ℕ) (s t : ι → Config L) (center : ι → ℝ)
    (rank : Function.Surjective (fun x : Fin L → ℝ =>
      fun a => ∑ j, (bareGapRows s t a j : ℝ)*x j))
    {σ : ℝ} (hs : 0<σ) (small : σ<1) :
    (∫⁻ ω, ∏ a, ENNReal.ofReal ((|bareEnergy Δ ω o L (s a)-bareEnergy Δ ω o L (t a)-center a|⁻¹)^σ)
      ∂law) ≤ ENNReal.ofReal (((1/2:ℝ)^σ)/(1-σ))^Fintype.card ι := by
  let A := bareGapRows s t
  let c (a : ι) := (bareEnergy Δ 0 o L (s a)-bareEnergy Δ 0 o L (t a)-center a)/2
  let X (ω : Disorder) (j : Fin L) := ω (o+j.val)
  let g (x : Fin L → ℝ) a := c a+∑ j, (A a j:ℝ)*x j
  let f (x : Fin L → ℝ) := ∏ a, ENNReal.ofReal (((2*|g x a|)⁻¹)^σ)
  have mf : Measurable f := by
    apply Finset.measurable_prod
    intro a _
    have mg : Measurable fun x : Fin L → ℝ => g x a := by
      dsimp [g]
      exact measurable_const.add (Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j))
    exact (((mg.abs.const_mul 2).inv).pow_const σ).ennreal_ofReal
  have mp : MeasurePreserving X law (Measure.pi fun _ => WeakLink.unif) :=
    ⟨measurable_pi_iff.mpr (fun j => measurable_pi_apply (o+j.val)),box_fields_law o L⟩
  have gap (ω : Disorder) (a : ι) :
      bareEnergy Δ ω o L (s a)-bareEnergy Δ ω o L (t a)-center a = 2*g (X ω) a := by
    rw [bareEnergy_gap_affine]
    dsimp [g,c,A,bareGapRows,X]
    ring
  have eq (ω : Disorder) :
      (∏ a, ENNReal.ofReal ((|bareEnergy Δ ω o L (s a)-bareEnergy Δ ω o L (t a)-center a|⁻¹)^σ)) = f (X ω) := by
    simp only [gap,f,abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  simp_rw [eq]
  rw [mp.lintegral_comp mf]
  exact BareJointGaps.joint_moment A c rank hs small

end BoundedMBL
