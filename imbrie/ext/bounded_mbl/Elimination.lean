import imbrie.ext.bounded_mbl.LocalConjugation

/-! # A complete Lie conjugation after homological cancellation -/

open MBL Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.Interaction

universe u
variable {L : ℕ} {ι κ χ : Type u} [Fintype ι] [Fintype κ] [Fintype χ]

/-- The coefficient of the perturbation at order `n` after subtracting the
contribution generated from the diagonal background. In particular it vanishes at zero. -/
def elimCoeff (n : ℕ) : ℝ := (n.factorial : ℝ)⁻¹-((n+1).factorial : ℝ)⁻¹

theorem elimCoeff_bounds (n : ℕ) : 0 ≤ elimCoeff n ∧ elimCoeff n ≤ (n.factorial : ℝ)⁻¹ := by
  unfold elimCoeff
  have h : (n.factorial : ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  exact ⟨sub_nonneg.mpr (inv_anti₀ (by positivity) h),sub_le_self _ (by positivity)⟩

/-- If the frozen generator leaves an explicitly decomposed first-order defect
`E`, the conjugated remainder is an exact series in local commutators of `V`
and `E`. There is no norm of the extensive background in its coefficients. -/
theorem hasSum_elimination (A : Interaction L ι) (V : Interaction L κ) (E : Interaction L χ)
    (D : Op L) (cancel : A.total*D-D*A.total+V.total = E.total) :
    HasSum (fun n : ℕ => (elimCoeff n : ℂ) • (nested A V n).total +
        ((n+1).factorial : ℂ)⁻¹ • (nested A E n).total)
      (exp A.total*(D+V.total)*exp (-A.total)-D) := by
  let f := ad A.total
  have hom : f D = E.total-V.total := by rw [← cancel,show f D = A.total*D-D*A.total from ad_apply ..]; abel
  have shift (n : ℕ) : (f^(n+1)) D = (nested A E n).total-(nested A V n).total := by
    rw [pow_succ]
    change (f^n) (f D) = _
    rw [hom,map_sub,ad_pow_total,ad_pow_total]
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_ad A.total D)
  simp only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,pow_zero,
    one_apply_eq_self] at hs
  have both := hs.add (hasSum_conjugation A V)
  rw [show exp A.total*D*exp (-A.total)-D+exp A.total*V.total*exp (-A.total) =
      exp A.total*(D+V.total)*exp (-A.total)-D by rw [mul_add,add_mul]; abel] at both
  apply both.congr_fun
  intro n
  change _ = ((n+1).factorial : ℂ)⁻¹ • ((f^(n+1)) D) + _
  rw [shift,smul_sub]
  simp only [elimCoeff,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast,sub_smul]
  abel

/-- Sitewise strength of one order, before division by the series coefficient. -/
def siteMass (V : Interaction L κ) (ν : ℝ) (i : Fin L) :=
  ∑ x, if i ∈ V.region x then V.weight ν x else 0

theorem siteMass_nonneg (V : Interaction L κ) (ν : ℝ) (i : Fin L) : 0 ≤ siteMass V ν i :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> first | exact V.weight_nonneg ν x | rfl

/-- The full remainder after one elimination has weighted strength at most
`(b*q+c)/(1-q)` for perturbation strength `b` and first-order defect `c`. -/
theorem elimination_mass (A : Interaction L ι) (V : Interaction L κ) (E : Interaction L χ)
    {μ ν a b c : ℝ} (hν : 0 ≤ ν) (h : ν < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : A.Bounded μ a) (hV : V.Bounded μ b) (hE : E.Bounded μ c)
    (small : 4*Real.exp 1*a/(μ-ν) < 1) (i : Fin L) :
    let q := 4*Real.exp 1*a/(μ-ν)
    let mass (n : ℕ) := elimCoeff n*siteMass (nested A V n) ν i +
      siteMass (nested A E n) ν i/(n+1).factorial
    Summable mass ∧ ∑' n, mass n ≤ (b*q+c)/(1-q) := by
  let q := 4*Real.exp 1*a/(μ-ν)
  let x (n : ℕ) := elimCoeff n*siteMass (nested A V n) ν i
  let y (n : ℕ) := siteMass (nested A E n) ν i/(n+1).factorial
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have nonx (n : ℕ) : 0 ≤ x n := mul_nonneg (elimCoeff_bounds n).1 (siteMass_nonneg ..)
  have nony (n : ℕ) : 0 ≤ y n := div_nonneg (siteMass_nonneg ..) (by positivity)
  have bx (n : ℕ) : x (n+1) ≤ b*q*q^n := by
    rw [mul_assoc,← pow_succ']
    refine (mul_le_mul_of_nonneg_right (elimCoeff_bounds _).2 (siteMass_nonneg ..)).trans ?_
    rw [← div_eq_inv_mul]
    exact nested_coefficient_le A V hν h ha hb hA hV _ i
  have by' (n : ℕ) : y n ≤ c*q^n := by
    refine le_trans ?_ (nested_coefficient_le A E hν h ha hc hA hE n i)
    exact div_le_div_of_nonneg_left (siteMass_nonneg ..) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  have geom := hasSum_geometric_of_lt_one hq small
  have xs := Summable.of_nonneg_of_le (fun n => nonx (n+1)) bx (geom.mul_left (b*q)).summable
  have ys := Summable.of_nonneg_of_le nony by' (geom.mul_left c).summable
  have x0 : x 0 = 0 := by simp [x,elimCoeff]
  have hxs : HasSum x (∑' n, x (n+1)) := (hasSum_nat_add_iff' 1).mp (by simpa only [Finset.sum_range_one,x0,sub_zero] using xs.hasSum)
  refine ⟨hxs.summable.add ys, ((hxs.add ys.hasSum).tsum_eq).le.trans ?_⟩
  have xle := xs.tsum_le_tsum bx (geom.mul_left (b*q)).summable
  have yle := ys.tsum_le_tsum by' (geom.mul_left c).summable
  rw [(geom.mul_left (b*q)).tsum_eq] at xle
  rw [(geom.mul_left c).tsum_eq] at yle
  exact (add_le_add xle yle).trans_eq (by ring)

end BoundedMBL.Interaction
