import imbrie.PhysicalStep

/-! # The first quadratic diagonal and its longitudinal field response

In the first Lie correction the commutator of two different flips has zero
diagonal. The same-site commutator comes with coefficient one half. Its
energy shift has a small secant on the nonresonant field slices.
-/

noncomputable section
open MBL Matrix BoundedMBL
namespace ImbrieModel
variable {L : ℕ}

private theorem flip_eq_iff (s : Config L) (i j : Fin L) :
    flip s i = flip s j ↔ i = j := by
  constructor
  · intro eq
    by_contra ne
    have h := congrFun eq i
    rw [flip_same, flip_other _ ne] at h
    revert h
    generalize s i = b
    fin_cases b <;> decide
  · rintro rfl; rfl

private theorem back_flip (s : Config L) (i j : Fin L) :
    s = flip (flip s i) j ↔ i = j := by
  constructor
  · intro h
    have e := congrArg (fun t => flip t j) h
    simpa only [flip_flip, flip_eq_iff, eq_comm] using e
  · rintro rfl; simp

/-- The leading BCH diagonal receives contributions only from a flip paired
with itself. The expression is total at a zero gap, as is `swGenerator`. -/
theorem flip_commutator_diag (e : Config L → ℝ) (a b : ℝ) (i j : Fin L) (s : Config L) :
    let V := (a : ℂ) • siteOp i (pauli 0)
    let T := (b : ℂ) • siteOp j (pauli 0)
    let A := swGenerator e V
    (A*T-T*A) s s = if i = j then ((2*a*b/(e s - e (flip s i)) : ℝ) : ℂ) else 0 := by
  classical
  intro V T A
  have ent (v : ℝ) (k : Fin L) (u t : Config L) :
      ((v : ℂ) • siteOp k (pauli 0)) u t = if t = flip u k then (v : ℂ) else 0 :=
    FirstRotation.transverse_entry v k u t
  have at' : (A*T) s s = A s (flip s i)*T (flip s i) s := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single (flip s i)
    · intro t _ hn
      simp only [A, swGenerator, Matrix.of_apply, V, ent, ite_eq_right hn, mul_zero, zero_mul]
    · simp
  have ta : (T*A) s s = T s (flip s j)*A (flip s j) s := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single (flip s j)
    · intro t _ hn
      simp only [T, ent, ite_eq_right hn, zero_mul]
    · simp
  rw [Matrix.sub_apply, at', ta]
  by_cases ij : i = j
  · subst j
    simp only [A, swGenerator, Matrix.of_apply, V, T, ent, ite_true,
      eq_self, flip_flip]
    rw [show e (flip s i) - e s = -(e s - e (flip s i)) by ring, inv_neg]
    push_cast
    ring
  · simp only [A, swGenerator, Matrix.of_apply, V, T, ent, back_flip, ite_true,
      ite_eq_right ij, ite_eq_right (Ne.symm ij), mul_zero, sub_zero]

def quadraticShift (γ : ℝ) (ω : Disorder) (o : ℤ) (s : Config L) (i : Fin L) : ℝ :=
  (γ * transverse ω (o + (i.val : ℤ)))^2 /
    (bareEnergy ω o s - bareEnergy ω o (flip s i))

/-- The diagonal of the degree-two BCH contribution [A,V] - [A,T]/2, with
T the accepted part of the full transverse interaction V. -/
theorem quadratic_bch_diag (γ : ℝ) (ω : Disorder) (o : ℤ) (s : Config L)
    (good : Finset (Fin L)) :
    let v (i : Fin L) := flipTerm γ ω o i
    let A := ∑ i ∈ good, swGenerator (bareEnergy ω o) (v i)
    let V := ∑ i, v i
    let T := ∑ i ∈ good, v i
    ((A*V-V*A) - (2 : ℂ)⁻¹ • (A*T-T*A)) s s =
      ∑ i ∈ good, (quadraticShift γ ω o s i : ℂ) := by
  classical
  intro v A V T
  let gen (i : Fin L) := swGenerator (bareEnergy ω o) (v i)
  have c (B : Finset (Fin L)) (hB : good ⊆ B) :
      (A*(∑ j ∈ B, v j) - (∑ j ∈ B, v j)*A) s s =
        ∑ i ∈ good, 2 * (quadraticShift γ ω o s i : ℂ) := by
    change ((∑ i ∈ good, gen i) * (∑ j ∈ B, v j) - (∑ j ∈ B, v j) * (∑ i ∈ good, gen i)) s s = _
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply,
      Finset.sum_eq_single i]
    · rw [show (gen i*v i-v i*gen i) s s = _ from
        flip_commutator_diag (bareEnergy ω o) _ _ i i s]
      simp [quadraticShift, sq, div_eq_mul_inv, mul_assoc]
    · intro j _ ne
      simpa only [gen, v, flipTerm, ite_eq_right (Ne.symm ne)] using
        flip_commutator_diag (bareEnergy ω o) (γ * transverse ω (o + (i.val : ℤ)))
          (γ * transverse ω (o + (j.val : ℤ))) i j s
    · exact fun h => False.elim (h (hB hi))
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, c _ (Finset.subset_univ _),
    c _ (Finset.Subset.refl _), ← Finset.mul_sum]
  ring

/-- On two configurations of disorder with the same incident bonds and
transverse amplitude, the first diagonal correction has a small secant.
The two samples can lie in distinct components of the accepted field set. -/
theorem quadraticShift_field_secant (γ : ℝ) {ε : ℝ} (he : 0 < ε)
    (ω ω' : Disorder) (o : ℤ) (s : Config L) (i : Fin L)
    (regular : ¬SiteResonant ε ω (o + (i.val : ℤ)))
    (regular' : ¬SiteResonant ε ω' (o + (i.val : ℤ)))
    (left : bond ω (o + (i.val : ℤ) - 1) = bond ω' (o + (i.val : ℤ) - 1))
    (right : bond ω (o + (i.val : ℤ)) = bond ω' (o + (i.val : ℤ)))
    (same : transverse ω (o + (i.val : ℤ)) = transverse ω' (o + (i.val : ℤ))) :
    let x := o + (i.val : ℤ)
    |quadraticShift γ ω o s i - quadraticShift γ ω' o s i| ≤
      2 * (γ * transverse ω x / ε)^2 * |field ω x - field ω' x| := by
  intro x
  let d := bareEnergy ω o s - bareEnergy ω o (flip s i)
  let d' := bareEnergy ω' o s - bareEnergy ω' o (flip s i)
  have hd : ε ≤ |d| := gap_le_of_not_siteResonant regular s
  have hd' : ε ≤ |d'| := gap_le_of_not_siteResonant regular' s
  have nz := abs_pos.mp (he.trans_le hd)
  have nz' := abs_pos.mp (he.trans_le hd')
  have dif : |d'-d| = 2 * |field ω x - field ω' x| := by
    dsimp [d,d']
    rw [bareEnergy_flip_sub, bareEnergy_flip_sub, left, right, ← mul_sub]
    rw [show ∀ a b c k : ℝ, (a+c+k)-(b+c+k) = a-b by intros; ring]
    rw [abs_mul, abs_mul, abs_sub_comm]
    simp [x, spinSign, apply_ite abs]
  let a := γ * transverse ω' x
  change |(γ * transverse ω x)^2/d - (γ * transverse ω' x)^2/d'| ≤ _
  change transverse ω x = transverse ω' x at same
  rw [same]
  change |a^2/d-a^2/d'| ≤ 2*(a/ε)^2*_
  rw [show a^2/d - a^2/d' = a^2*(d'-d)/(d*d') by field_simp,
    abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), dif]
  apply (div_le_iff₀ (mul_pos (he.trans_le hd) (he.trans_le hd'))).mpr
  calc
    _ = (2*(a/ε)^2*|field ω x - field ω' x|)*(ε*ε) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hd hd' he.le (abs_nonneg _)) (by positivity)

end ImbrieModel
