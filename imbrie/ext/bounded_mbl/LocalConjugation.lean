import imbrie.ext.bounded_mbl.InteractionNorm

/-! # Exponential conjugation of interactions in a weaker spatial weight -/

open MBL Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.Interaction

universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- Each order retains the original term and the ordered list of generator
terms acting on it. -/
def Word (ι κ : Type u) : ℕ → Type u
  | 0 => κ
  | n+1 => ι × Word ι κ n

@[implicit_reducible] instance wordFintype : (n : ℕ) → Fintype (Word ι κ n)
  | 0 => inferInstanceAs (Fintype κ)
  | n+1 => @instFintypeProd ι _ _ (wordFintype n)

private theorem fintype_zero : wordFintype (ι := ι) (κ := κ) 0 = (inferInstance : Fintype κ) := Subsingleton.elim ..
private theorem fintype_succ (n : ℕ) : wordFintype (ι := ι) (κ := κ) (n+1) =
    (inferInstance : Fintype (ι × Word ι κ n)) := Subsingleton.elim ..

def nested (A : Interaction L ι) (B : Interaction L κ) : (n : ℕ) → Interaction L (Word ι κ n)
  | 0 => B
  | n+1 => A.bracket (nested A B n)

private theorem bounded_grid (A : Interaction L ι) (B : Interaction L κ) {ν δ a b : ℝ}
    (hν : 0 ≤ ν) (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    A.Bounded (ν+n*δ) a → B.Bounded (ν+n*δ) b →
    (nested A B n).Bounded ν ((4*a/δ)^n*b) := by
  induction n generalizing ν with
  | zero =>
    intro _ hB
    change @Bounded L κ (wordFintype (ι := ι) (κ := κ) 0) B ν _
    rw [fintype_zero (ι := ι) (κ := κ)]
    simpa using hB
  | succ n ih =>
    intro hA hB
    have eq : ν+(n+1 : ℕ)*δ = (ν+δ)+n*δ := by push_cast; ring
    rw [eq] at hA hB
    have hprev := ih (by linarith : 0 ≤ ν+δ) hA hB
    have hlow := hA.weaken (le_add_of_nonneg_right (show 0 ≤ (n:ℝ)*δ by positivity))
    have h := bounded_bracket hν (by linarith : ν < ν+δ) hlow hprev ha (by positivity)
    have bound : 4*a*((4*a/δ)^n*b)/(ν+δ-ν) = (4*a/δ)^(n+1)*b := by rw [pow_succ,show ν+δ-ν=δ by ring]; ring
    rw [bound] at h
    rw [fintype_succ (ι := ι) (κ := κ) n]
    exact h

/-- The factorial in the exponential series compensates for distributing
the available weight loss among arbitrarily many commutators. -/
theorem nested_coefficient_le (A : Interaction L ι) (B : Interaction L κ) {μ ν a b : ℝ}
    (hν : 0 ≤ ν) (h : ν < μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A.Bounded μ a) (hB : B.Bounded μ b) (n : ℕ) (i : Fin L) :
    (∑ x, if i ∈ (nested A B n).region x then (nested A B n).weight ν x else 0) / n.factorial ≤
      b*(4*Real.exp 1*a/(μ-ν))^n := by
  cases n with
  | zero =>
    change (∑ x ∈ (@Finset.univ κ (wordFintype (ι := ι) (κ := κ) 0)), if i ∈ B.region x then B.weight ν x else 0) / _ ≤ _
    rw [fintype_zero (ι := ι) (κ := κ)]
    simpa using hB.weaken h.le i
  | succ k =>
    let n := k+1
    have hn : (0:ℝ) < n := by dsimp [n]; positivity
    let δ := (μ-ν)/n
    have hδ : 0 < δ := div_pos (sub_pos.mpr h) hn
    have eq : ν+n*δ = μ := by dsimp [δ]; field_simp; ring
    have grid := bounded_grid A B hν hδ ha hb n (eq ▸ hA) (eq ▸ hB) i
    have fact := Real.pow_div_factorial_le_exp (n : ℝ) hn.le n
    rw [show Real.exp (n:ℝ) = (Real.exp 1)^n by simpa only [mul_one] using Real.exp_nat_mul 1 n] at fact
    have coef : 4*a/δ = 4*a/(μ-ν)*n := by dsimp [δ]; field_simp
    change _ / (n.factorial : ℝ) ≤ b*(4*Real.exp 1*a/(μ-ν))^n
    refine (div_le_div_of_nonneg_right grid (by positivity)).trans ?_
    calc
      _ = (b*(4*a/(μ-ν))^n)*((n:ℝ)^n/n.factorial) := by rw [coef,mul_pow]; ring
      _ ≤ (b*(4*a/(μ-ν))^n)*(Real.exp 1)^n := mul_le_mul_of_nonneg_left (by simpa only [mul_one] using fact) (by positivity)
      _ = _ := by rw [mul_assoc,← mul_pow]; congr 2; ring

open NormedSpace

private abbrev EndOp (L : ℕ) := Op L →L[ℂ] Op L

private theorem eval_exp (f : EndOp L) (X : Op L) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((f^n) X)) ((exp f) X) := by
  let ev := ContinuousLinearMap.apply ℂ (Op L) X
  exact (exp_series_hasSum_exp' (𝕂 := ℂ) f).map ev.toAddMonoidHom ev.continuous

private theorem exp_left (A X : Op L) :
    (exp (ContinuousLinearMap.mul ℂ (Op L) A)) X = exp A*X := by
  let f := ContinuousLinearMap.mul ℂ (Op L) A
  have pow (n : ℕ) : (f^n) X = A^n*X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' f]
      change A*((f^n) X) = _
      rw [ih,pow_succ' A,mul_assoc]
  have hs := (exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_right X
  apply (eval_exp f X).unique
  simpa only [pow,smul_mul_assoc] using hs

private theorem exp_right (A X : Op L) :
    (exp ((ContinuousLinearMap.mul ℂ (Op L)).flip A)) X = X*exp A := by
  let f := (ContinuousLinearMap.mul ℂ (Op L)).flip A
  have pow (n : ℕ) : (f^n) X = X*A^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' f]
      change (f^n) X*A = _
      rw [ih,pow_succ A,mul_assoc]
  have hs := (exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_left X
  apply (eval_exp f X).unique
  simpa only [pow,mul_smul_comm] using hs

/-- Commutation with a fixed generator as a continuous linear map. -/
def ad (S : Op L) : Op L →L[ℂ] Op L :=
  ContinuousLinearMap.mul ℂ (Op L) S + (ContinuousLinearMap.mul ℂ (Op L)).flip (-S)

theorem ad_apply (S X : Op L) : ad S X = S*X-X*S := by
  change S*X+X*(-S) = _
  rw [mul_neg,sub_eq_add_neg]

theorem ad_pow_total (A : Interaction L ι) (B : Interaction L κ) (n : ℕ) :
    (ad A.total^n) B.total = (nested A B n).total := by
  induction n with
  | zero => simp only [pow_zero,nested]; rfl
  | succ n ih =>
    rw [pow_succ' (ad A.total)]
    change ad A.total ((ad A.total^n) B.total) = _
    rw [ih,ad_apply,fintype_succ (ι := ι) (κ := κ) n]
    exact (total_bracket A (nested A B n)).symm

theorem hasSum_ad (S X : Op L) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((ad S^n) X)) (exp S*X*exp (-S)) := by
  let f := ContinuousLinearMap.mul ℂ (Op L) S
  let g := (ContinuousLinearMap.mul ℂ (Op L)).flip (-S)
  have comm : Commute f g := by
    apply ContinuousLinearMap.ext
    intro Y
    exact (mul_assoc _ _ _).symm
  have heq : (exp (f+g)) X = exp S*X*exp (-S) := by
    rw [NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) comm (by rw [expSeries_radius_eq_top]; exact edist_lt_top ..) (by rw [expSeries_radius_eq_top]; exact edist_lt_top ..)]
    change (exp f) ((exp g) X) = _
    rw [exp_left,exp_right,mul_assoc]
  rw [← heq]
  exact eval_exp (f+g) X

/-- Summing the explicit local commutator expansion gives the conjugation
of the actual finite-volume matrix. -/
theorem hasSum_conjugation (A : Interaction L ι) (B : Interaction L κ) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (nested A B n).total)
      (exp A.total*B.total*exp (-A.total)) := by
  simpa only [ad_pow_total] using hasSum_ad A.total B.total

/-- All positive orders together have finite sitewise weight as soon as the
generator is small compared with the available loss of spatial weight. -/
theorem conjugation_tail_le (A : Interaction L ι) (B : Interaction L κ) {μ ν a b : ℝ}
    (hν : 0 ≤ ν) (h : ν < μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A.Bounded μ a) (hB : B.Bounded μ b)
    (small : 4*Real.exp 1*a/(μ-ν) < 1) (m : ℕ) (i : Fin L) :
    let q := 4*Real.exp 1*a/(μ-ν)
    let mass (n : ℕ) := (∑ x, if i ∈ (nested A B n).region x then (nested A B n).weight ν x else 0)/n.factorial
    Summable (fun j => mass (m+j)) ∧ ∑' j, mass (m+j) ≤ b*q^m/(1-q) := by
  let q := 4*Real.exp 1*a/(μ-ν)
  dsimp only
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hs := (summable_geometric_of_lt_one hq small).mul_left (b*q^m)
  have bound (j : ℕ) := nested_coefficient_le A B hν h ha hb hA hB (m+j) i
  simp only [pow_add,← mul_assoc] at bound
  have non (j : ℕ) : 0 ≤ (∑ x, if i ∈ (nested A B (m+j)).region x then (nested A B (m+j)).weight ν x else 0)/(m+j).factorial := by
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro x _
    split_ifs <;> first | exact weight_nonneg .. | rfl
  have absSum := Summable.of_nonneg_of_le non bound hs
  exact ⟨absSum,(absSum.tsum_le_tsum bound hs).trans_eq (by change (∑' j, b*q^m*q^j) = b*q^m/(1-q); rw [tsum_mul_left,tsum_geometric_of_lt_one hq small,div_eq_mul_inv (b*q^m)])⟩

end BoundedMBL.Interaction
