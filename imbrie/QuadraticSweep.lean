import imbrie.FirstQuadraticRemainder
import imbrie.FiniteSweepTail
import imbrie.FirstPaddedHull

/-! # The second perturbative rotation at fixed spatial weights -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone BoundedMBL BoundedMBL.Multiscale MeasureTheory NormedSpace Matrix Filter
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.QuadraticSweep

variable {L : ℕ}

/-- Fixed counting constants can be absorbed by spending a strict margin
in the coupling exponent. -/
theorem absorb (C : ℝ) {a b : ℝ} (hab : b < a) :
    ∀ᶠ t : ℝ in atTop, C*Real.exp (-a*t) ≤ Real.exp (-b*t) := by
  filter_upwards [eventually_ge_atTop (Real.log (max 1 C)/(a-b))] with t ht
  have bnd := (div_le_iff₀ (sub_pos.mpr hab)).mp ht
  have pos : 0 < max 1 C := zero_lt_one.trans_le (le_max_left ..)
  have pre : C ≤ Real.exp ((a-b)*t) :=
    (le_max_right 1 C).trans ((Real.exp_log pos).symm.le.trans (Real.exp_le_exp.mpr (by linarith)))
  apply (mul_le_mul_of_nonneg_right pre (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

def smallMass (t : ℝ) := Real.exp (-(3/2)*t)
def inputMass (t : ℝ) := Real.exp (-(3/4)*t)
def ratio (t : ℝ) := 4*Real.exp 1*smallMass t

/-- A quarter power of the coupling remains available to absorb numerical
constants after rotating the old resonant transverse flips. -/
theorem budgets : ∀ᶠ t : ℝ in atTop,
    ratio t ≤ 1/2 ∧ smallMass t ≤ 1 ∧
    Real.exp 2*Real.exp (-t)+smallMass t ≤ inputMass t ∧
    (inputMass t+2*smallMass t)*ratio t/(1-ratio t) + Real.exp (-(12*t/5)) ≤ Real.exp (-2*t) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    absorb (8*Real.exp 1) (a:=3/2) (b:=0) (by norm_num),
    absorb (Real.exp 2+1) (a:=1) (b:=3/4) (by norm_num),
    absorb (24*Real.exp 1+1) (a:=9/4) (b:=2) (by norm_num)] with t ht sm inc out
  have hq : ratio t ≤ 1/2 := by
    simp only [neg_zero,zero_mul,Real.exp_zero] at sm
    dsimp [ratio,smallMass]
    linarith only [sm]
  have less : smallMass t ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have leI : smallMass t ≤ inputMass t := Real.exp_le_exp.mpr (by linarith)
  have hH : Real.exp (-(12*t/5)) ≤ Real.exp (-(9/4)*t) := Real.exp_le_exp.mpr (by linarith)
  have hq0 : 0 ≤ ratio t := by unfold ratio smallMass; positivity
  have id : inputMass t*smallMass t = Real.exp (-(9/4)*t) := by
    unfold inputMass smallMass
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨hq, Real.exp_le_one_iff.mpr (by linarith), ?_, ?_⟩
  · apply (add_le_add_right less _).trans
    simpa only [inputMass,add_mul,one_mul,neg_one_mul] using inc
  · have bound : (inputMass t+2*smallMass t)*ratio t/(1-ratio t) ≤ 6*inputMass t * ratio t := by
      apply (div_le_iff₀ (by linarith only [hq])).mpr
      have p : 0 ≤ 6*inputMass t*ratio t := by dsimp [inputMass]; positivity
      have h := mul_le_mul_of_nonneg_left (by linarith only [hq] : (1/2:ℝ) ≤ 1-ratio t) p
      linarith only [h, mul_le_mul_of_nonneg_right leI hq0]
    apply (add_le_add bound hH).trans
    rw [show 6*inputMass t*ratio t = 24*Real.exp 1*(inputMass t*smallMass t) by unfold ratio; ring,id]
    simpa only [add_mul, one_mul] using out

/-- A coupling-independent tail bound for the product of two small
finite-range rotations. -/
def firstFactor : ℝ := 4*Real.exp 2
def secondFactor : ℝ := firstFactor + Real.sqrt (4*FiniteSweepTail.farConstant 1 1 2 firstFactor)

theorem two_tails {ι χ : Type} [Fintype ι] [Fintype χ]
    (A : Interaction L ι) (B : Interaction L χ) (U V : Frame L)
    (u : (U : Op L) = exp A.total) (v : (V : Op L) = exp B.total)
    (skA : star A.total = -A.total) (skB : star B.total = -B.total)
    (intA : A.Intervals) (intB : B.Intervals) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (qa : 4*Real.exp 1*a ≤ 1/2) (qb : 4*Real.exp 1*b ≤ 1/2)
    (mA : A.Bounded 2 a) (mB : B.Bounded 2 b) (i : Fin L) (s : Fin 3) (r : ℕ) :
    tail (V*U) i s r ≤ secondFactor*Real.exp (-(1/8)*r) := by
  have old (j : Fin L) (p : Fin 3) (d : ℕ) : tail U j p d ≤ firstFactor * Real.exp (-(1:ℝ)*d) := by
    have h := lbit_tail_of_generator A intA U u skA (ν:=1) (μ:=2) zero_lt_one (by norm_num)
      a0 mA (by norm_num; linarith only [qa]) j p d
    norm_num only [show (2:ℝ)-1=1 by norm_num, div_one] at h
    apply h.trans (mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le)
    apply (div_le_iff₀ (by linarith only [qa])).mpr
    dsimp [firstFactor]
    exact (by linarith only [mul_le_mul_of_nonneg_left qa (Real.exp_pos 2).le])
  have inc := FiniteSweepTail.increment_bound B U V v skB intB (a:=b) (b:=1) (ν:=1) (μ:=2)
    b0 b1 zero_lt_one zero_lt_one (by norm_num) (by dsimp [firstFactor]; positivity) mB
    (by simpa only [show (2:ℝ)-1=1 by norm_num,div_one] using qb)
    i s r (fun j _ l _ p => old j p _)
  have triangle : tail (V*U) i s r ≤ tail U i s r + BoundedMBL.ScaleClass.increment U (V*U) i s r := by
    simp only [tail,MFI.opNorm_eq,BoundedMBL.ScaleClass.increment,Anderson.localize_sub]
    convert norm_add_le (lbit U i s-localize (ball i r) (lbit U i s))
      ((lbit (V*U) i s-lbit U i s)-(localize (ball i r) (lbit (V*U) i s)-localize (ball i r) (lbit U i s))) using 2
    abel
  have slow : Real.exp (-(1:ℝ)*r) ≤ Real.exp (-(1/8)*r) :=
    Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  let F := FiniteSweepTail.farConstant 1 1 2 firstFactor
  have f0 : 0 ≤ F := by
    dsimp [F,FiniteSweepTail.farConstant,firstFactor]
    apply add_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))) (by positivity)
  have sz : Real.sqrt (4*b*F) ≤ Real.sqrt (4*F) := Real.sqrt_le_sqrt (by
    nlinarith only [mul_le_mul_of_nonneg_right b1 f0])
  rw [show min (1:ℝ) 1 = 1 from min_self _] at inc
  apply triangle.trans ((add_le_add (old i s r) inc).trans _)
  rw [secondFactor,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left slow (by dsimp [firstFactor]; positivity))
    (mul_le_mul_of_nonneg_right sz (Real.exp_pos _).le)

/-- The complete old resonant linear bank may enter the second Lie
correction. Its commutator with the small quadratic generator fits inside
the target error density. -/
theorem rotate {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]
    (A : Interaction L ι) (R : Interaction L χ) (S : Interaction L κ)
    (U V : Frame L) (H D X : Op L) (t : ℝ) (v : (V : Op L) = exp A.total)
    (sk : star A.total = -A.total) (cancel : A.total*D-D*A.total = -S.total)
    (form : inEigenbasis U H = D + R.total + X)
    (xbound : ‖X‖ ≤ (L:ℝ)*Real.exp (-(12*t/5)))
    (ia : A.Intervals) (ir : R.Intervals) (isrc : S.Intervals)
    (rn : ∀ j, (R.region j).Nonempty) (sn : ∀ j, (S.region j).Nonempty)
    (ga : A.Bounded 2 (smallMass t)) (rb : R.Bounded 2 (inputMass t)) (sb : S.Bounded 2 (smallMass t))
    (small : ratio t ≤ 1/2)
    (budget : (inputMass t+2*smallMass t)*ratio t/(1-ratio t)+Real.exp (-(12*t/5)) ≤ Real.exp (-2*t)) :
    ∃ X' : Op L, inEigenbasis (V*U) H = D + (R.total-S.total) + X' ∧
      ‖X'‖ ≤ (L:ℝ)*Real.exp (-2*t) := by
  let T := SweptPulledLie.correction A R S
  have a0 : 0 ≤ smallMass t := (Real.exp_pos _).le
  have b0 : 0 ≤ inputMass t := (Real.exp_pos _).le
  have q : 4*Real.exp 1*smallMass t/((2:ℝ)-1) = ratio t := by unfold ratio; norm_num
  have out := SweptPulledLie.eliminate A R S D cancel ia ir isrc (ν:=1) zero_le_one
    (by norm_num) a0 b0 a0 ga rb sb (by rw [q]; linarith only [small])
  rw [q] at out
  have bounds := FirstField.total_norm_of_site_bound T zero_le_one out.2.2 (by
    intro j hj
    cases j with
    | inl W =>
      change W = ∅ at hj
      subst W
      exact FirstField.lieTail_empty A S _ sn
    | inr W =>
      change W = ∅ at hj
      subst W
      exact FirstField.lieTail_empty A (SweptPulledLie.kept R S) _ (fun j => by
        cases j with
        | inl j => exact rn j
        | inr j => exact sn j))
  refine ⟨T.total + inEigenbasis V X,?_,?_⟩
  · have comp : inEigenbasis (V*U) H = inEigenbasis V (inEigenbasis U H) := by
      simp only [inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
    have add (Y Z : Op L) : inEigenbasis V (Y+Z) = inEigenbasis V Y + inEigenbasis V Z := by
      simp only [inEigenbasis,Matrix.add_mul,Matrix.mul_add]
    have first : inEigenbasis V (D+R.total) = D+(R.total-S.total)+T.total := by
      simpa only [inEigenbasis,v,star_exp,sk] using out.1
    rw [comp,form,add,first,add_assoc]
  · apply (norm_add_le ..).trans
    rw [norm_inEigenbasis]
    exact (add_le_add bounds xbound).trans (by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg _))

/-- At fixed spatial weight the first physical generator has a small norm
uniformly over box lengths and disorder samples at sufficiently large t. -/
theorem bulk_small : ∀ᶠ t : ℝ in atTop, ∀ γ : ℝ, |γ| = Real.exp (-t) →
    ∀ (o : ℤ) (L : ℕ) (ω : Disorder), (∀ j, |transverse ω j| ≤ 1) →
      let G := FirstField.generator (L:=L) γ (Real.exp (-t/20)) o ω
      ∃ a ≥ (0:ℝ), G.Bounded 2 a ∧ 4*Real.exp 1*a ≤ 1/2 := by
  filter_upwards [absorb (8*Real.exp 1*(3*Real.exp (3*2))) (a:=19/20) (b:=0) (by norm_num)] with t h
  intro γ size o L ω amp G
  let a := 3*Real.exp (3*2)*(|γ|/Real.exp (-t/20))
  refine ⟨a, by dsimp [a]; positivity, FirstField.generator_bound γ _ 2 o ω (Real.exp_pos _)
    (by norm_num) amp,?_⟩
  dsimp only [a]
  rw [size, ← Real.exp_sub, show -t- -t/20 = -(19/20)*t by ring]
  simp only [neg_zero,zero_mul,Real.exp_zero] at h
  linarith only [h]

end ImbrieModel.Multiscale.QuadraticSweep

