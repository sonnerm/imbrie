import imbrie.FullVolumeResponse
import imbrie.FullVolumeInverseBound
import imbrie.InstalledResponse

/-! # Weighted field response of the individual local inverse coefficients -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolumeResponse

open FullVolumeInverse Interaction

variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- On aligned support labels, a commutator difference is bounded by
varying first the source and then the diagonal. The weight is unchanged. -/
theorem weightedMass_bracket_secant (A B : Interaction L ι) (V W : Interaction L κ)
    (ab : A.region = B.region) (vw : V.region = W.region) {μ : ℝ} (μ0 : 0 ≤ μ) :
    weightedMass ((A.bracket V).difference (B.bracket W)
      (funext fun p => congrArg₂ (· ∪ ·) (congrFun ab p.1) (congrFun vw p.2))) μ ≤
    2*(weightedMass A μ*weightedMass (V.difference W vw) μ+
      weightedMass (A.difference B ab) μ*weightedMass W μ) := by
  let M := A.bracket (V.difference W vw)
  let N := (A.difference B ab).bracket W
  calc
    _ ≤ weightedMass M μ + weightedMass N μ := by
      simp only [weightedMass,Interaction.totalMass,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      rintro ⟨x,y⟩ _
      simp only [M,N,bracket,difference,Interaction.weight,← congrFun vw y]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      convert norm_add_le (A.term x*(V.term y-W.term y)-(V.term y-W.term y)*A.term x)
        ((A.term x-B.term x)*W.term y-W.term y*(A.term x-B.term x)) using 2
      noncomm_ring
    _ ≤ _ := by
      calc
        _ ≤ 2*(weightedMass A μ*weightedMass (V.difference W vw) μ)+
            2*(weightedMass (A.difference B ab) μ*weightedMass W μ) :=
          by simpa only [mul_assoc] using
            add_le_add (weightedMass_bracket_le A (V.difference W vw) μ0)
              (weightedMass_bracket_le (A.difference B ab) W μ0)
        _ = _ := by ring

/-- The total absolute weight of an aligned difference of nested terms
charges each possible far-diagonal variation once. No factorial is needed
because this is the whole weight of a single fixed-core expansion. -/
theorem weightedMass_nested_secant (A B : Interaction L ι) (V W : Interaction L κ)
    (ab : A.region = B.region) (vw : V.region = W.region) {μ a r b s : ℝ}
    (μ0 : 0 ≤ μ) (a0 : 0 ≤ a) (r0 : 0 ≤ r) (_b0 : 0 ≤ b) (_s0 : 0 ≤ s)
    (massA : weightedMass A μ ≤ a) (massB : weightedMass B μ ≤ a)
    (far : weightedMass (A.difference B ab) μ ≤ r*a)
    (base : weightedMass W μ ≤ b)
    (change : weightedMass (V.difference W vw) μ ≤ s) (n : ℕ) :
    weightedMass ((A.nested V n).difference (B.nested W n) (nested_regions ab vw n)) μ ≤
      (2*a)^n*(s+(n:ℝ)*r*b) := by
  have weightB (n : ℕ) : weightedMass (B.nested W n) μ ≤ (2*a)^n*b := by
    refine (weightedMass_nested_le B W μ0 n).trans ?_
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity [weightedMass_nonneg B μ])
        (mul_le_mul_of_nonneg_left massB (by norm_num)) n) base (weightedMass_nonneg W μ)
      (by positivity)
  induction n with
  | zero =>
    change @weightedMass L κ (wordFintype (ι := ι) (κ := κ) 0) (V.difference W vw) μ ≤ _
    rw [show wordFintype (ι := ι) (κ := κ) 0=(inferInstance : Fintype κ) from Subsingleton.elim ..]
    simpa using change
  | succ n ih =>
    rw [show wordFintype (ι := ι) (κ := κ) (n+1) =
      (inferInstance : Fintype (ι × Word ι κ n)) from Subsingleton.elim ..]
    let X := A.nested V n
    let Y := B.nested W n
    let eq : X.region = Y.region := nested_regions ab vw n
    refine (weightedMass_bracket_secant A B X Y ab eq μ0).trans ?_
    calc
      _ ≤ 2*(a*((2*a)^n*(s+(n:ℝ)*r*b))+(r*a)*((2*a)^n*b)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (mul_le_mul massA ih (weightedMass_nonneg _ _) a0)
          (mul_le_mul far (weightB n) (weightedMass_nonneg _ _) (mul_nonneg r0 a0))
      _ = _ := by rw [pow_succ]; push_cast; ring

private theorem inversePower_eq_iterate (e : Config L → ℝ) (V : Op L) (m : ℕ) :
    inversePower e V m = (swGenerator e)^[m] V := by
  induction m with
  | zero => rfl
  | succ m ih => rw [inversePower,Function.iterate_succ_apply',ih]

/-- The canonically grouped response of an exact inverse coefficient.
The far and near variations are priced separately at the same weight. -/
theorem degree_response (A B : Interaction L ι) (collar : Region L) (near far : Config L → ℝ)
    (V W : Op L) (vSupp : MFI.SupportedOn collar V) (wSupp : MFI.SupportedOn collar W)
    (ab : A.region = B.region) {p : Config L → Config L → Prop} {μ a r b g : ℝ}
    (μ0 : 0 ≤ μ) (a0 : 0 ≤ a) (r0 : 0 ≤ r) (b0 : 0 ≤ b) (hg : 0 < g)
    (massA : weightedMass A μ ≤ a) (massB : weightedMass B μ ≤ a)
    (dif : weightedMass (A.difference B ab) μ ≤ r*a)
    (eFloor : ∀ i j, p i j → g ≤ |frozenEnergy collar near i-frozenEnergy collar near j|)
    (fFloor : ∀ i j, p i j → g ≤ |frozenEnergy collar far i-frozenEnergy collar far j|)
    (drift : Config L → ℝ) (driftBound : ∀ i, |drift i| ≤ b)
    (driftGap : ∀ i j, p i j →
      (frozenEnergy collar near i-frozenEnergy collar near j)-
        (frozenEnergy collar far i-frozenEnergy collar far j) = drift i-drift j)
    (enV : ∀ i j, V i j ≠ 0 → p i j) (enW : ∀ i j, W i j ≠ 0 → p i j) (n : ℕ) :
    let M := 18/g
    let q := 2*a*M
    responseMass μ (degree A collar near V vSupp n) (degree B collar far W wSupp n) ≤
      Real.exp (μ*collar.card)*M*q^n*
        (‖V-W‖+(2*((n+1:ℕ):ℝ)*M*b+(n:ℝ)*r)*‖W‖) := by
  intro M q
  let X := seed collar near V vSupp (n+1)
  let Y := seed collar far W wSupp (n+1)
  let α := Real.exp (μ*collar.card)
  let c := α*M^(n+1)*‖W‖
  let d := α*M^(n+1)*(‖V-W‖+2*((n+1:ℕ):ℝ)*M*b*‖W‖)
  have xy : X.region = Y.region := rfl
  have yesY : weightedMass Y μ ≤ c := by
    simpa [weightedMass,Interaction.totalMass,Interaction.weight,Y,seed,inversePower_eq_iterate,
      c,α,M,mul_assoc] using mul_le_mul_of_nonneg_left
        (inverse_iterate_bound _ _ hg fFloor enW (n+1)) (Real.exp_pos (μ*collar.card)).le
  have yesD : weightedMass (X.difference Y xy) μ ≤ d := by
    simpa [weightedMass,Interaction.totalMass,Interaction.weight,X,Y,seed,difference,
      inversePower_eq_iterate,d,α,M,mul_assoc] using mul_le_mul_of_nonneg_left
        (inverse_iterate_secant _ _ drift V W hg b0 driftBound eFloor fFloor driftGap enV enW (n+1))
        (Real.exp_pos (μ*collar.card)).le
  have changed := weightedMass_nested_secant A B X Y ab xy μ0 a0 r0
    (show 0 ≤ c by positivity) (show 0 ≤ d by positivity) massA massB dif yesY yesD n
  have reg : (degree A collar near V vSupp n).region = (degree B collar far W wSupp n).region :=
    nested_regions ab xy n
  calc
    _ ≤ ∑ j, Real.exp (μ*((degree A collar near V vSupp n).region j).card) *
        ‖(degree A collar near V vSupp n).term j-(degree B collar far W wSupp n).term j‖ :=
      FiniteOrder.responseMass_le_sum_terms _ _ reg
    _ = weightedMass ((A.nested X n).difference (B.nested Y n) (nested_regions ab xy n)) μ := by
      unfold weightedMass
      apply Finset.sum_congr rfl
      intro j _
      simp only [degree,X,Y,scaled,difference,Interaction.weight,← smul_sub,norm_smul,
        Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    _ ≤ (2*a)^n*(d+(n:ℝ)*r*c) := changed
    _ = _ := by
      dsimp only [d,c,q,α]
      rw [pow_succ M,mul_pow]
      ring

private theorem bank_piece (A : Interaction L ι) (B : Region L) (e : Config L → ℝ) (V : Op L)
    (supp : MFI.SupportedOn B V) (S : Region L) :
    (bank A B e V supp).piece S = ∑' n, (degree A B e V supp n).piece S := by
  rw [Interaction.piece,Finset.sum_eq_single S]
  · simp [bank]
  · intro T _ ne
    simp [bank,ne]
  · simp

/-- Summing the actual inverse coefficients costs a geometric factor for
the numerator and one geometric first moment for each varying inverse
or far-diagonal factor. The far-diagonal response retains its small ratio. -/
theorem bank_response (A B : Interaction L ι) (collar : Region L) (near far : Config L → ℝ)
    (V W : Op L) (vSupp : MFI.SupportedOn collar V) (wSupp : MFI.SupportedOn collar W)
    (ab : A.region = B.region) {p : Config L → Config L → Prop} {μ a r b g : ℝ}
    (μ0 : 0 ≤ μ) (a0 : 0 ≤ a) (r0 : 0 ≤ r) (b0 : 0 ≤ b) (hg : 0 < g)
    (massA : weightedMass A μ ≤ a) (massB : weightedMass B μ ≤ a)
    (dif : weightedMass (A.difference B ab) μ ≤ r*a)
    (eFloor : ∀ i j, p i j → g ≤ |frozenEnergy collar near i-frozenEnergy collar near j|)
    (fFloor : ∀ i j, p i j → g ≤ |frozenEnergy collar far i-frozenEnergy collar far j|)
    (drift : Config L → ℝ) (driftBound : ∀ i, |drift i| ≤ b)
    (driftGap : ∀ i j, p i j →
      (frozenEnergy collar near i-frozenEnergy collar near j)-
        (frozenEnergy collar far i-frozenEnergy collar far j) = drift i-drift j)
    (enV : ∀ i j, V i j ≠ 0 → p i j) (enW : ∀ i j, W i j ≠ 0 → p i j)
    (vx : ∀ S, Summable fun n => (degree A collar near V vSupp n).piece S)
    (wx : ∀ S, Summable fun n => (degree B collar far W wSupp n).piece S)
    (small : 2*a*(18/g) ≤ 1/2) :
    let M := 18/g
    let q := 2*a*M
    responseMass μ (bank A collar near V vSupp) (bank B collar far W wSupp) ≤
      Real.exp (μ*collar.card)*M*(2*‖V-W‖+(8*M*b+4*r*q)*‖W‖) := by
  intro M q
  let α := Real.exp (μ*collar.card)*M
  let U := ‖V-W‖+2*M*b*‖W‖
  let H := (2*M*b+r)*‖W‖
  have q0 : 0 ≤ q := by positivity
  have half : q ≤ 1/2 := small
  have q1 : q < 1 := by linarith only [half]
  have den : 0 < 1-q := sub_pos.mpr q1
  have geom := (hasSum_geometric_of_lt_one q0 q1).mul_left U
  have moment := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg q0])).mul_left H
  have val : HasSum (fun n : ℕ => α*q^n*(‖V-W‖+(2*((n+1:ℕ):ℝ)*M*b+(n:ℝ)*r)*‖W‖))
      (α*(U*(1-q)⁻¹+H*(q/(1-q)^2))) := by
    apply ((geom.add moment).mul_left α).congr_fun
    intro n
    dsimp [U,H]
    push_cast
    ring
  have total : responseMass μ (bank A collar near V vSupp) (bank B collar far W wSupp) ≤
      α*(U*(1-q)⁻¹+H*(q/(1-q)^2)) := by
    unfold responseMass
    simp only [bank_piece]
    exact sum_response_of_hasSum (fun S => (vx S).hasSum) (fun S => (wx S).hasSum) val
      (fun n => degree_response A B collar near far V W vSupp wSupp ab μ0 a0 r0 b0 hg
        massA massB dif eFloor fFloor drift driftBound driftGap enV enW n)
  have inv : (1-q)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ den).mpr (by linarith only [half])
  have ratio : q/(1-q)^2 ≤ 4*q := by
    apply (div_le_iff₀ (sq_pos_of_pos den)).mpr
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 4*(1-q)^2 by
      nlinarith only [half,sq_nonneg (q-1/2)]) q0
    nlinarith only [h]
  have ratio2 : q/(1-q)^2 ≤ 2 := ratio.trans (by linarith only [half])
  refine total.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  dsimp only [U,H]
  have first := mul_le_mul_of_nonneg_left inv
    (show 0 ≤ ‖V-W‖+2*M*b*‖W‖ by positivity)
  have second := mul_le_mul_of_nonneg_left ratio2 (show 0 ≤ 2*M*b*‖W‖ by positivity)
  have third := mul_le_mul_of_nonneg_left ratio (show 0 ≤ r*‖W‖ by positivity)
  nlinarith only [first,second,third]

end ImbrieModel.Multiscale.FullVolumeResponse
