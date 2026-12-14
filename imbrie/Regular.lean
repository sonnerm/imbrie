import imbrie.ClearStep
import imbrie.ClearRemainderField
import imbrie.RegularWeights

/-! # State carried by successive physical clear rotations -/

noncomputable section
open MBL MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale
open RegularWeights
variable {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {L k : ℕ}
variable {ι : Type} [Fintype ι]

/-- Volume-independent estimates at both ends of every clear field fiber.
The ordinary site mass and the grouped field response have different units. -/
structure RegularBank (o : ℤ) (B : ImbrieModel.Disorder → Hulls L)
    (R : ImbrieModel.Disorder → Interaction L ι) (μ mass slope : ℝ) : Prop where
  measurable : ClearDiagonalField.MeasurableBank R
  bound : ∀ ω (i : Fin L), Clear (B ω) i → (R ω).Bounded μ mass
  secant : ∀ ω (i : Fin L) u v, let f := vary ω (o+(i.val:ℤ))
    Clear (B (f u)) i → Clear (B (f v)) i →
    responseMass μ (R (f u)) (R (f v)) ≤ slope*|u-v|

/-- The induction keeps the installed gap slope and the entire exterior
remainder, including its disorder dependence after the hull split. -/
structure Regular (x : ScaleClass P γ t p o L k) (M c θ : ℝ) : Prop where
  gap : GapResponse o x.paid x.energy θ
  hull_measurable : ∀ I, MeasurableSet {ω | I∈x.paid ω}
  bank : RegularBank o x.paid x.remainder (weight k)
    (budget M c t k*Real.exp (-2*c*t*k)) (budget M c t k)

/-- The additional pre-rotation inputs for a graded trial. The kept mass
must already earn the next order. The new nonlinear mass is calculated. -/
structure RegularTrial {x : ScaleClass P γ t p o L k} (v : ClearTrial x ι) (M c : ℝ) : Prop where
  generator : RegularBank o x.paid v.generator (weight k)
    (budget M c t k*Real.exp (-3*c*t*k)) (budget M c t k)
  accepted : RegularBank o x.paid v.accepted (weight k)
    (budget M c t k*Real.exp (-2*c*t*k)) (budget M c t k)
  retained : RegularBank o x.paid v.kept (weight (k+1))
    (budget M c t k*Real.exp (-2*c*t*(k+1))/2) (budget M c t k)
  intervals : ∀ ω i, Clear (x.paid ω) i →
    (v.generator ω).Intervals ∧ (x.remainder ω).Intervals ∧ (v.accepted ω).Intervals
  stable : ∀ ω (i : Fin L) u w, let f := vary ω (o+(i.val:ℤ))
    Clear (x.paid (f u)) i → Clear (x.paid (f w)) i → ∀ S : Region L,
      (∃ I∈x.paid (f u), S⊆I) ↔ ∃ I∈x.paid (f w), S⊆I

private theorem response_weaken {τ : Type} [Fintype τ] (A B : Interaction L τ) {μ ν : ℝ} (h : ν≤μ) :
    responseMass ν A B ≤ responseMass μ A B := by
  apply Finset.sum_le_sum
  intro S _
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))) (norm_nonneg _)

private theorem spatial_room (k : ℕ) : (1/256:ℝ) ≤ weight k := by
  unfold weight
  linarith [show 0 ≤ (1/2:ℝ)^k by positivity]

private theorem larger_mass {L : ℕ} {τ : Type} [Fintype τ] {Q : Interaction L τ}
    {μ a b : ℝ} (h : Q.Bounded μ a) (ab : a≤b) : Q.Bounded μ b :=
  fun i => (h i).trans ab

/-- One threshold for all scales. The inherited remainder of the returned
member has the same regularity predicate as its predecessor. Producing the
next graded trial and its physical observable budget is a separate task. -/
theorem regular_clear_step (M c : ℝ) (hM : 0<M) (hc : 0<c) :
    ∃ T : ℝ, ∀ {P γ t} {p : Prices t} {o L k} (x : ScaleClass P γ t p o L k)
      {ι : Type} [Fintype ι] (v : ClearTrial x ι) {θ μ a b h e : ℝ},
      T≤t → 1≤k → Regular x M c θ → RegularTrial v M c → v.LieBudget μ a b h e →
      v.TailRoom → θ+decay c t k ≤ p.slope (k+1) →
      ∃ y : ScaleClass P γ t p o L (k+1), y.energy=v.newEnergy ∧ y.paid=x.paid ∧
        Regular y M c (θ+decay c t k) ∧ (∀ ω, y.U ω=v.rotation ω*x.U ω) ∧ Nonempty (ScaleStep x y) := by
  let upper := M*Real.exp 2
  obtain ⟨T₁,prices⟩ := uniform_loss M c hM hc
  obtain ⟨T₂,field⟩ := ClearDiagonalField.scheduled_gapResponse upper c (by dsimp [upper]; positivity) hc
  refine ⟨max 0 (max T₁ T₂),?_⟩
  intro P γ t p o L k x ι _ v θ μ a b h e ht hk old trial norm room fits
  have ht0 : 0≤t := (le_max_left ..).trans ht
  have both := (le_max_right ..).trans ht
  obtain ⟨paid,small,Mbound⟩ := prices t ((le_max_left ..).trans both) k hk
  let m := budget M c t k
  let f := decay c t k
  let z := Real.exp (-2*c*t*k)
  let s := Real.exp (-3*c*t*k)
  let next := Real.exp (-2*c*t*(k+1))
  let H := 4*Real.exp 1*m/(weight k-weight (k+1))
  have mpos : 0 < m := budget_pos hM k
  have fpos : 0<f := Real.exp_pos _
  have zpos : 0<z := Real.exp_pos _
  have spos : 0<s := Real.exp_pos _
  have Hpos : 0<H := div_pos (by positivity) (sub_pos.mpr (weight_strict _))
  have sz : s=z*f := by dsimp [s,z,f,decay]; rw [←Real.exp_add]; congr 1; ring
  have zf : z=f*f := by dsimp [z,f,decay]; rw [←Real.exp_add]; congr 1; ring
  have szle : s≤z := sz.trans_le (mul_le_of_le_one_right zpos.le small)
  have Hsmall : H*z ≤ 1/2 := by change 36*H*z≤f at paid; linarith
  have Hs : H*s≤z/36 := by
    rw [sz,←mul_assoc]
    change 36*H*z≤f at paid
    nlinarith only [mul_le_mul_of_nonneg_right paid fpos.le,zf]
  have znext : z*z≤next := by
    dsimp [z,next]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have kn : (1:ℝ)≤k := by exact_mod_cast hk
    nlinarith only [mul_le_mul_of_nonneg_left kn (mul_nonneg hc.le ht0)]
  have gbound ω i (hi : Clear (x.paid ω) i) := larger_mass (trial.generator.bound ω i hi)
    (mul_le_mul_of_nonneg_left szle mpos.le)
  have inputs : ClearDiagonalField.ClearInputs o x.paid v.generator x.remainder v.accepted upper z := by
    intro ω i u w atH hu hw
    have mass := mul_le_mul_of_nonneg_right Mbound zpos.le
    have fee := mul_le_mul_of_nonneg_right Mbound (abs_nonneg (u-w))
    exact ⟨larger_mass ((gbound _ _ hu).weaken (spatial_room k)) mass,
      larger_mass ((gbound _ _ hw).weaken (spatial_room k)) mass,
      larger_mass ((old.bank.bound _ _ hu).weaken (spatial_room k)) mass,
      larger_mass ((trial.accepted.bound _ _ hu).weaken (spatial_room k)) mass,
      (response_weaken _ _ (spatial_room k)).trans ((trial.generator.secant ω i u w hu hw).trans fee),
      (response_weaken _ _ (spatial_room k)).trans ((old.bank.secant ω i u w hu hw).trans fee),
      (response_weaken _ _ (spatial_room k)).trans ((trial.accepted.secant ω i u w hu hw).trans fee)⟩
  have gap : GapResponse o x.paid v.newEnergy (θ+f) :=
    field ((le_max_right ..).trans both) hk _ _ _ (L+1) old.gap (fun _ _ hi => hi) inputs
  let N ω := ClearSweep.remainder (v.generator ω) (x.remainder ω) (v.accepted ω) (v.kept ω)
  let post := fun {τ : Type} [Fintype τ] (Q : ImbrieModel.Disorder → Interaction L τ) =>
    RegularBank o x.paid Q (weight (k+1)) (budget M c t (k+1)*next) (budget M c t (k+1))
  have mnext : m≤budget M c t (k+1) := by
    rw [budget_succ]
    exact le_mul_of_one_le_right mpos.le (by linarith)
  have npos : 0≤weight (k+1) := (by norm_num : (0:ℝ)≤1/256).trans (spatial_room _)
  have out : post (ClearTrial.exteriorBank x.paid N) := by
    refine ⟨ClearRemainderField.measurable_exterior_remainder _ _ _ _ _ old.hull_measurable
      trial.generator.measurable old.bank.measurable trial.accepted.measurable trial.retained.measurable,?_,?_⟩
    · intro ω i hi
      obtain ⟨ia,ir,iv⟩ := trial.intervals ω i hi
      let q := 4*Real.exp 1*(m*s)/(weight k-weight (k+1))
      have eq : q=H*s := by dsimp [q,H]; ring
      have q₀ : 0≤q := eq ▸ mul_nonneg Hpos.le spos.le
      have half : q≤1/2 := (eq.trans_le (mul_le_mul_of_nonneg_left szle Hpos.le)).trans Hsmall
      have est := ClearRemainderField.remainder_bounded (v.generator ω) (x.remainder ω) (v.accepted ω)
        (v.kept ω) ia ir iv npos (weight_strict k) (mul_nonneg mpos.le spos.le)
        (mul_nonneg mpos.le zpos.le) (mul_nonneg mpos.le zpos.le) (trial.generator.bound ω i hi)
        (old.bank.bound ω i hi) (trial.accepted.bound ω i hi) (trial.retained.bound ω i hi) (lt_of_le_of_lt half (by norm_num))
      apply larger_mass (Interaction.bounded_select _ est)
      change m*next/2+2*((m*z+2*(m*z))*q/(1-q)) ≤ _
      have cost : (m*z+2*(m*z))*q/(1-q) ≤ 6*(m*z)*q := by
        apply (div_le_iff₀ (by linarith)).2
        nlinarith only [mul_le_mul_of_nonneg_left half (mul_nonneg (mul_nonneg mpos.le zpos.le) q₀)]
      have fee := mul_le_mul_of_nonneg_left (eq.trans_le Hs) (mul_nonneg mpos.le zpos.le)
      have nn : 0≤next := (Real.exp_pos _).le
      apply le_trans _ (mul_le_mul_of_nonneg_right mnext nn)
      nlinarith only [cost,fee,mul_le_mul_of_nonneg_left znext mpos.le,mul_nonneg mpos.le nn]
    · intro ω i u w atH hu hw
      have est := ClearRemainderField.remainder_secant (v.generator (atH u)) (v.generator (atH w))
        (x.remainder (atH u)) (x.remainder (atH w)) (v.accepted (atH u)) (v.accepted (atH w))
        (v.kept (atH u)) (v.kept (atH w)) npos (weight_strict k) mpos zpos (abs_nonneg _) Hsmall
        (gbound _ _ hu) (gbound _ _ hw) (old.bank.bound _ _ hu) (trial.accepted.bound _ _ hu)
        (trial.generator.secant ω i u w hu hw) (old.bank.secant ω i u w hu hw)
        (trial.accepted.secant ω i u w hu hw)
      apply (ClearRemainderField.exterior_response_le _ _ (N (atH u)) (N (atH w)) _
        (trial.stable ω i u w hu hw)).trans (est.trans ?_)
      rw [budget_succ]
      have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left paid mpos.le) (abs_nonneg (u-w))
      have kept := trial.retained.secant ω i u w hu hw
      change _ + (36*m*H*z)*|u-w| ≤ m*(1+f)*|u-w|
      change m*(36*H*z)*|u-w| ≤ m*f*|u-w| at cost
      linarith only [kept,cost]
  obtain ⟨y,energy,paid',frame,bank,step⟩ := v.step_of_response_with_post norm gap fits
    (trial.generator.measurable.increment old.bank.measurable trial.accepted.measurable (L+1))
    room (@post) out
  exact ⟨y,energy,paid',⟨by simpa only [paid',energy] using gap,paid'.symm ▸ old.hull_measurable,
    by simpa only [paid',post,next,Nat.cast_add,Nat.cast_one] using bank⟩,frame,step⟩

end ImbrieModel.Multiscale
