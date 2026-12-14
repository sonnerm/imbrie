import imbrie.LogSquaredFrame
import imbrie.LogCubedEpochRates

/-! # Cumulative Pauli weight across fixed-reference epochs -/

noncomputable section
open MBL Matrix BoundedMBL BoundedMBL.Multiscale Filter
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogPower
open LogCubedEpochRates

variable {L : ℕ}

/-- A frame transports anchored expansions with the stated total weight loss. -/
structure TransportBudget (loss : ℝ) (U : Frame L) : Prop where
  nonneg : 0 ≤ loss
  pull : ∀ {i : Fin L} {v b : ℝ} {X : Op L}, loss ≤ v → v ≤ 2 →
    Interaction.ObservableExpansion i v b X →
    Interaction.ObservableExpansion i (v-loss) b (star (U:Op L)*X*(U:Op L))

theorem TransportBudget.of_sweep {n j : ℕ} {U : Frame L} {loss : ℝ}
    (h : LogSquaredSweep.Transport n j U) (price : (j:ℝ)/((n:ℝ)+1) ≤ loss) :
    TransportBudget loss U := by
  refine ⟨(by positivity : 0 ≤ (j:ℝ)/((n:ℝ)+1)).trans price, ?_⟩
  intro i v b X hv h₂ hx
  exact (h (price.trans hv) h₂ hx).weaken (sub_le_sub_left price _)

theorem TransportBudget.product {U V : Frame L} {p q : ℝ}
    (old : TransportBudget p U) (next : TransportBudget q V) :
    TransportBudget (p+q) (V*U) := by
  refine ⟨add_nonneg old.nonneg next.nonneg, ?_⟩
  intro i v b X room h₂ hx
  have h₁ := next.pull (show q ≤ v by linarith only [room,old.nonneg]) h₂ hx
  have h₂' := old.pull (show p ≤ v-q by linarith only [room])
    (show v-q ≤ 2 by linarith only [h₂,next.nonneg]) h₁
  simpa only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc, sub_sub, add_comm q p] using h₂'

/-- One unit for the first bare run and a summable allowance afterwards. -/
def transportLoss (k : ℕ) : ℝ := 3/2 - (1/2:ℝ)^(k+1)

def epochLoss (k : ℕ) : ℝ := (1/2:ℝ)^(k+2)

theorem transportLoss_zero : transportLoss 0 = 1 := by norm_num [transportLoss]

theorem transportLoss_succ (k : ℕ) : transportLoss (k+1) = transportLoss k + epochLoss k := by
  unfold transportLoss epochLoss
  rw [show k+1+1 = k+2 by omega, show k+2 = (k+1)+1 by omega, pow_succ]
  ring

/-- Adapt the discrete transport theorem to the allowance for epoch `k`. -/
def transportSlots (k : ℕ) (ν : ℝ) : ℕ := 2^(k+2)*(rotations ν+1)

theorem slots_price (k : ℕ) (ν : ℝ) :
    (rotations ν:ℝ)/((transportSlots k ν:ℝ)+1) ≤ epochLoss k := by
  apply (div_le_iff₀ (by positivity)).mpr
  have nonneg : 0 ≤ epochLoss k := by unfold epochLoss; positivity
  calc
    _ ≤ (rotations ν:ℝ)+1 := by linarith
    _ = epochLoss k*(transportSlots k ν:ℝ) := by
      unfold epochLoss transportSlots
      push_cast
      have inv : (1/2:ℝ)^(k+2)*2^(k+2) = 1 := by rw [← mul_pow]; norm_num
      rw [← mul_assoc, inv, one_mul]
    _ ≤ epochLoss k*((transportSlots k ν:ℝ)+1) :=
      mul_le_mul_of_nonneg_left (by linarith) nonneg

/-- The extra transport slots cost a fixed-index polynomial prefactor.
The generator mass absorbs it as the logarithm of the coupling grows. -/
theorem eventually_transport_slots (k : ℕ) : ∀ᶠ t : ℝ in atTop, ∀ j : ℕ,
    2*generatorMass (exponent k t) j ≤ 1/((transportSlots k (initialWeight k t):ℝ)+1) := by
  obtain ⟨cpos,vpos⟩ := coefficients_pos k
  let c := (coefficients k).1
  let v := (coefficients k).2
  let C := (2:ℝ)^(k+2)
  let B := 2*(C*(v/64+1)+1)
  have c₀ : 0 < c := cpos
  have v₀ : 0 < v := vpos
  have C₀ : 0 ≤ C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (B/((3/8:ℝ)*c))] with t ht large
  intro j
  have t₀ : 0 ≤ t := zero_le_one.trans ht
  have init : 0 ≤ initialWeight k t := mul_nonneg v₀.le t₀
  have rounds : (rotations (initialWeight k t):ℝ) ≤ initialWeight k t/64 := Nat.floor_le (by positivity)
  change (rotations (initialWeight k t):ℝ) ≤ v*t/64 at rounds
  have count : 2*((transportSlots k (initialWeight k t):ℝ)+1) ≤ B*t := by
    unfold transportSlots
    push_cast
    change 2*(C*((rotations (initialWeight k t):ℝ)+1)+1) ≤ B*t
    unfold B
    nlinarith only [mul_le_mul_of_nonneg_left
      (show (rotations (initialWeight k t):ℝ)+1 ≤ (v/64+1)*t by linarith only [rounds,ht]) C₀, ht]
  have basic : B ≤ (3/8:ℝ)*c*t := by
    have h := (div_le_iff₀ (by positivity : 0 < (3/8:ℝ)*c)).mp large
    nlinarith only [h]
  have power : c*(t*t) ≤ exponent k t := by
    change c*(t*t) ≤ c*t^(k+2)
    rw [pow_add, pow_two]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg t₀ t₀) (one_le_pow₀ ht)) c₀.le
  have fit : B*t ≤ (3/8:ℝ)*exponent k t := by
    nlinarith only [mul_le_mul_of_nonneg_right basic t₀, power]
  have A₀ : 0 ≤ exponent k t := (mul_nonneg c₀.le (mul_nonneg t₀ t₀)).trans power
  have fee : 2*((transportSlots k (initialWeight k t):ℝ)+1) ≤
      Real.exp (((3/8:ℝ)+(j:ℝ)/8)*exponent k t) := by
    have inc : (3/8:ℝ)*exponent k t ≤ ((3/8:ℝ)+(j:ℝ)/8)*exponent k t := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) A₀]
    linarith only [count,fit,inc,Real.add_one_le_exp (((3/8:ℝ)+(j:ℝ)/8)*exponent k t)]
  unfold generatorMass
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by simpa only [one_mul] using fee)

/-- The exact cumulative frame still has at least one half unit of
anchored observable weight, uniformly over the number of finished epochs. -/
theorem transport_tail {k : ℕ} {U : Frame L} (h : TransportBudget (transportLoss k) U)
    (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail U i a r ≤ (2*Real.exp 2)*Real.exp (-(1/2)*(r:ℝ)) := by
  have cap : transportLoss k ≤ 3/2 := by unfold transportLoss; exact sub_le_self _ (by positivity)
  let X := siteOp i (pauli a)
  let c := Real.exp (2*(ball i 0).card)*‖X‖
  have base : Interaction.ObservableExpansion i 2 c X := Interaction.observableExpansion_ball i 0
    (by
      intro j hj P
      apply Anderson.siteOp_commute _ P (pauli a)
      rintro rfl
      simp [ball] at hj) 2
  have lifted := h.pull (cap.trans (by norm_num : (3/2:ℝ) ≤ 2)) le_rfl base
  have expan : Interaction.ObservableExpansion i (1/2) c (lbit U i a) :=
    lifted.weaken (by linarith only [cap])
  have card : ((ball i 0).card:ℝ) ≤ 1 := by exact_mod_cast MFI.card_ball_le i 0
  have pref : c ≤ Real.exp 2 := by
    exact (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [card]))
      (Anderson.norm_siteOp_pauli_le i a) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_one _)
  calc
    _ ≤ 2*Real.exp (-(1/2)*(r:ℝ))*c := expan.lbit_tail (by norm_num) r
    _ ≤ 2*Real.exp (-(1/2)*(r:ℝ))*Real.exp 2 := mul_le_mul_of_nonneg_left pref (by positivity)
    _ = _ := by ring

end ImbrieModel.Multiscale.LogPower
