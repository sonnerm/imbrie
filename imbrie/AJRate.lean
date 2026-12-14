import imbrie.AJTarget
import imbrie.QuasiWeights
import imbrie.LLAVacuous
import imbrie.QuasiEndgame
import imbrie.ext.weak_link.Locality
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open MBL MeasureTheory Matrix
namespace ImbrieModel.AJRate

/-- Outside twice the certified radius, the exponential pays for both the
linear prefactor and the log-squared spatial weight. -/
theorem exterior {μ κ K : ℝ} (hμ : 0 < μ) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    {R r : ℕ} (h : 2*R ≤ r) :
    quasiWeight κ r * (2*K*(2*(R:ℝ)+1)*Real.exp (-μ*((r:ℝ)-R))) ≤
      2*K*(1+4/μ)*Real.exp (μ/4+64*κ^2/(μ/4)) := by
  have hr : 2*(R:ℝ) ≤ r := by exact_mod_cast h
  have pos : 0 < μ/4 := by positivity
  let x := μ/4*(r:ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have he : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have ho := Real.one_le_exp hx
  have lin : (r:ℝ) ≤ (4/μ)*Real.exp x := by
    have := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4/μ)
    dsimp only [x] at this
    convert this using 1
    field_simp
  have pref : 2*(R:ℝ)+1 ≤ (1+4/μ)*Real.exp x := by linarith
  have expb : Real.exp (-μ*((r:ℝ)-R)) ≤ Real.exp (-x-x) := by
    apply Real.exp_le_exp.mpr
    dsimp [x]
    nlinarith [mul_le_mul_of_nonneg_left hr hμ.le]
  have b := mul_le_mul pref expb (Real.exp_pos _).le (by positivity)
  have join : Real.exp x * Real.exp (-x-x) = Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
  have q := quasiWeight_mul_decay_le hκ pos r
  rw [neg_mul] at q
  change quasiWeight κ r * Real.exp (-x) ≤ _ at q
  calc
    _ = 2*K*quasiWeight κ r * ((2*(R:ℝ)+1)*Real.exp (-μ*((r:ℝ)-R))) := by ring
    _ ≤ 2*K*quasiWeight κ r * (((1+4/μ)*Real.exp x)*Real.exp (-x-x)) :=
      mul_le_mul_of_nonneg_left b (by positivity [quasiWeight_pos κ r])
    _ = 2*K*(1+4/μ)*(quasiWeight κ r * Real.exp (-x)) := by rw [mul_assoc (1+4/μ),join]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left q (by positivity)

/-- The radius law pays for every observation inside twice the radius.
The shift by one handles a strict, integer-valued radius tail. -/
theorem interior {c ζ : ℝ} (hc : 0 < c) (hz : 2 ≤ ζ) (m : ℕ) :
    quasiWeight (c/4) (2*(m+1)) ≤ Real.exp (c*Real.log (Real.exp 1+m)^ζ) := by
  have e : (2:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  let y := Real.exp 1 + (m:ℝ)
  have hy : (2:ℝ) ≤ y := by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have l : 1 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have grow : 1+((2*(m+1):ℕ):ℝ) ≤ y^2 := by
    push_cast
    have : 2+(m:ℝ) ≤ y := by dsimp [y]; linarith
    nlinarith [sq_nonneg (y-2)]
  have logb := Real.log_le_log (by positivity) grow
  rw [Real.log_pow] at logb
  have ls := pow_le_pow_left₀ (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))) logb 2
  have le := Real.rpow_le_rpow_of_exponent_le l hz
  rw [Real.rpow_two] at le
  apply Real.exp_le_exp.mpr
  change c/4 * _ ≤ c * Real.log y ^ ζ
  norm_cast at logb
  norm_num only [Nat.cast_ofNat] at ls
  calc
    _ ≤ c/4 * (2*Real.log y)^2 := mul_le_mul_of_nonneg_left ls (by positivity)
    _ = c * (Real.log y)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left le hc.le

theorem tail_law_le {ζ C₀ c₀ Kw μ : ℝ} (hz : 2 ≤ ζ) (hC : 0 < C₀)
    (hc : 0 < c₀) (hK : 1 ≤ Kw) (hμ : 0 < μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : DisorderLaw) (L : ℕ)
      (V : Disorder → unitaryGroup (Config L) ℂ) (R : Disorder → Fin L → ℕ),
      (∀ᵐ ω ∂law P, ∀ i a r, R ω i ≤ r → tail (V ω) i a r ≤
        2*Kw*(2*(R ω i:ℝ)+1)*Real.exp (-μ*((r:ℝ)-R ω i))) →
      (∀ i (m : ℕ), law P {ω | m < R ω i} ≤
        ENNReal.ofReal (C₀*Real.exp (-c₀*Real.log (Real.exp 1+m)^ζ))) →
      ∀ i M, 0 < M → law P {ω | ∃ a r, M < quasiWeight (c₀/4) r * tail (V ω) i a r} ≤
        ENNReal.ofReal (K/M) := by
  classical
  let κ := c₀/4
  let E := 2*Kw*(1+4/μ)*Real.exp (μ/4+64*κ^2/(μ/4))
  let K := max (max 2 E) (2*C₀)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have two : 2 ≤ K := (le_max_left ..).trans (le_max_left ..)
  have ext : E ≤ K := (le_max_right ..).trans (le_max_left ..)
  refine ⟨K,by linarith,?_⟩
  intro P L V R tails lawR i M hM
  by_cases small : M ≤ K
  · exact prob_le_one.trans (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
      ((le_div_iff₀ hM).mpr (by simpa using small)))
  have reduce : ∀ᵐ ω ∂law P, (∃ a r, M < quasiWeight κ r * tail (V ω) i a r) →
      ∃ m : ℕ, m < R ω i ∧ M < 2*quasiWeight κ (2*(m+1)) := by
    filter_upwards [tails] with ω bound
    rintro ⟨a,r,hit⟩
    by_cases far : 2*R ω i ≤ r
    · have h := exterior hμ hκ (by linarith : 0 ≤ Kw) far
      have le := mul_le_mul_of_nonneg_left (bound i a r (by omega)) (quasiWeight_pos κ r).le
      exact False.elim (small ((hit.trans_le (le.trans h)).le.trans ext))
    · let m := R ω i - 1
      have eq : R ω i = m+1 := by dsimp [m]; omega
      refine ⟨m,by omega,hit.trans_le ?_⟩
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul (quasiWeight_mono_radius hκ (by omega)) (WeakLink.tail_le_two ..)
        (tail_nonneg ..) (quasiWeight_pos ..).le
  by_cases hs : ∃ m : ℕ, M < 2*quasiWeight κ (2*(m+1))
  · let m := Nat.find hs
    have first : M < 2*quasiWeight κ (2*(m+1)) := Nat.find_spec hs
    apply (measure_mono_ae (t := {ω | m < R ω i}) ?_).trans ((lawR i m).trans ?_)
    · filter_upwards [reduce] with ω f hit
      obtain ⟨j,hj,hp⟩ := f hit
      exact lt_of_le_of_lt (Nat.find_min' hs hp) hj
    · apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ hM]
      let v := c₀*Real.log (Real.exp 1+m)^ζ
      have pay : M ≤ 2*Real.exp v := first.le.trans
        (mul_le_mul_of_nonneg_left (interior hc hz m) (by norm_num))
      change C₀*Real.exp (-c₀*_) * M ≤ K
      rw [neg_mul]
      calc
        _ ≤ (C₀*Real.exp (-v))*(2*Real.exp v) :=
          mul_le_mul_of_nonneg_left pay (by positivity)
        _ = 2*C₀ := by rw [Real.exp_neg]; field_simp
        _ ≤ K := le_max_right .. 
  · have zero : law P {ω | ∃ a r, M < quasiWeight κ r * tail (V ω) i a r} = 0 := by
      apply le_antisymm _ bot_le
      calc
        _ ≤ law P ∅ := by
          apply measure_mono_ae
          filter_upwards [reduce] with ω f hit
          obtain ⟨m,_,hm⟩ := f hit
          exact (hs ⟨m,hm⟩).elim
        _ = 0 := measure_empty
    rw [zero]; exact bot_le

/-- The weak-rate endpoint also permits the critical logarithmic exponent two. -/
def TwoHalvesOnLe (E : (γ : ℝ) → (L : ℕ) → Fin L → ℕ → Set Disorder)
    (P : DisorderLaw) : Prop :=
  ∀ ν C : ℝ, 0 < ν → 1 ≤ C → ∃ δ : ℝ, 0 < δ ∧
    ∀ γ : ℝ, 0 < |γ| → |γ| < δ → LLA P γ ν C →
      ∃ ζ C₀ c₀ Kw μ : ℝ, 2 ≤ ζ ∧ 0 < C₀ ∧ 0 < c₀ ∧ 1 ≤ Kw ∧ 0 < μ ∧
        AJTarget.DeterministicOn E γ Kw μ ∧ AJTarget.ProbabilityOn E P γ ζ C₀ c₀

theorem qa_of_twoHalvesOnLe {E : (γ : ℝ) → (L : ℕ) → Fin L → ℕ → Set Disorder}
    {P : DisorderLaw} (h : TwoHalvesOnLe E P) : QAStatement P := by
  intro ν C hν
  by_cases hC : C ≤ 0
  · exact ⟨1,one_pos,fun γ _ lla => (LLAVacuous.not_LLA_of_nonpos hC lla).elim⟩
  obtain ⟨δ,hδ,run⟩ := h ν (max C 1) hν (le_max_right ..)
  refine ⟨δ/2,by positivity,?_⟩
  intro γ small lla
  by_cases z : γ = 0
  · subst γ; exact isQLAIOMLocalized_zero P
  obtain ⟨ζ,C₀,c₀,Kw,μ,hζ,hC₀,hc₀,hKw,hμ,det,prob⟩ :=
    run γ (abs_pos.mpr z) (by linarith) (LLA.mono_C (lt_of_not_ge hC) (le_max_left ..) lla)
  obtain ⟨K,_,bounds⟩ := tail_law_le hζ hC₀ hc₀ hKw hμ
  choose V R diag tailR lawR using AJTarget.fixed_reductionOn hKw det prob
  refine ⟨{ κ := c₀/4, K := K, α := 1, κ_pos := by positivity, α_pos := one_pos,
            U := V, D := fun L ω => MBL.Imbrie.inEigenbasis (V L ω) (hamiltonian γ L ω),
            diagonal := diag, ε := fun _ => 0, ε_tendsto := tendsto_const_nhds,
            approx := ?_, tail_bound := ?_ }⟩
  · intro L
    exact Filter.Eventually.of_forall fun ω => by simp [opNorm]
  · intro L i M hM
    rw [Real.rpow_neg_one,← div_eq_mul_inv]
    exact bounds P L (V L) (R L) (tailR L) (lawR L) i M hM

end ImbrieModel.AJRate
