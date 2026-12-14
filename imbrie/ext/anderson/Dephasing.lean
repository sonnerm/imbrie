import imbrie.ext.anderson.OneParticle

/-! A finite time average extracting the diagonal of a simple-spectrum
transition probability. For each nonzero frequency d, average a function at
t and t + π/d to annihilate that Fourier mode exactly. -/
noncomputable section
open Finset Complex
namespace Anderson

def phase (d t : ℝ) : ℂ := Complex.exp (((t * d : ℝ) : ℂ) * Complex.I)

private theorem phase_add (d t h : ℝ) : phase d (t+h) = phase d t * phase d h := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_halfPeriod {d : ℝ} (hd : d ≠ 0) : phase d (Real.pi/d) = -1 := by
  simp [phase, div_mul_cancel₀ _ hd, Complex.exp_pi_mul_I]

/-- Successive two-point averages at half-periods of the listed frequencies. -/
def timeAverage : List ℝ → (ℝ → ℂ) → ℝ → ℂ
  | [], f, t => f t
  | d :: ds, f, t => (timeAverage ds f t + timeAverage ds f (t + Real.pi/d)) / 2

theorem timeAverage_sum {ι : Type*} (ds : List ℝ) (s : Finset ι)
    (f : ι → ℝ → ℂ) (t : ℝ) :
    timeAverage ds (fun t => ∑ i ∈ s, f i t) t = ∑ i ∈ s, timeAverage ds (f i) t := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => simp only [timeAverage, ih, ← Finset.sum_add_distrib, Finset.sum_div]

theorem timeAverage_phase (ds : List ℝ) (d t : ℝ) (c : ℂ) :
    timeAverage ds (fun t => c * phase d t) t =
      c * phase d t * (ds.map (fun e => (1 + phase d (Real.pi/e))/2)).prod := by
  induction ds generalizing t with
  | nil => simp [timeAverage]
  | cons e ds ih =>
    simp only [timeAverage, ih, phase_add, List.map_cons, List.prod_cons]
    ring

private theorem timeAverage_norm_le (ds : List ℝ) (f : ℝ → ℂ) (t B : ℝ)
    (h : ∀ u, ‖f u‖ ≤ B) : ‖timeAverage ds f t‖ ≤ B := by
  induction ds generalizing t with
  | nil => exact h t
  | cons d ds ih =>
    simp only [timeAverage, norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact (norm_add_le _ _).trans (by linarith [ih t, ih (t+Real.pi/d)])

/-- Finite-spectrum dephasing. No lower bound on eigenvalue gaps enters the
estimate. The averaging times may depend on the actual spectrum. -/
theorem sum_sq_le_uniform_probability {ι : Type*} [Fintype ι] (e a : ι → ℝ)
    (he : Function.Injective e) (B : ℝ)
    (h : ∀ t, ‖∑ k, (a k : ℂ) * phase (e k) t‖^2 ≤ B) :
    ∑ k, (a k)^2 ≤ B := by
  classical
  let freqs := ((univ : Finset (ι × ι)).image (fun k => e k.1 - e k.2)).toList
  let amp := fun t => ∑ k, (a k : ℂ) * phase (e k) t
  have prodphase (i j : ι) (t : ℝ) :
      phase (e i) t * star (phase (e j) t) = phase (e i - e j) t := by
    simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_sub]
    congr 1
    ring
  have expand (t) : amp t * star (amp t) =
      ∑ i, ∑ j, ((a i : ℂ)*a j) * phase (e i-e j) t := by
    simp only [amp, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← prodphase]
    change _ * (star (phase (e j) t) * _) = _
    ring
  have eval (i j : ι) :
      timeAverage freqs (fun t => ((a i : ℂ)*a j) * phase (e i-e j) t) 0 =
      if i = j then (a i : ℂ)^2 else 0 := by
    rw [timeAverage_phase]
    by_cases hij : i = j
    · subst j
      simp [phase, sq]
    · have hd : e i-e j ≠ 0 := sub_ne_zero.mpr (he.ne hij)
      have hmem : e i - e j ∈ freqs := by
        simp [freqs]
      have zero_mem : (0 : ℂ) ∈ freqs.map (fun d => (1+phase (e i-e j) (Real.pi/d))/2) :=
        List.mem_map.mpr ⟨_,hmem,by rw [phase_halfPeriod hd]; norm_num⟩
      simp [hij, List.prod_eq_zero zero_mem]
  have hconst : timeAverage freqs (fun t => amp t * star (amp t)) 0 =
      ∑ i, (a i : ℂ)^2 := by
    simp_rw [expand, timeAverage_sum, eval]
    simp
  have hin := timeAverage_norm_le freqs (fun t => amp t * star (amp t)) 0 B
    (fun u => by simpa [norm_mul, sq] using h u)
  rw [hconst] at hin
  simp_rw [← Complex.ofReal_pow] at hin
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg (a i)))] at hin
  exact hin

/-- Spectral formula for the transition amplitude between physical sites. -/
def transition {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) (t : ℝ) : ℂ :=
  ∑ k, (((eigenbasis v).val x k * (eigenbasis v).val y k : ℝ) : ℂ) *
    phase ((oneParticle_isHermitian v).eigenvalues k) (-t)

theorem norm_transition_le_one {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) (t : ℝ) :
    ‖transition v x y t‖ ≤ 1 := by
  let w := (eigenbasis v).val
  have hn (z : Fin L) : ∑ k, (w z k)^2 = 1 := (weightsOfBasis (eigenbasis v)).col z
  have hphase (e u : ℝ) : ‖phase e u‖ = 1 := by simp [phase, Complex.norm_exp]
  unfold transition
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∑ k, ((w x k)^2 + (w y k)^2)/2 := by
      apply Finset.sum_le_sum
      intro k _
      change |w x k| * |w y k| ≤ _
      nlinarith [sq_nonneg (|w x k| - |w y k|), sq_abs (w x k), sq_abs (w y k)]
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hn, hn]; norm_num

/-- A uniform-in-time bound in a given sample controls the overlap of its
one-particle eigenvectors, with constant one. -/
theorem overlap_le_of_transition_bound {L : ℕ} (v : Fin L → ℝ) (x y : Fin L)
    (B : ℝ) (h : ∀ t, ‖transition v x y t‖ ≤ B) :
    (weightsOfBasis (eigenbasis v)).overlap x y ≤ B := by
  let w := (eigenbasis v).val
  have hh := sum_sq_le_uniform_probability (oneParticle_isHermitian v).eigenvalues
    (fun k => w x k * w y k) (oneParticle_eigenvalues_injective v) B
  simp only [mul_pow] at hh
  apply hh
  intro t
  have h₁ := norm_transition_le_one v x y (-t)
  have h₂ := h (-t)
  apply le_trans _ h₂
  simpa only [transition, neg_neg] using
    (show ‖transition v x y (-t)‖^2 ≤ ‖transition v x y (-t)‖ from
      by nlinarith [mul_nonneg (norm_nonneg (transition v x y (-t))) (sub_nonneg.mpr h₁)])

/-- The spectral sum is the entry of the physical time-evolution matrix exp(-it h). -/
theorem transition_eq_matrix_exp {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) (t : ℝ) :
    transition v x y t = (NormedSpace.exp
      ((((-t : ℝ) : ℂ) * Complex.I) • (oneParticle v).map Complex.ofReal)) x y := by
  let f : Matrix (Fin L) (Fin L) ℝ →+* Matrix (Fin L) (Fin L) ℂ := Complex.ofRealHom.mapMatrix
  let w := eigenbasis v
  let u := Units.map f.toMonoidHom (Unitary.toUnits w)
  let e := (oneParticle_isHermitian v).eigenvalues
  let c : ℂ := ((-t : ℝ) : ℂ) * Complex.I
  have hr : oneParticle v = w.val * Matrix.diagonal e * star w.val :=
    (oneParticle_isHermitian v).spectral_theorem
  have hd : f (Matrix.diagonal e) = Matrix.diagonal (fun k => (e k : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [f, Matrix.diagonal, h]
  have hdiag : f (oneParticle v) = (u : Matrix _ _ ℂ) *
      Matrix.diagonal (fun k => (e k : ℂ)) * (↑(u⁻¹) : Matrix _ _ ℂ) := by
    change f (oneParticle v) = f w.val * _ * f (star w.val)
    rw [← hd, ← map_mul, ← map_mul, ← hr]
  change transition v x y t = NormedSpace.exp (c • f (oneParticle v)) x y
  rw [hdiag, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
    Matrix.exp_units_conj, Matrix.exp_diagonal, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  change (((w.val x k * w.val y k : ℝ) : ℂ) * phase (e k) (-t)) =
    ((w.val x k : ℂ) * Complex.exp (c * e k)) * ((star w.val k y : ℝ) : ℂ)
  simp [phase, c, mul_comm, mul_assoc]

/-- The random variable in the finite-volume dynamical localization estimate. -/
def timeSup {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) : ℝ := ⨆ t : ℝ, ‖transition v x y t‖

private theorem transition_bounded {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) :
    BddAbove (Set.range fun t => ‖transition v x y t‖) :=
  ⟨1, fun _ ⟨t,ht⟩ => ht ▸ norm_transition_le_one v x y t⟩

theorem overlap_le_timeSup {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) :
    (weightsOfBasis (eigenbasis v)).overlap x y ≤ timeSup v x y :=
  overlap_le_of_transition_bound v x y _ (fun t => le_ciSup (transition_bounded v x y) t)

theorem timeSup_le_one {L : ℕ} (v : Fin L → ℝ) (x y : Fin L) : timeSup v x y ≤ 1 :=
  ciSup_le (norm_transition_le_one v x y)

open scoped Matrix.Norms.Operator in
theorem measurable_timeSup {L : ℕ} (x y : Fin L) : Measurable (fun v => timeSup v x y) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup (fun v => transition_bounded v x y)
  intro t
  apply Continuous.lowerSemicontinuous
  simp_rw [transition_eq_matrix_exp]
  have hm : Continuous (fun v : Fin L → ℝ => (oneParticle v).map Complex.ofReal) := by
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simp [oneParticle, h] <;> fun_prop
  let c : ℂ := ((-t : ℝ) : ℂ) * Complex.I
  have hExp := NormedSpace.exp_continuous.comp (hm.const_smul c)
  exact ((hExp.matrix_elem x y).norm)

end Anderson
