import imbrie.ext.weak_link.ProbE2
import imbrie.ext.weak_link.ProbE1
import imbrie.ext.weak_link.Asymptotics

/-! # Cuts and spectral gaps at the scale of a single interval

At width `n` erase every bond with `|l| ≤ n^(-1/4)/2`. Both the chance of
missing a cut and the chance of a small level spacing in the *cut* Hamiltonian
are uniform in the interval origin and in the surrounding chain length.
-/

noncomputable section
open MBL MeasureTheory Real
open scoped ENNReal
namespace WeakLink

def ensembleCutLevel (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ)) / 2

def ensembleGap (n : ℕ) : ℝ := (((65536 : ℝ)^n)⁻¹)^(4^n)

def eraseWeak (n : ℕ) (ω : Disorder) : Disorder := fun j =>
  if j.2 = 3 ∧ |ω j| ≤ ensembleCutLevel n then 0 else ω j

private theorem measurable_eraseWeak (n : ℕ) : Measurable (eraseWeak n) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j.2 = 3
  · simpa [eraseWeak, hj] using (Measurable.ite
      (measurableSet_le (measurable_pi_apply j).abs measurable_const)
      (measurable_const : Measurable (fun _ : Disorder => (0 : ℝ))) (measurable_pi_apply j) :
      Measurable (fun ω : Disorder => if |ω j| ≤ ensembleCutLevel n then 0 else ω j))
  · simpa [eraseWeak, hj] using (measurable_pi_apply j : Measurable (fun ω : Disorder => ω j))

private theorem eraseWeak_patch (n o m : ℕ) (ω : Disorder) (v : intervalCoords o m → ℝ) :
    eraseWeak n (patch _ ω v) = patch _ (eraseWeak n ω) v := by
  funext j
  by_cases hj : j ∈ intervalCoords o m
  · have h3 : j.2 ≠ 3 := by
      rintro h
      exact bond_not_mem_intervalCoords o m j.1 (by simpa [← h] using hj)
    simp [eraseWeak, patch, hj, h3]
  · simp [eraseWeak, patch, hj]

/-- Uniform in the origin; the gap is tested after selecting and erasing the weak bonds. -/
theorem law_erased_gap (o n : ℕ) (hn : 1 ≤ n) :
    law {ω | ¬ IntervalSep (eraseWeak n ω) o n (ensembleGap n)} ≤
      ENNReal.ofReal ((1/2 : ℝ)^n) := by
  let S := {ω : Disorder | ¬ IntervalSep ω o n (ensembleGap n)}
  have hS := measurableSet_not_intervalSep o n (ensembleGap n)
  have hpre := (measurable_eraseWeak n) hS
  have hcard : Fintype.card (Config n) = 2^n := by simp [Fintype.card_pi]
  have hn' : (n : ℝ) ≤ 2^(n-1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    subst n
    simpa using (show (k : ℝ)+1 ≤ 2^k by exact_mod_cast k.lt_two_pow_self)
  have h12 : 12*(n : ℝ) ≤ 16^n := by
    calc
      _ ≤ 16 * (16 : ℝ)^(n-1) := mul_le_mul (by norm_num)
        (hn'.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)) (by positivity) (by norm_num)
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hreal := gapT_le _ n (4^n) hcard hn le_rfl ((65536 : ℝ)^n)
    (one_le_pow₀ (by norm_num))
  have hnum : (2048 : ℝ)^n * (12*n) * ((65536 : ℝ)^n)⁻¹ ≤ (1/2 : ℝ)^n := by
    calc
      _ ≤ (2048 : ℝ)^n * 16^n * ((65536 : ℝ)^n)⁻¹ := by gcongr
      _ = _ := by rw [← inv_pow, ← mul_pow, ← mul_pow]; norm_num
  have hi (ω : Disorder) := (resampled_gap_le o n (eraseWeak n ω) hn (ensembleGap n)
    (by unfold ensembleGap; positivity)).trans (ENNReal.ofReal_le_ofReal (hreal.trans hnum))
  change law (eraseWeak n ⁻¹' S) ≤ _
  rw [← lintegral_indicator_one hpre]
  rw [lintegral_resample_finset (intervalCoords o n) ((eraseWeak n ⁻¹' S).indicator 1)
    (measurable_one.indicator hpre)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((1/2 : ℝ)^n)) fun ω => ?_).trans_eq (by simp)
  calc
    _ = ∫⁻ v : intervalCoords o n → ℝ, S.indicator 1
        (patch _ (eraseWeak n ω) v) ∂(Measure.pi fun _ : intervalCoords o n => unif) := by
      apply lintegral_congr
      intro v
      classical
      by_cases hv : patch _ (eraseWeak n ω) v ∈ S
      · have hp : patch _ ω v ∈ eraseWeak n ⁻¹' S := by
          simpa only [Set.mem_preimage, eraseWeak_patch] using hv
        rw [Set.indicator_of_mem hv, Set.indicator_of_mem hp]; rfl
      · have hp : patch _ ω v ∉ eraseWeak n ⁻¹' S := by
          simpa only [Set.mem_preimage, eraseWeak_patch] using hv
        rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hp]
    _ ≤ _ := hi ω

/-- A failed interval is allowed to use an arbitrary exact eigenbasis. -/
def ensembleFailure (o n : ℕ) : Set Disorder :=
  {ω | ∀ j, o ≤ j → j < o+(n-1) → ensembleCutLevel n < |bondVar ω j|} ∪
  {ω | ¬ IntervalSep (eraseWeak n ω) o n (ensembleGap n)}

theorem law_ensembleFailure (o n : ℕ) (hn : 2 ≤ n) :
    law (ensembleFailure o n) ≤ ENNReal.ofReal
      (Real.exp (-((n : ℝ)^(3/4 : ℝ))/4) + (1/2 : ℝ)^n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hc1 : ensembleCutLevel n ≤ 1 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num : -(1/4 : ℝ) ≤ 0)
    unfold ensembleCutLevel
    linarith
  have hc0 : 0 ≤ ensembleCutLevel n := by unfold ensembleCutLevel; positivity
  have hpow : (n : ℝ)^(-(1/4 : ℝ)) * n = (n : ℝ)^(3/4 : ℝ) := by
    rw [← Real.rpow_add_one (by positivity : (n : ℝ) ≠ 0)]
    norm_num
  have hmiss := law_window_le (ensembleCutLevel n) o (n-1)
  rw [← ENNReal.ofReal_pow (by linarith)] at hmiss
  have hcount : (n : ℝ)/2 ≤ ((n-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast; linarith
  have hcost := mul_le_mul_of_nonneg_left hcount hc0
  have hb : (1-ensembleCutLevel n)^(n-1) ≤ Real.exp (-((n : ℝ)^(3/4 : ℝ))/4) := by
    calc
      _ ≤ (Real.exp (-(ensembleCutLevel n)))^(n-1) :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        unfold ensembleCutLevel at hcost ⊢
        nlinarith only [hcost, hpow]
  unfold ensembleFailure
  refine (measure_union_le ..).trans ((add_le_add (hmiss.trans (ENNReal.ofReal_le_ofReal hb))
    (law_erased_gap o n (by omega))).trans_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]

end WeakLink