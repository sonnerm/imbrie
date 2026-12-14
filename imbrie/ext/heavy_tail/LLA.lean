import imbrie.ext.heavy_tail.Heisenberg
import imbrie.ext.heavy_tail.Smooth
import imbrie.ext.weak_link.LLA
import imbrie.ext.weak_link.LLAWeight

/-!
# Physical interval gaps and candidate frozen sites under LLA

The logarithmic level below is shared by the strong XYZ and bounded tilted
Ising laws. Only the interior sites are counted, as required by an overlapping
split. Neither the gap test nor the cut test conditions the other's law.
-/

noncomputable section
open MBL Matrix Real MeasureTheory Filter
open WeakLink (Disorder law bondVar ensembleCutLevel)
open scoped ENNReal Matrix.Norms.L2Operator

namespace HeavyTail

/-- A minimum spacing for all levels, counted with multiplicity. -/
def HasGap {n : ℕ} (H : Op n) (δ : ℝ) : Prop :=
  ∃ h : H.IsHermitian, ∀ i j, i ≠ j → δ ≤ |h.eigenvalues i - h.eigenvalues j|

/-- A unitary change of frame preserves every positive lower bound on the spacing. -/
theorem HasGap.of_unitary_frame {n : ℕ} {A B : Op n} {δ : ℝ} (hδ : 0 < δ)
    (h : HasGap A δ) (R : Matrix.unitaryGroup (Config n) ℂ)
    (hR : (R : Op n)*A*star (R : Op n) = B) : HasGap B δ := by
  obtain ⟨hA,hsep⟩ := h
  have hB : B.IsHermitian := by
    change star B = B
    rw [← hR,star_mul,star_mul,star_star,show star A = A from hA,mul_assoc]
  let W := star hB.eigenvectorUnitary
  let d (i : Config n) := (hB.eigenvalues i : ℂ)
  have hdiag : (W : Op n)*B*star (W : Op n) = diagonal d := by
    have he := hB.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    simpa [W,d,Function.comp_def] using he
  have hprod : ((W*R : Matrix.unitaryGroup (Config n) ℂ) : Op n)*A*
      star ((W*R : Matrix.unitaryGroup (Config n) ℂ) : Op n) = diagonal d := by
    change ((W : Op n)*(R : Op n))*A*star ((W : Op n)*(R : Op n)) = _
    rw [← hdiag,← hR,star_mul]
    simp only [mul_assoc]
  obtain ⟨f,hf,hs,_⟩ := diag_levels hA (W*R) d hprod hδ hsep
  have he : f = hB.eigenvalues := funext fun i => Complex.ofReal_injective (hf i)
  exact ⟨hB,he ▸ hs⟩

/-- Limited level attraction on every original open interval, uniformly in its origin. -/
def PhysicalLLA (H : (o n : ℕ) → Disorder → Op n) (ν C : ℝ) : Prop :=
  ∀ o n δ, 0 < δ → law {ω | ¬ HasGap (H o n ω) δ} ≤ ENNReal.ofReal (δ^ν * C^n)

/-- Translate the original disorder coordinates to an interval origin. -/
def shift (o : ℕ) (ω : Disorder) : Disorder := fun j => ω (o+j.1,j.2)

/-- The physical XYZ interval keeps the angle functions of the original sites. -/
def xyzBox (J : Fin 3 → ℝ) (θ φ : ℕ → ℝ → ℝ) (o n : ℕ) (ω : Disorder) : Op n :=
  xyzStrongHam J (fun i => θ (o+i)) (fun i => φ (o+i)) n (shift o ω)

/-- The open bounded tilted Ising interval in its on-site field frame. -/
def smoothBox (o n : ℕ) (ω : Disorder) : Op n :=
  let v := shift o ω
  chain n (@mag smooth v) (fun i => @ca smooth (bondVar v i)) (fun i => @cb smooth (bondVar v i))

theorem smoothBox_unitarily_equivalent (o n : ℕ) (ω : Disorder) :
    ∃ R : Matrix.unitaryGroup (Config n) ℂ,
      (R : Op n) * @hamiltonian smooth n (shift o ω) * star (R : Op n) = smoothBox o n ω := by
  obtain ⟨R,h,_⟩ := @exists_field_frame smooth n (shift o ω)
  exact ⟨R, by rwa [@hamiltonian_empty smooth rfl]⟩

namespace PhysicalLLA

/-- Physical LLA stated directly on the laboratory Ising Hamiltonian transfers
to the field frame used in the recursion. -/
theorem smooth_of_lab {ν C : ℝ}
    (h : PhysicalLLA (fun o n ω => @hamiltonian smooth n (shift o ω)) ν C) :
    PhysicalLLA smoothBox ν C := by
  intro o n δ hδ
  refine (measure_mono ?_).trans (h o n δ hδ)
  intro ω hbad hgap
  obtain ⟨R,hR⟩ := smoothBox_unitarily_equivalent o n ω
  exact hbad (HasGap.of_unitary_frame hδ hgap R hR)

/-- At this level the field-frame transverse Ising coefficient is exponentially
small in the width and a nonzero strong-law coordinate has an exponentially large pin. -/
def cutLevel (b : ℝ) (n : ℕ) : ℕ := ⌈log (exp 1 + b*n)⌉₊

private theorem log_one_le {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : 1 ≤ log (exp 1 + b*n) :=
  (le_log_iff_exp_le (by positivity)).mpr (by linarith [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) n)])

theorem level_pos {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : 1 ≤ cutLevel b n := by
  have h := (log_one_le hb n).trans (Nat.le_ceil _)
  exact_mod_cast h

private theorem exp_le_Q (k : ℕ) : exp (exp k) ≤ Q k := by
  have h4 : exp 1 ≤ 4 := by linarith [exp_one_lt_d9]
  have hpow (m : ℕ) : exp (m : ℝ) ≤ 4^m := by
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (exp_pos _).le h4 m
  have he : 2*k+1 ≤ k^2+3*k+5 := by nlinarith
  have hn : 4^(4^k) ≤ Q k := by
    unfold Q
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [show 2 * 2^(2*k) = 2^(2*k+1) by rw [pow_succ]; omega]
    exact Nat.pow_le_pow_right (by decide) he
  calc exp (exp k) ≤ exp ((4^k : ℕ) : ℝ) := exp_le_exp.mpr (by exact_mod_cast hpow k)
    _ ≤ 4^(4^k : ℕ) := hpow _
    _ ≤ _ := by exact_mod_cast hn

theorem exp_le_scale {b : ℝ} (hb : 0 ≤ b) (n : ℕ) : exp (b*n) ≤ Q (cutLevel b n) := by
  refine (exp_le_exp.mpr ?_).trans (exp_le_Q _)
  calc b*n ≤ exp 1 + b*n := by linarith [exp_pos 1]
    _ = exp (log (exp 1 + b*n)) := (exp_log (by positivity)).symm
    _ ≤ _ := exp_le_exp.mpr (Nat.le_ceil _)

theorem smooth_transverse_le {b l : ℝ} (hb : 0 ≤ b) {n : ℕ}
    (hl : |l| ≤ ensembleCutLevel (cutLevel b n)) : |@cb smooth l| ≤ exp (-(b*n)) := by
  rw [abs_of_nonneg (@cb_nonneg smooth l), exp_neg]
  exact (@cb_le_of_frz smooth smooth_aligned _ l ⟨level_pos hb n,hl⟩).trans
    (inv_anti₀ (exp_pos _) (exp_le_scale hb n))

theorem xyz_pin_ge {b l : ℝ} (hb : 0 ≤ b) {n : ℕ} (hl₀ : l ≠ 0)
    (hl : |l| ≤ ensembleCutLevel (cutLevel b n)) : exp (b*n)/2 ≤ strongPin l := by
  have hk := level_pos hb n
  have ht := (le_cutLevel_iff hk hl₀).mp hl
  have hQ : (Q (cutLevel b n) : ℝ) ≤ Q (lev l) := by exact_mod_cast Q_mono ht
  linarith [(strongPin_mem (by omega : lev l ≠ 0)).1, exp_le_scale hb n]

/-- A cut must lie strictly between the two endpoints. -/
def noCut (b : ℝ) (o n : ℕ) : Set Disorder :=
  {ω | ∀ j, o+1 ≤ j → j < o+1+(n-2) → ensembleCutLevel (cutLevel b n) < |bondVar ω j|}

theorem threshold_lower {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    1/(4*(log (exp 1 + b*n))^(1/4:ℝ)) ≤ ensembleCutLevel (cutLevel b n) := by
  let x := log (exp 1 + b*n)
  let k := cutLevel b n
  have hx : 1 ≤ x := log_one_le hb n
  have hk : 0 < (k:ℝ) := by exact_mod_cast level_pos hb n
  have hkle : (k : ℝ) ≤ 2*x := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    change (⌈x⌉₊ : ℝ) ≤ 2*x
    linarith
  have hkpow : (k:ℝ)^(1/4:ℝ) ≤ 2*x^(1/4:ℝ) := calc
    _ ≤ (2*x)^(1/4:ℝ) := rpow_le_rpow (by positivity) hkle (by norm_num)
    _ ≤ _ := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith)]
      gcongr
      exact rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hxpos : 0 < x^(1/4:ℝ) := rpow_pos_of_pos (by linarith) _
  change 1/(4*x^(1/4:ℝ)) ≤ (k:ℝ)^(-(1/4:ℝ))/2
  rw [rpow_neg (by positivity), ← one_div, div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem law_noCut {b : ℝ} (hb : 0 ≤ b) (o n : ℕ) (hn : 4 ≤ n) :
    law (noCut b o n) ≤ ENNReal.ofReal (exp (-(WeakLink.LLA.reach b n / 8))) := by
  let x := log (exp 1 + b*n)
  let k := cutLevel b n
  let t := ensembleCutLevel k
  have hk : 1 ≤ (k : ℝ) := by exact_mod_cast level_pos hb n
  have ht : 0 ≤ t := (HeavyTail.cutLevel_pos (level_pos hb n)).le
  have ht1 : t ≤ 1 := by
    have := rpow_le_one_of_one_le_of_nonpos hk (by norm_num : -(1/4:ℝ) ≤ 0)
    dsimp [t,ensembleCutLevel]; linarith
  have hx : 0 < x := zero_lt_one.trans_le (log_one_le hb n)
  have htp : 1/(4*x^(1/4:ℝ)) ≤ t := threshold_lower hb n
  have hn' : (n:ℝ)/2 ≤ ((n-2 : ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast
    have : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hreach : WeakLink.LLA.reach b n / 8 ≤ ((n-2:ℕ):ℝ)*t := calc
    _ = ((n:ℝ)/2)*(1/(4*x^(1/4:ℝ))) := by unfold WeakLink.LLA.reach; dsimp [x]; ring
    _ ≤ _ := mul_le_mul hn' htp (by positivity) (by positivity)
  rw [noCut, WeakLink.law_window_eq ht ht1]
  apply ENNReal.ofReal_le_ofReal
  calc (1-t)^(n-2) ≤ (exp (-t))^(n-2) := pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) _
    _ ≤ _ := by rw [← exp_nat_mul,exp_le_exp]; linarith

/-- A physical small gap or missing interior candidate is an almost-exponentially
rare event. This holds even when the eigenvalues depend on all the cut coordinates. -/
theorem law_gap_or_noCut {H ν C} (h : PhysicalLLA H ν C) {a b : ℝ} (hb : 0 ≤ b)
    (o n : ℕ) (hn : 4 ≤ n) :
    law ({ω | ¬ HasGap (H o n ω) (exp (-a*n))} ∪ noCut b o n) ≤
      ENNReal.ofReal ((exp (-a*ν)*C)^n) + ENNReal.ofReal (exp (-(WeakLink.LLA.reach b n / 8))) := by
  refine (measure_union_le ..).trans (add_le_add ((h o n _ (exp_pos _)).trans_eq ?_) (law_noCut hb o n hn))
  rw [mul_pow, ← exp_nat_mul, ← exp_mul]
  rw [show -a * (n : ℝ) * ν = n*(-a*ν) by ring]

/-- Choose an exponential spacing so the LLA term is at most 2⁻ⁿ. -/
def gapRate (ν C : ℝ) : ℝ := log (2 * max C 1) / ν

theorem gapRate_nonneg {ν : ℝ} (hν : 0 < ν) (C : ℝ) : 0 ≤ gapRate ν C :=
  div_nonneg (log_nonneg (by linarith [le_max_right C 1])) hν.le

theorem law_small_gap {H ν C} (h : PhysicalLLA H ν C) (hν : 0 < ν) (hC : 0 < C) (o n : ℕ) :
    law {ω | ¬ HasGap (H o n ω) (exp (-gapRate ν C*n))} ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
  have hbase : exp (-(gapRate ν C)*ν)*C ≤ 1/2 := by
    rw [neg_mul, gapRate, div_mul_cancel₀ _ hν.ne', exp_neg, exp_log (by positivity),
      inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith [le_max_left C 1]
  refine (h o n _ (exp_pos _)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← exp_mul, show -(gapRate ν C)*(n:ℝ)*ν = n*(-(gapRate ν C)*ν) by ring,exp_nat_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase n

/-- A physical LLA gap and an interior candidate are available simultaneously,
with error decaying faster than any prescribed stretched exponential of power β < 1. -/
theorem eventually_smooth_gap_cut {ν C : ℝ} (h : PhysicalLLA smoothBox ν C)
    (hν : 0 < ν) (hC : 0 < C) {β : ℝ} (hβ : β < 1) :
    let a := gapRate ν C
    ∀ᶠ n : ℕ in atTop, ∀ o, law ({ω | ¬ HasGap (smoothBox o n ω) (exp (-a*n))} ∪
      noCut (a+10) o n) ≤ ENNReal.ofReal ((1/2:ℝ)^n + exp (-((n:ℝ)^β))) := by
  let a := gapRate ν C
  have hb : 0 < a+10 := by linarith [gapRate_nonneg hν C]
  filter_upwards [WeakLink.LLA.eventually_rpow_le_reach_div hb hβ (by norm_num : (0:ℝ) < 8),
    eventually_ge_atTop 4] with n hr hn
  intro o
  rw [ENNReal.ofReal_add (by positivity) (exp_pos _).le]
  exact (measure_union_le ..).trans (add_le_add (law_small_gap h hν hC o n)
    ((law_noCut hb.le o n hn).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg hr)))))

end PhysicalLLA
end HeavyTail
