import imbrie.ext.anderson.weak_box.OrderedSpectrum
import imbrie.ext.anderson.weak_box.DirichletRows
import imbrie.ext.anderson.weak_box.RatioAveraging
import imbrie.ext.anderson.weak_box.CorrelatorMeasurability
import imbrie.ext.anderson.Uniform

open Matrix Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace AndersonTransfer
open Anderson

/-- Outside the deterministic spectral window each exterior Dirichlet ratio has modulus
at most one. This holds for both signs of the energy. -/
theorem exterior_ratio_le_one (p : ℕ → ℝ) (W E : ℝ) (n : ℕ) (hout : W+2 < |E|)
    (hbound : ∀ i, i < n → |p i| ≤ W) :
    |dirichletValue p E n / dirichletValue p E (n+1)| ≤ 1 := by
  have grow (j : ℕ) (hj : j ≤ n) :
      |dirichletValue p E j| ≤ |dirichletValue p E (j+1)| ∧ 0 < |dirichletValue p E (j+1)| := by
    induction j with
    | zero => norm_num [dirichletValue]
    | succ j ih =>
      obtain ⟨hle,hpos⟩ := ih (by omega)
      have hDiff : 2 < |E - p j| := by
        have H := abs_add_le (E-p j) (p j)
        rw [sub_add_cancel] at H
        linarith [hbound j (by omega)]
      have hmul := mul_le_mul_of_nonneg_right hDiff.le hpos.le
      have htri := abs_add_le ((E-p j)*dirichletValue p E (j+1)-dirichletValue p E j)
        (dirichletValue p E j)
      rw [sub_add_cancel,abs_mul] at htri
      have inc : |dirichletValue p E (j+1)| ≤ |dirichletValue p E (j+2)| := by
        change _ ≤ |(E-p j)*dirichletValue p E (j+1)-dirichletValue p E j|
        linarith
      exact ⟨inc,hpos.trans_le inc⟩
  obtain ⟨hle,hpos⟩ := grow n le_rfl
  rw [abs_div, div_le_one hpos]
  exact hle

private theorem kernel_support (left right : ℕ → ℝ) (m n : ℕ) (W : ℝ)
    (g : ℝ → ℝ≥0∞) (hg : ∀ v, W < |v| → g v = 0)
    (hl : ∀ i, i < m → |left i| ≤ W) (hr : ∀ i, i < n → |right i| ≤ W)
    {E : ℝ} (hout : E ∉ Set.Icc (-(W+2)) (W+2)) :
    g (anchorPotential left right m n E) = 0 := by
  have hab : W+2 < |E| := lt_of_not_ge fun h => hout (Set.mem_Icc.mpr (abs_le.mp h))
  apply hg
  let l := dirichletValue left E m / dirichletValue left E (m+1)
  let r := dirichletValue right E n / dirichletValue right E (n+1)
  have h₁ : |l| ≤ 1 := exterior_ratio_le_one left W E m hab hl
  have h₂ : |r| ≤ 1 := exterior_ratio_le_one right W E n hab hr
  have tri := abs_add_le (E-l-r) (l+r)
  rw [show E-l-r+(l+r) = E by ring] at tri
  change W < |E-l-r|
  linarith [abs_add_le l r]

/-- Conditional averaging for the actual finite one-particle eigenbasis, with the
potential held fixed away from x. The output keeps the site density evaluated at
the unique anchor potential belonging to the given regular energy. -/
theorem repository_conditional_correlator {L : ℕ} (w : Fin L → ℝ) (x y : Fin L) (hxy : x ≤ y)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    let left := fun i => fromEnd w (i+1)
    let right := fun i => fromEnd (w ∘ Fin.rev) (i+1)
    let m := x.val
    let n := x.rev.val
    (∫⁻ v, g v * ENNReal.ofReal (eigenfunctionCorrelator (Function.update w x v) x y)) ≤
      ∫⁻ E in {E | dirichletValue left E (m+1) ≠ 0 ∧ dirichletValue right E (n+1) ≠ 0},
        g (anchorPotential left right m n E) *
          ENNReal.ofReal |dirichletValue right E (y.rev.val+1) / dirichletValue right E (n+1)| := by
  let V := Function.update w x
  let u := fun (v : ℝ) (k : Fin L) => (eigenbasis (V v)).val.col (energyOrder (V v) k)
  let val := fun (v : ℝ) (k : Fin L) => orderedEnergy (V v) k
  let a := fun v k => fromEnd (u v k)
  let b := fun v k => fromEnd (u v k ∘ Fin.rev)
  let left := fun i => fromEnd w (i+1)
  let right := fun i => fromEnd (w ∘ Fin.rev) (i+1)
  have he : ∀ v k, oneParticle (V v) *ᵥ u v k = val v k • u v k :=
    fun v k => (oneParticle_isHermitian (V v)).mulVec_eigenvectorBasis (energyOrder (V v) k)
  have hbX (v k) (j : Fin L) : b v k (j.rev.val+1) = u v k j := by
    change fromEnd (u v k ∘ Fin.rev) (j.rev.val+1) = _
    rw [fromEnd_at_site]
    simp
  have haX (v k) (j : Fin L) : a v k (j.val+1) = u v k j := fromEnd_at_site _ j
  have leftRec (v k i) (hi : i+2 ≤ x.val+1) :
      a v k (i+2) = (val v k - left i)*a v k (i+1)-a v k i := by
    have hiL : i < L := by have := x.isLt; omega
    have hne : (⟨i,hiL⟩ : Fin L) ≠ x := by intro eq; have := congrArg Fin.val eq; simp at this; omega
    have hp : fromEnd (V v) (i+1) = left i := by
      simp [left, fromEnd, hiL,V,Function.update_of_ne hne]
    simpa only [hp] using fromEnd_recurrence (V v) (u v k) (val v k) (he v k) i hiL
  have rightRec (v k i) (hi : i+2 ≤ x.rev.val+1) :
      b v k (i+2) = (val v k - right i)*b v k (i+1)-b v k i := by
    have hiL : i < L := by have := x.rev.isLt; omega
    have hne : (⟨i,hiL⟩ : Fin L).rev ≠ x := by
      intro eq
      have h := congrArg Fin.rev eq
      simp at h
      have := congrArg Fin.val h
      dsimp only at this
      omega
    have hp : fromEnd (V v ∘ Fin.rev) (i+1) = right i := by
      simp [right,fromEnd,hiL,V,Function.update_of_ne hne]
    simpa only [hp] using fromEnd_recurrence (V v ∘ Fin.rev) (u v k ∘ Fin.rev) (val v k)
      (rev_eigenvector _ _ _ (he v k)) i hiL
  have row (v k) : a v k x.val + v * a v k (x.val+1) + b v k x.rev.val =
      val v k * a v k (x.val+1) := by
    rw [haX]
    change fromEnd (u v k) x.val + v * u v k x + fromEnd (u v k ∘ Fin.rev) x.rev.val = _
    rw [neighbor_from_right]
    have hh := congrFun (he v k) x
    rw [open_row] at hh
    simpa only [V, Function.update_self, Pi.smul_apply, smul_eq_mul] using hh
  have normalized (v k) : (∑ i ∈ range (x.val+1), (a v k i)^2) + (a v k (x.val+1))^2 +
      (∑ i ∈ range (x.rev.val+1), (b v k i)^2) = 1 := by
    rw [haX]
    change (∑ i ∈ _, (fromEnd (u v k) i)^2) + _ +
      (∑ i ∈ _, (fromEnd (u v k ∘ Fin.rev) i)^2) = _
    rw [mass_split]
    exact (weightsOfBasis (eigenbasis (V v))).row (energyOrder (V v) k)
  have hm (k : Fin L) : Measurable (fun v => (b v k (x.rev.val+1))^2) := by
    simp only [hbX]
    exact (measurable_orderedWeight k x).comp (measurable_update w)
  have hy : y.rev.val+1 ≤ x.rev.val+1 := by
    simp only [Fin.val_rev]
    have h := Fin.le_iff_val_le_val.mp hxy
    omega
  have bound := (two_ended_correlator_integral left right x.val x.rev.val (y.rev.val+1) hy val a b
    g hg (fun k => (measurable_orderedEnergy k).comp (measurable_update w)) hm
    (fun v => (oneParticle_eigenvalues_injective (V v)).comp (energyOrder (V v)).injective)
    (fun _ _ => rfl) (fun _ _ => rfl) leftRec rightRec
    (fun v k => (hbX v k x).trans (haX v k x).symm) row normalized).1
  apply le_trans (le_of_eq ?_) bound
  apply lintegral_congr
  intro v
  congr 1
  simp only [hbX]
  unfold eigenfunctionCorrelator
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact (Equiv.sum_comp (energyOrder (V v))
    (fun k => ENNReal.ofReal |(eigenbasis (V v)).val x k * (eigenbasis (V v)).val y k|)).symm

/-- The one-site correlator estimate restricted to the deterministic energy window.
Only the exterior potential values and the support of the site density enter the bound. -/
theorem repository_conditional_window {L : ℕ} (w : Fin L → ℝ) (x y : Fin L) (hxy : x ≤ y)
    (W : ℝ) (hw : ∀ j, j ≠ x → |w j| ≤ W)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hsupp : ∀ v, W < |v| → g v = 0) :
    let left := fun i => fromEnd w (i+1)
    let right := fun i => fromEnd (w ∘ Fin.rev) (i+1)
    (∫⁻ v, g v * ENNReal.ofReal (eigenfunctionCorrelator (Function.update w x v) x y)) ≤
      ∫⁻ E in Set.Icc (-(W+2)) (W+2), g (anchorPotential left right x.val x.rev.val E) *
        ENNReal.ofReal |dirichletValue right E (y.rev.val+1) / dirichletValue right E (x.rev.val+1)| := by
  let left := fun i => fromEnd w (i+1)
  let right := fun i => fromEnd (w ∘ Fin.rev) (i+1)
  have hl (i : ℕ) (hi : i<x.val) : |left i| ≤ W := by
    have hiL : i<L := hi.trans x.isLt
    have hne : (⟨i,hiL⟩ : Fin L) ≠ x := by intro h; have he := congrArg Fin.val h; dsimp only at he; omega
    simpa [left,fromEnd,hiL] using hw ⟨i,hiL⟩ hne
  have hr (i : ℕ) (hi : i<x.rev.val) : |right i| ≤ W := by
    have hiL : i<L := hi.trans x.rev.isLt
    have hne : (⟨i,hiL⟩ : Fin L).rev ≠ x := by
      intro h
      have hh := congrArg Fin.rev h
      simp at hh
      have := congrArg Fin.val hh
      dsimp only at this
      omega
    simpa [right,fromEnd,hiL] using hw (⟨i,hiL⟩ : Fin L).rev hne
  let K := fun E => g (anchorPotential left right x.val x.rev.val E) *
    ENNReal.ofReal |dirichletValue right E (y.rev.val+1) / dirichletValue right E (x.rev.val+1)|
  let I := Set.Icc (-(W+2)) (W+2)
  apply (repository_conditional_correlator w x y hxy g hg).trans
  apply (setLIntegral_le_lintegral _ K).trans
  change (∫⁻ E, K E) ≤ ∫⁻ E in I, K E
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_mono
  intro E
  by_cases h : E ∈ I
  · rw [Set.indicator_of_mem h]
  · have hz := kernel_support left right x.val x.rev.val W g hsupp hl hr h
    rw [Set.indicator_of_notMem h]
    simp only [K,hz,zero_mul,le_refl]

/-- Bound under the repository's exact one-site box law on the spectral energy window. -/
theorem repository_box_conditional {L : ℕ} (w : Fin L → ℝ) (x y : Fin L) (hxy : x ≤ y)
    (W : ℝ) (hw : ∀ j, j ≠ x → |w j| ≤ W) :
    let left := fun i => fromEnd w (i+1)
    let right := fun i => fromEnd (w ∘ Fin.rev) (i+1)
    (∫⁻ v, ENNReal.ofReal (eigenfunctionCorrelator (Function.update w x v) x y) ∂boxLaw W) ≤
      ∫⁻ E in Set.Icc (-(W+2)) (W+2), (boxDensity W (anchorPotential left right x.val x.rev.val E) : ℝ≥0∞) *
        ENNReal.ofReal |dirichletValue right E (y.rev.val+1) / dirichletValue right E (x.rev.val+1)| := by
  have hg := measurable_coe_nnreal_ennreal.comp (measurable_boxDensity W)
  have hm := ENNReal.measurable_ofReal.comp
    ((measurable_eigenfunctionCorrelator x y).comp (measurable_update w (a := x)))
  apply (lintegral_withDensity_eq_lintegral_mul volume hg hm).trans_le
  exact repository_conditional_window w x y hxy W hw _ hg
    (fun v hv => by simp [boxDensity,not_le.mpr hv])

end AndersonTransfer
