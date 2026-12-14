import imbrie.PhysicalEntryTest

/-! # The actual single-flip generator in the repaired frame -/

open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory BoundedMBL
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace ImbrieModel.Multiscale

variable {L : ℕ}

/-- Keep exactly the transitions that reverse spin `i` and leave every
other spin unchanged. -/
def singleFlipProjection (i : Fin L) (H : Op L) : Op L :=
  open Classical in Matrix.of fun s u => if u = flip s i then H s u else 0

theorem singleFlipProjection_apply (i : Fin L) (H : Op L) (s u : Config L) :
    singleFlipProjection i H s u = if u = flip s i then H s u else 0 := by
  classical
  rfl

theorem singleFlipProjection_hermitian (i : Fin L) {H : Op L} (herm : H.IsHermitian) :
    (singleFlipProjection i H).IsHermitian := by
  classical
  ext s u
  have symm : s = flip u i ↔ u = flip s i := by
    constructor <;> rintro rfl <;> simp
  rw [Matrix.conjTranspose_apply, singleFlipProjection_apply, singleFlipProjection_apply]
  by_cases hit : u = flip s i
  · rw [ite_eq_left (symm.mpr hit), ite_eq_left hit]
    exact herm.apply s u
  · rw [ite_eq_right (mt symm.mp hit), ite_eq_right hit, star_zero]

/-- A single possible destination per row makes the entrywise ratio bound
an operator-norm bound with the same constant. -/
theorem singleFlipProjection_generator (e : Config L → ℝ) (H : Op L) (herm : H.IsHermitian)
    (i : Fin L) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (pass : ∀ s, ‖H s (flip s i)‖ ≤ ρ * |e s-e (flip s i)|) :
    let V := singleFlipProjection i H
    let A := swGenerator e V
    let D := diagonal fun s => (e s : ℂ)
    star A = -A ∧ ‖A‖ ≤ ρ ∧ A * D - D * A = -V := by
  classical
  intro V A D
  have hv : V.IsHermitian := singleFlipProjection_hermitian i herm
  have ratio (s u : Config L) : ‖V s u‖ ≤ ρ * |e s-e u| := by
    by_cases destination : u = flip s i
    · subst u
      simpa [V, singleFlipProjection_apply] using pass s
    · simpa [V, singleFlipProjection_apply, destination] using
        mul_nonneg hρ (abs_nonneg (e s-e u))
  refine ⟨swGenerator_skew e hv, ?_, ?_⟩
  · have out (s u : Config L) (h : u ∉ ({flip s i} : Finset (Config L))) : V s u = 0 := by
      have ne : u ≠ flip s i := by simpa using h
      simp [V, singleFlipProjection_apply, ne]
    have est := swGenerator_ratio_menu e V hv (fun s => {flip s i}) out 1
      (fun _ => by simp) hρ (fun s u _ => ratio s u)
    simpa [A] using est
  · ext s u
    simp only [A, D, Matrix.sub_apply, mul_diagonal, diagonal_mul, swGenerator,
      Matrix.of_apply, Matrix.neg_apply]
    by_cases eq : e s = e u
    · have z : V s u = 0 := norm_le_zero_iff.mp (by simpa [eq] using ratio s u)
      simp [z]
    · push_cast
      field_simp [show (e s : ℂ) - e u ≠ 0 by exact_mod_cast sub_ne_zero.mpr eq]
      ring

/-- In the actual repaired physical frame the clear single-flip projection
has an anti-Hermitian generator of size at most the scheduled degree budget.
Its commutator cancels that projection exactly against the installed diagonal. -/
theorem first_clear_flip_generator {P : DisorderLaw} {γ t ext : ℝ} {o : ℤ}
    (ht : 0 ≤ t) (x : ScaleClass P γ t (firstPrices t ext) o L 1)
    (energy : x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o)
    (paid : x.paid = firstCollarComponents (Real.exp (-t/20)) o L) :
    ∀ᵐ ω ∂law P, ∀ (i : Fin L) (d : ℕ), d ≤ 4 → Clear (x.paid ω) i →
      let V := singleFlipProjection i (inEigenbasis (x.U ω) (boxHam γ ω o L))
      let A := swGenerator (x.energy ω) V
      let D := diagonal (fun s => (x.energy ω s : ℂ))
      star A = -A ∧ ‖A‖ ≤ Real.exp (-(firstPrices t ext).gain*t*d) ∧
        A * D - D * A = -V := by
  filter_upwards [first_clear_flip_pass ht x energy paid] with ω pass
  intro i d degree clear
  apply singleFlipProjection_generator (x.energy ω)
    (inEigenbasis (x.U ω) (boxHam γ ω o L))
    (isHermitian_inEigenbasis (boxHam_isHermitian γ ω o L)) i (Real.exp_pos _).le
  exact fun s => (pass i s d degree clear).1

private theorem splice_flip (W : Finset (Fin L)) {i : Fin L} (hi : i ∈ W) (s w : Config L) :
    splice W (flip s i) w = flip (splice W s w) i := by
  funext j
  by_cases same : j = i
  · subst j
    simp [splice, hi]
  · simp [splice, flip_other _ same]

/-- A single-flip projection does not enlarge a window that contains the
flipped site. Partial trace and projection commute on such a window. -/
theorem singleFlipProjection_supported (W : Finset (Fin L)) {i : Fin L} (hi : i ∈ W)
    {H : Op L} (supp : MFI.SupportedOn W H) :
    MFI.SupportedOn W (singleFlipProjection i H) := by
  classical
  have fixed := WeakLink.localize_eq_of_commute H W fun j hj Q => (supp j hj Q).symm
  have commutes : localize W (singleFlipProjection i H) =
      singleFlipProjection i (localize W H) := by
    ext s u
    by_cases outside : ∀ j, j ∉ W → s j = u j
    · have same (w : Config L) :
          splice W u w = flip (splice W s w) i ↔ u = flip s i := by
        rw [← splice_flip W hi s w]
        constructor
        · intro eq
          funext j
          by_cases jW : j ∈ W
          · simpa [splice, jW] using congrFun eq j
          · have ne : j ≠ i := fun e => jW (e ▸ hi)
            rw [flip_other s ne, outside j jW]
        · intro eq
          rw [eq]
      by_cases dest : u = flip s i
      · subst u
        simp [singleFlipProjection_apply, localize, splice_flip W hi]
      · simp [singleFlipProjection_apply, localize, same, dest]
    · simp only [singleFlipProjection_apply, localize, Matrix.of_apply, outside, ite_false, ite_self]
  have eq : localize W (singleFlipProjection i H) = singleFlipProjection i H :=
    commutes.trans (congrArg (singleFlipProjection i) fixed)
  rw [← eq]
  exact MFI.supportedOn_localize _ _

/-- At a clear pivot the installed flip gap is bare, so the generator needs
only the original term's support and the two neighboring spin values. -/
theorem supported_installed_flip_generator (γ ε : ℝ) (o : ℤ) (ω : Disorder)
    (S : Finset (Fin L)) (i : Fin L) {H : Op L} (supp : MFI.SupportedOn S H)
    (clear : Clear (firstCollarComponents ε o L ω) i) :
    MFI.SupportedOn (S ∪ ball i 1)
      (swGenerator (firstInstalledEnergy γ ε o ω) (singleFlipProjection i H)) := by
  classical
  let W := S ∪ ball i 1
  let V := singleFlipProjection i H
  have hi : i ∈ W := Finset.mem_union_right _ (by simp [ball])
  have loc : MFI.SupportedOn W V := singleFlipProjection_supported W hi
    (supp.mono Finset.subset_union_left)
  have compare : swGenerator (firstInstalledEnergy γ ε o ω) V =
      swGenerator (fun s => bareEnergy ω o (splice W s 0)) V := by
    ext s u
    by_cases dest : u = flip s i
    · subst u
      have centerEq : splice (ball i 1) (splice W s 0) 0 = splice (ball i 1) s 0 := by
        funext j
        by_cases hj : j ∈ ball i 1
        · simp [splice, hj, (show j ∈ W from Finset.mem_union_right _ hj)]
        · simp [splice, hj]
      have bare : bareEnergy ω o (splice W s 0) - bareEnergy ω o (flip (splice W s 0) i) =
          bareEnergy ω o s - bareEnergy ω o (flip s i) := by
        have one := bareEnergy_flip_sub_splice ω o (splice W s 0) 0 i
        rw [centerEq, bareEnergy_flip_sub_splice] at one
        exact one.symm
      simp only [swGenerator, Matrix.of_apply, splice_flip W hi, bare,
        firstInstalled_clear_flip_gap γ ε o ω s i clear]
    · simp [swGenerator, V, singleFlipProjection_apply, dest]
  change MFI.SupportedOn W (swGenerator (firstInstalledEnergy γ ε o ω) V)
  rw [compare]
  exact swGenerator_frozen_support W (bareEnergy ω o) loc

/-- The actual projected generator is the sum of generators made from
the repaired-frame residual interaction terms. Each summand has its
original support enlarged only by the radius-one flip neighborhood. -/
theorem first_clear_flip_generator_terms {P : DisorderLaw} {γ t ext : ℝ} {o : ℤ}
    (ht : 0 ≤ t) (x : ScaleClass P γ t (firstPrices t ext) o L 1)
    (energy : x.energy = firstInstalledEnergy γ (Real.exp (-t/20)) o)
    (paid : x.paid = firstCollarComponents (Real.exp (-t/20)) o L) :
    ∀ᵐ ω ∂law P, ∀ i : Fin L, Clear (x.paid ω) i →
      let G (h : x.RIndex) := swGenerator (x.energy ω)
        (singleFlipProjection i ((x.remainder ω).term h))
      (∀ h, MFI.SupportedOn ((x.remainder ω).region h ∪ ball i 1) (G h)) ∧
      swGenerator (x.energy ω) (singleFlipProjection i
        (inEigenbasis (x.U ω) (boxHam γ ω o L))) = ∑ h, G h := by
  classical
  filter_upwards [x.clear_physical_entries ht] with ω entries
  intro i clear G
  refine ⟨fun h => ?_, ?_⟩
  · have hc : Clear (firstCollarComponents (Real.exp (-t/20)) o L ω) i := by
      simpa only [paid] using clear
    change MFI.SupportedOn _ (swGenerator (x.energy ω)
      (singleFlipProjection i ((x.remainder ω).term h)))
    rw [energy]
    exact supported_installed_flip_generator γ _ o ω _ i ((x.remainder ω).supported h) hc
  · ext s u
    by_cases dest : u = flip s i
    · subst u
      have neq : s i ≠ flip s i i := by
        rw [flip_same]
        generalize s i = b
        fin_cases b <;> decide
      have eq := (entries s (flip s i) i neq clear).1
      simp only [G, swGenerator, Matrix.of_apply, singleFlipProjection_apply, ite_true, Matrix.sum_apply]
      rw [eq, Interaction.total, Matrix.sum_apply, Finset.mul_sum]
    · simp [G, swGenerator, singleFlipProjection_apply, dest, Matrix.sum_apply]

end ImbrieModel.Multiscale
