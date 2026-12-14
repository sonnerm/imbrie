import imbrie.FirstRegularBank
import imbrie.ClearGeneratorField
import imbrie.BufferedRatio

/-! # Bare witnesses for failed tests of the corrected first diagonal -/

noncomputable section
open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open ImbrieModel.ParallelRepair
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FirstField

variable {L : ℕ}

/-- The singleton installations agree on labels that only differ on clear
sites. The uncorrected first installed gap is therefore the bare gap. -/
theorem firstInstalled_gap_eq_bare (γ ε : ℝ) (o : ℤ) (ω : Disorder)
    (S : Region L) (s u : Config L) (agree : ∀ i ∉ S, s i = u i)
    (clear : ∀ i ∈ S, Clear (firstCollarComponents ε o L ω) i) :
    firstInstalledEnergy γ ε o ω s-firstInstalledEnergy γ ε o ω u =
      bareEnergy ω o s-bareEnergy ω o u := by
  let C := isolated (firstBad ε o L ω)
  let A : Interaction L (Fin L) :=
    ⟨fun j => ball j 1, bareShift γ o ω, fun j => (bareGate_spec γ o ω j).2.1⟩
  have term (j : Fin L) (hj : j ∈ C) : (bareShift γ o ω j s s).re = (bareShift γ o ω j u u).re := by
    apply A.diagonal_entry_congr j s u
    intro i hi
    apply agree i
    intro moved
    have marked : i ∈ firstCollarMask ε o L ω := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,j,mem_firstBad.mp (Finset.mem_filter.mp hj).1,hi⟩
    obtain ⟨I,hI,hIT⟩ := contiguousComponents_cover marked
    exact clear i moved I hI hIT
  have sums : (∑ j ∈ C, (bareShift γ o ω j s s).re) =
      ∑ j ∈ C, (bareShift γ o ω j u u).re := Finset.sum_congr rfl term
  dsimp only [C] at sums
  simp only [firstInstalledEnergy, bareInstalled, Matrix.add_apply, Matrix.sum_apply,
    Complex.add_re, Complex.re_sum, bareDiagonal, diagonal_apply_eq, Complex.ofReal_re]
  rw [sums]
  ring

/-- The full first physical diagonal differs from the bare gap by the
repaired-bank weight through the changed region. The bound is pointwise
for the clipped representative, independent of the box length. -/
theorem installed_gap_sub_bare_le (γ t : ℝ) (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (ω : Disorder) (S : Region L) (s u : Config L) (agree : ∀ i ∉ S, s i = u i)
    (clear : ∀ i ∈ S, Clear (firstCollarComponents (Real.exp (-t/20)) o L ω) i) :
    |(installed γ (Real.exp (-t/20)) o ω s-installed γ (Real.exp (-t/20)) o ω u) -
      (bareEnergy ω o s-bareEnergy ω o u)| ≤ 2*(S.card*Real.exp (-(11*t/8))) := by
  let ε := Real.exp (-t/20)
  let X := clipTransverse ω
  let G := repairedBank γ ε o X L
  have form (v : Config L) : installed γ ε o ω v =
      firstInstalledEnergy γ ε o X v + G.energy v := by
    unfold installed
    change physicalEnergy γ ε o X v = _
    rw [physicalEnergy_eq_corrected γ t ht size o X (clipTransverse_bound ω)]
    simp only [correctedEnergy, repairedShift, ← repairedBank_total]
    simp only [G, ε, Interaction.total, Interaction.energy, Matrix.sum_apply, Complex.re_sum]
  have clearX (i : Fin L) (hi : i ∈ S) : Clear (firstCollarComponents ε o L X) i := by
    simpa only [X,clipTransverse_hulls] using clear i hi
  have base : firstInstalledEnergy γ ε o X s-firstInstalledEnergy γ ε o X u =
      bareEnergy ω o s-bareEnergy ω o u := by
    simpa only [X,clipTransverse_bare] using firstInstalled_gap_eq_bare γ ε o X S s u agree clearX
  have bd : G.Bounded (t/40) (Real.exp (-(11*t/8))) :=
    (clipped_repairedBank_bounds γ t ht size o L ω).2
  have drift := Interaction.energy_difference_le (bd.weaken (by linarith : 0 ≤ t/40)) agree
  rw [form,form,show (firstInstalledEnergy γ ε o X s+G.energy s-
      (firstInstalledEnergy γ ε o X u+G.energy u))-(bareEnergy ω o s-bareEnergy ω o u) =
      G.energy s-G.energy u by linarith only [base]]
  exact drift

/-- A failed corrected gap test has a widened bare witness for the same
transition and centre. -/
theorem bare_witness_of_installed_window (γ t : ℝ) (ht : 1000 ≤ t) (size : |γ| = Real.exp (-t))
    (o : ℤ) (ω : Disorder) (S : Region L) (s u : Config L) (agree : ∀ i ∉ S, s i = u i)
    (clear : ∀ i ∈ S, Clear (firstCollarComponents (Real.exp (-t/20)) o L ω) i)
    (c δ : ℝ)
    (failed : |installed γ (Real.exp (-t/20)) o ω s-installed γ (Real.exp (-t/20)) o ω u-c| ≤ δ) :
    |bareEnergy ω o s-bareEnergy ω o u-c| ≤ δ+2*(S.card*Real.exp (-(11*t/8))) := by
  have bd := installed_gap_sub_bare_le γ t ht size o ω S s u agree clear
  let g := installed γ (Real.exp (-t/20)) o ω s - installed γ (Real.exp (-t/20)) o ω u
  let b := bareEnergy ω o s-bareEnergy ω o u
  have tri := abs_sub (g-c) (g-b)
  rw [show (g-c)-(g-b)=b-c by ring] at tri
  exact tri.trans (add_le_add failed bd)

/-- For an arbitrary fixed physical pair, one changed longitudinal spin
gives a bare window with sharp density times half-width. -/
theorem law_bare_pair_closed_window (P : DisorderLaw) (o : ℤ) (s u : Config L)
    (i : Fin L) (hit : s i ≠ u i) (c δ : ℝ) :
    law P {ω | |bareEnergy ω o s-bareEnergy ω o u-c| ≤ δ} ≤
      (P.densityBound : ℝ≥0∞)*ENNReal.ofReal δ := by
  let j := o+(i.val:ℤ)
  let A := {ω : Disorder | |bareEnergy ω o s-bareEnergy ω o u-c| ≤ δ}
  have me (v : Config L) : Measurable (fun ω : Disorder => bareEnergy ω o v) := by
    unfold bareEnergy field bond
    fun_prop
  have mA : MeasurableSet A :=
    measurableSet_le (((me s).sub (me u)).sub_const c).abs measurable_const
  apply law_le_of_field_fibers P j A mA
  intro ω
  let F := {v : ℝ | vary ω j v ∈ A}
  change P.marginal (j,0) F ≤ _
  refine ((marginal_le_uniform P (j,0)) F).trans ?_
  rw [Measure.smul_apply, smul_eq_mul]
  have uniform : WeakLink.unif F ≤ ENNReal.ofReal (δ/2) := by
    apply BoundedMBL.unif_le_of_diameter
    intro x hx y hy
    let Gap (z : ℝ) := bareEnergy (vary ω j z) o s-bareEnergy (vary ω j z) o u
    have hx' : |Gap x-c| ≤ δ := hx
    have hy' : |Gap y-c| ≤ δ := hy
    have eq : Gap x-Gap y = (x-y)*(spinSign (s i)-spinSign (u i)) := by
      dsimp only [Gap,j]
      rw [mul_sub]
      linarith only [bare_field_sub ω o s i x y,bare_field_sub ω o u i x y]
    have sign : |spinSign (s i)-spinSign (u i)| = 2 := by
      revert hit
      generalize s i = a
      generalize u i = b
      fin_cases a <;> fin_cases b <;> norm_num [spinSign]
    have level := abs_sub (Gap x-c) (Gap y-c)
    rw [show (Gap x-c)-(Gap y-c) = Gap x-Gap y by ring, eq, abs_mul, sign] at level
    linarith only [level,hx',hy']
  have two : 2*ENNReal.ofReal (δ/2) = ENNReal.ofReal δ := by
    calc
      _ = ENNReal.ofReal (2*(δ/2)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ = _ := by rw [show 2*(δ/2) = δ by ring]
  calc
    _ ≤ (2*(P.densityBound : ℝ≥0∞))*ENNReal.ofReal (δ/2) := mul_le_mul_right uniform _
    _ = (P.densityBound : ℝ≥0∞)*(2*ENNReal.ofReal (δ/2)) := by ac_rfl
    _ = _ := by rw [two]

/-- Probability of the first corrected test for fixed labels, restricted to
samples on which the changed region is clear. -/
theorem law_installed_window_le_bare (P : DisorderLaw) (γ t : ℝ) (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) (o : ℤ) (S : Region L) (s u : Config L)
    (agree : ∀ i ∉ S, s i=u i) (i : Fin L) (hit : s i ≠ u i) (c δ : ℝ) :
    law P {ω | (∀ j ∈ S, Clear (firstCollarComponents (Real.exp (-t/20)) o L ω) j) ∧
      |installed γ (Real.exp (-t/20)) o ω s-installed γ (Real.exp (-t/20)) o ω u-c| ≤ δ} ≤
      (P.densityBound : ℝ≥0∞)*ENNReal.ofReal (δ+2*(S.card*Real.exp (-(11*t/8)))) := by
  refine (measure_mono ?_).trans (law_bare_pair_closed_window P o s u i hit c _)
  rintro ω ⟨clear,fail⟩
  exact bare_witness_of_installed_window γ t ht size o ω S s u agree clear c δ fail

/-- A nonzero retained entry in the actual buffered split is covered by the
widened bare test for that entry. The numerator may depend on the disorder. -/
theorem law_installed_retained_pair_le_bare (P : DisorderLaw) (γ t : ℝ) (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) (o : ℤ) (S : Region L) (V : Disorder → Op L)
    (s u : Config L) (agree : ∀ i ∉ S, s i=u i) (i : Fin L) (hit : s i ≠ u i)
    {g : ℝ} (hg : 0 < g) :
    law P {ω | (∀ j ∈ S, Clear (firstCollarComponents (Real.exp (-t/20)) o L ω) j) ∧
      BufferedRatio.retained g (installed γ (Real.exp (-t/20)) o ω) (V ω) s u ≠ 0} ≤
      (P.densityBound : ℝ≥0∞)*ENNReal.ofReal (2*g+2*(S.card*Real.exp (-(11*t/8)))) := by
  refine (measure_mono ?_).trans (law_installed_window_le_bare P γ t ht size o S s u agree i hit 0 (2*g))
  rintro ω ⟨clear,nz⟩
  refine ⟨clear,?_⟩
  rw [sub_zero]
  exact (lt_of_not_ge fun far => nz (BufferedRatio.retained_zero hg _ _ _ _ far)).le

end ImbrieModel.Multiscale.FirstField
