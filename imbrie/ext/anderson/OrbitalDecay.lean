import imbrie.ext.anderson.OrbitalCuts

/-! Summing exponentially decaying overlaps across a one-dimensional cut. -/
open Finset MeasureTheory
noncomputable section
namespace Anderson

private theorem geometric_sum_injective {L : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (s : Finset (Fin L)) (d : Fin L → ℕ) (hd : Set.InjOn d s) :
    (∑ x ∈ s, q ^ d x) ≤ (1-q)⁻¹ := by
  classical
  rw [← Finset.sum_image (f := fun n => q^n) hd]
  rw [← tsum_geometric_of_lt_one hq hq']
  exact (summable_geometric_of_lt_one hq hq').sum_le_tsum _ fun _ _ => pow_nonneg hq _

/-- A geometric bound on a rectangular sum across an empty interval. -/
theorem sum_across_gap {L : ℕ} (D : Fin L → Fin L → ℝ) {A q : ℝ} (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hq' : q < 1) (hD : ∀ x y, D x y ≤ A * q^Nat.dist x.val y.val)
    (s t : Finset (Fin L)) (l r : ℕ) (gap : ℕ) (hlr : gap+l ≤ r)
    (hs : ∀ x ∈ s, x.val ≤ l) (ht : ∀ y ∈ t, r ≤ y.val) :
    (∑ x ∈ s, ∑ y ∈ t, D x y) ≤ A * q^gap * ((1-q)⁻¹)^2 := by
  let f (x : Fin L) := l-x.val
  let g (y : Fin L) := y.val-r
  have hf : Set.InjOn f s := by
    intro x hx y hy h
    apply Fin.ext
    have := hs x hx
    have := hs y hy
    dsimp [f] at h
    omega
  have hg : Set.InjOn g t := by
    intro x hx y hy h
    apply Fin.ext
    have := ht x hx
    have := ht y hy
    dsimp [g] at h
    omega
  have hxy (x : Fin L) (hx : x ∈ s) (y : Fin L) (hy : y ∈ t) :
      D x y ≤ A * q^gap * q^(f x) * q^(g y) := by
    have h₁ := hs x hx
    have h₂ := ht y hy
    have hdist : gap + f x + g y ≤ Nat.dist x.val y.val := by
      rw [Nat.dist_eq_sub_of_le (by omega)]
      dsimp [f,g]
      omega
    calc
      _ ≤ A * q^Nat.dist x.val y.val := hD x y
      _ ≤ A * q^(gap + f x + g y) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq'.le hdist) hA
      _ = _ := by simp [pow_add, mul_assoc]
  calc
    _ ≤ ∑ x ∈ s, ∑ y ∈ t, A * q^gap * q^(f x) * q^(g y) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hxy x hx y hy
    _ = A * q^gap * ((∑ x ∈ s, q^(f x)) * ∑ y ∈ t, q^(g y)) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      rw [sq]
      have hG : 0 ≤ (1-q)⁻¹ := by positivity
      gcongr
      · exact geometric_sum_injective hq hq' s f hf
      · exact geometric_sum_injective hq hq' t g hg

/-- Uniform bound on sums of a kernel over two sets separated by a gap. -/
def GapSumBound {L : ℕ} (D : Fin L → Fin L → ℝ) (U : ℕ → ℝ) : Prop :=
  ∀ (s t : Finset (Fin L)) (l r gap : ℕ), gap + l ≤ r →
    (∀ x ∈ s, x.val ≤ l) → (∀ y ∈ t, r ≤ y.val) →
    (∑ x ∈ s, ∑ y ∈ t, D x y) ≤ U gap

/-- Sorting the mass medians transfers any rectangular overlap bound to a labeled mode. -/
theorem ranked_weight_at_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L : ℕ} (p : Ω → OrbitalMass L) (U : ℕ → ℝ)
    (ho : ∀ x y, Integrable (fun ω => (p ω).overlap x y) μ)
    (hw : ∀ i x, Integrable (fun ω => (p ω).weight ((p ω).labeling i) x) μ)
    (direct : GapSumBound (fun x y => ∫ ω, (p ω).overlap x y ∂μ) U)
    (i x : Fin L) (d : ℕ) (sep : 2*d ≤ Nat.dist i.val x.val + 1) :
    (∫ ω, (p ω).weight ((p ω).labeling i) x ∂μ) ≤ 4 * U d := by
  classical
  let D (u z : Fin L) := ∫ ω, (p ω).overlap u z ∂μ
  let c : Fin L := ⟨(i.val+x.val)/2, by have := i.isLt; have := x.isLt; omega⟩
  have transfer (s t u : Finset (Fin L))
      (h : ∀ ω, (p ω).weight ((p ω).labeling i) x ≤
        2*((∑ y ∈ s, (p ω).overlap x y) + ∑ y ∈ t, ∑ z ∈ u, (p ω).overlap y z)) :
      (∫ ω, (p ω).weight ((p ω).labeling i) x ∂μ) ≤
        2*((∑ y ∈ s, D x y) + ∑ y ∈ t, ∑ z ∈ u, D y z) := by
    have h₁ := integrable_finsetSum s (fun y _ => ho x y)
    have hrow (y : Fin L) := integrable_finsetSum u (fun z _ => ho y z)
    have h₂ := integrable_finsetSum t (fun y _ => hrow y)
    have hh := integral_mono (hw i x) ((h₁.add h₂).const_mul 2) h
    simpa only [D, Pi.add_apply, Finset.sum_apply, integral_const_mul,
      integral_add h₁ h₂, integral_finsetSum _ (fun y _ => ho x y),
      integral_finsetSum _ (fun y _ => hrow y), integral_finsetSum _ (fun z _ => ho _ z)] using hh
  let upper := U d
  have symm (a b : Fin L) : D a b = D b a := by
    dsimp [D, OrbitalMass.overlap]
    simp only [mul_comm]
  have rev : GapSumBound (fun a b => D b a) U := by
    rw [show (fun a b => D b a) = D by funext a b; exact symm b a]
    exact direct
  by_cases hix : i ≤ x
  · have hi : i.val ≤ x.val := hix
    have hg : d+i.val ≤ c.val+1 ∧ d+c.val ≤ x.val := by simp only [Nat.dist] at sep; dsimp [c]; omega
    have hs : (∑ y ∈ Iic c, D x y) ≤ upper := by
      simpa [upper] using rev (Iic c) {x} c.val x.val d hg.2
        (fun _ hy => Fin.le_def.mp (mem_Iic.mp hy)) (by simp)
    have ht : (∑ y ∈ Ioi c, ∑ z ∈ Iic i, D y z) ≤ upper := by
      rw [Finset.sum_comm]
      exact rev (Iic i) (Ioi c) i.val (c.val+1) d hg.1 (fun _ hz => Fin.le_def.mp (mem_Iic.mp hz))
        (fun _ hy => Finset.mem_Ioi.mp hy)
    have hh := transfer _ _ _ (fun ω => (p ω).weight_le_right_cut i x c)
    change _ ≤ 4 * U d
    dsimp only [upper] at hs ht
    linarith
  · have hi : x.val ≤ i.val := (lt_of_not_ge hix).le
    have hg : d+x.val ≤ c.val+1 ∧ d+c.val ≤ i.val := by simp only [Nat.dist] at sep; dsimp [c]; omega
    have hs : (∑ y ∈ Ioi c, D x y) ≤ upper := by
      simpa [upper] using direct {x} (Ioi c) x.val (c.val+1) d hg.1 (by simp)
        (fun _ hy => Finset.mem_Ioi.mp hy)
    have ht : (∑ y ∈ Iic c, ∑ z ∈ Ici i, D y z) ≤ upper :=
      direct (Iic c) (Ici i) c.val i.val d hg.2 (fun _ hy => Fin.le_def.mp (mem_Iic.mp hy))
        (fun _ hz => Fin.le_def.mp (mem_Ici.mp hz))
    have hh := transfer _ _ _ (fun ω => (p ω).weight_le_left_cut i x c)
    change _ ≤ 4 * U d
    dsimp only [upper] at hs ht
    linarith

theorem ranked_weight_of_gap_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L : ℕ} (p : Ω → OrbitalMass L) (U : ℕ → ℝ)
    (ho : ∀ x y, Integrable (fun ω => (p ω).overlap x y) μ)
    (hw : ∀ i x, Integrable (fun ω => (p ω).weight ((p ω).labeling i) x) μ)
    (direct : GapSumBound (fun x y => ∫ ω, (p ω).overlap x y ∂μ) U)
    (i x : Fin L) :
    (∫ ω, (p ω).weight ((p ω).labeling i) x ∂μ) ≤ 4 * U (Nat.dist i.val x.val / 2) :=
  ranked_weight_at_gap μ p U ho hw direct i x _ (by omega)

/-- Expected weight at a fixed site, given integrable squared amplitudes and a
finite-volume exponential bound on the expected overlap kernel. -/
theorem ranked_weight_decay {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L : ℕ} (p : Ω → OrbitalMass L) {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (ho : ∀ x y, Integrable (fun ω => (p ω).overlap x y) μ)
    (hw : ∀ i x, Integrable (fun ω => (p ω).weight ((p ω).labeling i) x) μ)
    (hD : ∀ x y, (∫ ω, (p ω).overlap x y ∂μ) ≤ A * q^Nat.dist x.val y.val)
    (i x : Fin L) :
    (∫ ω, (p ω).weight ((p ω).labeling i) x ∂μ) ≤
      4 * A * q^(Nat.dist i.val x.val / 2) * ((1-q)⁻¹)^2 := by
  have h := ranked_weight_of_gap_bound μ p _ ho hw
    (sum_across_gap _ hA hq hq' hD) i x
  linarith

end Anderson
