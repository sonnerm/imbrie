import imbrie.QPMR

/-!
# QPMRPV · the frozen statement `QPMR.PVStmt` (joint measurability of `fW` and its two derivatives)
-/

set_option autoImplicit false

namespace QPMRPV

open ImbrieModel.Birth.Stage

/-- `g t = χ t / t`: smooth (zero near `0`). -/
theorem g_smooth (χ : Cutoff) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => χ.χ t / t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have : (fun t : ℝ => χ.χ t / t) =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      have hs : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hs] with s hs
      rw [χ.zero s (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)]; simp
    exact (contDiffAt_const).congr_of_eventuallyEq this
  · exact (χ.smooth.contDiffAt).div contDiffAt_id ht

theorem deriv_scale (h : ℝ → ℝ) (hd : Differentiable ℝ h) (δ c : ℝ) :
    deriv (fun y => h (y / δ) * c) = fun y => deriv h (y / δ) * (δ⁻¹ * c) := by
  funext y
  have h1 : HasDerivAt (fun y : ℝ => y / δ) δ⁻¹ y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).mul_const δ⁻¹
  have h2 := ((hd (y / δ)).hasDerivAt.comp y h1).mul_const c
  have h3 : HasDerivAt (fun y => h (y / δ) * c) (deriv h (y / δ) * δ⁻¹ * c) y := h2
  rw [h3.deriv]; ring

theorem fW_eq (χ : Cutoff) {δ : ℝ} (hδ : δ ≠ 0) :
    PX.fW χ δ = fun y => (fun t : ℝ => χ.χ t / t) (y / δ) * δ⁻¹ := by
  funext y
  simp only [PX.fW, hδ, ite_false, Cutoff.fδ]
  by_cases hy : y = 0
  · simp [hy]
  · field_simp

theorem pv : QPMR.PVStmt := by
  intro χ
  set g : ℝ → ℝ := fun t => χ.χ t / t with hg
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := g_smooth χ
  have hg1 : Differentiable ℝ g := hgs.differentiable (by simp)
  have hg2 : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
    have := (contDiff_infty_iff_deriv.mp hgs).2
    simpa using this
  have hgd : Differentiable ℝ (deriv g) := hg2.differentiable (by simp)
  have hm0 : MeasurableSet {p : ℝ × ℝ | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hdiv : Measurable (fun p : ℝ × ℝ => p.2 / p.1) := measurable_snd.div measurable_fst
  have hinv : Measurable (fun p : ℝ × ℝ => p.1⁻¹) := measurable_fst.inv
  refine ⟨?_, ?_, ?_⟩
  · have : (fun p : ℝ × ℝ => PX.fW χ p.1 p.2) =
        fun p => if p.1 = 0 then p.2⁻¹ else g (p.2 / p.1) * p.1⁻¹ := by
      funext p
      by_cases h : p.1 = 0
      · simp [h, PX.fW_zero]
      · simp only [h, ite_false]; rw [fW_eq χ h]
    rw [this]
    exact Measurable.ite hm0 measurable_snd.inv
      ((hgs.continuous.measurable.comp hdiv).mul hinv)
  · have : (fun p : ℝ × ℝ => deriv (PX.fW χ p.1) p.2) =
        fun p => if p.1 = 0 then deriv (PX.fW χ 0) p.2
          else deriv g (p.2 / p.1) * (p.1⁻¹ * p.1⁻¹) := by
      funext p
      by_cases h : p.1 = 0
      · simp [h]
      · simp only [h, ite_false]
        rw [fW_eq χ h]
        exact congrFun (deriv_scale g hg1 p.1 _) p.2
    rw [this]
    exact Measurable.ite hm0 ((measurable_deriv _).comp measurable_snd)
      ((hg2.continuous.measurable.comp hdiv).mul (hinv.mul hinv))
  · have : (fun p : ℝ × ℝ => deriv (deriv (PX.fW χ p.1)) p.2) =
        fun p => if p.1 = 0 then deriv (deriv (PX.fW χ 0)) p.2
          else deriv (deriv g) (p.2 / p.1) * (p.1⁻¹ * (p.1⁻¹ * p.1⁻¹)) := by
      funext p
      by_cases h : p.1 = 0
      · simp [h]
      · simp only [h, ite_false]
        have e1 : deriv (PX.fW χ p.1) = fun y => deriv g (y / p.1) * (p.1⁻¹ * p.1⁻¹) := by
          rw [fW_eq χ h]; exact deriv_scale g hg1 p.1 _
        rw [e1, deriv_scale (deriv g) hgd p.1 _]
    rw [this]
    exact Measurable.ite hm0 ((measurable_deriv _).comp measurable_snd)
      ((hgd.continuous.measurable.comp hdiv |> fun _ =>
        (((contDiff_infty_iff_deriv.mp hg2).2.continuous).measurable.comp hdiv)).mul
        (hinv.mul (hinv.mul hinv)))

end QPMRPV
