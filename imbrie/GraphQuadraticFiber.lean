import imbrie.GraphFloorResponse
import imbrie.QuadraticWindow
import imbrie.ClearGeneratorField

/-! # Smooth extension of the physical quadratic energy on a frozen site mask -/

noncomputable section
open MBL ImbrieModel.Multiscale
namespace ImbrieModel.GraphFloorResponse

variable {L : ℕ}

/-- Every admitted singleton uses the same global reciprocal extension. -/
def quadraticExtension (γ ε : ℝ) (o : ℤ) (good : Finset (Fin L)) (ω : Disorder)
    (s : Config L) : ℝ :=
  bareEnergy ω o s + ∑ j ∈ good, (γ * transverse ω (o+j.val))^2 *
    floorInv ε (bareEnergy ω o s - bareEnergy ω o (flip s j))

theorem quadraticExtension_agrees (γ : ℝ) {ε : ℝ} (he : 0 < ε) (o : ℤ) (ω : Disorder)
    (s : Config L) : quadraticExtension γ ε o (regularSites L o ε ω) ω s =
    quadraticEnergy γ ε ω o s := by
  classical
  unfold quadraticExtension quadraticEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [floorInv_eq he (gap_le_of_not_siteResonant (Finset.mem_filter.mp hj).2 s)]
  rfl

theorem bare_fiber_deriv (ω : Disorder) (o : ℤ) (s : Config L) (i : Fin L) (x : ℝ) :
    HasDerivAt (fun t => bareEnergy (vary ω (o+i.val) t) o s) (spinSign (s i)) x := by
  let E (t : ℝ) := bareEnergy (vary ω (o+i.val) t) o s
  have eq : E = fun t => t * spinSign (s i) + E 0 := by
    funext t
    have h := bare_field_sub ω o s i t 0
    change E t - E 0 = _ at h
    linarith
  change HasDerivAt E _ _
  rw [eq]
  simpa using (((hasDerivAt_id x).mul_const (spinSign (s i))).add_const (E 0))

private theorem quadratic_fiber_deriv (γ ε : ℝ) (ω : Disorder) (o : ℤ)
    (good : Finset (Fin L)) (s : Config L) (i : Fin L) (x : ℝ) :
    let X := vary ω (o+i.val) x
    let D := bareEnergy X o s - bareEnergy X o (flip s i)
    let shift := if i ∈ good then (γ * transverse ω (o+i.val))^2 *
      (deriv (floorInv ε) D * (spinSign (s i) - spinSign (flip s i i))) else 0
    HasDerivAt (fun t => quadraticExtension γ ε o good (vary ω (o+i.val) t) s)
      (spinSign (s i) + shift) x := by
  intro X D shift
  let gap (j : Fin L) (t : ℝ) := bareEnergy (vary ω (o+i.val) t) o s -
    bareEnergy (vary ω (o+i.val) t) o (flip s j)
  let a (j : Fin L) := (γ * transverse ω (o+j.val))^2
  let c (j : Fin L) := a j * (deriv (floorInv ε) (gap j x) *
    (spinSign (s i) - spinSign (flip s j i)))
  have terms (j : Fin L) : HasDerivAt (fun t => a j * floorInv ε (gap j t)) (c j) x :=
    (((floorInv_smooth ε).differentiable (by norm_num) (gap j x)).hasDerivAt.comp x
      ((bare_fiber_deriv ω o s i x).sub (bare_fiber_deriv ω o (flip s j) i x))).const_mul _
  have off (j : Fin L) (hne : j ≠ i) : c j = 0 := by simp [c, flip_other s hne.symm]
  have total : ∑ j ∈ good, c j = shift := by
    by_cases hi : i ∈ good
    · rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => off j hj)]
      simp [shift, hi, c, a, gap, D, X]
    · rw [Finset.sum_eq_zero fun j hj => off j (fun e => hi (e ▸ hj))]
      simp [shift, hi]
  rw [← total]
  exact (bare_fiber_deriv ω o s i x).add (HasDerivAt.fun_sum fun j _ => terms j)

/-- Any pair of physical labels and any frozen first-step mask. Only the
resampled site's own shift differentiates, independently of volume. -/
theorem quadratic_gap_slope (γ : ℝ) {ε : ℝ} (he : 0 < ε) (ω : Disorder) (o : ℤ)
    (good : Finset (Fin L)) (s u : Config L) (i : Fin L) (x : ℝ)
    (amp : |transverse ω (o+i.val)| ≤ 1) :
    let F (t : ℝ) := quadraticExtension γ ε o good (vary ω (o+i.val) t) s -
      quadraticExtension γ ε o good (vary ω (o+i.val) t) u
    DifferentiableAt ℝ F x ∧ |deriv F x| ≤ 2 + 8*(γ/ε)^2 := by
  intro F
  let X := vary ω (o+i.val) x
  let shift (v : Config L) := if i ∈ good then (γ * transverse ω (o+i.val))^2 *
    (deriv (floorInv ε) (bareEnergy X o v - bareEnergy X o (flip v i)) *
    (spinSign (v i) - spinSign (flip v i i))) else 0
  have h (v : Config L) := quadratic_fiber_deriv γ ε ω o good v i x
  have hd : HasDerivAt F ((spinSign (s i) + shift s) - (spinSign (u i) + shift u)) x :=
    (h s).sub (h u)
  have signs (v v' : Fin 2) : |spinSign v - spinSign v'| ≤ 2 := by
    fin_cases v <;> fin_cases v' <;> norm_num [spinSign]
  have hs (v : Config L) : |shift v| ≤ 4*(γ/ε)^2 := by
    dsimp only [shift]
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), mul_pow]
      have ht : (transverse ω (o+i.val))^2 ≤ 1 := by
        nlinarith [sq_abs (transverse ω (o+i.val)), abs_nonneg (transverse ω (o+i.val))]
      calc
        _ ≤ (γ^2*1) * ((2/ε^2)*2) := by
          gcongr
          · exact (floorInv_bounds he _).2
          · exact signs _ _
        _ = _ := by ring
    · rw [abs_zero]; positivity
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, add_sub_add_comm]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 + (|shift s| + |shift u|) := add_le_add (signs _ _) (abs_sub _ _)
    _ ≤ _ := by linarith [hs s, hs u]

end ImbrieModel.GraphFloorResponse
