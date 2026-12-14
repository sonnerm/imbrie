import imbrie.CollarGeometry
import imbrie.ScaleClass

/-! # A bounded representative along every longitudinal field fiber -/

noncomputable section
open MBL MeasureTheory
namespace ImbrieModel.Multiscale

/-- The transverse marginals live on [-1,1]. Clipping those coordinates
selects a representative for an everywhere-defined field secant. -/
def clipTransverse (ω : Disorder) : Disorder :=
  (ω.1,fun j => max (-1) (min 1 (transverse ω j)),ω.2.2)

theorem clipTransverse_bound (ω : Disorder) (j : ℤ) : |transverse (clipTransverse ω) j|≤1 := by
  apply abs_le.mpr
  exact ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

theorem clipTransverse_ae (P : DisorderLaw) : ∀ᵐ ω ∂law P, clipTransverse ω = ω := by
  filter_upwards [ae_transverse_bound P] with ω h
  have eq : (fun j => max (-1) (min 1 (transverse ω j))) = ω.2.1 := by
    funext j
    exact (congrArg (max (-1)) (min_eq_right (abs_le.mp (h j)).2)).trans (max_eq_right (abs_le.mp (h j)).1)
  simp [clipTransverse,eq]

theorem clipTransverse_measurable : Measurable clipTransverse := by
  unfold clipTransverse transverse
  fun_prop

theorem clipTransverse_vary (ω : Disorder) (z : ℤ) (x : ℝ) :
    clipTransverse (vary ω z x) = vary (clipTransverse ω) z x := rfl

theorem clipTransverse_hulls (ε : ℝ) (o : ℤ) (L : ℕ) (ω : Disorder) :
    firstCollarComponents ε o L (clipTransverse ω) = firstCollarComponents ε o L ω := rfl

theorem clipTransverse_bare {L : ℕ} (ω : Disorder) (o : ℤ) (s : Config L) :
    bareEnergy (clipTransverse ω) o s = bareEnergy ω o s := rfl

end ImbrieModel.Multiscale
