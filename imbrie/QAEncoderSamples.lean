import imbrie.QAGaugeWeightSpace
import imbrie.QAShellSmall

/-! # Uniform coordinate bounds for joint rows on the extended box -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAShell
variable {Q : Finset ℤ} {x y : QPT2Cat.crd Q → ℝ} {L : ℕ} {ε : ℝ}

theorem sample_one (hx : AJGood.UnitBox (QPT2Cat.ofSample Q x)) (c : QPT2Cat.crd Q) : |x c| ≤ 1 := by
  obtain ⟨⟨z,k⟩,hk⟩ := c
  have hz : z ∈ Q := (Finset.mem_product.1 hk).1
  obtain ⟨h0,h1,h2⟩ := QPCyl.unitBox_blockUnit hx z
  simp only [field,transverse,bond,QPT2Cat.ofSample,hz,↓reduceDIte] at h0 h1 h2
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

theorem sample_two (hx : AJGood.UnitBox (QPT2Cat.ofSample Q x)) (hy : AJGood.UnitBox (QPT2Cat.ofSample Q y))
    (c : QPT2Cat.crd Q) : |x c - y c| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (sample_one hx c) (sample_one hy c)).trans_eq (by norm_num))

theorem spatial_II (hε : Tiny ε)
    (hx : AJGood.UnitBox (QPT2Cat.ofSample Q x)) (hy : AJGood.UnitBox (QPT2Cat.ofSample Q y))
    (S : Finset (QPT2Cat.crd Q)) :
    QAGauge.Budget.Spatial (L := L) ε S (QAPair.dist 100000) (fun c => |x c - y c|) := by
  have hu : ε ≤ 1/2 := by
    refine le_trans ?_ hε.half
    simpa only [Real.rpow_one] using hε.power (by norm_num [QPConstEx.κT] : QPConstEx.κT ≤ (1:ℝ))
  exact QAGauge.Budget.spatial_dist hε.pos hu (by norm_num) le_rfl (sample_two hx hy) S

end QAShell
