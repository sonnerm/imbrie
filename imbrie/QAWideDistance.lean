import imbrie.QPGeoFzDef

/-! # Off-core separation in the reduced distance
Off the own core we use the larger direct margin of `safeK` at constant 1024. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX

namespace QAWide
section Triangle

variable {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {a : FH.BirthRec}
    {c : QPT2Cat.T2Class} {h : QPT2Cat.KRow} {y : ℤ}

theorem off_core_far (hsafe : QPGeoFz.safeK F γ 1024 c h a) (hhi : 0 ≤ a.S.hi)
    (hy : y ∈ QPGeoFz.S0 c h) (hny : y ∉ QPGeoFz.qS a)
    (x : ℤ) (hx : x ∈ QUBxRowsRef.bbox F γ L a.k a.S ∨
      (x = -1 ∧ (0 : ℤ) ∈ QUBxRowsRef.bbox F γ L a.k a.S)) :
    1024 * ((F.P γ).a (a.k + 1) : ℝ) ≤ |((x-y : ℤ) : ℝ)| := by
  have hf : ∀ z ∈ QUBxRowsRef.bbox F γ L a.k a.S,
      1024 * ((F.P γ).a (a.k+1) : ℝ) + 1 ≤ |((z-y : ℤ) : ℝ)| := fun z hz =>
    hsafe.2.2 z (QPGeoFz.bbox_sub_boxU F γ L a (by omega) hz) y (Finset.mem_sdiff.2 ⟨hy,hny⟩)
  rcases hx with hx | ⟨rfl,hx⟩
  · exact (le_add_of_nonneg_right zero_le_one).trans (hf x hx)
  · have hd := hf 0 hx
    have ht := abs_sub_le (0 : ℝ) (-1) (y : ℝ)
    norm_num at hd ht ⊢
    linarith

end Triangle
end QAWide
