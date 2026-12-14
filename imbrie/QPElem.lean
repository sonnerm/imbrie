import imbrie.QPLadder
import imbrie.QDSignPf
import imbrie.QMLaw

/-! # QPElem · package E: elementary facts about `law P`

`QPElem.elem : QPLadder.Elem P` for every `DisorderLaw P`. E1 (`null_block`): coordinate marginals and
`P.supported`. E2 (`mask_prod`): `QMLaw.law_iInter_eq_prod` over singletons plus `P.dominated`.
E3 (`gap_sign`): `QDSignPf.signFacts` (the conjugation by `Z_all`) and
`HeavyTail.HasGap.of_unitary_frame`; for `δ ≤ 0` both gap sets are empty (`boxHam` is Hermitian). -/

set_option autoImplicit false

noncomputable section
open MeasureTheory ImbrieModel

namespace QPElem

/-! ### E1 -/

/-- One coordinate outside `[-1,1]` is null. -/
theorem coord_null (P : DisorderLaw) (k : ℤ × Fin 3) :
    Measure.infinitePi P.marginal {f : ℤ × Fin 3 → ℝ | 1 < |f k|} = 0 := by
  have hm : MeasurableSet {t : ℝ | 1 < |t|} := measurableSet_lt measurable_const (by fun_prop)
  have h1 : {f : ℤ × Fin 3 → ℝ | 1 < |f k|} = (fun f : ℤ × Fin 3 → ℝ => f k) ⁻¹' {t : ℝ | 1 < |t|} :=
    rfl
  rw [h1, ← Measure.map_apply (by fun_prop) hm, Measure.infinitePi_map_eval]
  have := P.supported k
  rw [ae_iff] at this
  simpa only [Set.mem_ofPred_eq, not_le] using this

theorem null_block (P : DisorderLaw) (x : ℤ) : law P {ω | ¬ QPCyl.BlockUnit ω x} = 0 := by
  rw [QMLaw.law_apply]
  refine measure_mono_null ?_
    (measure_union_null (measure_union_null (coord_null P (x, 0)) (coord_null P (x, 1)))
      (coord_null P (x, 2)))
  intro f hf
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, QPCyl.BlockUnit, not_and_or, not_le] at hf
  have h0 := QMLaw.field_toDisorder f x
  have h1 := QMLaw.transverse_toDisorder f x
  have h2 := QMLaw.bond_toDisorder f x
  rcases hf with h | h | h
  · exact Or.inl (Or.inl (by simp only [Set.mem_ofPred_eq]; rwa [h0] at h))
  · exact Or.inl (Or.inr (by simp only [Set.mem_ofPred_eq]; rwa [h1] at h))
  · exact Or.inr (by simp only [Set.mem_ofPred_eq]; rwa [h2] at h)

/-! ### E2 -/

theorem mask_prod (P : DisorderLaw) (τ0 : ℝ) (hτ : 0 < τ0) (T : Finset ℤ) :
    law P (QPMembers.maskSet τ0 T) ≤ ENNReal.ofReal ((2 * (P.densityBound : ℝ) * τ0) ^ T.card) := by
  have hE : QPMembers.maskSet τ0 T = ⋂ x ∈ T, {ω | |transverse ω x| < τ0} := by
    ext ω; simp only [QPMembers.maskSet, Set.mem_iInter, Set.mem_ofPred_eq]
  have hprod := QMLaw.law_iInter_eq_prod P T (fun x => {((x : ℤ), (1 : Fin 3))})
    (fun x => {ω | |transverse ω x| < τ0})
    (by
      intro i _ j _ hij
      rw [Set.disjoint_singleton]
      intro h; exact hij (congrArg Prod.fst h))
    (by
      intro x _ ω ω' h hω
      have := h (x, 1) rfl
      simp only [QMLaw.coord_one] at this
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rwa [← this])
  have hone : ∀ x : ℤ, law P {ω | |transverse ω x| < τ0} ≤
      ENNReal.ofReal (2 * (P.densityBound : ℝ) * τ0) := by
    intro x
    rw [QMLaw.law_apply]
    have hm : MeasurableSet {t : ℝ | |t| < τ0} := measurableSet_lt (by fun_prop) measurable_const
    have h1 : QMLaw.toDisorder ⁻¹' {ω | |transverse ω x| < τ0} =
        (fun f : ℤ × Fin 3 → ℝ => f (x, 1)) ⁻¹' {t : ℝ | |t| < τ0} := by
      ext f
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [QMLaw.transverse_toDisorder]
    rw [h1, ← Measure.map_apply (by fun_prop) hm, Measure.infinitePi_map_eval]
    refine (P.dominated (x, 1) _).trans ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    have hI : {t : ℝ | |t| < τ0} = Set.Ioo (-τ0) τ0 := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt]
    rw [hI, Real.volume_Ioo]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq; congr 1; ring
  rw [hE, hprod]
  calc ∏ x ∈ T, law P {ω | |transverse ω x| < τ0}
      ≤ ∏ x ∈ T, ENNReal.ofReal (2 * (P.densityBound : ℝ) * τ0) := Finset.prod_le_prod fun x _ => hone x
    _ = ENNReal.ofReal ((2 * (P.densityBound : ℝ) * τ0) ^ T.card) := by
      rw [Finset.prod_const, ENNReal.ofReal_pow (by positivity)]

/-! ### E3 -/

theorem gap_sign (γ δ : ℝ) (lo hi : ℤ) :
    QPMembers.gapSet γ δ lo hi = QPMembers.gapSet (-γ) δ lo hi := by
  have key : ∀ γ : ℝ, ∀ ω : Disorder, ¬ HeavyTail.HasGap (boxHam γ ω (lo + 1) (hi - lo).toNat) δ →
      ¬ HeavyTail.HasGap (boxHam (-γ) ω (lo + 1) (hi - lo).toNat) δ := by
    intro γ ω hg hg'
    rcases lt_or_ge 0 δ with hδ | hδ
    · obtain ⟨Z, hZ, -⟩ := (QDSignPf.signFacts).conj (hi - lo).toNat
      refine hg (hg'.of_unitary_frame hδ Z ?_)
      have := hZ (-γ) ω (lo + 1)
      rwa [neg_neg] at this
    · exact hg ⟨boxHam_isHermitian γ ω _ _, fun _ _ _ => hδ.trans (abs_nonneg _)⟩
  ext ω
  refine ⟨fun h => key γ ω h, fun h => ?_⟩
  have := key (-γ) ω h
  rwa [neg_neg] at this

/-! ### Package E -/

theorem elem (P : DisorderLaw) : QPLadder.Elem P :=
  ⟨null_block P, mask_prod P, gap_sign⟩

end QPElem
