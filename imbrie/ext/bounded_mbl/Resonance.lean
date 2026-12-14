import imbrie.ext.bounded_mbl.Model

/-!
# Resonant bonds are rare

For the disorder of `bounded_mbl/Model.lean` (independent fields, uniform on `[-1, 1]`),
the difference of two neighbouring fields falls in a window of half-width `ε` with
probability at most `ε`, and a bond is resonant at level `ε` with probability at most `5 ε`.
-/

open MeasureTheory MBL
open scoped ENNReal

noncomputable section

namespace BoundedMBL

/-- The uniform probability of an open window of half-width `ε`. -/
theorem unif_abs_sub_lt_le (b ε : ℝ) :
    WeakLink.unif {x : ℝ | |x - b| < ε} ≤ ENNReal.ofReal ε := by
  have hsub : {x : ℝ | |x - b| < ε} ⊆ Set.Ioo (b - ε) (b + ε) := by
    intro x hx
    have hx' : |x - b| < ε := hx
    rw [abs_lt] at hx'
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  rw [WeakLink.unif, Measure.smul_apply, smul_eq_mul]
  calc (2 : ℝ≥0∞)⁻¹ * (volume.restrict (Set.Icc (-1 : ℝ) 1)) {x : ℝ | |x - b| < ε}
      ≤ (2 : ℝ≥0∞)⁻¹ * volume (Set.Ioo (b - ε) (b + ε)) := by
        gcongr
        exact Measure.restrict_le_self
    _ =(2 : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal ε) := by
        rw [Real.volume_Ioo, show b + ε - (b - ε) = 2 * ε by ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal ε := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Two neighbouring fields are independent and uniform. -/
theorem law_map_pair (i : ℕ) :
    law.map (fun ω : Disorder => (ω i, ω (i + 1))) = WeakLink.unif.prod WeakLink.unif := by
  have hmeas : Measurable (fun ω : Disorder => (ω i, ω (i + 1))) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1))
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hmeas (hs.prod ht)]
  have hne : i ≠ i + 1 := by omega
  have hset : (fun ω : Disorder => (ω i, ω (i + 1))) ⁻¹' (s ×ˢ t)
      = Set.pi ((({i, i + 1} : Finset ℕ)) : Set ℕ) (fun j => if j = i then s else t) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩ j (rfl | rfl)
      · simpa using h1
      · simpa using h2
    · intro h
      refine ⟨by simpa using h i (Or.inl rfl), by simpa using h (i + 1) (Or.inr rfl)⟩
  rw [hset, law, Measure.infinitePi_pi (μ := fun _ : ℕ => WeakLink.unif)
    (fun j _ => by split_ifs <;> assumption), Finset.prod_pair hne]
  simp

-- The hypothesis `hε` is not needed for the bound; it is kept for the callers.
set_option linter.unusedVariables false in
/-- The difference of two neighbouring fields is in a given window of half-width `ε`
with probability at most `ε`. -/
theorem law_abs_sub_lt_le (i : ℕ) (c ε : ℝ) (hε : 0 ≤ ε) :
    law {ω | |ω i - ω (i + 1) - c| < ε} ≤ ENNReal.ofReal ε := by
  have hmeas : Measurable (fun ω : Disorder => (ω i, ω (i + 1))) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1))
  have hT : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2 - c| < ε} :=
    measurableSet_lt ((measurable_fst.sub measurable_snd).sub measurable_const).abs
      measurable_const
  have hpre : {ω : Disorder | |ω i - ω (i + 1) - c| < ε}
      = (fun ω : Disorder => (ω i, ω (i + 1))) ⁻¹' {p : ℝ × ℝ | |p.1 - p.2 - c| < ε} := rfl
  rw [hpre, ← Measure.map_apply hmeas hT, law_map_pair, Measure.prod_apply hT]
  calc ∫⁻ x, WeakLink.unif (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.1 - p.2 - c| < ε}) ∂WeakLink.unif
      ≤ ∫⁻ _x, ENNReal.ofReal ε ∂WeakLink.unif := by
        refine lintegral_mono fun x => ?_
        refine (measure_mono ?_).trans (unif_abs_sub_lt_le (x - c) ε)
        intro y hy
        have hy' : |x - y - c| < ε := hy
        show |y - (x - c)| < ε
        rw [abs_sub_comm]
        rwa [show x - c - y = x - y - c by ring]
    _ = ENNReal.ofReal ε := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Bond `(i, i+1)` is resonant at level `ε`: exchanging two opposite spins on it costs
less than `2ε` for some configuration of the neighbouring spins. The possible shifts from
the interaction are `Δ * k`, `k ∈ {-2,-1,0,1,2}`. -/
def BondResonant (Δ ε : ℝ) (ω : Disorder) (i : ℕ) : Prop :=
  ∃ k : Fin 5, |ω i - ω (i + 1) + Δ * ((k : ℕ) - 2 : ℝ)| < ε

/-- A bond is resonant at level `ε` with probability at most `5 ε`. -/
theorem law_bondResonant_le (Δ ε : ℝ) (hε : 0 ≤ ε) (i : ℕ) :
    law {ω | BondResonant Δ ε ω i} ≤ ENNReal.ofReal (5 * ε) := by
  have hsub : {ω : Disorder | BondResonant Δ ε ω i}
      ⊆ ⋃ k : Fin 5, {ω : Disorder | |ω i - ω (i + 1) - -(Δ * ((k : ℕ) - 2 : ℝ))| < ε} := by
    intro ω hω
    obtain ⟨k, hk⟩ := hω
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    show |ω i - ω (i + 1) - -(Δ * ((k : ℕ) - 2 : ℝ))| < ε
    rwa [sub_neg_eq_add]
  calc law {ω | BondResonant Δ ε ω i}
      ≤ law (⋃ k : Fin 5,
          {ω : Disorder | |ω i - ω (i + 1) - -(Δ * ((k : ℕ) - 2 : ℝ))| < ε}) :=
        measure_mono hsub
    _ ≤ ∑ k : Fin 5,
          law {ω : Disorder | |ω i - ω (i + 1) - -(Δ * ((k : ℕ) - 2 : ℝ))| < ε} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin 5, ENNReal.ofReal ε :=
        Finset.sum_le_sum fun k _ => law_abs_sub_lt_le i _ ε hε
    _ = ENNReal.ofReal (5 * ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by norm_num)]
        simp

end BoundedMBL
