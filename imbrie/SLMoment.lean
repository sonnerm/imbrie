import imbrie.EndpointPivotMoment
import imbrie.ext.bounded_mbl.DressedWindowMoment

noncomputable section
open Finset MeasureTheory
open BoundedMBL.DressedWindowMoment
open scoped ENNReal

namespace ImbrieModel.SLMoment

/-- Rectangle bounds on all subfamilies give the moment of `∏ (1 + |g|⁻ᵖ)`. -/
theorem moment_one_add {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : ι → Ω → ℝ) (mg : ∀ i, Measurable (g i)) (S : Finset ι) (F : Set Ω) (K : ℝ≥0∞)
    (bill : RectangleBound μ g F 1 K S) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫⁻ ω in F, ∏ i ∈ S, (1 + ENNReal.ofReal ((|g i ω|⁻¹) ^ p)) ∂μ ≤ (1 + cost K p) ^ S.card := by
  classical
  set c := cost K p
  let y (i : ι) (ω : Ω) := ENNReal.ofReal ((|g i ω|⁻¹) ^ p)
  have my (i : ι) : Measurable (y i) :=
    ENNReal.measurable_ofReal.comp ((mg i).abs.inv.pow_const p)
  calc ∫⁻ ω in F, ∏ i ∈ S, (1 + y i ω) ∂μ
      = ∫⁻ ω in F, ∑ T ∈ S.powerset, ∏ i ∈ T, y i ω ∂μ := by
        congr 1; funext ω; exact prod_one_add S
    _ = ∑ T ∈ S.powerset, ∫⁻ ω in F, ∏ i ∈ T, y i ω ∂μ :=
        lintegral_finsetSum _ fun T _ => Finset.measurable_prod _ fun i _ => my i
    _ ≤ ∑ T ∈ S.powerset, c ^ T.card := by
        refine sum_le_sum fun T hT => ?_
        have := joint_moment μ g mg T F 1 K
          (fun T' hT' => bill T' (hT'.trans (mem_powerset.mp hT))) hp0 hp1
        simpa using this
    _ = (1 + c) ^ S.card := by
        have h := prod_one_add (s := S) (f := fun _ => c)
        simp only [prod_const] at h
        exact h.symm

theorem typeII_price {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (μ : Measure Ω) (g : ι → Ω → ℝ) (mg : ∀ i, Measurable (g i))
    (D : Set Ω) (grp : ι → κ) (hκ : 0 < Fintype.card κ) (K : ℝ≥0∞)
    (bill : ∀ j, RectangleBound μ g D 1 K (univ.filter (grp · = j)))
    {s : ℝ} (hs : 0 < s) (hp : Fintype.card κ * s < 1)
    (Z : Ω → ℝ≥0∞) (A T : ℝ≥0∞) (hT : T ≠ 0) (hT' : T ≠ ⊤)
    (env : ∀ ω ∈ D, Z ω ≤ A * ∏ i, max 1 (ENNReal.ofReal (|g i ω|⁻¹))) :
    μ (D ∩ {ω | T < Z ω}) ≤
      (A / T) ^ s * ((1 + cost K (Fintype.card κ * s)) ^ ((Fintype.card κ : ℝ)⁻¹)) ^
        Fintype.card ι := by
  classical
  set G : ℝ := ((Fintype.card κ : ℕ) : ℝ) with hG
  have Gpos : 0 < G := by rw [hG]; exact_mod_cast hκ
  set p : ℝ := G * s with hpdef
  have hp0 : 0 < p := mul_pos Gpos hs
  have hp1 : p < 1 := hp
  let X (i : ι) (ω : Ω) : ℝ≥0∞ := (max 1 (ENNReal.ofReal (|g i ω|⁻¹))) ^ s
  have mX (i : ι) : Measurable (X i) :=
    (measurable_const.max (ENNReal.measurable_ofReal.comp (mg i).abs.inv)).pow_const s
  have point (i : ι) (ω : Ω) :
      X i ω ^ G ≤ 1 + ENNReal.ofReal ((|g i ω|⁻¹) ^ p) := by
    have x0 : 0 ≤ |g i ω|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    simp only [X]
    rw [← ENNReal.rpow_mul, mul_comm s G, ← hpdef]
    rcases le_total (|g i ω|⁻¹) 1 with le | ge
    · rw [max_eq_left (ENNReal.ofReal_le_one.mpr le), ENNReal.one_rpow]
      exact le_self_add
    · rw [max_eq_right (ENNReal.one_le_ofReal.mpr ge),
        ENNReal.ofReal_rpow_of_nonneg x0 hp0.le]
      exact le_add_self
  have group (j : κ) :
      ∫⁻ ω in D, ∏ i ∈ univ.filter (grp · = j), X i ω ^ (Fintype.card κ : ℝ) ∂μ ≤
        (1 + cost K p) ^ #(univ.filter (grp · = j)) :=
    (lintegral_mono fun ω => prod_le_prod fun i _ => point i ω).trans
      (moment_one_add μ g mg _ D K (bill j) hp0 hp1)
  have hold := ImbrieModel.EndpointPivot.holder_groups μ D X mX grp hκ (1 + cost K p) group
  set B := ((1 + cost K p) ^ G⁻¹) ^ Fintype.card ι with hB
  have hTs0 : T ^ s ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hT) hT').ne'
  have hTs1 : T ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.le hT'
  let W (ω : Ω) : ℝ≥0∞ := A ^ s * ∏ i, X i ω
  have mW : Measurable W := measurable_const.mul (Finset.measurable_prod _ fun i _ => mX i)
  have sub : D ∩ {ω | T < Z ω} ⊆ {ω | T ^ s ≤ W ω} ∩ D := by
    rintro ω ⟨hD, hω⟩
    refine ⟨?_, hD⟩
    have h1 : T ^ s ≤ Z ω ^ s := ENNReal.rpow_le_rpow hω.le hs.le
    refine h1.trans ((ENNReal.rpow_le_rpow (env ω hD) hs.le).trans_eq ?_)
    simp only [W, X]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ENNReal.prod_rpow_of_nonneg hs.le]
  have markov : T ^ s * μ (D ∩ {ω | T < Z ω}) ≤ A ^ s * B := by
    calc T ^ s * μ (D ∩ {ω | T < Z ω})
        ≤ T ^ s * (μ.restrict D) {ω | T ^ s ≤ W ω} :=
          mul_le_mul' le_rfl ((measure_mono sub).trans (Measure.le_restrict_apply _ _))
      _ ≤ ∫⁻ ω in D, W ω ∂μ := mul_meas_ge_le_lintegral mW _
      _ = A ^ s * ∫⁻ ω in D, ∏ i, X i ω ∂μ :=
          lintegral_const_mul _ (Finset.measurable_prod _ fun i _ => mX i)
      _ ≤ A ^ s * B := mul_le_mul' le_rfl hold
  have : (A / T) ^ s * B = A ^ s * B / T ^ s := by
    rw [ENNReal.div_rpow_of_nonneg _ _ hs.le]
    simp only [div_eq_mul_inv]; ring
  rw [this]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hTs0) (Or.inl hTs1)).2 (by rwa [mul_comm])

end ImbrieModel.SLMoment
