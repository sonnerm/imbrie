import imbrie.PrefixInventoryDefs

/-! # The anchor weight and weighted amplitude of the prefix

`cutoff n ω o I = radius · ε^{κ_pre}` and the radius is a Euclidean norm containing
`transverse ω z` for every site `z` of the visit, so `cutoff ≥ wt n ω o I`, where
`wt = ε^{κ_pre} · ‖(Γ_z)_{z ∈ I}‖`. This file provides `wt`, its basic bounds (`wt_nonneg`,
`wt_le_cutoff`, `wt_anchor`, `wt_point`, `wt_mono`, `wt_zero_van`), `ampW`, `ampW_leaf`,
and `CondW`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QPDerInvW
open ImbrieModel ImbrieModel.Prefix ImbrieModel.Prefix.Inventory
open Birth.Stage (Cutoff Numerics)
open Birth.Geometry (Ival)
variable {L : ℕ}

/-- The anchor weight of a visit: `ε^{κ_pre}` times the Euclidean norm of the transverse fields on it. -/
def wt (n : Numerics) (ω : Disorder) (o : ℤ) (I : Ival) : ℝ :=
  Real.sqrt (∑ z ∈ (⟨o + I.lo, I.span⟩ : Ival).sites, transverse ω z ^ 2) * n.ε ^ n.κpre

theorem wt_nonneg (n : Numerics) (hε : 0 ≤ n.ε) (ω : Disorder) (o : ℤ) (I : Ival) : 0 ≤ wt n ω o I :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε _)

theorem wt_le_cutoff (n : Numerics) (hε : 0 ≤ n.ε) (ω : Disorder) (o : ℤ) (I : Ival) :
    wt n ω o I ≤ cutoff n ω o I := by
  unfold wt cutoff Birth.Records.radius
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hε _)
  apply Real.sqrt_le_sqrt
  have a : ∑ z ∈ (⟨o + I.lo, I.span⟩ : Ival).sites, transverse ω z ^ 2 ≤
      ∑ z ∈ (⟨o + I.lo, I.span⟩ : Ival).sites, (field ω z ^ 2 + transverse ω z ^ 2) :=
    Finset.sum_le_sum fun a _ => by linarith [sq_nonneg (field ω a)]
  have b : 0 ≤ ∑ k ∈ Finset.Icc ((⟨o + I.lo, I.span⟩ : Ival).lo - 1) (⟨o + I.lo, I.span⟩ : Ival).hi,
      bond ω k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem wt_anchor (n : Numerics) (hε : 0 ≤ n.ε) (ω : Disorder) (o : ℤ) {I : Ival} {z : ℤ} (hz : I.Mem z) :
    |transverse ω (o + z)| * n.ε ^ n.κpre ≤ wt n ω o I := by
  have zi : o + z ∈ (⟨o + I.lo, I.span⟩ : Ival).sites := by
    apply Finset.mem_Icc.mpr
    obtain ⟨lo, hi⟩ := hz
    simp only [Ival.hi] at *
    constructor <;> omega
  have hs := Finset.single_le_sum (s := (⟨o + I.lo, I.span⟩ : Ival).sites)
    (f := fun a => transverse ω a ^ 2) (fun a _ => sq_nonneg _) zi
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hε _)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact hs

theorem wt_point (n : Numerics) (ω : Disorder) (o z : ℤ) :
    wt n ω o (Ival.point z) = |transverse ω (o + z)| * n.ε ^ n.κpre := by
  simp only [wt, Ival.point, Ival.sites, Ival.hi, Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton,
    Real.sqrt_sq_eq_abs]

theorem wt_mono (n : Numerics) (hε : 0 ≤ n.ε) (ω : Disorder) (o : ℤ) {I J : Ival} (h : I ≤ J) :
    wt n ω o I ≤ wt n ω o J := by
  obtain ⟨h₁, h₂⟩ := h
  unfold wt
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hε _)
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  apply Finset.Icc_subset_Icc
  · simp only; omega
  · simp only [Ival.hi] at *; omega

/-- weighted amplitude -/
def ampW (n : Numerics) (ω : Disorder) (o : ℤ) {b : Bool} (x : Term L b) : ℝ := amp x / wt n ω o x.visit

/-- The conditions of the weighted inventory: no mask, no hardness, no amplitude bound. -/
structure CondW (χ : Cutoff) (n : Numerics) (C : ℝ) : Prop where
  positiveEpsilon : 0 < n.ε
  nonneg : 0 ≤ C
  profile : ∀ u, |χ.χ u| ≤ C

theorem wt_zero_van (n : Numerics) (hε : 0 < n.ε) (ω : Disorder) (o : ℤ) (I : Ival)
    (h : wt n ω o I = 0) : ∀ z, I.Mem z → transverse ω (o + z) = 0 := by
  intro z hz
  have a := wt_anchor n hε.le ω o hz
  rw [h] at a
  have e : 0 < n.ε ^ n.κpre := Real.rpow_pos_of_pos hε _
  have : |transverse ω (o + z)| ≤ 0 := by
    by_contra hc
    linarith [mul_pos (not_le.mp hc) e]
  exact abs_nonpos_iff.mp this

theorem ampW_leaf (n : Numerics) (hε : 0 < n.ε) (γ : ℝ) (ω : Disorder) (o : ℤ) (i : Fin L) :
    ampW n ω o (leaf γ ω o i) ≤ |γ| / n.ε ^ n.κpre := by
  have e : 0 < n.ε ^ n.κpre := Real.rpow_pos_of_pos hε _
  have ha : amp (leaf γ ω o i) ≤ |γ| * |transverse ω (o + (i : ℕ))| := by
    apply amp_le
    intro s
    change |γ * transverse ω (o + (i : ℕ))| ≤ _
    rw [abs_mul]
  unfold ampW
  have hv : (leaf γ ω o i).visit = Ival.point (i : ℕ) := rfl
  rw [hv, wt_point]
  by_cases hT : transverse ω (o + (i : ℕ)) = 0
  · rw [hT] at ha ⊢
    simp only [abs_zero, mul_zero, zero_mul, div_zero] at ha ⊢
    exact div_nonneg (abs_nonneg _) e.le
  · have hp : 0 < |transverse ω (o + (i : ℕ))| * n.ε ^ n.κpre :=
      mul_pos (abs_pos.mpr hT) e
    rw [div_le_iff₀ hp]
    calc _ ≤ |γ| * |transverse ω (o + (i : ℕ))| := ha
      _ = _ := by field_simp

end QPDerInvW
