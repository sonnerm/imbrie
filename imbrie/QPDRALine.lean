import imbrie.QPDRSplit

/-! # QPDRALine · from coordinate-line regularity to DR's radial increments (package DR2)

Round QA, package DR2; log `QP_DR2_log.md`. Paper source: `CP_Derivative_Radial.md` (DR) §0
("every derivative estimate is uniform on this domain and is an almost-everywhere estimate for
locally Lipschitz functions; the same local regularity assertion holds after fixing arbitrary other
coordinates"), §10 last paragraphs (uniform coordinate derivative bounds ⇒ radial bound).

DR's `QPDR.DRRow` asks the remainder `G = F − Λ` for radial coordinate increments `RadLip`. The
paper delivers instead, on every coordinate line of the product domain, **local Lipschitz
regularity** and an **almost-everywhere derivative bound** `|∂_c G| ≤ β_c`. This file proves the
passage (re-derived; no area formula):

* `abs_sub_le_of_lip` — FTC on a segment: Lipschitz on `[a, b]` and `|φ'| ≤ B` a.e. there give
  `|φ b − φ a| ≤ B |b − a|`;
* `LineReg A C G β` — the paper's form of the bound on the product domain `Prod A`, line by line;
* `radLip_of_lineReg` — `LineReg ⇒ RadLip` (the sections must be *ray-convex*: the segment from
  `a` to `u·a` stays in the section when both ends do; `rayConv_of_ordConnected`, `rayConv_hard`);
* `DRRow.ofLine` — a `QPDR.DRRow` from the leading part, the gap and `LineReg` of the remainder.
-/

set_option autoImplicit false

noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace QPDRA
open QPDR ImbrieModel ImbrieModel.SLPolar

/-! ## FTC on a segment -/

/-- **A Lipschitz function on a segment with an a.e. derivative bound** moves by at most
`B |b − a|` (DR §10, last paragraph, one coordinate). -/
theorem abs_sub_le_of_lip (φ : ℝ → ℝ) {a b B : ℝ} {K : ℝ≥0}
    (hL : LipschitzOnWith K φ (uIcc a b))
    (hd : ∀ᵐ t, t ∈ uIcc a b → |deriv φ t| ≤ B) :
    |φ b - φ a| ≤ B * |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · have h := this (a := b) (b := a) (by rwa [uIcc_comm]) (by simpa only [uIcc_comm] using hd)
      (le_of_not_ge hab)
    rwa [abs_sub_comm, abs_sub_comm a] at h
  have hAC := hL.absolutelyContinuousOnInterval
  rw [← hAC.integral_deriv_eq_sub]
  have hb : ∀ᵐ t ∂volume, t ∈ Ioc a b → ‖deriv φ t‖ ≤ B := by
    filter_upwards [hd] with t ht hmem
    exact ht (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hmem)
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab hb
    intervalIntegrable_const
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  simpa [intervalIntegral.integral_const, mul_comm] using h

/-! ## Line regularity on a product domain -/

/-- A set of reals is **ray-convex**: if `a` and `u·a` (`u > 0`) lie in it, so does the segment
between them. -/
def RayConv (A : Set ℝ) : Prop := ∀ a ∈ A, ∀ u : ℝ, 0 < u → u * a ∈ A → uIcc a (u * a) ⊆ A

theorem rayConv_of_ordConnected {A : Set ℝ} (h : A.OrdConnected) : RayConv A :=
  fun _ ha _ _ hua => h.uIcc_subset ha hua

/-- The hard section `{τ ≤ |s| ≤ 1}` is ray-convex (it is not convex). -/
theorem rayConv_hard (τ : ℝ) : RayConv {s : ℝ | τ ≤ |s| ∧ |s| ≤ 1} := by
  intro a ha u hu hua t ht
  simp only [mem_ofPred_eq] at ha hua ⊢
  rcases le_total 0 a with h0 | h0
  · have hua0 : 0 ≤ u * a := mul_nonneg hu.le h0
    rw [abs_of_nonneg h0] at ha
    rw [abs_of_nonneg hua0] at hua
    have ht' := mem_uIcc.mp ht
    have t0 : 0 ≤ t := by rcases ht' with h | h <;> linarith [h.1]
    rw [abs_of_nonneg t0]
    rcases ht' with h | h <;> constructor <;> linarith [h.1, h.2]
  · have hua0 : u * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le h0
    rw [abs_of_nonpos h0] at ha
    rw [abs_of_nonpos hua0] at hua
    have ht' := mem_uIcc.mp ht
    have t0 : t ≤ 0 := by rcases ht' with h | h <;> linarith [h.2]
    rw [abs_of_nonpos t0]
    rcases ht' with h | h <;> constructor <;> linarith [h.1, h.2]

variable {κ : Type*} [DecidableEq κ]

/-- **The paper's form of a coordinate derivative bound on the product domain `Prod A`** (DR §0,
§4.1, (8.3)–(8.6), (10.1)): along every coordinate `c ∈ C` and every line
`s ↦ z with z_c ↦ s` through a point `z` of the domain, `G` is Lipschitz on every segment of the
section `A c`, and its derivative is at most `β c` almost everywhere on the section. -/
structure LineReg (A : κ → Set ℝ) (C : Finset κ) (G : (κ → ℝ) → ℝ) (β : κ → ℝ) : Prop where
  ray : ∀ c ∈ C, RayConv (A c)
  lip : ∀ z ∈ Prod A, ∀ c ∈ C, ∀ a b : ℝ, uIcc a b ⊆ A c →
    ∃ K : ℝ≥0, LipschitzOnWith K (fun s => G (Function.update z c s)) (uIcc a b)
  der : ∀ z ∈ Prod A, ∀ c ∈ C, ∀ᵐ s, s ∈ A c →
    |deriv (fun s => G (Function.update z c s)) s| ≤ β c

/-- **Line regularity gives DR's radial increments** (`QPDR.RadLip`). -/
theorem radLip_of_lineReg {A : κ → Set ℝ} {C : Finset κ} {G : (κ → ℝ) → ℝ} {β : κ → ℝ}
    (h : LineReg A C G β) : RadLip (Prod A) C G β := by
  intro z hz c hc u hu hmem
  have hzc : z c ∈ A c := hz c
  have huc : u * z c ∈ A c := by simpa using hmem c
  have hseg := h.ray c hc (z c) hzc u hu huc
  obtain ⟨K, hK⟩ := h.lip z hz c hc (z c) (u * z c) hseg
  have hd : ∀ᵐ t, t ∈ uIcc (z c) (u * z c) →
      |deriv (fun s => G (Function.update z c s)) t| ≤ β c := by
    filter_upwards [h.der z hz c hc] with t ht hmem'
    exact ht (hseg hmem')
  have key := abs_sub_le_of_lip _ hK hd
  simp only [Function.update_eq_self] at key
  calc |G (Function.update z c (u * z c)) - G z| ≤ β c * |u * z c - z c| := key
    _ = β c * |u - 1| * |z c| := by rw [← sub_one_mul, abs_mul, mul_assoc]

/-- **A DR split from line regularity of the remainder** (DR (8.1), §10). -/
def DRRow.ofLine {S : Finset κ} {D : Set (κ → ℝ)} {F : (κ → ℝ) → ℝ} {g η₀ : ℝ}
    (A : κ → Set ℝ) (sub : D ⊆ Prod A) (Λ N : (κ → ℝ) → ℝ) (β : κ → ℝ)
    (hom : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → Λ (dil S u x) = u * Λ x)
    (gap : ∀ x ∈ D, g * N x ≤ |Λ x|) (norm : ∀ x ∈ D, ∀ k ∈ S, |x k| ≤ N x)
    (N_nonneg : ∀ x ∈ D, 0 ≤ N x) (g_nonneg : 0 ≤ g) (η_le : η₀ ≤ 1)
    (β_nonneg : ∀ c ∈ S, 0 ≤ β c) (line : LineReg A S (fun x => F x - Λ x) β)
    (budget : ∑ c ∈ S, β c ≤ η₀ * g) : DRRow S D F g η₀ :=
  ⟨A, sub, Λ, N, β, hom, gap, norm, N_nonneg, g_nonneg, η_le, β_nonneg, radLip_of_lineReg line,
    budget⟩

/-- **`Expands` reads `F` only on `D`**: a function equal to `F` on `D` has the same expansion
rates. (Used to replace RL's `Fr` by the paper's single function of the sample on the product
domain, which agrees with `Fr` on `Dr'`.) -/
theorem expands_congr [Fintype κ] {S : Finset κ} {D : Set (κ → ℝ)} {F F' : (κ → ℝ) → ℝ} {s : ℝ}
    (hF : ∀ x ∈ D, F x = F' x) (h : SLRadial.Expands S D F' s) : SLRadial.Expands S D F s := by
  intro x hx u hu hux k hk
  rw [hF x hx, hF _ hux]
  exact h x hx u hu hux k hk

end QPDRA
