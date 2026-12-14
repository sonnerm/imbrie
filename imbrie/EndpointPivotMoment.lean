import imbrie.EndpointPivotJacobian
import imbrie.EndpointPivotSelection
import imbrie.GraphTreeJacobian

/-! # Endpoint pivots: joint fractional moment of nested bare rows

Source: `imbrie-log-moment/pointwise_exponential_lioms.tex`, lines 4662–4736
(selection, Hall grouping, triangular ordering, (63)), with `s = 1/(2 b₀ G)`
from the overview (§87.2 item 2 of `fables_opinion.md`).

Chain of the proof, all for **bare** rows (`EndpointPivotJacobian.bareRow`):

1. `law_group_rectangle`: one group (distinct pivots, all at the same end of
   their flip sets, pivot coefficient `±2`) satisfies the rectangle bound
   `P(|row_h| ≤ r_h ∀ h ∈ T) ≤ ∏ K r_h`, `K = pivotK P = ρ₀`, through the
   triangular change of variables (`pivotJacobian_det`) fed to the existing
   fiber Jacobian bound `GraphTreeJacobian.law_column_budget_rectangle` with
   `T = diag(2σ) A⁻¹` (unimodular) and zero remainder (`η = 0`).
2. `moment_exponents_of_rectangle`: rectangle bound on all subfamilies ⇒ joint
   moment with per-row exponents in `[0, p]`, `p < 1`, at most `(1 + cost K p)`
   per row (`DressedWindowMoment.joint_moment` on every subset, plus
   `∏(1 + y) = ∑_T ∏_T y`).
3. `holder_groups`: Hölder across a fixed number `G` of groups.
4. `law_endpoint_pivot_moment` (main): rows with flip sets `I h` of hull
   `[a h, b h)`, unit signs at both ends, bin ply `P` on the hulls, `D ≥ 4P`,
   multiplicities `m h ≤ b₀`, exponent `s ≥ 0` with `2D · s · b₀ ≤ p < 1`:

       E[1_F ∏_h |row_h|^{-s m_h}] ≤ ((1 + cost K p)^{1/(2D)})^{#rows}.

   The groups come from `exists_endpoint_assignment`; nothing about joint
   rank of the whole family is used.
5. `dyadic_moment`: the full dyadic family of depth `K` (parents are sums of
   their children, `bareRow_union`) with `D = 4`, `G = 8`: the constant per
   row does not depend on `K`.

Conventions. `|0|⁻¹ = 0` in Lean, so the integrand vanishes on the null set
where a row vanishes (the repository's convention in `joint_moment`). The
manuscript's condition is `s = 1/(2 b₀ G)`, i.e. `G s b₀ = 1/2`; here any
`G s b₀ ≤ p < 1` is allowed and the constant depends on `p`. The manuscript's
(63) uses `max(1,|F|^{-s})` and a hard-anchor indicator; the indicator is the
arbitrary set `F` here. Not covered: radial (core-box) pivots, guard
components, and dressed rows (the weighted triangular criterion (62)).
-/

noncomputable section
open MBL Finset Matrix MeasureTheory
open BoundedMBL.DressedWindowMoment
open scoped ENNReal BigOperators

namespace ImbrieModel.EndpointPivot

open Multiscale.JointWindow GraphTreeJacobian

/-- Rectangle constant per pivot: `law_column_budget_rectangle` at `η = 0`,
i.e. `2 ρ₀ · (1/2) = ρ₀`. -/
def pivotK (P : DisorderLaw) : ℝ≥0∞ := (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (1 / 2)

/-- **Rectangle bound for one group** by the triangular change of variables. -/
theorem law_group_rectangle (P : DisorderLaw) {ι : Type*} (T : Finset ι)
    (I : ι → Finset ℤ) (σ : ι → ℤ → ℝ) (off : ι → Stream × Stream → ℝ)
    (moff : ∀ h, Measurable (off h)) (piv : ι → ℤ) (inj : Set.InjOn piv T)
    (mem : ∀ h ∈ T, piv h ∈ I h) (unit : ∀ h ∈ T, |σ h (piv h)| = 1) (side : Bool)
    (hend : ∀ h ∈ T, ∀ y ∈ I h, AtEnd side (piv h) y) (r : ι → ℝ) (hr : ∀ h ∈ T, 0 ≤ r h) :
    law P {ω | ∀ h ∈ T, |bareRow (I h) (σ h) (off h) ω| ≤ r h} ≤
      ∏ h ∈ T, pivotK P * ENNReal.ofReal (r h) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨h0, -⟩
  · simp
  have : Nonempty ι := ⟨h0⟩
  set S := T.image piv
  let hv : ℤ → ι := Function.invFunOn piv T
  have hex (v : S) : ∃ h ∈ (T : Set ι), piv h = v := by
    obtain ⟨h, hh, e⟩ := mem_image.mp v.2
    exact ⟨h, hh, e⟩
  have hvT (v : S) : hv v ∈ T := Function.invFunOn_mem (hex v)
  have hvpiv (v : S) : piv (hv v) = v := Function.invFunOn_eq (hex v)
  have hvleft (h) (hh : h ∈ T) : hv (piv h) = h := inj.leftInvOn_invFunOn hh
  let I' : S → Finset ℤ := fun v => I (hv v)
  let σ' : S → ℤ → ℝ := fun v => σ (hv v)
  let off' : S → Stream × Stream → ℝ := fun v => off (hv v)
  let A := pivotJacobian S I' σ'
  have hend' : ∀ v : S, ∀ y ∈ I' v, AtEnd side v y := fun v y hy => by
    have := hend (hv v) (hvT v) y hy; rwa [hvpiv v] at this
  have mem' : ∀ v : S, (v : ℤ) ∈ I' v := fun v => by
    have := mem (hv v) (hvT v); rwa [hvpiv v] at this
  have unit' : ∀ v : S, |σ' v v| = 1 := fun v => by
    have := unit (hv v) (hvT v); rwa [hvpiv v] at this
  have detA : A.det = ∏ v : S, 2 * σ' v v := pivotJacobian_det S I' σ' side hend' mem'
  have diag0 (v : S) : 2 * σ' v v ≠ 0 := by
    intro e
    have : σ' v v = 0 := by linarith
    have := unit' v
    simp_all
  have detA0 : A.det ≠ 0 := by rw [detA]; exact prod_ne_zero_iff.mpr fun v _ => diag0 v
  let D : Matrix S S ℝ := diagonal fun v => 2 * σ' v v
  let Tm : Matrix S S ℝ := D * A⁻¹
  let c0 : Disorder → S → ℝ := fun ω v => bareRow ((I' v).filter (· ∉ S)) (σ' v) (off' v) ω
  let G : Set Disorder := {ω | ∀ h ∈ T, |bareRow (I h) (σ h) (off h) ω| ≤ r h}
  have mG : MeasurableSet G := by
    have : G = ⋂ h ∈ T, {ω | |bareRow (I h) (σ h) (off h) ω| ≤ r h} := by ext; simp [G]
    rw [this]
    exact Finset.measurableSet_biInter T fun h _ =>
      measurableSet_le (measurable_bareRow _ _ (moff h)).abs measurable_const
  have hdet : |Tm.det| = 1 := by
    simp only [Tm, D, det_mul, det_diagonal, det_nonsing_inv, Ring.inverse_eq_inv', ← detA]
    rw [mul_inv_cancel₀ detA0, abs_one]
  have hTF : ∀ ω x, Tm *ᵥ (fun v => bareRow (I' v) (σ' v) (off' v) (replacePivots S ω x)) =
      fun v => 2 * σ' v v * x v + (Tm *ᵥ c0 ω) v := by
    intro ω x
    have F_eq : (fun v => bareRow (I' v) (σ' v) (off' v) (replacePivots S ω x)) =
        A *ᵥ x + c0 ω := by
      funext v
      exact bareRow_replacePivots S I' σ' off' ω x v
    have TA : Tm * A = D := by
      simp only [Tm, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr detA0),
        Matrix.mul_one]
    rw [F_eq, mulVec_add, mulVec_mulVec, TA]
    funext v
    simp [D, mulVec_diagonal]
  have key := law_column_budget_rectangle P S G mG (fun _ => Tm)
    (fun ω x v => bareRow (I' v) (σ' v) (off' v) (replacePivots S ω x))
    (fun ω _ => Tm *ᵥ c0 ω) (fun _ _ => 0) (fun _ v => σ' v v) 0 (fun v => r (hv v))
    (fun v => hr _ (hvT v)) le_rfl (by norm_num) (fun _ => hdet) (fun _ v => unit' v)
    (fun ω x => hTF ω x) (fun _ _ => hasFDerivAt_const _ _) (fun _ _ _ => by simp)
    (fun ω x hx v => by
      have := hx (hv v) (hvT v)
      simpa using this)
  refine key.trans (le_of_eq ?_)
  rw [Finset.prod_coe_sort S
    (fun v => (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal (r (hv v) / (2 - 0))),
    prod_image inj]
  refine prod_congr rfl fun h hh => ?_
  have e : r h / (2 - 0) = 1 / 2 * r h := by ring
  rw [hvleft h hh, pivotK, e, ENNReal.ofReal_mul (by norm_num)]
  ring

/-- Rectangle bounds on all subfamilies give the joint moment with one exponent
`q i ∈ [0, p]` per row, at most `1 + cost K p` per row. -/
theorem moment_exponents_of_rectangle {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : ι → Ω → ℝ) (mg : ∀ i, Measurable (g i)) (S : Finset ι) (F : Set Ω) (K : ℝ≥0∞)
    (bill : RectangleBound μ g F 1 K S) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (q : ι → ℝ) (q0 : ∀ i ∈ S, 0 ≤ q i) (qp : ∀ i ∈ S, q i ≤ p) :
    ∫⁻ ω in F, ∏ i ∈ S, ENNReal.ofReal ((|g i ω|⁻¹) ^ q i) ∂μ ≤ (1 + cost K p) ^ S.card := by
  classical
  set c := cost K p
  let y (i : ι) (ω : Ω) := ENNReal.ofReal ((|g i ω|⁻¹) ^ p)
  have my (i : ι) : Measurable (y i) :=
    ENNReal.measurable_ofReal.comp ((mg i).abs.inv.pow_const p)
  have point (ω : Ω) (i : ι) (hi : i ∈ S) : ENNReal.ofReal ((|g i ω|⁻¹) ^ q i) ≤ 1 + y i ω := by
    have x0 : 0 ≤ |g i ω|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    rcases le_total (|g i ω|⁻¹) 1 with le | ge
    · exact (ENNReal.ofReal_le_one.mpr (Real.rpow_le_one x0 le (q0 i hi))).trans le_self_add
    · exact (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le ge (qp i hi))).trans le_add_self
  calc ∫⁻ ω in F, ∏ i ∈ S, ENNReal.ofReal ((|g i ω|⁻¹) ^ q i) ∂μ
      ≤ ∫⁻ ω in F, ∏ i ∈ S, (1 + y i ω) ∂μ :=
        lintegral_mono fun ω => prod_le_prod fun i hi => point ω i hi
    _ = ∫⁻ ω in F, ∑ T ∈ S.powerset, ∏ i ∈ T, y i ω ∂μ := by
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

/-- **Hölder across a fixed number of groups.** -/
theorem holder_groups {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (μ : Measure Ω) (F : Set Ω) (X : ι → Ω → ℝ≥0∞) (mX : ∀ i, Measurable (X i))
    (grp : ι → κ) (hG : 0 < Fintype.card κ) (C : ℝ≥0∞)
    (group : ∀ j, ∫⁻ ω in F, ∏ i ∈ univ.filter (grp · = j), X i ω ^ (Fintype.card κ : ℝ) ∂μ ≤
      C ^ #(univ.filter (grp · = j))) :
    ∫⁻ ω in F, ∏ i, X i ω ∂μ ≤ (C ^ ((Fintype.card κ : ℝ)⁻¹)) ^ Fintype.card ι := by
  set G : ℝ := ((Fintype.card κ : ℕ) : ℝ)
  set q : ℝ := G⁻¹
  have Gpos : 0 < G := by simp only [G]; exact_mod_cast hG
  have hq : 0 ≤ q := inv_nonneg.mpr Gpos.le
  have Gq : G * q = 1 := mul_inv_cancel₀ Gpos.ne'
  let T (j : κ) := univ.filter (grp · = j)
  let Y (j : κ) (ω : Ω) := ∏ i ∈ T j, X i ω ^ G
  have my (j : κ) : Measurable (Y j) := Finset.measurable_prod _ fun i _ => (mX i).pow_const G
  have point (ω : Ω) : ∏ i, X i ω = ∏ j, Y j ω ^ q := by
    simp only [Y, ← ENNReal.prod_rpow_of_nonneg hq, ← ENNReal.rpow_mul, Gq, ENNReal.rpow_one]
    exact (prod_fiberwise univ grp (fun i => X i ω)).symm
  simp_rw [point]
  have sumq : ∑ _j : κ, q = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]; exact Gq
  refine (ENNReal.lintegral_prod_norm_pow_le univ (fun j _ => (my j).aemeasurable)
    (p := fun _ => q) sumq (fun _ _ => hq)).trans ?_
  refine (prod_le_prod fun j _ => ENNReal.rpow_le_rpow (group j) hq).trans_eq ?_
  have each (j : κ) : (C ^ #(T j)) ^ q = (C ^ q) ^ #(T j) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul,
      ENNReal.rpow_natCast]
  have count : ∑ j, #(T j) = Fintype.card ι := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f := grp) (fun _ _ => mem_univ _)).symm
  rw [prod_congr rfl fun j _ => each j, prod_pow_eq_pow_sum, count]

/-- **Endpoint-pivot joint moment** for bare rows. Each row `h` has flip set
`I h` with hull `[a h, b h)` (both ends flipped, unit signs there), the hulls
have length-bin ply `Pply`, and there are `D ≥ 4 Pply` slots, hence
`G = 2D` groups. With multiplicities `m h ≤ b₀` and `2D · s · b₀ ≤ p < 1`, the
joint moment costs at most `(1 + cost ρ₀ p)^{1/(2D)}` per row. No joint rank
of the family is assumed: parents equal to sums of children are allowed. -/
theorem law_endpoint_pivot_moment (P : DisorderLaw) {ι : Type*} [Fintype ι]
    (I : ι → Finset ℤ) (a b : ι → ℤ) (hull : ∀ h, I h ⊆ Ico (a h) (b h))
    (leftMem : ∀ h, a h ∈ I h) (rightMem : ∀ h, b h - 1 ∈ I h)
    (σ : ι → ℤ → ℝ) (unitL : ∀ h, |σ h (a h)| = 1) (unitR : ∀ h, |σ h (b h - 1)| = 1)
    (off : ι → Stream × Stream → ℝ) (moff : ∀ h, Measurable (off h))
    (Pply D : ℕ) (ply : BinPly a b Pply) (hD : 4 * Pply ≤ D) (hD0 : 0 < D)
    (b₀ : ℕ) (m : ι → ℕ) (hm : ∀ h, m h ≤ b₀) {s p : ℝ} (hs : 0 ≤ s) (hp0 : 0 < p)
    (hp1 : p < 1) (hsG : (2 * D : ℝ) * s * b₀ ≤ p) (F : Set Disorder) :
    ∫⁻ ω in F, ∏ h, ENNReal.ofReal ((|bareRow (I h) (σ h) (off h) ω|⁻¹) ^ (s * m h)) ∂law P ≤
      ((1 + cost (pivotK P) p) ^ ((2 * D : ℝ)⁻¹)) ^ Fintype.card ι := by
  classical
  have pos (h : ι) : a h < b h := (mem_Ico.mp (hull h (leftMem h))).2.trans_le' le_rfl |>.trans_le'
    (mem_Ico.mp (hull h (leftMem h))).1
  obtain ⟨side, slot, sep⟩ := exists_endpoint_assignment a b pos Pply D ply hD
  let g (h : ι) : Disorder → ℝ := bareRow (I h) (σ h) (off h)
  have mg (h : ι) : Measurable (g h) := measurable_bareRow _ _ (moff h)
  let grp (h : ι) : Bool × Fin D := (side h, slot h)
  have cardκ : Fintype.card (Bool × Fin D) = 2 * D := by simp
  have cardR : ((Fintype.card (Bool × Fin D) : ℕ) : ℝ) = 2 * D := by rw [cardκ]; push_cast; ring
  let X (h : ι) (ω : Disorder) := ENNReal.ofReal ((|g h ω|⁻¹) ^ (s * m h))
  have mX (h : ι) : Measurable (X h) :=
    ENNReal.measurable_ofReal.comp ((mg h).abs.inv.pow_const _)
  have main := holder_groups (law P) F X mX grp (by rw [cardκ]; omega) (1 + cost (pivotK P) p)
    (fun j => ?_)
  · rw [cardR] at main
    exact main
  -- one group
  obtain ⟨js, jsl⟩ := j
  set Tj : Finset ι := univ.filter (grp · = (js, jsl))
  let q (h : ι) : ℝ := (2 * D : ℝ) * (s * m h)
  have pow_eq (h : ι) (ω : Disorder) :
      X h ω ^ ((Fintype.card (Bool × Fin D) : ℕ) : ℝ) = ENNReal.ofReal ((|g h ω|⁻¹) ^ q h) := by
    rw [cardR, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul
      (inv_nonneg.mpr (abs_nonneg _))]
    congr 2
    ring
  simp_rw [pow_eq]
  have sideT (h : ι) (hh : h ∈ Tj) : side h = js ∧ slot h = jsl := by
    have := (mem_filter.mp hh).2
    simp only [grp] at this
    exact Prod.mk.inj this
  let piv (h : ι) : ℤ := cond js (b h - 1) (a h)
  have bill : RectangleBound (law P) g F 1 (pivotK P) Tj := by
    intro T' hT' r
    by_cases hr : ∀ h ∈ T', 0 ≤ r h
    · rw [one_mul]
      refine (measure_mono Set.inter_subset_right).trans ?_
      refine law_group_rectangle P T' I σ off moff piv ?_ ?_ ?_ js ?_ r hr
      · intro h hh h' hh' e
        obtain ⟨s1, s2⟩ := sideT h (hT' hh)
        obtain ⟨s1', s2'⟩ := sideT h' (hT' hh')
        refine sep h h' (s1.trans s1'.symm) (s2.trans s2'.symm) ?_
        rw [s1, s1']
        cases js <;> simp only [piv, endOf, cond] at e ⊢ <;> omega
      · intro h _
        cases js
        · exact leftMem h
        · exact rightMem h
      · intro h _
        cases js
        · exact unitL h
        · exact unitR h
      · intro h _ y hy
        have := mem_Ico.mp (hull h hy)
        cases js
        · exact this.1
        · show y ≤ b h - 1; omega
    · obtain ⟨h, hh, hneg⟩ : ∃ h ∈ T', r h < 0 := by
        by_contra hc
        exact hr fun h hh => le_of_not_gt fun hlt => hc ⟨h, hh, hlt⟩
      have empty : F ∩ {ω | ∀ i ∈ T', |g i ω| ≤ r i} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro _ hall
        have := hall h hh
        linarith [abs_nonneg (g h ω)]
      rw [empty, measure_empty]
      exact bot_le
  refine moment_exponents_of_rectangle (law P) g mg Tj F (pivotK P) bill hp0 hp1 q
    (fun h _ => by positivity) (fun h _ => ?_)
  have : (s * m h) ≤ s * b₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast hm h) hs
  calc q h = (2 * D : ℝ) * (s * m h) := rfl
    _ ≤ (2 * D : ℝ) * (s * b₀) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = (2 * D : ℝ) * s * b₀ := by ring
    _ ≤ p := hsG

/-- **Non-triviality: the dyadic family.** For every depth `K`, all dyadic
rows `[i 2^k, (i+1) 2^k)` (`k ≤ K`, `i < 2^K`), where every parent is the sum
of its two children up to offsets (`bareRow_union`), have joint moment at most
`C^{#rows}` with `C = (1 + cost ρ₀ p)^{1/8}` independent of `K`, whenever
`8 s b₀ ≤ p < 1`. -/
theorem dyadic_moment (P : DisorderLaw) (K : ℕ)
    (σ : Fin (K + 1) × Fin (2 ^ K) → ℤ → ℝ) (unit : ∀ h y, |σ h y| = 1)
    (off : Fin (K + 1) × Fin (2 ^ K) → Stream × Stream → ℝ) (moff : ∀ h, Measurable (off h))
    (b₀ : ℕ) (m : Fin (K + 1) × Fin (2 ^ K) → ℕ) (hm : ∀ h, m h ≤ b₀) {s p : ℝ} (hs : 0 ≤ s)
    (hp0 : 0 < p) (hp1 : p < 1) (hsG : 8 * s * b₀ ≤ p) (F : Set Disorder) :
    ∫⁻ ω in F, ∏ h, ENNReal.ofReal
        ((|bareRow (Ico (dyA K h) (dyB K h)) (σ h) (off h) ω|⁻¹) ^ (s * m h)) ∂law P ≤
      ((1 + cost (pivotK P) p) ^ ((2 * (4 : ℕ) : ℝ)⁻¹)) ^ ((K + 1) * 2 ^ K) := by
  have hab := dyA_lt_dyB K
  have main := law_endpoint_pivot_moment P (fun h => Ico (dyA K h) (dyB K h)) (dyA K) (dyB K)
    (fun _ => subset_rfl) (fun h => mem_Ico.mpr ⟨le_rfl, hab h⟩)
    (fun h => mem_Ico.mpr ⟨by have := hab h; omega, by omega⟩) σ (fun h => unit h _)
    (fun h => unit h _) off moff 1 4 (dyadic_binPly K) le_rfl (by norm_num) b₀ m hm hs hp0 hp1
    (by push_cast; linarith) F
  simpa using main

end ImbrieModel.EndpointPivot
