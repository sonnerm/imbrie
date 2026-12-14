import imbrie.GraphMassCap
import imbrie.ScaleWindow

/-! # A uniform slope for recursively installed gaps on one field fiber -/

noncomputable section
namespace ImbrieModel.GraphFloorResponse

/-- A finite expression on a fixed branch. Each generator divides a whole
numerator by a gap from the specified family. The mass records the actual
additions, coefficient scalings and attachments in the expression. -/
inductive ResponseExpr (ε : ℝ) (earlier : (ℝ → ℝ) → Prop) :
    ℕ → ℝ → (ℝ → ℝ) → Prop where
  | seed {a : ℝ} (bound : |a| ≤ ε^19) : ResponseExpr ε earlier 1 1 (fun _ => a)
  | add {n u v f g} : ResponseExpr ε earlier n u f → ResponseExpr ε earlier n v g →
      ResponseExpr ε earlier n (u+v) (fun x => f x + g x)
  | scale {n w f} (c : ℝ) : ResponseExpr ε earlier n w f →
      ResponseExpr ε earlier n (|c| * w) (fun x => c*f x)
  | attach {b d v w f g D} (ratio : d ≤ 2*b) (old : earlier D) :
      ResponseExpr ε earlier b v f → ResponseExpr ε earlier d w g →
      ResponseExpr ε earlier (b+d) (v*(3+8*w)) (fun x => f x * generator ε d g D x)

/-- Widening the common extension cap is expressible by two scalar rescalings.
The resulting attachment still has mass linear in the numerator mass. -/
theorem ResponseExpr.attachMassCap {ε w v : ℝ} {b d : ℕ} {earlier f g D}
    (ratio : d ≤ 2*b) (old : earlier D) (hw : 0 ≤ w)
    (base : ResponseExpr ε earlier b v f) (num : ResponseExpr ε earlier d w g) :
    ResponseExpr ε earlier (b+d) (v*(3+11*w))
      (fun x => f x * massCapRatio w (ε^d) (ε^(19*d)) g D x) := by
  have hc : 0 < 1+w := by linarith
  have expr := (base.attach ratio old (num.scale (1+w)⁻¹)).scale (1+w)
  have mass : |1+w| * (v*(3+8*(|(1+w)⁻¹| * w))) = v*(3+11*w) := by
    rw [abs_of_pos hc, abs_of_pos (inv_pos.mpr hc)]
    field_simp; ring
  rw [mass] at expr
  convert expr using 1
  funext x
  rw [massCapRatio_rescale]
  ring

theorem ResponseExpr.response {ε L : ℝ} {earlier n w f}
    (expr : ResponseExpr ε earlier n w f) (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L)
    (gaps : ∀ D, earlier D → ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ L) :
    Response ε L n w f := by
  induction expr with
  | seed bound => exact Response.seed he.le hL bound
  | add _ _ hf hg => exact hf.add hg
  | scale c _ hf => exact hf.scale c
  | attach ratio old _ _ hf hg =>
    exact hf.attach he small hL ratio hg _ (gaps _ old).1 (gaps _ old).2

/-- Each installed term contributing to a label difference is assigned to
one flipped spin, indexed by its signed displacement from the resampled
field. Both endpoint values use the same index and mass bound. The degree
cutoff and the term lists describe the entire installation prefix. -/
structure GapExpansion (ι : Type*) where
  bare : ℝ → ℝ
  sites : Finset ℤ
  cutoff : ℕ
  terms : ℤ → ℕ → Finset ι
  weight : ℤ → ℕ → ι → ℝ
  energy : Bool → ℤ → ℕ → ι → ℝ → ℝ

namespace GapExpansion

variable {ι : Type*} (E : GapExpansion ι)

def shift (s : Bool) (x : ℝ) : ℝ :=
  ∑ y ∈ E.sites, ∑ k ∈ Finset.range E.cutoff,
    ∑ a ∈ E.terms y (k+1), E.energy s y (k+1) a x

def gap (x : ℝ) : ℝ := E.bare x + (E.shift true x - E.shift false x)

/-- The mass of the spatial kernel on any finite set of distinct chain sites. -/
private theorem kernel_sum (sites : Finset ℤ) :
    ∑ y ∈ sites, (1/2 : ℝ)^y.natAbs ≤ 3 := by
  let f (y : ℤ) := (1/2 : ℝ)^y.natAbs
  have h : HasSum (fun n : ℕ => (1/2 : ℝ)^n) 2 := by
    convert hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have hp : HasSum (fun n : ℕ => f n) 2 := by simpa [f] using h
  have hn : HasSum (fun n : ℕ => f (- (n : ℤ))) 2 := by simpa [f] using h
  have hz : HasSum f 3 := by convert hp.of_nat_of_neg hn using 1; norm_num [f]
  exact (hz.summable.sum_le_tsum sites (fun _ _ => by dsimp [f]; positivity)).trans_eq hz.tsum_eq

private theorem shift_response {ε L C : ℝ} {B : ℕ} (s : Bool)
    (he : 0 ≤ ε) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (mass : ∀ y ∈ E.sites, ∀ n, ∑ a ∈ E.terms y n, E.weight y n a ≤ C^n)
    (response : ∀ y ∈ E.sites, ∀ n a, a ∈ E.terms y n →
      Response ε L n (E.weight y n a) (E.energy s y n a))
    (locality : ∀ y ∈ E.sites, ∀ n a, a ∈ E.terms y n → B*n < y.natAbs →
      ∀ x, deriv (E.energy s y n a) x = 0)
    (small : C * 2^B * ε^17 < 1) :
    ContDiff ℝ 1 (E.shift s) ∧ ∀ x,
      |deriv (E.shift s) x| ≤ 3 * (L * (C*2^B*ε^17) / (1-C*2^B*ε^17)) := by
  refine ⟨ContDiff.sum fun y hy => ContDiff.sum fun k _ => ContDiff.sum fun a ha =>
    (response y hy _ a ha).smooth, ?_⟩
  intro x
  let r := C * 2^B * ε^17
  let δ := L*r/(1-r)
  have hδ : 0 ≤ δ := by
    have hr : 0 ≤ r := by dsimp [r]; positivity
    exact div_nonneg (mul_nonneg hL hr) (sub_nonneg.mpr small.le)
  let d (y : ℤ) (n : ℕ) (a : ι) := deriv (E.energy s y n a) x
  have hd : HasDerivAt (E.shift s)
      (∑ y ∈ E.sites, ∑ k ∈ Finset.range E.cutoff, ∑ a ∈ E.terms y (k+1), d y (k+1) a) x :=
    HasDerivAt.fun_sum fun y hy => HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun a ha =>
      ((response y hy _ a ha).smooth.differentiable (by norm_num) x).hasDerivAt
  have anchor (y : ℤ) (hy : y ∈ E.sites) :
      |∑ k ∈ Finset.range E.cutoff, ∑ a ∈ E.terms y (k+1), d y (k+1) a| ≤
        (1/2 : ℝ)^y.natAbs * δ := by
    have h := spatial_response_of_anchored_mass (E.terms y) (fun n a => |d y n a|)
      (E.weight y) E.cutoff B y.natAbs he hL hC (mass y hy)
      (fun n a ha => (response y hy n a ha).mass_nonneg)
      (fun n a ha => (response y hy n a ha).field x)
      (fun n a ha far => by simp [d, locality y hy n a ha far x]) small
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range E.cutoff, ∑ a ∈ E.terms y (k+1), |d y (k+1) a| :=
        Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ δ / 2^y.natAbs := (le_div_iff₀ (by positivity)).2 (by rwa [mul_comm])
      _ = _ := by rw [one_div, inv_pow]; ring
  rw [hd.deriv]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ E.sites, (1/2 : ℝ)^y.natAbs * δ := Finset.sum_le_sum anchor
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (kernel_sum _) hδ

end GapExpansion

/-- Uniform induction on the snapshot. The hypotheses concern the graph
expansion, its absolute anchored mass and its field footprint. Every gap
in an expression must come from a strictly earlier snapshot. With
r = C 2^B ε^17 ≤ 1/19 the slope bound 3 pays for its own next use.
The second estimate controls drift from the bare slope at a flipped pivot. -/
theorem recursive_gap_slope {ε C : ℝ} {B : ℕ} (he : 0 < ε) (small : ε ≤ 1)
    (hC : 0 ≤ C) (room : C * 2^B * ε^17 ≤ 1/19)
    {ι P : Type*} (E : ℕ → P → GapExpansion ι)
    (bare : ∀ k p, ContDiff ℝ 1 (E k p).bare ∧ ∀ x, |deriv (E k p).bare x| ≤ 2)
    (mass : ∀ k p y, y ∈ (E k p).sites → ∀ n,
      ∑ a ∈ (E k p).terms y n, (E k p).weight y n a ≤ C^n)
    (expr : ∀ k p s y, y ∈ (E k p).sites → ∀ n a, a ∈ (E k p).terms y n →
      ResponseExpr ε (fun D => ∃ j < k, ∃ q, D = (E j q).gap)
        n ((E k p).weight y n a) ((E k p).energy s y n a))
    (locality : ∀ k p s y, y ∈ (E k p).sites → ∀ n a, a ∈ (E k p).terms y n →
      B*n < y.natAbs → ∀ x, deriv ((E k p).energy s y n a) x = 0) :
    ∀ k p, ContDiff ℝ 1 (E k p).gap ∧
      (∀ x, |deriv (E k p).gap x| ≤ 3) ∧
      ∀ x, |deriv (E k p).gap x - deriv (E k p).bare x| ≤
        18 * (C*2^B*ε^17) / (1-C*2^B*ε^17) := by
  let r := C*2^B*ε^17
  have hr : r < 1 := lt_of_le_of_lt room (by norm_num)
  have close : 18*r/(1-r) ≤ 1 := (div_le_iff₀ (sub_pos.mpr hr)).2 (by change r ≤ 1/19 at room; linarith)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p
    let F := E k p
    have hs (s : Bool) := F.shift_response s he.le (L := 3) (by norm_num) hC (mass k p)
      (fun y hy n a ha => (expr k p s y hy n a ha).response he small (by norm_num) (by
        rintro _ ⟨j, hj, q, rfl⟩
        exact ⟨(ih j hj q).1, (ih j hj q).2.1⟩)) (locality k p s) hr
    have drift (x : ℝ) : |deriv F.gap x - deriv F.bare x| ≤ 18*r/(1-r) := by
      have hd := (((bare k p).1.differentiable (by norm_num) x).hasDerivAt).add
        ((((hs true).1.differentiable (by norm_num) x).hasDerivAt).sub
          (((hs false).1.differentiable (by norm_num) x).hasDerivAt))
      change |deriv ((E k p).bare + (F.shift true - F.shift false)) x - deriv (E k p).bare x| ≤ _
      rw [hd.deriv, add_sub_cancel_left]
      calc
        _ ≤ _ := abs_sub _ _
        _ ≤ _ := (add_le_add ((hs true).2 x) ((hs false).2 x)).trans_eq (by dsimp [r]; ring)
    refine ⟨(bare k p).1.add ((hs true).1.sub (hs false).1), ?_, drift⟩
    intro x
    calc
      _ = |(deriv F.gap x - deriv F.bare x) + deriv F.bare x| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ 3 := by linarith [(drift x).trans close, (bare k p).2 x]

/-- At a flipped pivot a unit drift from the bare slope of magnitude two
gives a unit lower secant for the smooth extension on the entire fiber. -/
theorem GapExpansion.lower_secant {ι : Type*} (E : GapExpansion ι)
    (smooth : ContDiff ℝ 1 E.gap) (pivot : ∀ x, |deriv E.bare x| = 2)
    (drift : ∀ x, |deriv E.gap x - deriv E.bare x| ≤ 1) (x y : ℝ) :
    |x-y| ≤ |E.gap x - E.gap y| := by
  wlog ordered : y ≤ x generalizing x y
  · simpa only [abs_sub_comm y x, abs_sub_comm (E.gap y) (E.gap x)] using
      this y x (le_of_not_ge ordered)
  rcases ordered.eq_or_lt with rfl | lt
  · simp
  obtain ⟨c, _, slope⟩ := exists_deriv_eq_slope E.gap lt smooth.continuous.continuousOn
    (smooth.differentiable (by norm_num)).differentiableOn
  have tri := abs_sub (deriv E.gap c) (deriv E.gap c - deriv E.bare c)
  rw [sub_sub_cancel, pivot] at tri
  have lower : 1 ≤ |deriv E.gap c| := by linarith [drift c]
  rw [slope, abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr lt.ne'))] at lower
  simpa using lower

open MeasureTheory
open scoped ENNReal

/-- Marginal price of a shifted floor on a fixed passing branch. For each
frozen exterior one global expansion must cover all field values in the
event. Its drift hypothesis follows from `recursive_gap_slope` at r ≤ 1/19. -/
theorem law_shifted_floor_of_gap_expansion {ι : Type*} (P : DisorderLaw) (j : ℤ)
    (A : Set Disorder) (meas : MeasurableSet A) (center radius : ℝ)
    (fiber : ∀ ω : Disorder, ∃ E : GapExpansion ι, ContDiff ℝ 1 E.gap ∧
      (∀ x, |deriv E.bare x| = 2) ∧ (∀ x, |deriv E.gap x - deriv E.bare x| ≤ 1) ∧
      ∀ x, Multiscale.vary ω j x ∈ A → |E.gap x - center| ≤ radius) :
    law P A ≤ (2 * (P.densityBound : ℝ≥0∞)) * ENNReal.ofReal radius := by
  apply law_le_of_field_fibers P j A meas
  intro ω
  obtain ⟨E, smooth, pivot, drift, window⟩ := fiber ω
  let F := {x | Multiscale.vary ω j x ∈ A}
  change P.marginal (j, 0) F ≤ _
  refine ((marginal_le_uniform P (j,0)) F).trans ?_
  rw [Measure.smul_apply, smul_eq_mul]
  apply mul_le_mul_right
  apply BoundedMBL.unif_le_of_diameter
  intro x hx y hy
  obtain ⟨ax, bx⟩ := abs_le.mp (window x hx)
  obtain ⟨ay, by'⟩ := abs_le.mp (window y hy)
  exact (E.lower_secant smooth pivot drift x y).trans
    (abs_le.mpr ⟨by linarith only [ax, by'], by linarith only [bx, ay]⟩)

/-- For an identical pair of spin labels, an earlier floor persists when
the subsequent value drift has a geometric tail from the earlier band.
The bound is uniform in the later snapshot. -/
theorem inherited_gap_floor {ε b D E : ℝ} {N p : ℕ} (he : 0 < ε) (small : ε ≤ 1)
    (hb : 0 ≤ b) (rate : b ≤ ε^2/32) (band : 1 ≤ N) (tested : p ≤ 2*N)
    (floor : ε^p ≤ |D|) (drift : |E-D| ≤ 4*N*b^N/(1-b)) :
    ε^p/2 ≤ |E| := by
  have eb : b ≤ 1/32 := rate.trans (by gcongr; exact pow_le_one₀ he.le small)
  have cost : (N:ℝ)*b^N ≤ ε^p/16 := by
    have count : (N:ℝ) ≤ (2:ℝ)^N := by exact_mod_cast N.lt_two_pow_self.le
    calc
      _ ≤ (2:ℝ)^N*b^N := by gcongr
      _ = (2*b)^N := (mul_pow ..).symm
      _ ≤ ((1/16:ℝ)*ε^2)^N := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (1/16:ℝ)^N * ε^(2*N) := by rw [mul_pow, pow_mul]
      _ ≤ (1/16:ℝ)^1 * ε^p := mul_le_mul
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) band)
        (pow_le_pow_of_le_one he.le small tested) (by positivity) (by positivity)
      _ = _ := by ring
  have tight : |E-D| ≤ ε^p/2 := drift.trans ((div_le_iff₀ (by linarith)).mpr (by
    linarith only [cost, pow_nonneg he.le p, mul_le_mul_of_nonneg_left eb (pow_nonneg he.le p)]))
  have diff := abs_sub E (E-D)
  rw [sub_sub_cancel] at diff
  linarith

end ImbrieModel.GraphFloorResponse
