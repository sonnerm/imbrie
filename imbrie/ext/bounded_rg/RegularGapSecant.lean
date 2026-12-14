import imbrie.ext.bounded_mbl.ScaleResponse

/-! Sharp clear-site window for two fixed labels of the multiscale diagonal.
The scale allowance pays for the current diagonal. Installing a responsive
remainder adds its slope to that allowance. -/
open MBL MeasureTheory

noncomputable section
namespace BoundedMBL.Multiscale

variable {L : ℕ} {Δ q : ℝ} {H : Disorder → Hulls L} {E : Disorder → Config L → ℝ}

/-- Both endpoints must be clear. The correction to the signed bare gap
secant costs at most the full field budget for the two labels together. -/
theorem FieldControl.gap_deviation (h : FieldControl Δ H E q) (i : Fin L)
    (s t : Config L) (ω : Disorder) (x y : ℝ) :
    let u := fun z => Function.update ω i.val z
    (∀ I ∈ H (u x), ¬NearHull i I) → (∀ I ∈ H (u y), ¬NearHull i I) →
    |((E (u x) s-E (u x) t)-(E (u y) s-E (u y) t)) -
      (x-y)*((Anderson.zsign (s i)).re-(Anderson.zsign (t i)).re)| ≤ q*|x-y| := by
  intro u hx hy
  let err := fun v => (E (u x) v-E (u y) v)-(x-y)*(Anderson.zsign (v i)).re
  have bound (v : Config L) : |err v| ≤ q*(|x-y|/2) := by
    have b := bareEnergy_field_secant Δ 0 i v ω x y
    simp only [zero_add] at b
    dsimp [err]
    rw [← b]
    convert h.secant i v ω x y hx hy using 2
    dsimp [u]
    ring
  have eq : ((E (u x) s-E (u x) t)-(E (u y) s-E (u y) t)) -
      (x-y)*((Anderson.zsign (s i)).re-(Anderson.zsign (t i)).re) = err s-err t := by
    dsimp [err]; ring
  rw [eq]
  linarith only [abs_sub (err s) (err t), bound s, bound t]

theorem FieldControl.gap_lower_secant (h : FieldControl Δ H E q) (i : Fin L)
    {s t : Config L} (flip : s i ≠ t i) (ω : Disorder) (x y : ℝ) :
    let u := fun z => Function.update ω i.val z
    (∀ I ∈ H (u x), ¬NearHull i I) → (∀ I ∈ H (u y), ¬NearHull i I) →
    (2-q)*|x-y| ≤ |(E (u x) s-E (u x) t)-(E (u y) s-E (u y) t)| := by
  intro u hx hy
  have gap := h.gap_deviation i s t ω x y hx hy
  let d := (E (u x) s-E (u x) t)-(E (u y) s-E (u y) t)
  let z := (Anderson.zsign (s i)).re-(Anderson.zsign (t i)).re
  change |d-(x-y)*z| ≤ q*|x-y| at gap
  have hz : |z| = 2 := by
    dsimp [z]
    generalize s i = a at flip ⊢
    generalize t i = b at flip ⊢
    fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign] at *
  have rev := abs_sub_abs_le_abs_sub ((x-y)*z) d
  rw [abs_sub_comm ((x-y)*z) d, abs_mul, hz] at rev
  change _ ≤ |d|
  linarith only [rev,gap]

theorem FieldControl.sharp_window (h : FieldControl Δ H E q) (hq : q < 2)
    (i : Fin L) {s t : Config L} (flip : s i ≠ t i) (c ε : ℝ) (ω : Disorder) :
    WeakLink.unif {z | let u := Function.update ω i.val z
      (∀ I ∈ H u, ¬NearHull i I) ∧ |E u s-E u t-c| ≤ ε} ≤ ENNReal.ofReal (ε/(2-q)) := by
  apply unif_le_of_diameter
  intro x hx y hy
  let u := fun z => Function.update ω i.val z
  let g := fun z => E (u z) s-E (u z) t
  have lo := h.gap_lower_secant i flip ω x y hx.1 hy.1
  change _ ≤ |g x-g y| at lo
  have a : |g x-c| ≤ ε := hx.2
  have b : |g y-c| ≤ ε := hy.2
  rw [show g x-g y=(g x-c)-(g y-c) by ring] at lo
  have cap := lo.trans ((abs_sub ..).trans (add_le_add a b))
  rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hq)]
  linarith only [cap]

theorem FieldControl.sharp_law_window {L : ℕ} {Δ q : ℝ} {H : Disorder → Hulls L} {E}
    (h : FieldControl Δ H E q) (hq : q < 2) (i : Fin L) {s t : Config L} (flip : s i ≠ t i)
    (c ε : ℝ) {A : Set Disorder} (ma : MeasurableSet A)
    (fresh : ∀ ω z, Function.update ω i.val z ∈ A ↔ ω ∈ A) :
    law (A ∩ {ω | (∀ I ∈ H ω, ¬NearHull i I) ∧ |E ω s-E ω t-c| ≤ ε}) ≤
      law A * ENNReal.ofReal (ε/(2-q)) := by
  let F := {ω | (∀ I ∈ H ω, ¬NearHull i I) ∧ |E ω s-E ω t-c| ≤ ε}
  have mf : MeasurableSet (A ∩ F) := ma.inter ((h.clear_measurable i).inter
    (measurableSet_le (((h.measurable s).sub (h.measurable t)).sub measurable_const).abs measurable_const))
  let upd := fun p : Disorder × ℝ => Function.update p.1 i.val p.2
  have hm : (law.prod WeakLink.unif).map upd=law := Anderson.map_update_disorderLaw WeakLink.unif _
  calc
    _ = ∫⁻ ω, WeakLink.unif {x | upd (ω,x) ∈ A ∩ F} ∂law := by
      conv_lhs => rw [← hm]
      rw [Measure.map_apply measurable_update' mf,Measure.prod_apply (measurable_update' mf)]
      rfl
    _ ≤ ∫⁻ ω, A.indicator (fun _ => ENNReal.ofReal (ε/(2-q))) ω ∂law := by
      apply lintegral_mono
      intro ω
      by_cases ha : ω ∈ A
      · rw [Set.indicator_of_mem ha]
        exact (measure_mono fun _ hx => hx.2).trans (h.sharp_window hq i flip c ε ω)
      · rw [Set.indicator_of_notMem ha]
        have empty : {x | upd (ω,x) ∈ A ∩ F} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          (fun x hx => ha ((fresh ω x).mp hx.1))
        change WeakLink.unif {x | upd (ω,x) ∈ A ∩ F} ≤ 0
        rw [empty,measure_empty]
    _ = _ := by rw [lintegral_indicator_const ma,mul_comm]

end BoundedMBL.Multiscale

namespace BoundedMBL.ScaleClass
open Multiscale

/-- A fixed pair of labels of the actual scale diagonal. The event includes
clearance at the chosen site and permits an arbitrary window center. -/
theorem diagonal_gap_window {J Δ : ℝ} {p : Schedule} {L k : ℕ}
    (x : ScaleClass J Δ p L k) (i : Fin L) {s t : Config L} (flip : s i ≠ t i)
    (c ε : ℝ) :
    law {ω | (∀ I ∈ paidHulls (x.layers ω), ¬NearHull i I) ∧
      |((x.D ω).total s s).re-((x.D ω).total t t).re-c| ≤ ε} ≤
      ENNReal.ofReal (ε/(2-p.allowance k)) := by
  simpa using x.fields.sharp_law_window ((p.allowance_le k).trans_lt (by norm_num))
    i flip c ε MeasurableSet.univ (fun _ _ => Iff.rfl)

/-- After installing the diagonal of the remainder the cumulative field
budget controls both the lower secant and the sharp window above. -/
theorem Regular.installed_fields {J Δ q : ℝ} {p : Schedule} {L k : ℕ}
    {x : ScaleClass J Δ p L k} (reg : x.Regular q) :
    FieldControl Δ (fun ω => paidHulls (x.layers ω))
      (fun ω s => ((x.D ω).total s s).re+((x.R ω).total s s).re) (p.allowance k+q) :=
  x.fields.trans (reg.remainder.install_diagonal (p.floor_pos.le.trans (p.floor_le k))
    _ x.fields.measurable x.fields.clear_measurable) (fun _ => le_rfl) le_rfl

end BoundedMBL.ScaleClass
