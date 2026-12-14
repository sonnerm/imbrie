import imbrie.ext.bounded_mbl.FieldTranslation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # One-field gap windows with a slope at each hit and local curvature -/

open Set MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

/-- On a frozen-field bin, only one large derivative is needed per hit.
The hit set may be disconnected, and need not be measurable. -/
theorem gap_window_bin (f : ℝ → ℝ) (hits : Set ℝ) {l u c w s K : ℝ}
    (hs : 0<s) (hk : 0≤K) (room : K*(u-l) ≤ s/2)
    (inside : hits ⊆ Icc l u) (window : ∀ x∈hits, |f x-c|≤w)
    (slope : ∀ x∈hits, s≤|deriv f x|)
    (smooth : ∀ x∈hits, ∀ t∈Icc l u, DifferentiableAt ℝ f t ∧
      DifferentiableAt ℝ (deriv f) t ∧ |deriv (deriv f) t|≤K) :
    volume hits ≤ ENNReal.ofReal (4*w/s) := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
  intro x hx y hy
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  wlog le : x≤y generalizing x y
  · rw [abs_sub_comm]; exact this y hy x hx (le_of_not_ge le)
  have wx := abs_le.mp (window x hx)
  have wy := abs_le.mp (window y hy)
  have hxl := inside hx
  have hyu := inside hy
  rcases le.eq_or_lt with rfl|lt
  · simp only [sub_self,abs_zero]
    exact div_nonneg (by linarith only [wx.1,wx.2]) hs.le
  have reg := smooth x hx
  have sub : Icc x y ⊆ Icc l u := Icc_subset_Icc hxl.1 hyu.2
  have diff : ∀ t∈Icc x y, DifferentiableAt ℝ f t := fun t ht => (reg t (sub ht)).1
  obtain ⟨t,ht,eq⟩ := exists_deriv_eq_slope f lt
    (fun z hz => (diff z hz).continuousAt.continuousWithinAt)
    (fun z hz => (diff z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
  have hti := sub (Ioo_subset_Icc_self ht)
  have osc := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := deriv f) (fun z hz => (reg z hz).2.1)
    (fun z hz => by simpa only [Real.norm_eq_abs] using (reg z hz).2.2)
    (convex_Icc l u) hti hxl
  simp only [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht.1.le)] at osc
  have near : |deriv f x-deriv f t|≤ s/2 := osc.trans
    ((mul_le_mul_of_nonneg_left (by linarith only [hti.2,hxl.1] : -(x-t)≤u-l) hk).trans room)
  have tri := norm_le_norm_sub_add (deriv f x) (deriv f t)
  simp only [Real.norm_eq_abs] at tri
  have low : s/2≤|deriv f t| := by linarith only [slope x hx,tri,near]
  rw [eq,abs_div,abs_of_pos (sub_pos.mpr lt),le_div_iff₀ (sub_pos.mpr lt)] at low
  have num : |f y-f x|≤2*w := abs_le.mpr ⟨by linarith only [wy.1,wx.2],by linarith only [wy.2,wx.1]⟩
  rw [abs_of_nonpos (sub_nonpos.mpr lt.le),le_div_iff₀ hs]
  linarith only [low,num]

/-- Local approximants on a finite family of bins. An index includes its
local spectral labels. A witness may be chosen after seeing the sampled
field. The comparison error adds to the requested half-width. -/
theorem gap_window_fiber {ι : Type*} (T : Finset ι) (event : Set ℝ)
    (hits : ι → Set ℝ) (f : ι → ℝ → ℝ) (l u K : ι → ℝ) {c ε η s : ℝ}
    (hs : 0<s) (cover : event ⊆ ⋃ k∈T, hits k)
    (bins : ∀ k∈T, 0≤K k ∧ K k*(u k-l k)≤ s/2 ∧ hits k ⊆ Icc (l k) (u k))
    (locality : ∀ k∈T, ∀ x∈hits k, ∃ g : ℝ, |g-c|≤ε ∧ |f k x-g|≤η)
    (slope : ∀ k∈T, ∀ x∈hits k, s≤|deriv (f k) x|)
    (curvature : ∀ k∈T, ∀ x∈hits k, ∀ t∈Icc (l k) (u k), DifferentiableAt ℝ (f k) t ∧
      DifferentiableAt ℝ (deriv (f k)) t ∧ |deriv (deriv (f k)) t|≤K k) :
    volume event ≤ T.card * ENNReal.ofReal (4*(ε+η)/s) := by
  refine (measure_mono cover).trans ((measure_biUnion_finset_le ..).trans ?_)
  calc
    _ ≤ ∑ _k∈T, ENNReal.ofReal (4*(ε+η)/s) := Finset.sum_le_sum fun k hk => by
      obtain ⟨kp,room,sub⟩ := bins k hk
      apply gap_window_bin (f k) (hits k) (c := c) hs kp room sub _ (slope k hk) (curvature k hk)
      intro x hx
      obtain ⟨g,hg,cmp⟩ := locality k hk x hx
      obtain ⟨a,b⟩ := abs_le.mp hg
      obtain ⟨d,e⟩ := abs_le.mp cmp
      exact abs_le.mpr ⟨by linarith only [a,d],by linarith only [b,e]⟩
    _ = _ := by simp [nsmul_eq_mul]

/-- Transfer a clipped fiber estimate to the disorder law. Only the full
event must be measurable. Its fiber cover can change with the other fields. -/
theorem law_of_gap_window_fibers (event : Set Disorder) (me : MeasurableSet event)
    (j : ℕ) (a : ℝ≥0∞)
    (fibers : ∀ ω, volume ({x : ℝ | Function.update ω j x ∈ event} ∩ Icc (-1) 1)≤a) :
    law event≤(2:ℝ≥0∞)⁻¹*a := by
  rw [law_resample_set event me j]
  calc
    _ ≤ ∫⁻ _ : Disorder, (2:ℝ≥0∞)⁻¹*a ∂law := by
      apply lintegral_mono
      intro ω
      have hm : MeasurableSet {x : ℝ | Function.update ω j x ∈ event} := (measurable_update _) me
      change WeakLink.unif {x : ℝ | Function.update ω j x ∈ event} ≤ _
      rw [WeakLink.unif,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hm]
      exact mul_le_mul_right (fibers ω) _
    _ = _ := by simp

end BoundedMBL

