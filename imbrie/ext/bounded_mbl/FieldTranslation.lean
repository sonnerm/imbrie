import imbrie.ext.bounded_mbl.HopResampling
import Mathlib.MeasureTheory.Measure.Real

/-! # Anti-concentration from a common translation of finitely many fields -/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

/-- Add the same field to every coordinate in a finite set. -/
def shiftFields (S : Finset ℕ) (h : ℝ) (ω : Disorder) (j : ℕ) :=
  if j ∈ S then ω j+h else ω j

theorem measurable_shiftFields (S : Finset ℕ) (h : ℝ) : Measurable (shiftFields S h) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j ∈ S <;> simp [shiftFields,hj] <;> fun_prop

private theorem unif_translate_le (F : Set ℝ) (hm : MeasurableSet F) {h : ℝ} (hh : 0 ≤ h) :
    WeakLink.unif ((· + h) ⁻¹' F) ≤ WeakLink.unif F + ENNReal.ofReal (h/2) := by
  let I := Set.Icc (-1:ℝ) 1
  let T (x : ℝ) := x+h
  have sub : (T ⁻¹' F) ∩ I ⊆ T ⁻¹' ((F ∩ I) ∪ Set.Ioc 1 (1+h)) := by
    rintro x ⟨hx,hI⟩
    change x+h ∈ (F ∩ I) ∪ Set.Ioc 1 (1+h)
    by_cases le : x+h ≤ 1
    · exact Or.inl ⟨hx,le_trans hI.1 (by linarith),le⟩
    · exact Or.inr ⟨lt_of_not_ge le,add_le_add_left hI.2 _⟩
  have upper := (measure_mono (μ := volume) sub).trans_eq (measure_preimage_add_right volume h _)
  have len : volume (Set.Ioc 1 (1+h))=ENNReal.ofReal h := by rw [Real.volume_Ioc]; congr 1; ring
  have mp : Measurable (fun x : ℝ => x+h) := by fun_prop
  rw [WeakLink.unif,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (mp hm),
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hm]
  refine (mul_le_mul_right (upper.trans (measure_union_le ..)) _).trans_eq ?_
  rw [len,mul_add,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat,div_eq_mul_inv]
  rw [mul_comm (2:ℝ≥0∞)⁻¹ (ENNReal.ofReal h)]

/-- Integrate the section of a measurable event along one independent field. -/
theorem law_resample_set (E : Set Disorder) (hm : MeasurableSet E) (j : ℕ) :
    law E = ∫⁻ ω,WeakLink.unif {x | Function.update ω j x ∈ E} ∂law := by
  let upd := fun z : Disorder × ℝ => Function.update z.1 j z.2
  have lawEq : (law.prod WeakLink.unif).map upd=law := Anderson.map_update_disorderLaw WeakLink.unif _
  conv_lhs => rw [← lawEq]
  rw [Measure.map_apply measurable_update' hm,Measure.prod_apply (measurable_update' hm)]
  rfl

private theorem law_single_translate_le (E : Set Disorder) (hm : MeasurableSet E)
    (j : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    law (shiftFields {j} h ⁻¹' E) ≤ law E+ENNReal.ofReal (h/2) := by
  rw [law_resample_set _ ((measurable_shiftFields _ _) hm) j,law_resample_set E hm j]
  have fixed (ω : Disorder) (x : ℝ) :
      shiftFields {j} h (Function.update ω j x)=Function.update ω j (x+h) := by
    funext k
    by_cases eq : k=j <;> simp [shiftFields,eq,Function.update_of_ne]
  have m : Measurable (fun ω => WeakLink.unif {x | Function.update ω j x ∈ E}) :=
    measurable_measure_prodMk_left (measurable_update' hm)
  calc
    _ ≤ ∫⁻ ω, (WeakLink.unif {x | Function.update ω j x ∈ E}+ENNReal.ofReal (h/2)) ∂law := by
      apply lintegral_mono
      intro ω
      simp only [Set.mem_preimage,fixed]
      exact unif_translate_le _ ((show Measurable (Function.update ω j) from measurable_update _) hm) hh
    _ = _ := by rw [lintegral_add_left m]; simp

/-- Translating |S| uniform coordinates by h costs at most |S| h/2 in
the probability of a measurable event, without any monotonicity hypothesis. -/
theorem law_shiftFields_le (S : Finset ℕ) {h : ℝ} (hh : 0 ≤ h)
    (E : Set Disorder) (hm : MeasurableSet E) :
    law (shiftFields S h ⁻¹' E) ≤ law E + S.card*ENNReal.ofReal (h/2) := by
  induction S using Finset.induction_on generalizing E with
  | empty =>
    simp [show shiftFields ∅ h=id by funext ω j; simp [shiftFields]]
  | @insert j S hj ih =>
    have comp : shiftFields (insert j S) h=shiftFields S h ∘ shiftFields {j} h := by
      funext ω k
      by_cases eq : k=j
      · subst k; simp [shiftFields,hj]
      · simp [shiftFields,eq]
    rw [comp,Set.preimage_comp,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (law_single_translate_le _ ((measurable_shiftFields _ _) hm) j hh).trans
      ((add_le_add_left (ih E hm) _).trans_eq (by ac_rfl))

/-- A common positive drift of at least k per unit field shift bounds
the density of a window by |S|/(2k). -/
theorem law_window_of_block_drift (S : Finset ℕ) (f : Disorder → ℝ) (mf : Measurable f)
    {k : ℝ} (hk : 0 < k) (drift : ∀ ω h,0 ≤ h → f ω+k*h ≤ f (shiftFields S h ω))
    (c ε : ℝ) (he : 0 ≤ ε) :
    law {ω | |f ω-c| ≤ ε} ≤ ENNReal.ofReal (S.card*ε/k) := by
  let W := {ω | |f ω-c| ≤ ε}
  let A := {ω | c+ε < f ω}
  have ma : MeasurableSet A := measurableSet_lt measurable_const mf
  have dis : Disjoint W A := Set.disjoint_left.mpr fun ω hw ha => by
    have upper := (abs_le.mp (show |f ω-c| ≤ ε from hw)).2
    change c+ε < f ω at ha
    linarith
  have bound (h : ℝ) (hh : 2*ε/k < h) : law.real W ≤ S.card*(h/2) := by
    have hp : 0 ≤ h := (div_nonneg (by positivity) hk.le).trans hh.le
    have covered : W ∪ A ⊆ shiftFields S h ⁻¹' A := by
      intro ω hω
      change c+ε < f (shiftFields S h ω)
      have d := drift ω h hp
      rcases hω with hw|ha
      · have lower := (abs_le.mp (show |f ω-c| ≤ ε from hw)).1
        linarith [(div_lt_iff₀ hk).mp hh]
      · change c+ε < f ω at ha
        linarith [mul_nonneg hk.le hp]
    have est := (measure_mono (μ := law) covered).trans (law_shiftFields_le S hp A ma)
    rw [measure_union dis ma] at est
    have fin : law A+S.card*ENNReal.ofReal (h/2) ≠ ⊤ := by finiteness
    have real := ENNReal.toReal_mono fin est
    simp only [ENNReal.toReal_add (measure_ne_top law W) (measure_ne_top law A),ENNReal.toReal_add (measure_ne_top law A)
      (show (S.card:ℝ≥0∞)*ENNReal.ofReal (h/2) ≠ ⊤ by finiteness),ENNReal.toReal_mul,
      ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity : 0 ≤ h/2)] at real
    change (law W).toReal ≤ _
    linarith
  have lim : law.real W ≤ S.card*((2*ε/k)/2) := by
    apply le_of_tendsto_of_tendsto (g := fun h : ℝ => (S.card:ℝ)*(h/2))
      (f := fun _ : ℝ => law.real W) (b := nhdsWithin (2*ε/k) (Set.Ioi (2*ε/k)))
    · exact tendsto_const_nhds
    · apply ContinuousWithinAt.tendsto
      fun_prop
    · filter_upwards [self_mem_nhdsWithin] with h hh using bound h hh
  rw [← ofReal_measureReal (μ := law) (s := W)]
  exact ENNReal.ofReal_le_ofReal (lim.trans_eq (by ring))

theorem law_window_of_block_secant (S : Finset ℕ) (f : Disorder → ℝ) (mf : Measurable f)
    {k : ℝ} (hk : k ≠ 0) (sec : ∀ ω h,f (shiftFields S h ω)=f ω+k*h)
    (c ε : ℝ) (he : 0 ≤ ε) :
    law {ω | |f ω-c| ≤ ε} ≤ ENNReal.ofReal (S.card*ε/|k|) := by
  rcases lt_or_gt_of_ne hk with neg|pos
  · have h := law_window_of_block_drift S (fun ω => -f ω) mf.neg (k := -k) (neg_pos.mpr neg)
      (fun ω h _ => by rw [sec]; linarith) (-c) ε he
    simpa only [neg_sub_neg,abs_sub_comm c,abs_of_neg neg] using h
  · rw [abs_of_pos pos]
    exact law_window_of_block_drift S f mf pos (fun ω h _ => (sec ω h).ge) c ε he

end BoundedMBL
