import imbrie.ext.bounded_mbl.ChargeReturn
import Mathlib.MeasureTheory.Integral.Layercake

/-! # Spectral averaging with weights invariant under a common field shift -/

open MBL MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

private theorem integrable_between {f : Disorder → ℝ} (mf : Measurable f) {b : ℝ}
    (pos : ∀ ω,0 ≤ f ω) (bound : ∀ ω,f ω ≤ b) : Integrable f law :=
  (integrable_const b).mono' mf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs,abs_of_nonneg (pos ω)] using bound ω)

/-- Translation estimate for a bounded observable. Its cost is proportional
to the range of the observable. -/
theorem integral_shiftFields_le (S : Finset ℕ) {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (f : Disorder → ℝ) (mf : Measurable f) (pos : ∀ ω,0 ≤ f ω) (bd : ∀ ω,f ω ≤ b) :
    (∫ ω,f (shiftFields S h ω) ∂law) ≤ (∫ ω,f ω ∂law)+b*(S.card*(h/2)) := by
  let sh := shiftFields S h
  have m := mf.comp (measurable_shiftFields S h)
  have layer (g : Disorder → ℝ) (mg : Measurable g) (p : ∀ ω,0 ≤ g ω) (q : ∀ ω,g ω ≤ b) :=
    (integrable_between mg p q).integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall p) (Filter.Eventually.of_forall q)
  change (∫ ω,(f ∘ sh) ω ∂law) ≤ _
  rw [layer (f ∘ sh) m (fun ω => pos _) (fun ω => bd _),layer f mf pos bd]
  let F (g : Disorder → ℝ) (t : ℝ) := law.real {ω | t ≤ g ω}
  have fint (g : Disorder → ℝ) : IntegrableOn (F g) (Set.Ioc 0 b) := by
    have ant : Antitone (F g) := fun u v h => measureReal_mono (fun _ hv => h.trans hv)
    apply (integrable_const (1:ℝ)).mono' ant.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
  have est (t : ℝ) : F (f ∘ sh) t ≤ F f t + S.card*(h/2) := by
    have ineq := law_shiftFields_le S hh {ω | t ≤ f ω} (measurableSet_le measurable_const mf)
    change (law {ω | t ≤ f (shiftFields S h ω)}).toReal ≤ (law {ω | t ≤ f ω}).toReal+_ 
    have finite : law {ω | t ≤ f ω}+S.card*ENNReal.ofReal (h/2) ≠ ⊤ := by finiteness
    rw [show shiftFields S h ⁻¹' {ω | t ≤ f ω}={ω | t ≤ f (shiftFields S h ω)} from rfl] at ineq
    simpa only [ENNReal.toReal_add (measure_ne_top law _) (show (S.card:ℝ≥0∞)*ENNReal.ofReal (h/2) ≠ ⊤ by finiteness),
      ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity : 0 ≤ h/2)]
      using ENNReal.toReal_mono finite ineq
  change (∫ t in Set.Ioc 0 b,F (f ∘ sh) t) ≤ (∫ t in Set.Ioc 0 b,F f t)+_
  calc
    _ ≤ ∫ t in Set.Ioc 0 b,F f t+S.card*(h/2) :=
      integral_mono (fint _) ((fint f).add (integrable_const _)) est
    _ = _ := by rw [integral_add (fint f) (integrable_const _),setIntegral_const,Real.volume_real_Ioc_of_le hb]; simp

/-- The expected mass in a half-open window depends only on the total
weight. The weights may be functions of all centered disorder variables. -/
theorem integral_weighted_window {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (e w : ι → Disorder → ℝ) (me : ∀ j,Measurable (e j)) (mw : ∀ j,Measurable (w j))
    (move : ∀ j ω h,e j (shiftFields S h ω)=e j ω+h)
    (fixed : ∀ j ω h,w j (shiftFields S h ω)=w j ω)
    (pos : ∀ j ω,0 ≤ w j ω) {b : ℝ} (bd : ∀ ω,∑ j,w j ω ≤ b)
    (l r : ℝ) (lr : l ≤ r) :
    (∫ ω,∑ j,if l < e j ω ∧ e j ω ≤ r then w j ω else 0 ∂law) ≤ b*(S.card*((r-l)/2)) := by
  classical
  let F (t : ℝ) (ω : Disorder) := ∑ j,if t < e j ω then w j ω else 0
  have fm t : Measurable (F t) := Finset.measurable_sum _ fun j _ =>
    (mw j).ite (measurableSet_lt measurable_const (me j)) measurable_const
  have fp t ω : 0 ≤ F t ω := Finset.sum_nonneg fun j _ => by split <;> simp [pos]
  have fb t ω : F t ω ≤ b := by
    apply le_trans _ (bd ω)
    apply Finset.sum_le_sum
    intro j _
    split <;> simp [pos]
  have iden (ω : Disorder) : (∑ j,if l < e j ω ∧ e j ω ≤ r then w j ω else 0)=
      F r (shiftFields S (r-l) ω)-F r ω := by
    dsimp only [F]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [move,fixed]
    by_cases a : l < e j ω <;> by_cases c : r < e j ω <;>
      simp [a,c,show (r < e j ω+(r-l)) ↔ l < e j ω by constructor <;> (intro; linarith)]
    all_goals linarith
  simp_rw [iden]
  change (∫ ω,(F r ∘ shiftFields S (r-l)) ω-F r ω ∂law) ≤ _
  rw [integral_sub (integrable_between ((fm r).comp (measurable_shiftFields ..)) (fun ω => fp r _) (fun ω => fb r _))
    (integrable_between (fm r) (fp r) (fb r))]
  simp only [Function.comp_apply]
  linarith only [integral_shiftFields_le S (sub_nonneg.mpr lr) ((fp r (fun _ => 0)).trans (fb r _))
    (F r) (fm r) (fp r) (fb r)]

/-- Sum of inverse denominators with a lower cutoff on their absolute values. -/
def clippedInverse {ι : Type*} [Fintype ι] (e w : ι → Disorder → ℝ) (K : ℕ) (ω : Disorder) :=
  ∑ j,w j ω / max ((2:ℝ)^K)⁻¹ |e j ω|

private theorem clipped_bounds {ι : Type*} [Fintype ι] (e w : ι → Disorder → ℝ)
    (pos : ∀ j ω,0 ≤ w j ω) {b : ℝ} (bd : ∀ ω,∑ j,w j ω ≤ b) (K : ℕ) (ω : Disorder) :
    0 ≤ clippedInverse e w K ω ∧ clippedInverse e w K ω ≤ b*2^K := by
  have step (j : ι) : w j ω / max ((2:ℝ)^K)⁻¹ |e j ω| ≤ w j ω*2^K := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (pos j ω)
    simpa using inv_anti₀ (by positivity : 0 < ((2:ℝ)^K)⁻¹) (le_max_left _ |e j ω|)
  constructor
  · exact Finset.sum_nonneg fun j _ => div_nonneg (pos j ω) ((abs_nonneg _).trans (le_max_right ..))
  · exact (Finset.sum_le_sum fun j _ => step j).trans (by rw [← Finset.sum_mul]; gcongr; exact bd ω)

private theorem clipped_integrable {ι : Type*} [Fintype ι] (e w : ι → Disorder → ℝ)
    (me : ∀ j,Measurable (e j)) (mw : ∀ j,Measurable (w j)) (pos : ∀ j ω,0 ≤ w j ω)
    {b : ℝ} (bd : ∀ ω,∑ j,w j ω ≤ b) (K : ℕ) : Integrable (clippedInverse e w K) law :=
  integrable_between (Finset.measurable_sum _ fun j _ => (mw j).div (measurable_const.max (me j).abs))
    (fun ω => (clipped_bounds e w pos bd K ω).1) (fun ω => (clipped_bounds e w pos bd K ω).2)

/-- Each additional dyadic shell has bounded expected weighted cost,
independent of the number of poles. -/
theorem integral_clippedInverse {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (e w : ι → Disorder → ℝ) (me : ∀ j,Measurable (e j)) (mw : ∀ j,Measurable (w j))
    (move : ∀ j ω h,e j (shiftFields S h ω)=e j ω+h)
    (fixed : ∀ j ω h,w j (shiftFields S h ω)=w j ω)
    (pos : ∀ j ω,0 ≤ w j ω) {b : ℝ} (bd : ∀ ω,∑ j,w j ω ≤ b) (K : ℕ) :
    (∫ ω,clippedInverse e w K ω ∂law) ≤ b*(1+3*S.card*K) := by
  classical
  have ci := clipped_integrable e w me mw pos bd
  induction K with
  | zero =>
    simpa using integral_mono (ci 0) (integrable_const b) (fun ω => by simpa using (clipped_bounds e w pos bd 0 ω).2)
  | succ K ih =>
    let p := (2:ℝ)^K
    have hp : 0 < p := by dsimp [p]; positivity
    let r := p⁻¹
    let W (ω : Disorder) := ∑ j,if -2*r < e j ω ∧ e j ω ≤ r then w j ω else 0
    have rp : 0 < r := inv_pos.mpr hp
    have wm : Measurable W := Finset.measurable_sum _ fun j _ =>
      (mw j).ite ((measurableSet_lt measurable_const (me j)).inter (measurableSet_le (me j) measurable_const)) measurable_const
    have wi : Integrable W law := by
      apply integrable_between wm
      · intro ω; exact Finset.sum_nonneg fun j _ => by split <;> simp [pos]
      · intro ω; apply le_trans _ (bd ω); apply Finset.sum_le_sum; intro j _; split <;> simp [pos]
    have step (ω : Disorder) : clippedInverse e w (K+1) ω ≤ clippedInverse e w K ω + (p*2)*W ω := by
      simp only [clippedInverse,W,Finset.mul_sum,← Finset.sum_add_distrib,pow_succ]
      apply Finset.sum_le_sum
      intro j _
      change w j ω / max (p*2)⁻¹ |e j ω| ≤ w j ω / max r |e j ω| + _
      by_cases small : |e j ω| ≤ r
      · have mem : -2*r < e j ω ∧ e j ω ≤ r := ⟨by linarith [(abs_le.mp small).1],(abs_le.mp small).2⟩
        rw [ite_eq_left mem]
        have num := inv_anti₀ (by positivity : 0 < (p*2)⁻¹) (le_max_left _ |e j ω|)
        rw [inv_inv] at num
        have addpos := div_nonneg (pos j ω) (rp.le.trans (le_max_left r |e j ω|))
        rw [div_eq_mul_inv]
        linarith only [mul_le_mul_of_nonneg_left num (pos j ω),addpos]
      · have le := le_of_not_ge small
        have cut : (p*2)⁻¹ ≤ r := inv_anti₀ hp (by linarith)
        rw [max_eq_right (cut.trans le),max_eq_right le]
        have nonneg : 0 ≤ (if -2*r < e j ω ∧ e j ω ≤ r then w j ω else 0) := by split <;> simp [pos]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) nonneg)
    have mass := integral_weighted_window S e w me mw move fixed pos bd (-2*r) r (by linarith)
    change (∫ ω,W ω ∂law) ≤ _ at mass
    calc
      _ ≤ _ := integral_mono (ci _) ((ci K).add (wi.const_mul (p*2))) step
      _ = (∫ ω,clippedInverse e w K ω ∂law)+(p*2)*(∫ ω,W ω ∂law) := by
        simp only [Pi.add_apply]
        rw [integral_add (ci K) (wi.const_mul _),integral_const_mul]
      _ ≤ _ := (add_le_add ih (mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ p*2))).trans_eq (by
        dsimp [r]; push_cast; field_simp; ring)

/-- A near pole or a large untruncated weighted inverse is rare. The
finite-volume factor occurs only at the last dyadic cutoff. -/
theorem law_moving_inverse {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (p w : ι → Disorder → ℝ) {a : ℝ} (sgn : |a|=1) (mp : ∀ j, Measurable (p j))
    (shift : ∀ j ω h, p j (shiftFields S h ω) = p j ω + a*h)
    (mw : ∀ j, Measurable (w j)) (fixed : ∀ j ω h, w j (shiftFields S h ω)=w j ω)
    (pos : ∀ j ω, 0 ≤ w j ω) {b : ℝ} (bd : ∀ ω,∑ j,w j ω ≤ b) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    law.real {ω | (∃ j, |p j ω| ≤ ((2:ℝ)^K)⁻¹) ∨ t ≤ ∑ j,w j ω / |p j ω|} ≤
      (Fintype.card ι)*(S.card*((2:ℝ)^K)⁻¹) + b*(1+3*S.card*K)/t := by
  let e (j : ι) (ω : Disorder) := a*p j ω
  have me j : Measurable (e j) := measurable_const.mul (mp j)
  have move j ω h : e j (shiftFields S h ω)=e j ω+h := by
    dsimp only [e]
    rw [shift]
    have eq : a^2=1 := by rw [← sq_abs,sgn]; norm_num
    linear_combination h*eq
  have ae j ω : |e j ω|=|p j ω| := by simp only [e,abs_mul,sgn,one_mul]
  let g := ((2:ℝ)^K)⁻¹
  have gp : 0 < g := by dsimp [g]; positivity
  let near := {ω | ∃ j,|p j ω| ≤ g}
  have nearLaw : law near ≤ ENNReal.ofReal ((Fintype.card ι)*(S.card*g)) := by
    rw [show near=⋃ j,{ω | |p j ω| ≤ g} by ext; simp [near]]
    refine (measure_iUnion_fintype_le ..).trans ((Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (S.card*g)) (fun j _ => ?_)).trans ?_)
    · have ne : a ≠ 0 := by intro h; simp [h] at sgn
      simpa only [sub_zero,sgn,div_one] using
        law_window_of_block_secant S (p j) (mp j) ne (shift j) 0 g gp.le
    · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp [nsmul_eq_mul]
  have nearReal : law.real near ≤ (Fintype.card ι)*(S.card*g) := by
    simpa only [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ ((Fintype.card ι):ℝ)*(S.card*g))]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top nearLaw
  let F := clippedInverse e w K
  have expect : (∫ ω,F ω ∂law) ≤ b*(1+3*S.card*K) := by
    exact integral_clippedInverse S e w me mw move fixed pos bd K
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := law) (f := F)
    (Filter.Eventually.of_forall fun ω => (clipped_bounds e w pos bd K ω).1)
    (clipped_integrable e w me mw pos bd K) t
  refine (measureReal_mono (s₂ := near ∪ {ω | t ≤ F ω}) ?_).trans ((measureReal_union_le ..).trans
    (add_le_add nearReal ((le_div_iff₀ ht).mpr ((mul_comm ..).le.trans (mark.trans expect)))))
  intro ω bad
  by_cases hit : ω ∈ near
  · exact Or.inl hit
  have far j : g < |p j ω| := lt_of_not_ge (fun le => hit ⟨j,le⟩)
  right
  have eq : F ω=∑ j,w j ω/|p j ω| := Finset.sum_congr rfl (fun j _ => by
    rw [ae,max_eq_right (far j).le])
  rcases bad with ⟨j,zero⟩|large
  · exact ((far j).not_ge zero).elim
  · exact eq.ge.trans' large

theorem law_channel_inverse_offset {L : ℕ} (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L))
    (i : Fin L) (hi : i ∈ S) (s : Config L) (T : Finset (Config L))
    {a : ℝ} (sgn : |a|=1) (z : Disorder → ℝ) (mz : Measurable z)
    (zf : ∀ ω h,z (shiftFields (regionFields o S) h ω)=z ω) (w : T → Disorder → ℝ)
    (mw : ∀ j,Measurable (w j)) (fixed : ∀ j ω h,w j (shiftFields (regionFields o S) h ω)=w j ω)
    (pos : ∀ j ω,0 ≤ w j ω) {b : ℝ} (bd : ∀ ω,∑ j,w j ω ≤ b) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    let p (j : T) (ω : Disorder) := channelPole J Δ o S i s T a (z ω) j ω
    law.real {ω | (∃ j, |p j ω| ≤ ((2:ℝ)^K)⁻¹) ∨ t ≤ ∑ j,w j ω / |p j ω|} ≤
      T.card*(S.card*((2:ℝ)^K)⁻¹) + b*(1+3*S.card*K)/t := by
  intro p
  have mp := measurable_channelPole_offset J Δ o S i s T a z mz
  have shift j ω h : p j (shiftFields (regionFields o S) h ω)=p j ω+a*h := by
    dsimp only [p]
    rw [zf,channelPole_shift J Δ o S i hi]
  simpa only [Fintype.card_coe,regionFields,Finset.card_map] using
    law_moving_inverse (regionFields o S) p w sgn mp shift mw fixed pos bd K ht

theorem law_channel_inverse_weight {L : ℕ} (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L))
    (i : Fin L) (hi : i ∈ S) (s : Config L) (T : Finset (Config L))
    {a : ℝ} (sgn : |a|=1) (z : ℝ) (w : T → Disorder → ℝ)
    (mw : ∀ j,Measurable (w j)) (fixed : ∀ j ω h,w j (shiftFields (regionFields o S) h ω)=w j ω)
    (pos : ∀ j ω,0 ≤ w j ω) {b : ℝ} (bd : ∀ ω,∑ j,w j ω ≤ b) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    let p := channelPole J Δ o S i s T a z
    law.real {ω | (∃ j, p j ω=0) ∨ t ≤ ∑ j,w j ω / |p j ω|} ≤
      T.card*(S.card*((2:ℝ)^K)⁻¹) + b*(1+3*S.card*K)/t := by
  intro p
  apply (measureReal_mono (s₂ := {ω | (∃ j,|p j ω| ≤ ((2:ℝ)^K)⁻¹) ∨ t ≤ ∑ j,w j ω/|p j ω|}) ?_).trans
    (law_channel_inverse_offset J Δ o S i hi s T sgn (fun _ => z) measurable_const (fun _ _ => rfl)
      w mw fixed pos bd K ht)
  rintro ω (⟨j,h⟩|h)
  · left; exact ⟨j,by rw [h,abs_zero]; positivity⟩
  · exact Or.inr h

end BoundedMBL
