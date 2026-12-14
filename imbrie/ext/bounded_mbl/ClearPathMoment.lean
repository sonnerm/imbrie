import imbrie.ext.bounded_mbl.TransitionFootprint
import imbrie.ext.bounded_mbl.ExcursionMoment
import imbrie.ext.anderson.Resample

/-! # Inverse moments along labeled paths in the attained scale diagonals -/

open MBL MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace BoundedMBL.Multiscale

variable {L : ℕ} {Δ q : ℝ} {H : Disorder → Hulls L} {E : Disorder → Config L → ℝ}

/-- The denominator of an adaptive channel. The selected labels and its
center may depend on all fields already read. The weight is zero at
excluded sites. Real inversion sets the value at an exact pole to zero. -/
def clearInvGap (H : Disorder → Hulls L) (E : Disorder → Config L → ℝ) (i : Fin L)
    (s t : Disorder → Config L) (c : Disorder → ℝ) (ω : Disorder) : ℝ :=
  if ∀ I∈H ω, ¬NearHull i I then |E ω (s ω)-E ω (t ω)-c ω|⁻¹ else 0

theorem FieldControl.clearInvGap_measurable (ctl : FieldControl Δ H E q) (i : Fin L)
    {s t : Disorder → Config L} {c : Disorder → ℝ}
    (ms : Measurable s) (mt : Measurable t) (mc : Measurable c) :
    Measurable (clearInvGap H E i s t c) := by
  have eval (v : Disorder → Config L) (mv : Measurable v) : Measurable (fun ω => E ω (v ω)) :=
    (measurable_from_prod_countable_left (f := fun a : Disorder × Config L => E a.1 a.2) ctl.measurable).comp
      (measurable_id.prodMk mv)
  exact Measurable.ite (ctl.clear_measurable i) (((eval s ms).sub (eval t mt)).sub mc).abs.inv measurable_const

/-- One inverse moment for a nonlinear dressed gap, allowing history-dependent
labels independent of the pivot. An exact clear pole has conditional measure zero. -/
theorem FieldControl.clearInvGap_fiber (ctl : FieldControl Δ H E q) (hq : q<2)
    (i : Fin L) (s t : Disorder → Config L) (c : Disorder → ℝ) (ω : Disorder)
    (stable : ∀ z, let u := Function.update ω i.val z
      s u=s ω ∧ t u=t ω ∧ c u=c ω) (flip : s ω i≠t ω i)
    {σ : ℝ} (hs : 0<σ) (hs' : σ<1) :
    WeakLink.unif {z | let u := Function.update ω i.val z
      (∀ I∈H u, ¬NearHull i I) ∧ E u (s u)-E u (t u)-c u=0} = 0 ∧
    (∫⁻ z, ENNReal.ofReal ((clearInvGap H E i s t c (Function.update ω i.val z))^σ) ∂WeakLink.unif) ≤
      ENNReal.ofReal (((2-q)⁻¹)^σ/(1-σ)) := by
  classical
  let u := Function.update ω i.val
  let D (z : ℝ) := E (u z) (s ω)-E (u z) (t ω)-c ω
  let X (z : ℝ) := if ∀ I∈H (u z), ¬NearHull i I then |D z|⁻¹ else 0
  have agree (z) : clearInvGap H E i s t c (u z)=X z := by
    obtain ⟨l,r,cen⟩ := stable z
    simp only [clearInvGap,X,D,u,l,r,cen]
  have md : Measurable D := (((ctl.measurable _).sub (ctl.measurable _)).comp (measurable_update ω)).sub_const _
  have mx : Measurable X := Measurable.ite ((measurable_update ω) (ctl.clear_measurable i)) md.abs.inv measurable_const
  constructor
  · apply le_antisymm _ bot_le
    refine (measure_mono ?_).trans ((ctl.sharp_window hq i flip (c ω) 0 ω).trans_eq (by simp))
    rintro z ⟨clear,pole⟩
    obtain ⟨l,r,cen⟩ := stable z
    exact ⟨clear,by simpa only [l,r,cen,abs_nonpos_iff] using pole⟩
  · change (∫⁻ z, ENNReal.ofReal ((clearInvGap H E i s t c (u z))^σ) ∂_) ≤ _
    simp_rw [agree]
    apply fractionalMoment_of_weakTail _ X (fun z => by dsimp [X]; split <;> positivity) mx.aemeasurable
      _ σ (inv_nonneg.mpr (by linarith)) hs hs'
    intro b hb
    refine (measure_mono ?_).trans ((ctl.sharp_window hq i flip (c ω) (1/b) ω).trans_eq ?_)
    · intro z hit
      change b ≤ X z at hit
      by_cases clear : ∀ I∈H (u z), ¬NearHull i I
      · refine ⟨clear,?_⟩
        change |D z|≤1/b
        simp only [X,ite_eq_left clear] at hit
        rcases (abs_nonneg (D z)).eq_or_lt with zero|pos
        · rw [←zero]; positivity
        · rw [←one_div,le_div_iff₀ pos] at hit
          exact (le_div_iff₀ hb).mpr (by linarith)
      · simp only [X,ite_eq_right clear] at hit
        exact (hb.not_ge hit).elim
    · congr 1
      ring

end BoundedMBL.Multiscale

namespace BoundedMBL.ScaleClass
open Multiscale
variable {L : ℕ} {J Δ : ℝ} {p : Schedule}

private theorem finite_pivot_product (i : ℕ → Fin L) (F : ℕ → Disorder → ℝ≥0∞)
    (C : ℕ → ℝ≥0∞) (n : ℕ) (meas : ∀ j, Measurable (F j))
    (past : ∀ m < n, ∀ j < m, ∀ ω z, F j (Function.update ω (i m).val z)=F j ω)
    (fiber : ∀ j < n, ∀ᵐ ω ∂law, (∫⁻ z, F j (Function.update ω (i j).val z) ∂WeakLink.unif) ≤ C j) :
    (∫⁻ ω, ∏ j ∈ Finset.range n, F j ω ∂law) ≤ ∏ j ∈ Finset.range n, C j := by
  -- Use the finite-prefix resampling identity directly, so past factors
  -- need no invariance at fictitious later coordinates.
  have bound (m : ℕ) (hm : m≤n) :
      (∫⁻ ω, ∏ j ∈ Finset.range m, F j ω ∂law) ≤ ∏ j ∈ Finset.range m, C j := by
    induction m with
    | zero => simp
    | succ m ih =>
      let P (ω : Disorder) := ∏ j ∈ Finset.range m, F j ω
      have mp : Measurable P := Finset.measurable_prod _ (fun j _ => meas j)
      have mlt : m<n := by omega
      simp only [Finset.prod_range_succ]
      change (∫⁻ ω, P ω*F m ω ∂law) ≤ _
      rw [show (∫⁻ ω, P ω*F m ω ∂law) = ∫⁻ ω, ∫⁻ z,
        P (Function.update ω (i m).val z)*F m (Function.update ω (i m).val z) ∂WeakLink.unif ∂law from
        Anderson.lintegral_resample WeakLink.unif (i m).val (fun ω => P ω*F m ω) (mp.mul (meas m))]
      have fixed (ω : Disorder) (z : ℝ) : P (Function.update ω (i m).val z)=P ω :=
        Finset.prod_congr rfl (fun j hj => past m mlt j (Finset.mem_range.mp hj) ω z)
      apply le_trans (lintegral_mono_ae (g := fun ω => P ω*C m) ?_)
      · rw [lintegral_mul_const _ mp]
        exact mul_le_mul_left (ih (by omega)) _
      · filter_upwards [fiber m mlt] with ω price
        simp_rw [fixed]
        have mx : Measurable (fun z => F m (Function.update ω (i m).val z)) :=
          (meas m).comp (measurable_update ω)
        rw [lintegral_const_mul _ mx]
        exact mul_le_mul_right price _
  exact bound n le_rfl

/-- A fixed path may visit different attained scales and choose its labels
from the previous disorder. Each previous inverse factor must be invariant
at the next pivot. The cost has no Hilbert-space dimension factor. -/
theorem adaptive_clear_path_moment (k : ℕ → ℕ) (x : ∀ j, ScaleClass J Δ p L (k j))
    (i : ℕ → Fin L) (s t : ℕ → Disorder → Config L) (c : ℕ → Disorder → ℝ)
    (ms : ∀ j, Measurable (s j)) (mt : ∀ j, Measurable (t j)) (mc : ∀ j, Measurable (c j))
    (σ : ℝ) (hs : 0<σ) (hs' : σ<1) (n : ℕ)
    (stable : ∀ j < n, ∀ ω z, let u := Function.update ω (i j).val z
      s j u=s j ω ∧ t j u=t j ω ∧ c j u=c j ω)
    (flip : ∀ j < n, ∀ ω, s j ω (i j)≠t j ω (i j)) :
    let G (j : ℕ) := clearInvGap (fun ω => paidHulls ((x j).layers ω))
      (fun ω v => (((x j).D ω).total v v).re) (i j) (s j) (t j) (c j)
    (∀ m < n, ∀ j < m, ∀ ω z, G j (Function.update ω (i m).val z)=G j ω) →
    (∫⁻ ω, ∏ j ∈ Finset.range n, ENNReal.ofReal ((G j ω)^σ) ∂law) ≤
      ∏ j ∈ Finset.range n, ENNReal.ofReal (((2-p.allowance (k j))⁻¹)^σ/(1-σ)) := by
  intro G past
  let F j ω := ENNReal.ofReal ((G j ω)^σ)
  let C j := ENNReal.ofReal (((2-p.allowance (k j))⁻¹)^σ/(1-σ))
  have meas j : Measurable (F j) := (((x j).fields.clearInvGap_measurable _ (ms j) (mt j) (mc j)).pow_const σ).ennreal_ofReal
  exact finite_pivot_product i F C n meas
    (fun m hm j hj ω z => by simp only [F,past m hm j hj ω z])
    (fun j hj => .of_forall fun ω => ((x j).fields.clearInvGap_fiber ((p.allowance_le _).trans_lt (by norm_num)) _
      (s j) (t j) (c j) ω (stable j hj ω) (flip j hj ω) hs hs').2)

/-- A local readout may replace the exact inverse, even if the full diagonal
reads every field. Only the paid factors Y must be invariant at later pivots.
This covers a clipped short inverse and permits an additional rejection mask. -/
theorem local_clear_path_moment (k : ℕ → ℕ) (x : ∀ j, ScaleClass J Δ p L (k j))
    (i : ℕ → Fin L) (s t : ℕ → Disorder → Config L) (c : ℕ → Disorder → ℝ)
    (Y : ℕ → Disorder → ℝ) (K : ℕ → ℝ) (n : ℕ) {σ : ℝ} (hs : 0<σ) (hs' : σ<1)
    (meas : ∀ j, Measurable (Y j)) (nn : ∀ j ω, 0≤Y j ω) (hk : ∀ j, 0≤K j)
    (stable : ∀ j < n, ∀ ω z, let u := Function.update ω (i j).val z
      s j u=s j ω ∧ t j u=t j ω ∧ c j u=c j ω)
    (flip : ∀ j < n, ∀ ω, s j ω (i j)≠t j ω (i j))
    (past : ∀ m < n, ∀ j < m, ∀ ω z, Y j (Function.update ω (i m).val z)=Y j ω)
    (paid : ∀ j < n, ∀ᵐ ω ∂law, 0<Y j ω →
      (∀ I∈paidHulls ((x j).layers ω), ¬NearHull (i j) I) ∧
      Y j ω * |(((x j).D ω).total (s j ω) (s j ω)).re-
        (((x j).D ω).total (t j ω) (t j ω)).re-c j ω| ≤ K j) :
    (∫⁻ ω, ∏ j ∈ Finset.range n, ENNReal.ofReal ((Y j ω)^σ) ∂law) ≤
      ∏ j ∈ Finset.range n, ENNReal.ofReal ((K j/(2-p.allowance (k j)))^σ/(1-σ)) := by
  apply finite_pivot_product i _ _ n (fun j => ((meas j).pow_const σ).ennreal_ofReal)
    (fun m hm j hj ω z => by rw [past m hm j hj ω z])
  intro j hj
  have all := paid j hj
  rw [← show (law.prod WeakLink.unif).map (fun v : Disorder × ℝ => Function.update v.1 (i j).val v.2)=law from
    Anderson.map_update_disorderLaw WeakLink.unif (i j).val] at all
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_update'.aemeasurable all)] with ω paidω
  let u := Function.update ω (i j).val
  have denom : 0<2-p.allowance (k j) := by linarith [p.allowance_le (k j)]
  apply fractionalMoment_of_weakTail _ (Y j ∘ u) (fun z => nn j _) ((meas j).comp (measurable_update ω)).aemeasurable
    _ σ (div_nonneg (hk j) denom.le) hs hs'
  intro b hb
  refine (measure_mono_ae ?_).trans (((x j).fields.sharp_window (by linarith) (i j)
    (flip j hj ω) (c j ω) (K j/b) ω).trans_eq ?_)
  · filter_upwards [paidω] with z good
    intro hit
    change b≤Y j (u z) at hit
    obtain ⟨clear,cost⟩ := good (hb.trans_le hit)
    obtain ⟨l,r,cen⟩ := stable j hj ω z
    change s j (u z)=_ at l
    change t j (u z)=_ at r
    change c j (u z)=_ at cen
    rw [l,r,cen] at cost
    refine ⟨clear,(le_div_iff₀ hb).mpr ?_⟩
    exact (mul_comm ..).le.trans ((mul_le_mul_of_nonneg_right hit (abs_nonneg _)).trans cost)
  · congr 1
    ring

/-- The factor used by a local truncation or a passing homological inverse.
A gap approximation of error at most its positive clipping floor costs two
even for arbitrarily small floors. -/
theorem clipped_gap_cost {gap localGap floor : ℝ} (hf : 0<floor) (err : |gap-localGap|≤floor) :
    (max floor |localGap|)⁻¹*|gap| ≤ 2 := by
  have pos := hf.trans_le (le_max_left floor |localGap|)
  have tri : |gap|≤|gap-localGap|+|localGap| := by simpa using abs_add_le (gap-localGap) localGap
  apply (inv_mul_le_iff₀ pos).mpr
  linarith [le_max_left floor |localGap|,le_max_right floor |localGap|]

/-- Apply the path's cost-two bound to the actual short scale diagonal.
The floor covers the long terms touching the changed spins, independently
of the other labels and of the window center. -/
theorem short_clipped_gap_cost (x : ScaleClass J Δ p L k) (ω : Disorder)
    (d : ℕ) {F : Finset (Fin L)} (s t : Config L) (c : ℝ) {b floor : ℝ}
    (agree : ∀ i ∉ F, s i=t i) (tail : ((x.D ω).long d).Bounded 0 b)
    (hf : 0<floor) (fee : 2*(F.card*b)≤floor) :
    (max floor |((x.D ω).short d).energy s-((x.D ω).short d).energy t-c|)⁻¹ *
      |((x.D ω).total s s).re-((x.D ω).total t t).re-c| ≤ 2 := by
  have energy (v : Config L) : ((x.D ω).total v v).re=(x.D ω).energy v := by
    simp [Interaction.total,Interaction.energy,Matrix.sum_apply]
  apply clipped_gap_cost hf
  rw [energy,energy,Interaction.split_energy (x.D ω) d s,Interaction.split_energy (x.D ω) d t]
  convert (Interaction.energy_difference_le tail agree).trans fee using 2; ring

/-- A product of actual canonical generator entries in the attained physical
diagonals. Each price depends on the source amplitude. The individual gap
floors drop out once they cover the long-diagonal error. Entries may depend
on the disorder and their field footprints may overlap away from later pivots. -/
theorem canonical_path_moment (k : ℕ → ℕ) (x : ∀ j, ScaleClass J Δ p L (k j))
    (i : ℕ → Fin L) (F : ℕ → Finset (Fin L)) (s t : ℕ → Config L) (d : ℕ → ℕ)
    (V : ℕ → Disorder → Op L) (floor amp b : ℕ → ℝ) (keys : ℕ → Finset ℕ)
    (n : ℕ) {σ : ℝ} (hs : 0<σ) (hs' : σ<1)
    (flip : ∀ j < n, s j (i j)≠t j (i j)) (out : ∀ j < n, ∀ a∉F j, s j a=t j a)
    (hf : ∀ j < n, 0<floor j) (ha : ∀ j, 0≤amp j)
    (fees : ∀ j < n, 2*((F j).card*b j)≤floor j)
    (tail : ∀ j < n, ∀ᵐ ω ∂law, (((x j).D ω).long (d j)).Bounded 0 (b j))
    (source : ∀ j < n, ∀ᵐ ω ∂law, ‖V j ω (s j) (t j)‖≤amp j)
    (pass : ∀ j < n, ∀ᵐ ω ∂law, V j ω (s j) (t j)≠0 →
      (∀ I∈paidHulls ((x j).layers ω), ¬NearHull (i j) I) ∧
      floor j ≤ |(((x j).D ω).short (d j)).energy (s j)-(((x j).D ω).short (d j)).energy (t j)|) :
    let G j (ω : Disorder) := ‖swGenerator (((x j).D ω).short (d j)).energy (V j ω) (s j) (t j)‖
    (∀ j, Measurable (G j)) → (∀ j < n, ReadsFields (keys j) (G j)) →
    (∀ m < n, ∀ j < m, (i m).val ∉ keys j) →
    (∫⁻ ω, ∏ j ∈ Finset.range n, ENNReal.ofReal ((G j ω)^σ) ∂law) ≤
      ∏ j ∈ Finset.range n, ENNReal.ofReal ((2*amp j/(2-p.allowance (k j)))^σ/(1-σ)) := by
  intro G meas reads fresh
  apply local_clear_path_moment k x i (fun j _ => s j) (fun j _ => t j) (fun _ _ => 0)
    G (fun j => 2*amp j) n hs hs' meas (fun _ _ => norm_nonneg _) (fun j => mul_nonneg (by norm_num) (ha j))
    (fun _ _ _ _ => ⟨rfl,rfl,rfl⟩) (fun j hj _ => flip j hj)
  · intro m hm j hj ω z
    apply reads j (by omega)
    intro a h
    apply Function.update_of_ne
    rintro rfl
    exact fresh m hm j hj h
  · intro j hj
    filter_upwards [tail j hj,source j hj,pass j hj] with ω bd amplitude passing
    intro active
    let e := (((x j).D ω).short (d j)).energy (s j)-(((x j).D ω).short (d j)).energy (t j)
    have entry : G j ω = |e|⁻¹*‖V j ω (s j) (t j)‖ := by
      change ‖((e⁻¹ : ℝ) : ℂ)*V j ω (s j) (t j)‖=_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_inv]
    have nz : V j ω (s j) (t j)≠0 := by
      intro zero
      simp [entry,zero] at active
    obtain ⟨clear,sep⟩ := passing nz
    refine ⟨clear,?_⟩
    have cost := short_clipped_gap_cost (x j) ω (d j) (s j) (t j) 0 (out j hj) bd (hf j hj) (fees j hj)
    simp only [sub_zero,max_eq_right sep] at cost
    simp only [entry,sub_zero]
    calc
      _ = ‖V j ω (s j) (t j)‖*(|e|⁻¹*_) := by ring
      _ ≤ amp j*2 := mul_le_mul amplitude cost (by positivity) (ha j)
      _ = _ := mul_comm ..

/-- Sum an entire countable family of paths after integrating each fresh
subsequence. Distinct paths, and the color classes of one path, can be
correlated. Splitting into m+1 fresh subsequences divides the moment
exponent by m+1. Each label history appears just once in the final sum. -/
theorem law_colored_path_series {α : Type*} [Countable α] (m : ℕ)
    (X : α → Fin (m+1) → Disorder → ℝ≥0∞) (B : α → Fin (m+1) → ℝ≥0∞)
    {σ : ℝ} (hs : 0<σ) (hs' : σ≤1) (M : ℝ≥0∞)
    (meas : ∀ a c, Measurable (X a c))
    (moment : ∀ a c, (∫⁻ ω, X a c ω ^ σ ∂law) ≤ B a c) :
    let q := ((m:ℝ)+1)⁻¹
    M^(σ*q) * law {ω | M ≤ ∑' a, ∏ c, X a c ω} ≤ ∑' a, ∏ c, (B a c)^q := by
  classical
  intro q
  let P a (ω : Disorder) := ∏ c, X a c ω
  have qp : 0<q := by dsimp [q]; positivity
  have tp : 0<σ*q := mul_pos hs qp
  have one : q ≤ 1 := inv_le_one_of_one_le₀ (by simp : (1:ℝ) ≤ (m:ℝ)+1)
  have t1 : σ*q≤1 := (mul_le_of_le_one_right hs.le one).trans hs'
  have measP a : Measurable (P a) := Finset.measurable_prod _ (fun c _ => meas a c)
  have price (a) : (∫⁻ ω, P a ω^(σ*q) ∂law) ≤ ∏ c, (B a c)^q := by
    have eq (ω) : P a ω^(σ*q) = ∏ c, (X a c ω ^ σ)^q := by
      simp only [P,← ENNReal.rpow_mul,ENNReal.prod_rpow_of_nonneg tp.le]
    simp_rw [eq]
    apply (ENNReal.lintegral_prod_norm_pow_le _ (fun c _ => ((meas a c).pow_const σ).aemeasurable)
      (p := fun _ => q) (by simp [q]; field_simp) (fun _ _ => qp.le)).trans
    exact Finset.prod_le_prod fun c _ => ENNReal.rpow_le_rpow (moment a c) qp.le
  have sub (ω : Disorder) : (∑' a, P a ω)^(σ*q) ≤ ∑' a, (P a ω)^(σ*q) := by
    apply (ENNReal.le_rpow_inv_iff tp).mp
    apply ENNReal.summable.tsum_le_of_sum_le
    intro S
    apply (ENNReal.le_rpow_inv_iff tp).mpr
    have small (T : Finset α) : (∑ a ∈ T, P a ω)^(σ*q) ≤ ∑ a ∈ T, (P a ω)^(σ*q) := by
      induction T using Finset.induction with
      | empty => simp [tp]
      | insert a T h ih =>
        rw [Finset.sum_insert h,Finset.sum_insert h]
        exact (ENNReal.rpow_add_le_add_rpow _ _ tp.le t1).trans (add_le_add_right ih _)
    exact (small S).trans (ENNReal.sum_le_tsum ..)
  let Y (ω : Disorder) := ∑' a, (P a ω)^(σ*q)
  have my : Measurable Y := Measurable.tsum (fun a => (measP a).pow_const _)
  have inc : {ω | M ≤ ∑' a, P a ω} ⊆ {ω | M^(σ*q) ≤ Y ω} :=
    fun ω hit => (ENNReal.rpow_le_rpow hit tp.le).trans (sub ω)
  exact (mul_le_mul_right (measure_mono inc) _).trans ((mul_meas_ge_le_lintegral my _).trans
    ((lintegral_tsum (fun a => ((measP a).pow_const (σ*q)).aemeasurable)).le.trans
      (ENNReal.tsum_le_tsum price)))

end BoundedMBL.ScaleClass
