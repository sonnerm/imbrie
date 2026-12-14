import imbrie.ext.bounded_rg.RegularGapSecant
import imbrie.ext.bounded_mbl.CoreFreeScheduled

/-! # Direct tests of flipped clear sites in the attained diagonal -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.ScaleClass
open Multiscale
variable {L k : ℕ} {J Δ : ℝ} {p : Schedule}

/-- A failed transition threshold for the truncated scale diagonal. All
possible spin spectators occur in this event. The field test needs a
flipped clear site, supplied here by clearance of the whole source. -/
def clearShortFailure (x : ScaleClass J Δ p L k) (c : Fin L) (r d : ℕ) (h : ℝ) : Set Disorder :=
  {ω | (∀ i ∈ ball c r, ∀ I ∈ paidHulls (x.layers ω), ¬NearHull i I) ∧
    ∃ s t : Config L, s≠t ∧ (∀ j ∉ ball c r, s j=t j) ∧
      |((x.D ω).short d).energy s-((x.D ω).short d).energy t| < h}

private def extend (W : Finset (Fin L)) (s : W → Fin 2) (i : Fin L) : Fin 2 :=
  if h : i∈W then s ⟨i,h⟩ else 0

/-- The finite test used by the generator, including its clearance record.
Only two configurations frozen to zero outside W are compared. -/
def clearTestFailure (x : ScaleClass J Δ p L k) (F W : Finset (Fin L)) (h fee : ℝ) : Set Disorder :=
  {ω | (∀ i∈F, ∀ I∈paidHulls (x.layers ω), ¬NearHull i I) ∧
    ¬Interaction.LocalTransitionPass (x.D ω) F W h fee}

theorem measurable_clearTestFailure (x : ScaleClass J Δ p L k) (F W : Finset (Fin L)) (h fee : ℝ) :
    MeasurableSet (x.clearTestFailure F W h fee) := by
  have energy (s : Config L) : Measurable fun ω => (x.D ω).energy s := by
    simpa only [Interaction.energy,Interaction.total,Matrix.sum_apply,Complex.re_sum] using x.fields.measurable s
  unfold clearTestFailure
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => by
      simpa only [Set.ofPred_forall] using x.fields.clear_measurable i
  change MeasurableSet {ω | Interaction.LocalTransitionPass (x.D ω) F W h fee}ᶜ
  apply MeasurableSet.compl
  simp only [Interaction.LocalTransitionPass,Set.ofPred_forall]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const ((energy s).sub (energy t)).abs

/-- Price failure of the very same predicate used in the homological equation. -/
theorem clearTestFailure_law (x : ScaleClass J Δ p L k) (F W : Finset (Fin L)) (h fee : ℝ)
    {P : Set Disorder} (meas : MeasurableSet P)
    (fresh : ∀ i∈F, ∀ ω z, Function.update ω i.val z ∈ P ↔ ω ∈ P) :
    law (P ∩ x.clearTestFailure F W h fee) ≤ law P *
      ((2:ℝ≥0∞)^(W.card+F.card) * ENNReal.ofReal ((h+fee)/(2-p.allowance k))) := by
  classical
  let Bits := W → Fin 2
  let Pair := Bits × (F → Fin 2)
  let right (a : Pair) (i : Fin L) := if hi : i∈F then a.2 ⟨i,hi⟩ else extend W a.1 i
  let E (ω : Disorder) (s : Config L) := ((x.D ω).total s s).re
  let Event (a : Pair) : Set Disorder := {ω | (∀ i∈F, ∀ I∈paidHulls (x.layers ω), ¬NearHull i I) ∧
    (∃ i ∈ F, extend W a.1 i ≠ right a i) ∧
      |E ω (extend W a.1)-E ω (right a)| ≤ h+fee}
  have sub : P ∩ x.clearTestFailure F W h fee ⊆ ⋃ a, P ∩ Event a := by
    rintro ω ⟨prior,clear,fail⟩
    unfold Interaction.LocalTransitionPass at fail
    push Not at fail
    obtain ⟨s,t,ne,agree,hs,_,hit⟩ := fail
    let a : Pair := (fun j => s j.val,fun j => t j.val)
    have es : extend W a.1 = s := by funext i; by_cases hi : i∈W <;> simp [extend,a,hi,hs]
    have et : right a = t := by
      funext i
      by_cases hi : i∈F
      · simp [right,a,hi]
      · simpa [right,hi,es] using agree i hi
    obtain ⟨i,flip⟩ := Function.ne_iff.mp ne
    have inside : i∈F := by by_contra out; exact flip (agree i out)
    refine Set.mem_iUnion.mpr ⟨a,prior,clear,⟨i,inside,by simpa only [es,et] using flip⟩,?_⟩
    simpa only [es,et,E,Interaction.energy,Interaction.total,Matrix.sum_apply,Complex.re_sum] using hit.le
  have each (a : Pair) : law (P ∩ Event a) ≤ law P*ENNReal.ofReal ((h+fee)/(2-p.allowance k)) := by
    by_cases active : ∃ i ∈ F, extend W a.1 i≠right a i
    · obtain ⟨i,hi,flip⟩ := active
      apply (measure_mono ?_).trans (x.fields.sharp_law_window ((p.allowance_le k).trans_lt (by norm_num))
        i flip 0 (h+fee) meas (fresh i hi))
      rintro ω ⟨prior,clear,_,cl⟩
      exact ⟨prior,clear i hi,by simpa only [sub_zero] using cl⟩
    · have z : P ∩ Event a = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hit => active hit.2.2.1
      simp [z]
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le ..).trans ((Finset.sum_le_sum fun a _ => each a).trans_eq ?_))
  have count : Fintype.card Pair=2^(W.card+F.card) := by simp [Pair,Bits,pow_add]
  rw [Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  ac_rfl

/-- The same estimate covers arbitrary spectators of the short diagonal.
The intervals come from the attained scale class. Only the discarded
diagonal needs a separate quantitative estimate. -/
theorem clearShortFailure_law (x : ScaleClass J Δ p L k) (c : Fin L) (r d : ℕ) (h b : ℝ)
    (tail : ∀ᵐ ω ∂law, ((x.D ω).long d).Bounded 0 b)
    {P : Set Disorder} (meas : MeasurableSet P)
    (fresh : ∀ i ∈ ball c r, ∀ ω z, Function.update ω i.val z ∈ P ↔ ω ∈ P) :
    law (P ∩ x.clearShortFailure c r d h) ≤ law P *
      ((2:ℝ≥0∞)^((ball c (r+d)).card+(ball c r).card) *
        ENNReal.ofReal ((h+2*((ball c r).card*b))/(2-p.allowance k))) := by
  let F := ball c r
  let W := ball c (r+d)
  apply le_trans (measure_mono_ae ?_) (x.clearTestFailure_law F W h (2*(F.card*b)) meas fresh)
  filter_upwards [x.diagonal,tail] with ω ints bd
  rintro ⟨prior,clear,s,t,ne,agree,close⟩
  refine ⟨prior,clear,fun pass => ?_⟩
  let fix (s : Config L) := splice W s 0
  have sub : F ⊆ W := by intro j hj; simp [F,W,ball] at hj ⊢; omega
  have frozen (u : Config L) (j : Fin L) (hj : j ∉ W) : fix u j=0 := by simp [fix,splice,hj]
  have equiv (j : Fin L) (hj : j∉F) : fix s j=fix t j := by
    by_cases inside : j∈W <;> simp [fix,splice,inside,agree j hj]
  have diff : fix s ≠ fix t := by
    intro eq
    apply ne
    funext j
    by_cases hj : j∈F
    · simpa [fix,splice,sub hj] using congrFun eq j
    · exact agree j hj
  have full := pass (fix s) (fix t) diff equiv (frozen s) (frozen t)
  have long := Interaction.energy_difference_le bd equiv
  rw [(x.D ω).short_local ints.2 c r d s t agree 0] at close
  change |((x.D ω).short d).energy (fix s)-((x.D ω).short d).energy (fix t)|<h at close
  rw [Interaction.split_energy _ d,Interaction.split_energy _ d (fix t),add_sub_add_comm] at full
  exact (not_lt_of_ge full) ((abs_add_le ..).trans_lt (add_lt_add_of_lt_of_le close long))

/-- Sequential joint estimate. Field footprints include the decisions about
clearance as well as the actual diagonal gap. They may overlap away from
the later pivots. Each new pivot must miss all preceding field footprints. -/
theorem joint_clearTestFailures (x : ScaleClass J Δ p L k) (F W : ℕ → Finset (Fin L))
    (h fee : ℕ → ℝ) (fields : ℕ → Finset ℕ) (n : ℕ)
    (reads : ∀ j<n, ∀ ω ν : Disorder, (∀ i∈fields j, ω i=ν i) →
      (ω∈x.clearTestFailure (F j) (W j) (h j) (fee j) ↔ ν∈x.clearTestFailure (F j) (W j) (h j) (fee j)))
    (distinct : ∀ (j m : ℕ), j < m → m < n → ∀ i ∈ F m, i.val ∉ fields j) :
    law {ω | ∀ j<n, ω ∈ x.clearTestFailure (F j) (W j) (h j) (fee j)} ≤
      ∏ j ∈ Finset.range n, (2:ℝ≥0∞)^((W j).card+(F j).card) * ENNReal.ofReal ((h j+fee j)/(2-p.allowance k)) := by
  let E j := x.clearTestFailure (F j) (W j) (h j) (fee j)
  induction n with
  | zero => simp
  | succ n ih =>
    let P := {ω | ∀ j<n, ω∈E j}
    have meas : MeasurableSet P := by
      simp only [P,Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => x.measurable_clearTestFailure ..
    have fresh (i : Fin L) (hi : i∈F n) (ω : Disorder) (z : ℝ) :
        Function.update ω i.val z ∈ P ↔ ω∈P := by
      have same (j : ℕ) (hj : j<n) := reads j (by omega) (Function.update ω i.val z) ω (by
        intro b hb
        apply Function.update_of_ne
        rintro rfl
        exact distinct j n hj (by omega) i hi hb)
      exact ⟨fun all j hj => (same j hj).mp (all j hj), fun all j hj => (same j hj).mpr (all j hj)⟩
    have eq : {ω | ∀ j<n+1, ω∈E j} = P ∩ E n := by
      ext ω
      exact ⟨fun all => ⟨fun j hj => all j (by omega),all n (by omega)⟩,
        fun ⟨old,new⟩ j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (old j) (fun eq => eq ▸ new)⟩
    change law {ω | ∀ j<n+1, ω∈E j} ≤ _
    rw [eq,Finset.prod_range_succ]
    exact (x.clearTestFailure_law _ _ _ _ meas fresh).trans
      (by gcongr; exact ih (fun j hj => reads j (by omega)) (fun j m hj hm => distinct j m hj (by omega)))

end BoundedMBL.ScaleClass
