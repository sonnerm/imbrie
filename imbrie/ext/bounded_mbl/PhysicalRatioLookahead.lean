import imbrie.ext.bounded_mbl.BareRankMoment
import imbrie.ext.bounded_mbl.RegularBareSweep
import imbrie.ext.bounded_mbl.RatioShortLaw

/-! # The next ratio for the exact simultaneous XXZ sweep

Write |J|=x² and screen the first sweep at g=x. Its convergent resummed
remainder has sitewise size O(x³), and clear-site field response O(x²).
The actual second ratio screen uses the whole rotated entry and diagonal. -/

open MBL Matrix MeasureTheory MBL.Imbrie
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace BoundedMBL.PhysicalRatioLookahead
open Multiscale Interaction
variable {L : ℕ}

def rotated (J Δ x : ℝ) (ω : Disorder) : Op L :=
  inEigenbasis (sweepUnitary J Δ x ω) (boxHam J Δ ω 0 L)

def hulls (J Δ x : ℝ) (ω : Disorder) : Hulls L := firstFootprints (failedMask J Δ x L ω)

/-- A flip can only receive matrix elements from terms meeting its site.
The exponential weight at that site pays even an arbitrarily long tail. -/
theorem entry_bound {ι : Type*} [Fintype ι] (A : Interaction L ι) {b : ℝ}
    (bound : A.Bounded 0 b) (i : Fin L) {s t : Config L} (flip : s i ≠ t i) :
    ‖A.total s t‖ ≤ b := by
  rw [total,Matrix.sum_apply]
  apply (norm_sum_le ..).trans
  apply le_trans _ (bound i)
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i ∈ A.region j
  · simpa [h,weight] using entry_le_norm (A.term j) s t
  · have z := HeavyTail.apply_eq_zero_of_commute_z _ i ((A.supported j) i h (pauli 2)).symm s t flip
    simp [h,z]

private theorem failed_diag (J : ℝ) (F : Region L) (s : Config L) :
    (failedSource J F).total s s = 0 := by
  simp only [total,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j ∈ F <;> simp [failedSource,select,hopping,h,cutBond_zero_diag]

private theorem failed_clear (J : ℝ) (F : Region L) (i : Fin L)
    (clear : ∀ I ∈ firstFootprints F, ¬NearHull i I)
    {s t : Config L} (flip : s i ≠ t i) : (failedSource J F).total s t=0 := by
  simp only [total,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j ∈ F
  · have outside : i ∉ ball j 1 := by
      intro inside
      have hi : i ∈ ball j 6 := by simp [ball] at inside ⊢; omega
      exact clear _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,h,rfl⟩))
        ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_add_right ..,Nat.le_add_right ..⟩⟩
    exact HeavyTail.apply_eq_zero_of_commute_z _ i
      (((failedSource J F).supported j) i outside (pauli 2)).symm s t flip
  · simp [failedSource,select,h]

private def k := 4*Real.exp 1*generatorCost 1 1/(4-1)
private def b := 6*Real.exp (4*3)
/-- A universal coefficient for the first nonzero remainder. -/
def massConstant := 4*b*k
private def slopeConstant := 256*b*k

private theorem kpos : 0 < k := by unfold k generatorCost; positivity
private theorem bpos : 0 < b := by unfold b; positivity

theorem massConstant_pos : 0 < massConstant := by
  unfold massConstant
  exact mul_pos (mul_pos (by norm_num) bpos) kpos

/-- Uniform in the interaction strength Δ and chain length. -/
private theorem scaled_sweep :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {J x : ℝ}, 0 < x → x ≤ δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ),
      let R := sweepTail (L:=L) J Δ x
      (∀ ω, rotated J Δ x ω =
        boxHam 0 Δ ω 0 L+(failedSource J (failedMask J Δ x L ω)).total+(R ω).total) ∧
      (∀ ω, (R ω).Bounded 0 (massConstant*x^3)) ∧
      FieldControl Δ (hulls (L:=L) J Δ x) (fun ω s => ((rotated J Δ x ω) s s).re) (slopeConstant*x^2) ∧
      slopeConstant*x^2 ≤ 1 ∧ RemainderResponse (hulls J Δ x) R 1 (slopeConstant*x^2) ∧
      ∀ ω, (R ω).Intervals ∧ (R ω).Bounded 1 (massConstant*x^3) := by
  have hk := kpos
  have hb := bpos
  have hs : 0 < slopeConstant := by unfold slopeConstant; positivity
  refine ⟨min (1/1056) (min (1/(2*k)) (1/slopeConstant)),lt_min (by norm_num)
    (lt_min (by positivity) (by positivity)),?_⟩
  intro J x hx hδ hJ Δ L R
  have x₁ : x ≤ 1/1056 := hδ.trans (min_le_left ..)
  have x₂ := hδ.trans (min_le_right ..)
  have qsmall : k*x ≤ 1/2 := by
    have z := (le_div_iff₀ (show 0<2*k by positivity)).mp (x₂.trans (min_le_left ..))
    linarith
  have cost : 4*Real.exp 1*generatorCost J x/(4-1) = k*x := by
    unfold k generatorCost
    rw [hJ,abs_one]
    field_simp
  have cut : 1056*|J| ≤ x := by
    rw [hJ]; nlinarith only [mul_le_mul_of_nonneg_right x₁ hx.le]
  have raw := regular_bare_sweep (L:=L) (Δ:=Δ) hx cut (hulls J Δ x)
    (failedMask_eq_on_clear J Δ x) (by rw [cost]; linarith)
  have den : 0 < 1-k*x := by linarith
  have mb : 2*(b*x^2*(k*x)/(1-k*x)) ≤ massConstant*x^3 := by
    rw [← mul_div_assoc,div_le_iff₀ den]
    unfold massConstant
    nlinarith only [mul_le_mul_of_nonneg_left qsmall (show 0 ≤ 4*b*k*x^3 by positivity)]
  have sb : (8/(x/8))*(b*x^2)*(k*x/(1-k*x)^2) ≤ slopeConstant*x^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos den)]
    have denBound := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (show 1/2 ≤ 1-k*x by linarith) 2
    have lower := mul_le_mul_of_nonneg_left denBound (show 0 ≤ slopeConstant*x^2 by positivity)
    refine le_trans ?_ lower
    unfold slopeConstant
    apply le_of_eq
    field_simp
    norm_num
  have rr := raw.2.2.install_diagonal (by norm_num) (fun ω s => bareEnergy Δ ω 0 L s)
    (measurable_bareEnergy Δ 0) (fun i => measurable_mask_property J Δ x
      (fun F : Region L => ∀ I ∈ firstFootprints F, ¬NearHull i I))
  have diagEq : (fun ω s => ((rotated J Δ x ω) s s).re) =
      fun ω s => bareEnergy Δ ω 0 L s+((R ω).total s s).re := by
    funext ω s
    rw [show rotated J Δ x ω = _ from raw.1 ω,Matrix.add_apply,Matrix.add_apply,
      boxHam_zero_diagonal,Matrix.diagonal_apply_eq,failed_diag,add_zero,Complex.add_re,Complex.ofReal_re]
  refine ⟨raw.1,?_,?_,?_,?_,?_⟩
  · intro ω i
    apply (((raw.2.1 ω).2.weaken (by norm_num : (0:ℝ)≤1)) i).trans
    simpa only [cost,hJ,b] using mb
  · rw [diagEq]
    exact ⟨rr.measurable,rr.clear_measurable,fun i s ω z w hz hw => (rr.secant i s ω z w hz hw).trans
      (mul_le_mul_of_nonneg_right (by simpa only [cost,hJ,b] using sb) (by positivity))⟩
  · have z := (le_div_iff₀ hs).mp (x₂.trans (min_le_right ..))
    nlinarith only [mul_le_mul_of_nonneg_right z hx.le,x₁]
  · exact ⟨raw.2.2.region_measurable,raw.2.2.term_measurable,
      fun i ω z w hz hw => (raw.2.2.secant i ω z w hz hw).trans
        (mul_le_mul_of_nonneg_right (by simpa only [cost,hJ,b] using sb) (by positivity))⟩

  · intro ω
    exact ⟨(raw.2.1 ω).1,fun i => ((raw.2.1 ω).2 i).trans (by simpa only [cost,hJ,b] using mb)⟩

theorem scaled_remainder :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {J x : ℝ}, 0 < x → x ≤ δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ) (ω : Disorder),
      rotated J Δ x ω = boxHam 0 Δ ω 0 L+(failedSource J (failedMask J Δ x L ω)).total+
        (sweepTail J Δ x ω).total ∧
      (sweepTail (L:=L) J Δ x ω).Intervals ∧ (sweepTail (L:=L) J Δ x ω).Bounded 1 (massConstant*x^3) := by
  obtain ⟨δ,hδ,run⟩ := scaled_sweep
  exact ⟨δ,hδ,fun hx sm hJ Δ L ω =>
    ⟨(run hx sm hJ Δ L).1 ω,(run hx sm hJ Δ L).2.2.2.2.2 ω⟩⟩

/-- Supportwise response of the actual installed diagonal of the first
global sweep. The same universal K works for all volumes and Δ. -/
theorem scaled_diagonal_response :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ {J x : ℝ}, 0 < x → x ≤ δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ),
      K*x^2 ≤ 1 ∧ RemainderResponse (hulls J Δ x) (sweepTail (L:=L) J Δ x) 1 (K*x^2) ∧
      ∀ ω (s : Config L), ((rotated J Δ x ω) s s).re=
        bareEnergy Δ ω 0 L s+(sweepTail J Δ x ω).energy s := by
  obtain ⟨δ,hδ,run⟩ := scaled_sweep
  have bp := bpos
  have kp := kpos
  refine ⟨δ,slopeConstant,hδ,by unfold slopeConstant; positivity,?_⟩
  intro J x hx sm hop Δ L
  obtain ⟨identity,_,_,cap,resp,_⟩ := run hx sm hop Δ L
  refine ⟨cap,resp,?_⟩
  intro ω s
  rw [identity,Matrix.add_apply,Matrix.add_apply,boxHam_zero_diagonal,Matrix.diagonal_apply_eq,
    failed_diag,add_zero,Complex.add_re,Complex.ofReal_re]
  simp [energy,total,Matrix.sum_apply,Complex.re_sum]

/-- Specific matrix entry used in the physical next ratio test. -/
def fails (J Δ x : ℝ) (s t : Config L) (ω : Disorder) : Prop :=
  let Y := rotated J Δ x ω
  x^2 * |(Y s s).re - (Y t t).re| < ‖Y s t‖

/-- One common cubic entry bound for every transition with a clear flipped
site, including transitions with arbitrarily many common spectators. -/
theorem clear_entry_bound :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ}, 0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ)
      (L : ℕ) (i : Fin L) (s t : Config L) (ω : Disorder), s i≠t i →
      (∀ I∈hulls J Δ x ω, ¬NearHull i I) → ‖rotated J Δ x ω s t‖ ≤ massConstant*x^3 := by
  obtain ⟨δ,hδ,run⟩ := scaled_sweep
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L i s t ω flip clear
  obtain ⟨identity,mass,_⟩ := run hx sm hop Δ L
  have ne : s≠t := fun eq => flip (congrFun eq i)
  rw [identity,Matrix.add_apply,Matrix.add_apply,boxHam_zero_diagonal,
    Matrix.diagonal_apply_ne _ ne,failed_clear J _ i clear flip,zero_add,zero_add]
  exact entry_bound _ (mass ω) i flip

/-- On a clear flipped field, the event is for the full residual entry and
the full post-rotation diagonal. A field-independent prior event costs its
own probability as a factor. -/
theorem clear_physical_ratio_law :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {J x : ℝ}, 0 < x → x ≤ δ → |J|=x^2 → ∀ (Δ : ℝ)
      (L : ℕ) (i : Fin L) (s t : Config L), s i≠t i → ∀ {P : Set Disorder},
      MeasurableSet P → (∀ ω z, Function.update ω i.val z ∈ P ↔ ω ∈ P) →
      law (P ∩ {ω | (∀ I ∈ hulls J Δ x ω, ¬NearHull i I) ∧ fails J Δ x s t ω}) ≤
        law P * ENNReal.ofReal (massConstant*x) := by
  obtain ⟨δ,hδ,run⟩ := scaled_sweep
  refine ⟨δ,hδ,?_⟩
  intro J x hx small hop Δ L i s t flip P meas fresh
  obtain ⟨identity,mass,fields,slope,_⟩ := run hx small hop Δ L
  apply (measure_mono ?_).trans (fields.law_window slope i flip 0 (massConstant*x) meas fresh)
  rintro ω ⟨prior,clear,fail⟩
  refine ⟨prior,clear,?_⟩
  have ne : s≠t := fun eq => flip (congrFun eq i)
  have same : (rotated J Δ x ω) s t=(sweepTail J Δ x ω).total s t := by
    rw [identity,Matrix.add_apply,Matrix.add_apply,boxHam_zero_diagonal,
      Matrix.diagonal_apply_ne _ ne,failed_clear J _ i clear flip,zero_add,zero_add]
  have bound := entry_bound _ (mass ω) i flip
  change x^2*|((rotated J Δ x ω) s s).re-((rotated J Δ x ω) t t).re| < _ at fail
  rw [same] at fail
  simp only [sub_zero]
  nlinarith only [fail.trans_le bound,sq_pos_of_pos hx]


private theorem bare_local (Δ : ℝ) (ω : Disorder) (c : Fin L) (r : ℕ) :
    LocalEnergyDifferences (bareEnergy Δ ω 0 L) (ball c r) (ball c (r+4)) := by
  let D := physical 0 Δ ω 0 L
  have eq : (D.short 4).energy = bareEnergy Δ ω 0 L := by
    funext s
    have sz (j : Fin L) : (D.region j).card<4 := (MFI.card_ball_le j 1).trans_lt (by decide)
    change _ = (D.total s s).re
    simp [energy,short,select,sz,total,Matrix.sum_apply]
  rw [← eq]
  exact D.short_local (intervals_of_balls id (fun _ => 1) (fun _ => rfl)) c r 4

/-- This event permits arbitrary common spectator spins outside the flip ball.
One clear flipped site suffices even when failed bonds elsewhere were retained. -/
def ballFailure (J Δ x : ℝ) (c : Fin L) (r : ℕ) : Set Disorder :=
  {ω | ∃ s t : Config L, (∀ j ∉ ball c r, s j=t j) ∧ fails J Δ x s t ω ∧
    ∃ i ∈ ball c r, s i ≠ t i ∧ ∀ I ∈ hulls J Δ x ω, ¬NearHull i I}

/-- Price of the finite bare comparison menu, including its collar of spin labels. -/
def ballCharge (x : ℝ) (c : Fin L) (r : ℕ) :=
  (2:ℝ≥0∞)^((ball c (r+4)).card+(ball c r).card) *
    ENNReal.ofReal ((massConstant*x+2*((ball c r).card*(massConstant*x^3)))/2)

/-- Freeze spectators in any spin collar sufficient to evaluate the bare gap.
Only the flipped fields enter the resulting comparison event. -/
theorem bare_menu_envelope (Δ ε : ℝ) (F W : Region L) (inside : F ⊆ W)
    (locality : ∀ ω, LocalEnergyDifferences (bareEnergy Δ ω 0 L) F W) :
    ∃ B : Set Disorder, {ω | ∃ s t : Config L, (∀ j∉F,s j=t j) ∧
      (∃ i∈F,s i≠t i) ∧ |bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t|≤ε} ⊆ B ∧
      MeasurableSet B ∧ (∀ ω ν : Disorder, (∀ i∈F,ω i.val=ν i.val) → (ω∈B ↔ ν∈B)) ∧
      ∀ {P : Set Disorder}, MeasurableSet P →
        (∀ i∈F,∀ ω z,Function.update ω i.val z∈P ↔ ω∈P) →
        law (P∩B) ≤ law P*((2:ℝ≥0∞)^(W.card+F.card)*ENNReal.ofReal (ε/2)) := by
  classical
  let e := fun ω => bareEnergy Δ ω 0 L
  let Pair := (W → Fin 2) × (F → Fin 2)
  let left (a : Pair) (i : Fin L) := if hi : i∈W then a.1 ⟨i,hi⟩ else 0
  let right (a : Pair) (i : Fin L) := if hi : i∈F then a.2 ⟨i,hi⟩ else left a i
  let event (a : Pair) : Set Disorder := {ω | (∃ i∈F, left a i ≠ right a i) ∧
    |e ω (left a)-e ω (right a)| ≤ ε}
  refine ⟨⋃ a, event a,?_,?_,?_,?_⟩
  · rintro ω ⟨s,t,agree,⟨i,hi,flip⟩,wide⟩
    let a : Pair := (fun j => s j.val,fun j => t j.val)
    have ls : left a=splice W s 0 := by
      funext j
      by_cases hj : j∈W <;> simp [left,a,splice,hj]
    have rt : right a=splice W t 0 := by
      funext j
      by_cases hj : j∈F
      · simp [right,a,splice,hj,inside hj]
      · by_cases hw : j∈W <;> simp [right,left,a,splice,hj,hw,agree j hj]
    apply Set.mem_iUnion.mpr
    refine ⟨a,⟨i,hi,?_⟩,?_⟩
    · simpa [left,right,show i∈F from hi,inside hi,a] using flip
    · rw [ls,rt,← locality ω s t agree 0]; exact wide
  · apply MeasurableSet.iUnion; intro a
    exact (MeasurableSet.const _).inter (measurableSet_le
      ((measurable_bareEnergy Δ 0 _).sub (measurable_bareEnergy Δ 0 _)).abs measurable_const)
  · intro ω ω' same
    simp only [Set.mem_iUnion]
    have eq (a : Pair) : e ω (left a)-e ω (right a)=e ω' (left a)-e ω' (right a) := by
      dsimp only [e]
      rw [bareEnergy_gap_affine Δ ω,bareEnergy_gap_affine Δ ω']
      congr 3
      funext j
      by_cases hj : j∈F
      · simp [same j hj]
      · simp [bareGapCoefficient,right,hj]
    simp only [event,Set.mem_ofPred_eq,eq]
  · intro P mp fresh
    have each (a : Pair) : law (P ∩ event a) ≤ law P * ENNReal.ofReal (ε/2) := by
      by_cases active : ∃ i∈F, left a i ≠ right a i
      · obtain ⟨i,hi,flip⟩ := active
        have ctl := bareFields Δ (fun _ => (∅ : Hulls L)) (le_refl (0:ℝ)) (by simp)
        have lawBare := ctl.sharp_law_window (by norm_num) i flip 0 ε mp (fresh i hi)
        simp only [sub_zero] at lawBare
        apply (measure_mono ?_).trans lawBare
        rintro ω ⟨prior,_,hit⟩
        exact ⟨prior,by simp,by simpa only [e,sub_zero] using hit⟩
      · have z : P ∩ event a=∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => active h.2.1
        simp [z]
    rw [Set.inter_iUnion]
    refine (measure_iUnion_fintype_le ..).trans ((Finset.sum_le_sum fun a _ => each a).trans_eq ?_)
    have count : Fintype.card Pair=2^(W.card+F.card) := by simp [Pair,pow_add]
    rw [Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    ac_rfl

/-- The finite bare menu dominates the full rotated-entry event, but as a
function of disorder it only reads the flip ball. Common spectator fields
cancel in every fixed menu gap. The conditional bill holds for any prior
event invariant under resampling the ball's fields. -/
theorem ball_failure_envelope :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {J x : ℝ}, 0 < x → x ≤ δ → |J|=x^2 → ∀ (Δ : ℝ)
      (L : ℕ) (c : Fin L) (r : ℕ), ∃ B : Set Disorder,
      ballFailure J Δ x c r ⊆ B ∧ MeasurableSet B ∧
      (∀ ω ω' : Disorder, (∀ i ∈ ball c r, ω i.val=ω' i.val) → (ω∈B ↔ ω'∈B)) ∧
      ∀ {P : Set Disorder}, MeasurableSet P →
        (∀ i ∈ ball c r, ∀ ω z, Function.update ω i.val z ∈ P ↔ ω ∈ P) →
        law (P ∩ B) ≤ law P * ballCharge x c r := by
  classical
  obtain ⟨δ,hδ,run⟩ := scaled_sweep
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L c r
  let F := ball c r
  let W := ball c (r+4)
  obtain ⟨identity,mass,_,_⟩ := run hx sm hop Δ L
  let R := sweepTail (L:=L) J Δ x
  let ε := massConstant*x + 2*(F.card*(massConstant*x^3))
  let e := fun ω => bareEnergy Δ ω 0 L
  obtain ⟨B,sub,mb,loc,pr⟩ := bare_menu_envelope Δ ε F W
    (fun j hj => by simp [F,W,ball] at hj ⊢; omega) (fun ω => bare_local Δ ω c r)
  refine ⟨B,?_,mb,loc,pr⟩
  · rintro ω ⟨s,t,agree,fail,i,hi,flip,clear⟩
    have ne : s≠t := fun eq => flip (congrFun eq i)
    have off : (rotated J Δ x ω) s t=(R ω).total s t := by
      rw [identity,Matrix.add_apply,Matrix.add_apply,boxHam_zero_diagonal,
        Matrix.diagonal_apply_ne _ ne,failed_clear J _ i clear flip,zero_add,zero_add]
    have diag (v : Config L) : ((rotated J Δ x ω) v v).re=e ω v+(R ω).energy v := by
      rw [identity,Matrix.add_apply,Matrix.add_apply,boxHam_zero_diagonal,Matrix.diagonal_apply_eq,
        failed_diag,add_zero,Complex.add_re,Complex.ofReal_re]
      simp [R,energy,total,Matrix.sum_apply,Complex.re_sum,e]
    change x^2*|((rotated J Δ x ω) s s).re-((rotated J Δ x ω) t t).re| < _ at fail
    rw [off,diag,diag,add_sub_add_comm] at fail
    have bound := entry_bound _ (mass ω) i flip
    have near : |(e ω s-e ω t)+((R ω).energy s-(R ω).energy t)| ≤ massConstant*x := by
      nlinarith only [fail.trans_le bound,sq_pos_of_pos hx]
    have d := energy_difference_le (mass ω) (F:=F) agree
    have wide : |e ω s-e ω t| ≤ ε := by
      have z := abs_sub ((e ω s-e ω t)+((R ω).energy s-(R ω).energy t)) ((R ω).energy s-(R ω).energy t)
      rw [add_sub_cancel_right] at z
      exact z.trans (add_le_add near d)
    exact sub ⟨s,t,agree,⟨i,hi,flip⟩,wide⟩

/-- At every volume, the union over all physical labels and every common
spectator configuration costs only patterns on the ball and its four-site
collar. For fixed r its probability is O(√|J|), with the next ratio cap
|J|. The second term pays the full long-range diagonal spectator dependence. -/
theorem ball_failure_law :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {J x : ℝ}, 0 < x → x ≤ δ → |J|=x^2 → ∀ (Δ : ℝ)
      (L : ℕ) (c : Fin L) (r : ℕ) {P : Set Disorder}, MeasurableSet P →
      (∀ i ∈ ball c r, ∀ ω z, Function.update ω i.val z ∈ P ↔ ω ∈ P) →
      let F := ball c r
      let W := ball c (r+4)
      law (P ∩ ballFailure J Δ x c r) ≤ law P * ((2:ℝ≥0∞)^(W.card+F.card) *
        ENNReal.ofReal ((massConstant*x + 2*(F.card*(massConstant*x^3)))/2)) := by
  obtain ⟨δ,hδ,run⟩ := ball_failure_envelope
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L c r P mp fresh
  obtain ⟨B,sub,_,_,bill⟩ := run hx sm hop Δ L c r
  exact (measure_mono (Set.inter_subset_inter_right _ sub)).trans (bill mp fresh)

end BoundedMBL.PhysicalRatioLookahead
