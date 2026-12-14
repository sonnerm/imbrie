import imbrie.ext.bounded_mbl.OrbitalJacobi
import Mathlib.Data.Nat.Choose.Bounds

/-! # Exponentially weighted absolute hopping rows in the physical orbital frame -/

open MBL Matrix Anderson MeasureTheory MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation
variable {L n : ℕ}

def changedSites (s t : Config L) := Finset.univ.filter fun i => s i ≠ t i

/-- Radius of all changed occupations about the marked orbital. -/
def changeRadius (x : Fin L) (s t : Config L) := (changedSites s t).sup fun y => Nat.dist x.val y.val

private theorem card_few_changes (s : Config L) (W : Finset (Fin L)) (T : Finset (Config L))
    (inside : ∀ t∈T, changedSites s t ⊆ W) (few : ∀ t∈T, (changedSites s t).card ≤ 4) :
    T.card ≤ 5*(W.card+1)^4 := by
  classical
  let P := (Finset.range 5).biUnion fun k => W.powersetCard k
  have inj : Function.Injective (changedSites s) := by
    intro t u eq
    funext i
    have h : s i≠t i ↔ s i≠u i := by
      simpa only [changedSites,Finset.mem_filter,Finset.mem_univ,true_and] using
        (show i∈changedSites s t ↔ i∈changedSites s u from eq ▸ Iff.rfl)
    generalize s i=a, t i=b, u i=c at h ⊢
    omega
  have size : T.card ≤ P.card := Finset.card_le_card_of_injOn _ (fun t ht =>
    Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le (few t ht)),
      Finset.mem_powersetCard.mpr ⟨inside t ht,rfl⟩⟩) inj.injOn
  refine size.trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _k ∈ Finset.range 5,(W.card+1)^4 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (by omega : W.card≤W.card+1) k).trans
        (Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hk; omega)))
    _ = _ := by simp

theorem tail_mean_small (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (x : Fin (n+1)) (r : ℕ) :
    (∫ ω,orbitalTail J x r ω ∂law) ≤
      8*Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*(3/4:ℝ)^r := by
  let K := Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)
  have nn : 0≤K := Real.sqrt_nonneg _
  unfold orbitalTail
  rw [integral_finsetSum _ (fun k _ => integrable_amplitude J x k)]
  have le := Finset.sum_le_sum (s := outside x r) (g := fun k => K*(3/4:ℝ)^Nat.dist x.val k.val)
    fun k hk => by
      have far := (Finset.mem_filter.mp hk).2
      have ne : x≠k := by rintro rfl; simp at far
      exact mean_orbital_amplitude_off J hJ small x k ne
  rw [← Finset.mul_sum] at le
  have sub : outside x r ⊆ Finset.univ.filter (fun k : Fin (n+1) => r≤Nat.dist x.val k.val) :=
    fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.le⟩
  have geom := geometric_far (by norm_num : (0:ℝ)≤3/4) (by norm_num) x r
  refine le.trans ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => by positivity)).trans geom) nn).trans_eq ?_)
  change K*_ = 8*K*_
  ring

private theorem pair_majorant (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (x y : Fin (n+1)) :
    let j := Nat.dist x.val y.val / 4
    ∃ M : Disorder → ℝ, Measurable M ∧ Integrable M law ∧ (∀ ω,0≤M ω) ∧
      (∀ ω (s t : Config (n+1)), s x≠t x → s y≠t y → ‖(orbitalStart J Δ ω (n+1)).matrix s t‖ ≤ M ω) ∧
      (∫ ω,M ω ∂law) ≤ 2*flipScale J Δ*(3/4:ℝ)^j := by
  intro j
  by_cases zero : j=0
  · obtain ⟨M,me,mi,dom,avg⟩ := free_frame_single_flip_law J Δ hJ small x
    refine ⟨M,me,mi,fun ω => (norm_nonneg _).trans (dom ω),?_,?_⟩
    · intro ω s t hx _
      have h := entry_le_norm (flipPart x (orbitalStart J Δ ω (n+1)).matrix) s t
      rw [flipPart_apply,ite_eq_right hx] at h
      exact h.trans (dom ω)
    · have nn : 0≤flipScale J Δ := by unfold flipScale; positivity
      rw [zero,pow_zero,mul_one]
      linarith
  · have far : 2*j+1 < Nat.dist x.val y.val := by dsimp only [j] at *; omega
    let M (ω : Disorder) := 4*|Δ| *(orbitalTail J x j ω+orbitalTail J y j ω)
    have me (i : Fin (n+1)) : Measurable (orbitalTail J i j) :=
      Finset.measurable_fun_sum _ fun k _ => measurable_amplitude J i k
    have mi (i : Fin (n+1)) : Integrable (orbitalTail J i j) law :=
      integrable_finsetSum _ fun k _ => integrable_amplitude J i k
    have dom ω := exact_frame_bound J Δ hJ ω x y j far
    refine ⟨M,measurable_const.mul ((me x).add (me y)),((mi x).add (mi y)).const_mul _,
      fun ω => (norm_nonneg _).trans (dom ω),?_,?_⟩
    · intro ω s t hx hy
      have h := entry_le_norm (flipPart x (flipPart y (orbitalStart J Δ ω (n+1)).matrix)) s t
      simp only [flipPart_apply,ite_eq_right hx,ite_eq_right hy] at h
      exact h.trans (dom ω)
    · unfold M
      rw [integral_const_mul,integral_add (mi x) (mi y)]
      refine (mul_le_mul_of_nonneg_left (add_le_add (tail_mean_small J hJ small x j)
        (tail_mean_small J hJ small y j)) (by positivity)).trans_eq ?_
      unfold flipScale
      ring

/-- The sum over all outgoing channels flipping x, weighted by the most
distant changed occupation. -/
def weightedFlipRowWith (base : ℝ) (X : Op L) (x : Fin L) (s : Config L) :=
  ∑ t ∈ Finset.univ.filter (fun t : Config L => s x≠t x),
    base^(changeRadius x s t / 4)*‖X s t‖

def weightedFlipRow (X : Op L) (x : Fin L) (s : Config L) :=
  weightedFlipRowWith (9/8) X x s

theorem in_radius_ball (x y : Fin L) {r : ℕ} (h : Nat.dist x.val y.val ≤ r) :
    y∈ball x r := by
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dist] at h ⊢
  omega

private def shellCount (j : ℕ) : ℝ := 5*(8*((j:ℝ)+1))^4

private theorem weighted_row_bound (base : ℝ) (hbase : 0≤base) (X : Op L) (x : Fin L) (M : Fin L → ℝ)
    (nn : ∀ y, 0≤M y) (four : ∀ s t, 4 < hammingDist s t → X s t=0)
    (dom : ∀ y (s t : Config L), s x≠t x → s y≠t y → ‖X s t‖≤M y) (s : Config L) :
    weightedFlipRowWith base X x s ≤ ∑ y : Fin L,
      shellCount (Nat.dist x.val y.val/4)*base^(Nat.dist x.val y.val/4)*M y := by
  classical
  let A := Finset.univ.filter (fun t : Config L => s x≠t x)
  let T := A.filter fun t => (changedSites s t).card≤4
  let f (t : Config L) := base^(changeRadius x s t/4)*‖X s t‖
  have drop : weightedFlipRowWith base X x s = ∑ t∈T,f t := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht out
    have far : 4 < (changedSites s t).card := lt_of_not_ge fun h => out (Finset.mem_filter.mpr ⟨ht,h⟩)
    simp [f,four s t far]
  let pick (t : Config L) := if h : (changedSites s t).Nonempty then
    (Finset.exists_mem_eq_sup _ h (fun y => Nat.dist x.val y.val)).choose else x
  have attains (t : Config L) (ht : t∈T) :
      pick t∈changedSites s t ∧ changeRadius x s t=Nat.dist x.val (pick t).val := by
    have hx := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have h : (changedSites s t).Nonempty := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    simpa only [pick,dite_eq_left h,changeRadius] using
      (Finset.exists_mem_eq_sup _ h (fun y => Nat.dist x.val y.val)).choose_spec
  rw [drop,← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin L)))
    (g := pick) (fun _ _ => Finset.mem_univ _) f]
  apply Finset.sum_le_sum
  intro y _
  let j := Nat.dist x.val y.val/4
  let F := T.filter fun t => pick t=y
  let W := ball x (4*j+3)
  have props (t : Config L) (ht : t∈F) :
      s x≠t x ∧ s y≠t y ∧ changeRadius x s t=Nat.dist x.val y.val := by
    obtain ⟨hT,eq⟩ := Finset.mem_filter.mp ht
    obtain ⟨hy,rad⟩ := attains t hT
    rw [eq] at hy rad
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2,(Finset.mem_filter.mp hy).2,rad⟩
  have inside (t : Config L) (ht : t∈F) : changedSites s t ⊆ W := by
    intro k hk
    have le : Nat.dist x.val k.val ≤ changeRadius x s t := Finset.le_sup (f := fun z => Nat.dist x.val z.val) hk
    rw [(props t ht).2.2] at le
    exact in_radius_ball x k (by dsimp only [j]; omega)
  have card := card_few_changes s W F inside (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2)
  have rb := MFI.card_ball_le x (4*j+3)
  have cnt : (F.card:ℝ) ≤ shellCount j := by
    unfold shellCount
    exact_mod_cast card.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by dsimp only [W]; omega) 4))
  change ∑ t∈F,f t ≤ shellCount j*base^j*M y
  calc
    _ ≤ ∑ _t∈F,base^j*M y := by
      refine Finset.sum_le_sum fun t ht => ?_
      obtain ⟨hx,hy,rad⟩ := props t ht
      dsimp only [f]
      rw [rad]
      exact mul_le_mul_of_nonneg_left (dom y s t hx hy) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_right cnt (mul_nonneg (by positivity) (nn y))

private def shellTerm (j : ℕ) : ℝ := 10*(8*((j:ℝ)+1))^5*(27/32:ℝ)^j

private theorem shell_summable : Summable shellTerm := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 5 (r := (27/32:ℝ)) (by norm_num)
  have shift := ((summable_nat_add_iff 1).mpr h).mul_left (10*8^5*(32/27:ℝ))
  refine shift.congr fun j => ?_
  simp only [shellTerm,Nat.cast_add,Nat.cast_one,pow_succ (27/32:ℝ)]
  ring

/-- Universal summable cost of the possible four-orbital destinations. -/
def orbitalRowConstant := ∑' j, shellTerm j

/-- Count four-flip destinations after the separation weight has been charged
to a two-orbital amplitude bound. -/
theorem orbital_row_of_pair_majorants (J Δ : ℝ) (x : Fin (n+1)) (base B : ℝ)
    (hbase : 0≤base) (bp : 0≤B)
    (pairs : ∀ y : Fin (n+1), ∃ P : Disorder → ℝ, Measurable P ∧ Integrable P law ∧
      (∀ ω,0≤P ω) ∧ (∀ ω (s t : Config (n+1)), s x≠t x → s y≠t y →
        ‖(orbitalStart J Δ ω (n+1)).matrix s t‖ ≤ P ω) ∧
      let j := Nat.dist x.val y.val/4
      base^j*(∫ ω,P ω ∂law) ≤ 2*B*(27/32:ℝ)^j) :
    ∃ M : Disorder → ℝ, Measurable M ∧ Integrable M law ∧
      (∀ ω s, weightedFlipRowWith base (orbitalStart J Δ ω (n+1)).matrix x s ≤ M ω) ∧
      (∫ ω,M ω ∂law) ≤ orbitalRowConstant*B := by
  classical
  choose P me mi nn dom avg using pairs
  let j (y : Fin (n+1)) := Nat.dist x.val y.val/4
  let c (y : Fin (n+1)) := shellCount (j y)*base^(j y)
  have cp y : 0≤c y := by dsimp [c,shellCount]; positivity
  refine ⟨fun ω => ∑ y,c y*P y ω,Finset.measurable_fun_sum _ (fun y _ => measurable_const.mul (me y)),
    integrable_finsetSum _ (fun y _ => (mi y).const_mul _),?_,?_⟩
  · intro ω s
    exact weighted_row_bound base hbase _ x (fun y => P y ω) (fun y => nn y ω)
      (rotated_xxz_entry_zero (rotation_dressing _) J Δ ω) (fun y => dom y ω) s
  · rw [integral_finsetSum _ (fun y _ => (mi y).const_mul _)]
    simp_rw [integral_const_mul]
    have maps (y : Fin (n+1)) (_ : y∈Finset.univ) : j y∈Finset.range (n+1) := by
      simp only [j,Finset.mem_range,Nat.dist]
      have := x.isLt
      have := y.isLt
      omega
    let cost (h : ℕ) := shellCount h*(2*B*(27/32:ℝ)^h)
    refine (Finset.sum_le_sum (s := Finset.univ) (g := fun y => cost (j y)) (fun y _ => ?_)).trans ?_
    · change shellCount (j y)*base^(j y)*_ ≤ cost (j y)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (avg y) (by dsimp [shellCount]; positivity)
    change ∑ y : Fin (n+1),cost (j y) ≤ _
    rw [← Finset.sum_fiberwise_of_maps_to maps (fun y => cost (j y))]
    calc
      _ ≤ ∑ h∈Finset.range (n+1),shellTerm h*B := by
        apply Finset.sum_le_sum
        intro h _
        let F := Finset.univ.filter fun y : Fin (n+1) => j y=h
        have sub : F ⊆ ball x (4*h+3) := by
          intro y hy
          have eq : Nat.dist x.val y.val/4=h := (Finset.mem_filter.mp hy).2
          exact in_radius_ball x y (by omega)
        have cnt : (F.card:ℝ) ≤ 8*((h:ℝ)+1) := by
          exact_mod_cast (Finset.card_le_card sub).trans ((MFI.card_ball_le x (4*h+3)).trans (by omega))
        have pos : 0≤cost h := by dsimp [cost,shellCount]; positivity
        change ∑ y∈F,cost (j y) ≤ _
        calc
          _ = ∑ _y∈F,cost h := Finset.sum_congr rfl fun y hy => congrArg cost (Finset.mem_filter.mp hy).2
          _ ≤ 8*((h:ℝ)+1)*cost h := by
            rw [Finset.sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right cnt pos
          _ = _ := by
            dsimp only [shellTerm,cost,shellCount]
            ring
      _ ≤ orbitalRowConstant*B := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (shell_summable.sum_le_tsum _ (fun j _ => by dsimp [shellTerm]; positivity)) bp

/-- One measurable envelope covers the weighted absolute row at every source.
Its mean tends to zero with the hopping, uniformly in volume and site. -/
theorem orbital_weighted_row_law (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (x : Fin (n+1)) :
    ∃ M : Disorder → ℝ, Measurable M ∧ Integrable M law ∧
      (∀ ω s, weightedFlipRow (orbitalStart J Δ ω (n+1)).matrix x s ≤ M ω) ∧
      (∫ ω,M ω ∂law) ≤ orbitalRowConstant*flipScale J Δ := by
  apply orbital_row_of_pair_majorants J Δ x (9/8) (flipScale J Δ) (by norm_num) (by unfold flipScale; positivity)
  intro y
  obtain ⟨P,me,mi,nn,dom,avg⟩ := pair_majorant J Δ hJ small x y
  refine ⟨P,me,mi,nn,dom,?_⟩
  intro j
  calc
    _ ≤ (9/8:ℝ)^j*(2*flipScale J Δ*(3/4:ℝ)^j) :=
      mul_le_mul_of_nonneg_left avg (by positivity)
    _ = _ := by rw [show (27/32:ℝ)^j=(9/8:ℝ)^j*(3/4:ℝ)^j by rw [← mul_pow]; norm_num]; ring

end BoundedMBL.FreeRotation
