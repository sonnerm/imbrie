import imbrie.ext.bounded_mbl.FirstScaleHulls
import imbrie.ext.bounded_mbl.IslandLaw

/-! # Annealed transport cost of the guarded first-scale islands -/

open MBL Matrix MeasureTheory MBL.Imbrie
open scoped ENNReal
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ}

theorem guarded_island_radius_of_box_bound {J Δ g : ℝ} (boxes : FirstBoxBound J Δ g)
    (i : Fin L) (m : ℕ) :
    law {ω | let c := islandPartition (failedMask J Δ g L ω)
             ¬ HeavyTail.blockSites c (c.index i) ⊆ ball i (3*m)} ≤
        2*(ENNReal.ofReal (3*firstBondRate))^m := by
  let F := failedMask J Δ g L
  let bad := fun a : ℕ => {ω | ∃ j ∈ F ω, j.val=a}
  have cost := law_block_radius_of_defects (show 1<3 by decide)
    (fun ω => islandPartition (F ω)) bad (ENNReal.ofReal firstBondRate)
    (fun S => mark_law_of_box_bound boxes S) (by
      intro ω p h he
      have miss : ¬islandCut (F ω) (p+1) := fun cut => (islandPartition_cuts _ _ h).mpr cut he
      simp only [islandCut,not_forall,not_or,not_lt] at miss
      obtain ⟨j,hj,_,lo,hi⟩ := miss
      exact ⟨⟨j.val-p,by omega⟩,j,hj,by dsimp; omega⟩) i m
  simpa only [Nat.cast_ofNat,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_ofNat] using cost

theorem guarded_island_radius {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν)
    (i : Fin L) (m : ℕ) :
    law {ω | let c := islandPartition (failedMask J Δ (firstGap ν C) L ω)
             ¬ HeavyTail.blockSites c (c.index i) ⊆ ball i (3*m)} ≤
        2*(ENNReal.ofReal (3*firstBondRate))^m :=
  guarded_island_radius_of_box_bound (firstBoxBound_of_lla lla hν) i m

/-- A size bin at a marked site costs one geometric factor per three
sites, and a linear number of possible left endpoints. -/
theorem guarded_island_size_bin {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν)
    (i : Fin L) (m : ℕ) :
    let n := fun ω => let c := islandPartition (failedMask J Δ (firstGap ν C) L ω)
                      c.blocksFun (c.index i)
    law {ω | 3*m+2 ≤ n ω ∧ n ω ≤ 3*m+4} ≤
      ENNReal.ofReal (6*m+9) * (2*(ENNReal.ofReal (3*firstBondRate))^m) := by
  intro n
  let c := fun ω => islandPartition (failedMask J Δ (firstGap ν C) L ω)
  let bad := fun j : Fin L => {ω | ¬HeavyTail.blockSites (c ω) ((c ω).index j) ⊆ ball j (3*m)}
  have incl : {ω | 3*m+2 ≤ n ω ∧ n ω ≤ 3*m+4} ⊆ ⋃ j ∈ ball i (3*m+4),bad j := by
    rintro ω ⟨lo,hi⟩
    let b := (c ω).index i
    let a := (c ω).sizeUpTo b
    have right : a+n ω≤L := by change _+(c ω).blocksFun b≤L; rw [← (c ω).sizeUpTo_succ']; exact (c ω).sizeUpTo_le _
    let x : Fin L := ⟨a,by omega⟩
    let y : Fin L := ⟨a+3*m+1,by omega⟩
    have xx : (c ω).index x=b := (HeavyTail.index_eq_iff _ _ _).mpr ⟨le_rfl,by change a<a+n ω; omega⟩
    have yy : (c ω).index y=b := (HeavyTail.index_eq_iff _ _ _).mpr ⟨by dsimp [a,y]; omega,by change a+3*m+1<a+n ω; omega⟩
    have ii : a ≤ i.val ∧ i.val<a+n ω := (HeavyTail.index_eq_iff _ _ _).mp rfl
    refine Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
    · simp [ball,x]; omega
    · intro sub
      have far := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,yy.trans xx.symm⟩)
      simp [ball,x,y] at far
  apply (measure_mono incl).trans ((measure_biUnion_finset_le ..).trans _)
  calc
    _ ≤ ∑ _j ∈ ball i (3*m+4), 2*(ENNReal.ofReal (3*firstBondRate))^m :=
      Finset.sum_le_sum fun j _ => guarded_island_radius lla hν j m
    _ = ((ball i (3*m+4)).card:ℝ≥0∞)*(2*(ENNReal.ofReal (3*firstBondRate))^m) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      exact_mod_cast (by have := MFI.card_ball_le i (3*m+4); omega : (ball i (3*m+4)).card ≤ 6*m+9)

/-- The factor exp(2n) spends six units of exponential rate per three-site
witness. The gap parameter pays the thirteen-color loss before this test. -/
theorem guarded_transport_exponent (ν C : ℝ) (hν : 0<ν) :
    (firstGap ν C)^ν*(1+|C|)^13=firstBondRate^13 ∧
      3*Real.exp 6*firstBondRate < 1 := by
  constructor
  · rw [firstGap,Real.rpow_inv_rpow (by unfold firstBondRate; positivity) hν.ne']; field_simp
  · unfold firstBondRate
    rw [mul_one_div]; apply (div_lt_one (by positivity)).mpr
    have e := Real.exp_le_exp.mpr (by norm_num : (6:ℝ) ≤ 80)
    linarith only [e,Real.exp_pos (80:ℝ)]

/-- A volume-independent summable majorant for the transport fee times
the probability of each guarded-island size bin. -/
theorem guarded_transport_summable {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν) (i : Fin L) :
    let n := fun ω => let c := islandPartition (failedMask J Δ (firstGap ν C) L ω)
                      c.blocksFun (c.index i)
    Summable fun m : ℕ => Real.exp (2*(3*m+4))*((6*m+9)*
      (law {ω | 3*m+2 ≤ n ω ∧ n ω ≤ 3*m+4}).toReal) := by
  intro n
  let r := 3*Real.exp 6*firstBondRate
  have pos : 0≤firstBondRate := by unfold firstBondRate; positivity
  have norm : ‖r‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [r]; positivity)]; exact (guarded_transport_exponent ν C hν).2
  have h0 := summable_geometric_of_norm_lt_one norm
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 norm
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 norm
  have sum : Summable fun m : ℕ => (2*Real.exp 8)*(6*m+9)^2*r^m := by
    convert (((h2.mul_left 36).add (h1.mul_left 108)).add (h0.mul_left 81)).mul_left (2*Real.exp 8) using 1
    ext m; simp only [pow_one]; ring
  apply Summable.of_nonneg_of_le (fun m => by positivity) _ sum
  intro m
  have bd := ENNReal.toReal_mono (by finiteness) (guarded_island_size_bin lla hν i m)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤6*m+9),
    ENNReal.toReal_ofReal (show 0≤3*firstBondRate by positivity)] at bd
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bd (by positivity)) (Real.exp_pos _).le).trans_eq
  rw [show (2*(3*(m:ℝ)+4))=8+m*6 by ring,Real.exp_add,Real.exp_nat_mul]
  dsimp [r]; rw [mul_pow,mul_pow]; ring

end BoundedMBL
