import imbrie.ext.bounded_mbl.SecondBoxGeometry
import imbrie.ext.bounded_mbl.FirstScaleHulls

/-! # Exponential size estimates for the fused second-box components -/

open MBL MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ}

private def hullRate : ℝ := Real.exp (-8)/64

/-- The per-center failure rate used when the new windows have radius `R`. -/
def secondBoxHullRate (R : ℕ) : ℝ := hullRate^(4*R)

theorem secondBoxHullRate_pos (R : ℕ) : 0 < secondBoxHullRate R := by
  unfold secondBoxHullRate hullRate
  positivity

private theorem exp_four : (16:ℝ) ≤ Real.exp 4 := by
  rw [show (4:ℝ) = ((4:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  exact (by norm_num : (16:ℝ)=2^4).le.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) 4)

private theorem hullRate_one : hullRate ≤ 1 := by
  unfold hullRate
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<64),one_mul]
  exact (Real.exp_le_one_iff.mpr (by norm_num)).trans (by norm_num)

theorem secondBoxHullRate_le_one (R : ℕ) : secondBoxHullRate R ≤ 1 :=
  pow_le_one₀ (by unfold hullRate; positivity) hullRate_one

private theorem first_rate_le : firstBondRate ≤ hullRate^6 := by
  have he : (2:ℝ)^32 ≤ Real.exp 32 := by
    rw [show (32:ℝ) = ((32:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) 32
  unfold firstBondRate hullRate
  rw [div_pow,← Real.exp_nat_mul,show ((6:ℕ):ℝ)*(-8) = -48 by norm_num,
    Real.exp_neg,show (80:ℝ)=48+32 by norm_num,Real.exp_add]
  rw [show (Real.exp 48)⁻¹ / (64:ℝ)^6 = 1/(Real.exp 48*(64:ℝ)^6) by field_simp]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ = Real.exp 48 * (64:ℝ)^6 := by ring
    _ ≤ Real.exp 48 * (256*Real.exp 32) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      nlinarith only [he]
    _ = _ := by ring

/-- Prescribed dense subsets are counted using their marginal joint laws. -/
private theorem law_dense (s : Finset ℕ) (k w : ℕ) (bad : Finset ℕ → Set Disorder)
    (joint : ∀ A, law (bad A) ≤ ((ENNReal.ofReal hullRate)^w)^A.card) :
    law (⋃ A ∈ s.powerset.filter (fun A => k ≤ w*A.card), bad A) ≤
      ENNReal.ofReal ((2:ℝ)^s.card * hullRate^k) := by
  have nn : 0≤hullRate := by unfold hullRate; positivity
  let P := s.powerset.filter (fun A => k ≤ w*A.card)
  have pc : P.card ≤ 2^s.card := (Finset.card_filter_le ..).trans_eq (Finset.card_powerset _)
  refine (measure_biUnion_finset_le ..).trans ?_
  calc
    _ ≤ ∑ _A ∈ P, ENNReal.ofReal (hullRate^k) := by
      apply Finset.sum_le_sum
      intro A hA
      have ha := (Finset.mem_filter.mp hA).2
      rw [ENNReal.ofReal_pow nn]
      refine (joint A).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (bot_le : 0 ≤ ENNReal.ofReal hullRate)
        (by simpa using ENNReal.ofReal_le_ofReal hullRate_one) ha
    _ = ENNReal.ofReal ((P.card:ℝ)*hullRate^k) := by
      simp [nsmul_eq_mul, ENNReal.ofReal_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by exact_mod_cast pc) (pow_nonneg nn _))

private def blockWitness (J Δ g d : ℝ) (L p R a n : ℕ) : Set Disorder :=
  let s := Finset.Ico a (a+n)
  (⋃ A ∈ s.powerset.filter (fun A => n-1 ≤ 6*A.card), mark J Δ g L A) ∪
  (⋃ A ∈ s.powerset.filter (fun A => n-1 ≤ (4*R)*A.card), secondBoxFailures J Δ d L p A)

private theorem blockWitness_law {J Δ f g : ℝ} (p R a n : ℕ)
    (old : ∀ A, law (mark J Δ f L A) ≤ (ENNReal.ofReal firstBondRate)^A.card)
    (recent : ∀ A, law (secondBoxFailures J Δ g L p A) ≤ (ENNReal.ofReal (secondBoxHullRate R))^A.card) :
    law (blockWitness J Δ f g L p R a n) ≤ ENNReal.ofReal (2*(2:ℝ)^n*hullRate^(n-1)) := by
  unfold blockWitness
  have first (A : Finset ℕ) : law (mark J Δ f L A) ≤ ((ENNReal.ofReal hullRate)^6)^A.card := by
    refine (old A).trans (pow_le_pow_left' ?_ A.card)
    rw [← ENNReal.ofReal_pow (by unfold hullRate; positivity)]
    exact ENNReal.ofReal_le_ofReal first_rate_le
  have new (A : Finset ℕ) :
      law (secondBoxFailures J Δ g L p A) ≤ ((ENNReal.ofReal hullRate)^(4*R))^A.card := by
    rw [← ENNReal.ofReal_pow (by unfold hullRate; positivity)]
    exact recent A
  refine (measure_union_le ..).trans ((add_le_add (law_dense _ _ _ _ first) (law_dense _ _ _ _ new)).trans_eq ?_)
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left]
  rw [← ENNReal.ofReal_add (by unfold hullRate; positivity) (by unfold hullRate; positivity)]
  congr 1; ring

private theorem exists_witness {J Δ g d : ℝ} {ω : Disorder} {p R : ℕ}
    (b : Fin (secondBoxPartition (failedMask J Δ g L ω) (secondBoxMask J Δ d L p ω) R).length) :
    let c := secondBoxPartition (failedMask J Δ g L ω) (secondBoxMask J Δ d L p ω) R
    ω ∈ blockWitness J Δ g d L p R (c.sizeUpTo b) (c.blocksFun b) := by
  classical
  let F := failedMask J Δ g L ω
  let B := secondBoxMask J Δ d L p ω
  let c := secondBoxPartition F B R
  let O := F ∩ HeavyTail.blockSites c b
  let N := B ∩ HeavyTail.blockSites c b
  let a := c.sizeUpTo b
  let n := c.blocksFun b
  have total := secondBox_block_edge_count F B R b
  change n-1 ≤ 3*O.card+(2*R)*N.card at total
  have subset (S : Region L) (hS : S ⊆ HeavyTail.blockSites c b) : S.image Fin.val ⊆ Finset.Ico a (a+n) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ico.mpr ((HeavyTail.index_eq_iff c b j).mp (Finset.mem_filter.mp (hS hj)).2)
  have subO : O.image Fin.val ⊆ Finset.Ico a (a+n) := subset O Finset.inter_subset_right
  have subN : N.image Fin.val ⊆ Finset.Ico a (a+n) := subset N Finset.inter_subset_right
  have cd (S : Region L) : (S.image Fin.val).card = S.card := Finset.card_image_of_injective _ Fin.val_injective
  have split : n-1 ≤ 6*O.card ∨ n-1 ≤ (4*R)*N.card := by
    have eq : (4*R)*N.card=2*((2*R)*N.card) := by ring
    omega
  rcases split with h | h
  · left
    refine Set.mem_iUnion₂.mpr ⟨O.image Fin.val,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subO,by rwa [cd]⟩,?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨j,(Finset.mem_inter.mp hj).1,rfl⟩
  · right
    refine Set.mem_iUnion₂.mpr ⟨N.image Fin.val,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subN,by rwa [cd]⟩,?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨j,rfl,(Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩

private def placements (i n : ℕ) := Finset.Icc (i-2*n) (i+2*n)

private theorem placement_count (i n : ℕ) : (placements i n).card ≤ 5^n := by
  have count : 4*n+1 ≤ 5^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  unfold placements
  rw [Nat.card_Icc]
  exact le_trans (by omega) count

/-- The event that a component near `i` has exactly `n` sites. -/
def secondBoxSizeBin (H : Disorder → Hulls L) (i : Fin L) (n : ℕ) : Set Disorder :=
  {ω | ∃ I ∈ H ω, NearHull i I ∧ I.card=n}

/-- The fused components have an exponential size bound uniform in the chain
length and in the radii, at the corresponding second-box threshold. -/
theorem secondBox_size_bin_law_of_marks {J Δ f g : ℝ} (p R : ℕ)
    (old : ∀ A, law (mark J Δ f L A) ≤ (ENNReal.ofReal firstBondRate)^A.card)
    (recent : ∀ A, law (secondBoxFailures J Δ g L p A) ≤ (ENNReal.ofReal (secondBoxHullRate R))^A.card)
    (i : Fin L) (n : ℕ) :
    let H := fun ω => secondBoxCores (failedMask J Δ f L ω) (secondBoxMask J Δ g L p ω) R
    law (secondBoxSizeBin H i n) ≤ ENNReal.ofReal (2*(10:ℝ)^n*hullRate^(n-1)) := by
  classical
  intro H
  let E (a : ℕ) := blockWitness J Δ f g L p R a n
  have sub : secondBoxSizeBin H i n ⊆ ⋃ a ∈ placements i.val n, E a := by
    rintro ω ⟨I,hI,⟨j,hj,near⟩,hn⟩
    let c := secondBoxPartition (failedMask J Δ f L ω) (secondBoxMask J Δ g L p ω) R
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hI
    have eq : c.blocksFun b=n := (secondBox_block_site_count c b).symm.trans hn
    let a := c.sizeUpTo b
    have jd : a ≤ j.val ∧ j.val < a+n := by
      rw [← eq]; exact (HeavyTail.index_eq_iff c b j).mp (Finset.mem_filter.mp hj).2
    simp only [hn,ball,Finset.mem_filter,Finset.mem_univ,true_and] at near
    refine Set.mem_iUnion₂.mpr ⟨a,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    have hw := exists_witness (g := f) (d := g) b
    change ω ∈ blockWitness J Δ f g L p R a (c.blocksFun b) at hw
    rwa [eq] at hw
  refine (measure_mono sub).trans ((measure_biUnion_finset_le ..).trans ?_)
  let K := 2*(2:ℝ)^n*hullRate^(n-1)
  have nn : 0≤K := by dsimp [K]; unfold hullRate; positivity
  calc
    _ ≤ ∑ _a ∈ placements i.val n, ENNReal.ofReal K :=
      Finset.sum_le_sum fun a _ => blockWitness_law p R a n old recent
    _ = ENNReal.ofReal (((placements i.val n).card:ℝ)*K) := by simp [nsmul_eq_mul,ENNReal.ofReal_mul]
    _ ≤ ENNReal.ofReal ((5:ℝ)^n*K) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by exact_mod_cast placement_count i.val n) nn)
    _ = _ := by congr 1; dsimp [K]; rw [show (10:ℝ) = 5*2 by norm_num,mul_pow]; ring

theorem secondBox_size_bin_law_of_le {J Δ ν C g : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν)
    (p R : ℕ) (hg : g ≤ secondBoxGap ν C (secondBoxHullRate R) p) (i : Fin L) (n : ℕ) :
    let H := fun ω => secondBoxCores (failedMask J Δ (firstGap ν C) L ω) (secondBoxMask J Δ g L p ω) R
    law (secondBoxSizeBin H i n) ≤ ENNReal.ofReal (2*(10:ℝ)^n*hullRate^(n-1)) := by
  apply secondBox_size_bin_law_of_marks p R (mark_law lla hν) _ i n
  intro A
  exact (measure_mono (secondBoxFailures_mono J Δ hg L p A)).trans
    (lla.law_secondBoxFailures_gap_le hν (secondBoxHullRate_pos R) (secondBoxHullRate_le_one R) L p A)

theorem secondBox_size_bin_law {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν)
    (p R : ℕ) (i : Fin L) (n : ℕ) :
    let g := secondBoxGap ν C (secondBoxHullRate R) p
    let H := fun ω => secondBoxCores (failedMask J Δ (firstGap ν C) L ω) (secondBoxMask J Δ g L p ω) R
    law (secondBoxSizeBin H i n) ≤ ENNReal.ofReal (2*(10:ℝ)^n*hullRate^(n-1)) :=
  secondBox_size_bin_law_of_le lla hν p R le_rfl i n

private theorem weighted_size (M : ℝ) (hm : 0<M) (m : ℕ) (hM : M < 2*Real.exp (4*(m+3:ℝ))) :
    2*(10:ℝ)^(m+3)*hullRate^(m+2) ≤ 1/(16*M)*(1/2)^m := by
  have ee : 0 < Real.exp 4 := Real.exp_pos _
  have nn : 0≤hullRate := by unfold hullRate; positivity
  have fee : M ≤ 2*(Real.exp 4)^(m+3) := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [mul_comm (4:ℝ)] at hM
    exact hM.le
  have ratio : 10*hullRate*Real.exp 4 = (10/64)/Real.exp 4 := by
    unfold hullRate
    rw [show (-8:ℝ) = -(4+4) by norm_num, Real.exp_neg,Real.exp_add]
    field_simp
  have small : 10*hullRate*Real.exp 4 ≤ 1/2 := by
    rw [ratio,div_le_iff₀ ee]
    linarith only [exp_four]
  have prefactor : 40*Real.exp 4*(10*hullRate*Real.exp 4)^2 ≤ 1/16 := by
    rw [ratio]
    have eq : 40*Real.exp 4*((10/64)/Real.exp 4)^2 = (40*(10/64)^2)/Real.exp 4 := by field_simp
    rw [eq,div_le_iff₀ ee]
    linarith only [exp_four]
  rw [show 1/(16*M)*(1/2:ℝ)^m = ((1/16)*(1/2)^m)/M by ring]
  apply (le_div_iff₀ hm).mpr
  calc
    _ ≤ (2*(10:ℝ)^(m+3)*hullRate^(m+2))*(2*(Real.exp 4)^(m+3)) :=
      mul_le_mul_of_nonneg_left fee (by positivity)
    _ = (40*Real.exp 4*(10*hullRate*Real.exp 4)^2)*(10*hullRate*Real.exp 4)^m := by
      rw [pow_add _ m 3,pow_add _ m 2,pow_add _ m 3,mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul prefactor (pow_le_pow_left₀ (by positivity) small _) (by positivity) (by norm_num)

/-- The fused hulls fit the scale-three budget, with the physical windows at
the second threshold and the guarded cores from the first threshold. -/
theorem secondBox_hull_law_of_marks {J Δ f g : ℝ} (p R : ℕ)
    (old : ∀ A, law (mark J Δ f L A) ≤ (ENNReal.ofReal firstBondRate)^A.card)
    (recent : ∀ A, law (secondBoxFailures J Δ g L p A) ≤ (ENNReal.ofReal (secondBoxHullRate R))^A.card)
    (i : Fin L) (M : ℝ) (hm : 1≤M) :
    let H := fun ω => secondBoxCores (failedMask J Δ f L ω) (secondBoxMask J Δ g L p ω) R
    law (hullEvent (geometricSchedule J) H i M) ≤ ENNReal.ofReal ((1/8)*M^(-(1:ℝ))) := by
  classical
  intro H
  let E (m : ℕ) := if M < 2*Real.exp (4*(m+3:ℝ)) then secondBoxSizeBin H i (m+3) else ∅
  have sub : hullEvent (geometricSchedule J) H i M ⊆ ⋃ m, E m := by
    rintro ω ⟨I,hI,near,price⟩
    have large : 3 ≤ I.card := (secondBoxCore_geometry _ _ _).large I hI
    let m := I.card-3
    have eq : m+3=I.card := by dsimp [m]; omega
    have hit : M < 2*Real.exp (4*(m+3:ℝ)) := by
      simpa [Schedule.weight,geometricSchedule,← eq] using price
    refine Set.mem_iUnion.mpr ⟨m,?_⟩
    rw [show E m = secondBoxSizeBin H i (m+3) by simp [E,hit]]
    exact ⟨I,hI,near,eq.symm⟩
  have pos : 0<M := by linarith
  have each (m : ℕ) : law (E m) ≤ ENNReal.ofReal (1/(16*M))*(2⁻¹:ℝ≥0∞)^m := by
    by_cases hit : M < 2*Real.exp (4*(m+3:ℝ))
    · simp only [E,ite_eq_left hit]
      refine (secondBox_size_bin_law_of_marks p R old recent i (m+3)).trans ?_
      rw [show m+3-1=m+2 by omega,
        show (2⁻¹:ℝ≥0∞) = ENNReal.ofReal (1/2) by norm_num [ENNReal.ofReal_div_of_pos],
        ← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2),← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (weighted_size M pos m hit)
    · simp [E,hit]
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum each).trans_eq ?_))
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,Real.rpow_neg_one,
    ← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem secondBox_hull_law_of_le {J Δ ν C g : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν)
    (p R : ℕ) (hg : g ≤ secondBoxGap ν C (secondBoxHullRate R) p) (i : Fin L) (M : ℝ) (hm : 1≤M) :
    let H := fun ω => secondBoxCores (failedMask J Δ (firstGap ν C) L ω) (secondBoxMask J Δ g L p ω) R
    law (hullEvent (geometricSchedule J) H i M) ≤ ENNReal.ofReal ((1/8)*M^(-(1:ℝ))) := by
  apply secondBox_hull_law_of_marks p R (mark_law lla hν) _ i M hm
  intro A
  exact (measure_mono (secondBoxFailures_mono J Δ hg L p A)).trans
    (lla.law_secondBoxFailures_gap_le hν (secondBoxHullRate_pos R) (secondBoxHullRate_le_one R) L p A)

theorem secondBox_hull_law {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0<ν)
    (p R : ℕ) (i : Fin L) (M : ℝ) (hm : 1≤M) :
    let g := secondBoxGap ν C (secondBoxHullRate R) p
    let H := fun ω => secondBoxCores (failedMask J Δ (firstGap ν C) L ω) (secondBoxMask J Δ g L p ω) R
    law (hullEvent (geometricSchedule J) H i M) ≤ ENNReal.ofReal ((1/8)*M^(-(1:ℝ))) :=
  secondBox_hull_law_of_le lla hν p R le_rfl i M hm

end BoundedMBL
