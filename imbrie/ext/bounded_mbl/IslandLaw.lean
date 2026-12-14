import imbrie.ext.bounded_mbl.Islands
import imbrie.ext.bounded_mbl.IslandGeometry
import imbrie.ext.weak_link.Locality

/-! # Distribution of retained islands at a fixed site -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

def islandPartition {L : ℕ} (active : Finset (Fin L)) : Composition L :=
  (WeakLink.exists_composition_of_cuts L (islandCut active)).choose

theorem islandPartition_cuts {L : ℕ} (active : Finset (Fin L)) (j : ℕ) (hj : j+1 < L) :
    (islandPartition active).index ⟨j,by omega⟩ ≠ (islandPartition active).index ⟨j+1,hj⟩ ↔
      islandCut active j :=
  (WeakLink.exists_composition_of_cuts L (islandCut active)).choose_spec.1 j hj

/-- The probability that the island containing a particular site reaches past
radius `3*m`. The estimate includes both ends of the open chain. -/
theorem LLA.law_island_radius {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0 < ν)
    (o L : ℕ) (i : Fin L) (m : ℕ) :
    law {ω | let c := islandPartition (Finset.univ \ goodHoppings J Δ ω o L (historyGap ν C 4))
             ¬ HeavyTail.blockSites c (c.index i) ⊆ ball i (3*m)} ≤
      2 * (ENNReal.ofReal (3/128))^m := by
  let δ := historyGap ν C 4
  let active ω := Finset.univ \ goodHoppings J Δ ω o L δ
  let bad (a : ℕ) := {ω | ∃ k : Fin L, k.val = a ∧ k.val+1 < L ∧ k ∉ goodHoppings J Δ ω o L δ}
  have cost := law_block_radius_of_defects (show 1 < 3 by decide) (fun ω => islandPartition (active ω))
    bad (ENNReal.ofReal (1/128)) (lla.law_remainingHoppings_historyGap_le hν o L) (by
      intro ω p h he
      have fail : ¬ islandCut (active ω) (p+1) := fun cut => (islandPartition_cuts _ _ h).mpr cut he
      simp only [islandCut,not_forall,not_or,not_lt] at fail
      obtain ⟨k,hk,hp,hl,hr⟩ := fail
      exact ⟨⟨k.val-p,by omega⟩,k,by dsimp; omega,hp,(Finset.mem_sdiff.mp hk).2⟩) i m
  have he : (3:ℝ≥0∞)*ENNReal.ofReal (1/128) = ENNReal.ofReal (3/128) := by
    rw [← ENNReal.ofReal_ofNat (n := 3),← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  simpa only [Nat.cast_ofNat,he] using cost

theorem lbit_supported_of_blocks {L : ℕ} (c : Composition L) (V : unitaryGroup (Config L) ℂ)
    (hs : ∀ Z, BlockClosed c Z → ∀ X, MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis V X))
    (i : Fin L) (a : Fin 3) : MFI.SupportedOn (HeavyTail.blockSites c (c.index i)) (lbit V i a) := by
  intro k hk P
  have hs0 : MFI.SupportedOn (HeavyTail.blockSites c (c.index k)) (siteOp k P) := by
    intro j hj Q
    apply Anderson.siteOp_commute _ Q P
    rintro rfl
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  have hi : i ∉ HeavyTail.blockSites c (c.index k) := fun h => hk
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.symm⟩)
  let f := Unitary.conjStarAlgAut ℂ (Op L) V
  have hc := ((hs _ (block_closed c _) _ hs0 i hi (pauli a)).symm).map f.symm.toRingEquiv.toRingHom
  change Commute (f.symm (f (siteOp k P))) (f.symm (siteOp i (pauli a))) at hc
  rwa [f.symm_apply_apply] at hc

/-- One basis diagonalizes the retained model and dresses each Pauli entirely
inside the island containing its site. -/
theorem exists_island_dressing {L : ℕ} (active : Finset (Fin L)) (J Δ : ℝ) (ω : Disorder) (o : ℕ) :
    ∃ V : unitaryGroup (Config L) ℂ, (inEigenbasis V (partialHam J Δ ω o active)).IsDiag ∧
      ∀ i a, let c := islandPartition active
             MFI.SupportedOn (HeavyTail.blockSites c (c.index i)) (lbit V i a) := by
  let c := islandPartition active
  obtain ⟨V,hd,hs⟩ := partialHam_island_basis active J Δ ω o c (islandPartition_cuts active)
  exact ⟨V,hd,lbit_supported_of_blocks c V hs⟩

theorem tail_zero_of_supported {L : ℕ} {U : unitaryGroup (Config L) ℂ} {i : Fin L} {a r}
    (hs : MFI.SupportedOn (ball i r) (lbit U i a)) : tail U i a r = 0 := by
  simp [tail,WeakLink.localize_eq_of_commute _ _ fun k hk P => (hs k hk P).symm,opNorm]

/-- The exact first-sweep retained Hamiltonian with all fields, all Ising
interactions, and precisely the hoppings that failed the local gap test. -/
def islandHamiltonian (J Δ δ : ℝ) (L : ℕ) (ω : Disorder) : Op L :=
  partialHam J Δ ω 0 (Finset.univ \ goodHoppings J Δ ω 0 L δ)

/-- The retained interacting model has exponent one uniformly in chain length.
LLA is imposed on the original physical Hamiltonian. -/
theorem LLA.isLIOMLocalized_islands {J Δ ν C : ℝ} (lla : LLA J Δ ν C) (hν : 0 < ν) :
    IsLIOMLocalized law (islandHamiltonian J Δ (historyGap ν C 4)) := by
  classical
  let δ := historyGap ν C 4
  let active (L : ℕ) (ω : Disorder) := Finset.univ \ goodHoppings J Δ ω 0 L δ
  choose U hd hs using fun L ω => exists_island_dressing (active L ω) J Δ ω 0
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨{ U := U, ξ := 3/Real.log 2, ξ_pos := by positivity, α := 1, α_pos := one_pos,
            K := 8, conserved := fun L => Filter.Eventually.of_forall fun ω i =>
              Anderson.commute_lbit_of_diagonal _ _ (hd L ω) i, tail_bound := ?_ }⟩
  intro L i M hM
  have grow (r : ℕ) : Real.exp ((r : ℝ)/(3/Real.log 2)) ≤ (2 : ℝ)^(r/3+1) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2),← Real.exp_nat_mul,Real.log_exp]
    apply Real.exp_le_exp.mpr
    have hr : r ≤ 3*(r/3+1) := by omega
    have hr' : (r : ℝ) ≤ 3*((r/3+1 : ℕ) : ℝ) := by exact_mod_cast hr
    rw [div_div_eq_mul_div]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hr' hlog.le]
  let threshold (n : ℕ) := M < 4*(2 : ℝ)^n
  by_cases hex : ∃ n, threshold n
  · let n := Nat.find hex
    have hn : M < 4*(2 : ℝ)^n := Nat.find_spec hex
    have sub : {ω | ∃ (a : Fin 3) (r : ℕ), M < Real.exp ((r : ℝ)/(3/Real.log 2))*tail (U L ω) i a r} ⊆
        {ω | let c := islandPartition (active L ω)
             ¬ HeavyTail.blockSites c (c.index i) ⊆ ball i (3*n)} := by
      rintro ω ⟨a,r,hr⟩ hsmall
      have hweight := (mul_le_mul_of_nonneg_left (WeakLink.tail_le_two (U L ω) i a r)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right (grow r) (by norm_num : (0 : ℝ) ≤ 2))
      have hthr : threshold (r/3) := by dsimp [threshold]; rw [pow_succ] at hweight; linarith
      have hnr : n ≤ r/3 := Nat.find_min' hex hthr
      have hinc : ball i (3*n) ⊆ ball i r := MBL.LightCone.ball_subset_ball (by rw [Nat.dist_self]; omega)
      rw [tail_zero_of_supported ((hs L ω i a).mono (hsmall.trans hinc)),mul_zero] at hr
      exact hM.not_gt hr
    refine (measure_mono sub).trans ((lla.law_island_radius hν 0 L i n).trans ?_)
    have hq : (3/128 : ℝ)^n ≤ (2^n : ℝ)⁻¹ := by
      rw [← inv_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hratio : 2*(3/128 : ℝ)^n ≤ 8/M := by
      refine (mul_le_mul_of_nonneg_left hq (by norm_num)).trans ?_
      rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) hM]; linarith
    simpa only [Real.rpow_neg_one,← div_eq_mul_inv,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3/128),ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hratio
  · refine (measure_mono (t := ∅) ?_).trans (by simp)
    rintro ω ⟨a,r,hr⟩
    apply hex
    refine ⟨r/3,?_⟩
    have h := hr.trans_le ((mul_le_mul_of_nonneg_left (WeakLink.tail_le_two ..) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (grow r) (by norm_num : (0 : ℝ) ≤ 2)))
    dsimp [threshold]; rw [pow_succ] at h; linarith

end BoundedMBL
