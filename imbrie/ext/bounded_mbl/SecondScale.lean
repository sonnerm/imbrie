import imbrie.ext.bounded_mbl.SecondSweep

/-! # A quartic conservation estimate uniform in the chain length -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

/-- A positive small-hopping interval for the two physical gap thresholds. -/
def secondHopping (δ γ : ℝ) := min (δ/76) (γ/(192*2^49))

theorem second_small {J δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (hJ : |J| ≤ secondHopping δ γ) :
    76*|J| ≤ δ ∧ 400*|J| ≤ γ ∧ 8*sweepError J δ ≤ γ-200*|J| ∧ secondAngle J δ γ ≤ 1/2 := by
  obtain ⟨h1,h2⟩ := le_min_iff.mp hJ
  have h : 76*|J| ≤ δ := by linarith
  have h' : (192*2^49 : ℝ)*|J| ≤ γ := by
    simpa only [mul_comm] using (le_div_iff₀ (by positivity)).mp h2
  have hwin : 400*|J| ≤ γ := by nlinarith [abs_nonneg J]
  have den : 0 < δ-12*|J| := by linarith [abs_nonneg J]
  have den' : 0 < γ-200*|J| := by linarith [abs_nonneg J]
  have hB : sweepError J δ ≤ 12*|J| := by
    rw [sweepError,← mul_div_assoc,div_le_iff₀ den]
    nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg J)]
  refine ⟨h,hwin,by linarith [abs_nonneg J],?_⟩
  rw [secondAngle,div_le_iff₀ den']
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (4*2^49:ℝ)),
    mul_le_mul_of_nonneg_right (by norm_num : (400:ℝ) ≤ 192*2^49) (abs_nonneg J)]

theorem box_rate {ν C δ : ℝ} (hδ : 0 < δ) {m n : ℕ} (hm : m ≤ n) :
    ENNReal.ofReal (δ^ν*C^m) ≤ ENNReal.ofReal (δ^ν*(1+|C|)^n) := by
  apply ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hδ.le _))
  calc
    _ ≤ |C|^m := by simpa only [abs_pow] using le_abs_self (C^m)
    _ ≤ (1+|C|)^m := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
    _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg C]) hm

/-- At one site, failure is charged to at most 101 short physical windows
and 49 larger ones, including windows clipped by the ends of the chain. -/
theorem LLA.law_second_neighborhood {J Δ ν C δ γ : ℝ} (lla : LLA J Δ ν C)
    (hδ : 0 < δ) (hγ : 0 < γ) (o L : ℕ) (i : Fin L) :
    law {ω | ¬ ball i 24 ⊆ secondGood J Δ ω o L δ γ} ≤
      101*ENNReal.ofReal (δ^ν*(1+|C|)^4) + 49*ENNReal.ofReal (γ^ν*(1+|C|)^51) := by
  classical
  let short (k : Fin L) := {ω | k.val+1 < L ∧ k ∉ goodHoppings J Δ ω o L δ}
  let long (j : Fin L) := {ω | ¬ BoxSep J Δ ω (o+residualStart j 24) (residualLength j 24) γ}
  have sub : {ω | ¬ ball i 24 ⊆ secondGood J Δ ω o L δ γ} ⊆
      (⋃ k ∈ ball i 50, short k) ∪ (⋃ j ∈ ball i 24, long j) := by
    intro ω hw
    obtain ⟨j,hj,hbad⟩ := Finset.not_subset.mp hw
    by_cases h : ω ∈ long j
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,h⟩)
    · left
      by_contra hnone
      apply hbad
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,not_not.mp h⟩
      intro k hk hp
      by_contra miss
      have hki : k ∈ ball i 50 := by simp [ball] at hk hj ⊢; omega
      exact hnone (Set.mem_iUnion₂.mpr ⟨k,hki,hp,miss⟩)
  refine (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add ?_ ?_))
  · refine (measure_biUnion_finset_le ..).trans ?_
    calc
      _ ≤ ∑ _k ∈ ball i 50, ENNReal.ofReal (δ^ν*(1+|C|)^4) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hp : k.val+1 < L
        · exact ((measure_mono fun _ hw => hw.2).trans (lla.law_not_goodHopping_le hδ o hp)).trans
            (box_rate hδ (by unfold bondWindowLength bondWindowStart; omega))
        · simp [short,hp]
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast MFI.card_ball_le i 50
  · refine (measure_biUnion_finset_le ..).trans ?_
    calc
      _ ≤ ∑ _j ∈ ball i 24, ENNReal.ofReal (γ^ν*(1+|C|)^51) := by
        apply Finset.sum_le_sum
        intro j _
        exact (lla _ _ _ hγ).trans (box_rate hγ (by unfold residualLength residualStart; omega))
      _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast MFI.card_ball_le i 24

/-- A common dressing for all sites and radii in the actual interacting
Hamiltonian. Its commutator is quartic on the two-scale good event. -/
theorem LLA.second_sweep_spins {J Δ ν C δ γ : ℝ} (lla : LLA J Δ ν C)
    (hδ : 0 < δ) (hγ : 0 < γ) (hJ : |J| ≤ secondHopping δ γ) (o L : ℕ) :
    ∃ W : Disorder → unitaryGroup (Config L) ℂ,
      (∀ ω i a r, 2629 ≤ r → tail (W ω) i a r = 0) ∧
      ∀ i : Fin L, law {ω | 10518*secondError J δ γ <
        ‖boxHam J Δ ω o L*lbit (W ω) i 2-lbit (W ω) i 2*boxHam J Δ ω o L‖} ≤
        101*ENNReal.ofReal (δ^ν*(1+|C|)^4) + 49*ENNReal.ofReal (γ^ν*(1+|C|)^51) := by
  classical
  obtain ⟨h1,h2,h3,h4⟩ := second_small hδ hγ hJ
  choose W D E R he hd _ hs hE hR using fun ω => physical_second_sweep (Δ := Δ) hδ h1 hγ h2 h3 h4 ω o L
  refine ⟨W,fun ω => tail_eq_zero_of_sweep_support (hs ω),?_⟩
  intro i
  refine (measure_mono ?_).trans (lla.law_second_neighborhood hδ hγ o L i)
  intro ω hbad clear
  let Z := siteOp i (pauli 2)
  let G := goodHoppings J Δ ω o L δ
  let P := secondGood J Δ ω o L δ γ
  have hi : i ∈ P := clear (by simp [ball])
  have hz : MFI.SupportedOn (ball i 0) Z := by
    intro k hk Q
    apply Anderson.siteOp_commute _ Q (pauli 2)
    rintro rfl; simp [ball] at hk
  have hD : Commute (D ω) Z := by
    rw [← (hd ω).diagonal_diag]; dsimp [Z]; rw [Anderson.siteOp_pauli_two]
    exact Matrix.commute_diagonal ..
  have hop : Commute (∑ k ∈ Finset.univ \ G, cutBond J 0 k) Z := by
    apply Commute.sum_left
    intro k hk
    by_cases phys : k.val+1 < L
    · have far : k ∉ ball i 26 := fun hk' => (Finset.mem_sdiff.mp hk).2 ((Finset.mem_filter.mp hi).2.1 k hk' phys)
      exact commute_supported_disjoint (supported_cut k J 0) hz (by
        apply Finset.disjoint_left.mpr
        intro x hx hx'
        simp [ball] at hx hx' far
        omega)
    · simp [cutBond,phys]
  have err : Commute (∑ k ∈ Finset.univ \ P, E ω k) Z := by
    apply Commute.sum_left
    intro k hk
    have far : k ∉ ball i 24 := fun h => (Finset.mem_sdiff.mp hk).2 (clear h)
    have hi' : i ∉ ball k 24 := by simpa [ball,and_comm] using far
    exact ((hE ω k).1 i hi' (pauli 2)).symm
  have hc := (hD.add_left hop).add_left err
  have hZ : inEigenbasis (W ω) (lbit (W ω) i 2) = Z :=
    (Unitary.conjStarAlgAut ℂ (Op L) (W ω)).apply_symm_apply _
  change 10518*secondError J δ γ < ‖boxHam J Δ ω o L*lbit (W ω) i 2-lbit (W ω) i 2*boxHam J Δ ω o L‖ at hbad
  apply hbad.not_ge
  rw [← norm_inEigenbasis (W ω),inEigenbasis_sub,inEigenbasis_mul,inEigenbasis_mul,hZ,he ω,
    add_mul,mul_add,hc.eq,add_sub_add_left_eq_sub]
  convert local_commutator_le (R ω) i 0 (fun k => (hR ω k).1) (fun k => (hR ω k).2.1)
    Z hz (Anderson.norm_siteOp_pauli_le i 2) using 1
  norm_num

/-- At fixed thresholds the new interaction is bounded by a constant times
the fourth power of the physical hopping, independently of the volume. -/
theorem secondError_le_fourth {J δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hJ : |J| ≤ secondHopping δ γ) :
    secondError J δ γ ≤ 420*(8*2^49/γ)*(1536/δ)^2*|J|^4 := by
  obtain ⟨h1,h2,_,_⟩ := second_small hδ hγ hJ
  have d1 : 0 < δ-12*|J| := by linarith [abs_nonneg J]
  have d2 : 0 < γ-200*|J| := by linarith [abs_nonneg J]
  have hb : 0 ≤ sweepError J δ := by unfold sweepError; positivity
  have hB : sweepError J δ ≤ 1536/δ*|J|^2 := by
    rw [sweepError,← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ d1 hδ]
    nlinarith [mul_nonneg (sq_nonneg |J|) (show 0 ≤ δ-24*|J| by linarith [abs_nonneg J])]
  have hu : secondAngle J δ γ ≤ (8*2^49/γ)*sweepError J δ := by
    rw [secondAngle,div_mul_eq_mul_div,div_le_div_iff₀ d2 hγ]
    nlinarith [mul_nonneg hb (show 0 ≤ γ-400*|J| by linarith)]
  calc
    _ ≤ 420*((8*2^49/γ)*sweepError J δ)*sweepError J δ := by
      unfold secondError; gcongr
    _ = 420*(8*2^49/γ)*(sweepError J δ)^2 := by ring
    _ ≤ 420*(8*2^49/γ)*(1536/δ*|J|^2)^2 := by gcongr
    _ = _ := by ring

/-- For any prescribed exception probability, choose a single positive
hopping interval and quartic prefactor before quantifying over box lengths. -/
theorem quartic_spins_of_lla (ν C ε : ℝ) (hν : 0 < ν) (hε : 0 < ε) :
    ∃ J₀ K : ℝ, 0 < J₀ ∧ 0 < K ∧ ∀ J Δ : ℝ, |J| ≤ J₀ → LLA J Δ ν C →
      ∀ o L, ∃ W : Disorder → unitaryGroup (Config L) ℂ,
        (∀ ω i a r, 2629 ≤ r → tail (W ω) i a r = 0) ∧ ∀ i : Fin L,
        law {ω | K*|J|^4 < ‖boxHam J Δ ω o L*lbit (W ω) i 2-lbit (W ω) i 2*boxHam J Δ ω o L‖} ≤
          ENNReal.ofReal ε := by
  let A := (1+|C|)^51
  let g := (ε/(150*A))^(1/ν)
  have hA : 0 < A := by dsimp [A]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have rate : g^ν*A = ε/150 := by
    rw [show g^ν = ε/(150*A) by
      dsimp only [g]; rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hν.ne',Real.rpow_one]]
    field_simp
  let K := 10518*(420*(8*2^49/g)*(1536/g)^2)
  refine ⟨secondHopping g g,K,lt_min (by positivity) (by positivity),by dsimp [K]; positivity,?_⟩
  intro J Δ hJ hlla o L
  obtain ⟨W,hs,hp⟩ := hlla.second_sweep_spins hg hg hJ o L
  refine ⟨W,hs,fun i => (measure_mono ?_).trans ((hp i).trans ?_)⟩
  · intro ω h
    simp only [Set.mem_ofPred_eq] at h ⊢
    apply lt_of_le_of_lt _ h
    dsimp [K]
    linarith [secondError_le_fourth hg hg hJ]
  · have small : g^ν*(1+|C|)^4 ≤ ε/150 := by
      rw [← rate]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [abs_nonneg C]) (by decide : 4 ≤ 51)) (Real.rpow_nonneg hg.le _)
    have large : g^ν*(1+|C|)^51 = ε/150 := rate
    rw [large]
    calc
      _ ≤ 101*ENNReal.ofReal (ε/150)+49*ENNReal.ofReal (ε/150) := by gcongr
      _ = _ := by
        rw [← add_mul,show (101:ℝ≥0∞)+49 = 150 by norm_num,← ENNReal.ofReal_ofNat (n := 150),
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

end BoundedMBL
