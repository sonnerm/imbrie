import imbrie.ext.bounded_mbl.LocalSweep

/-! # Finite-range dressed spins with a uniform approximate conservation bound -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Physical hopping bonds incident to the site. -/
def incidentHoppings (i : Fin L) : Finset (Fin L) :=
  Finset.univ.filter fun k => k.val+1 < L ∧ (i = k ∨ i.val = k.val+1)

private theorem card_incidentHoppings (i : Fin L) : (incidentHoppings i).card ≤ 2 := by
  have h : (incidentHoppings i).card ≤ (Finset.Ico (i.val-1) (i.val+1)).card := by
    apply Finset.card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro k hk
    obtain ⟨_,h | h⟩ := (Finset.mem_filter.mp hk).2
    · subst k; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    · exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  rw [Nat.card_Ico] at h
  omega

private theorem partialHam_commute_z {J Δ : ℝ} {ω : Disorder} {o : ℕ} {G : Finset (Fin L)}
    {i : Fin L} (hi : incidentHoppings i ⊆ G) :
    Commute (partialHam J Δ ω o (Finset.univ \ G)) (siteOp i (pauli 2)) := by
  unfold partialHam
  apply Commute.add_left
  · rw [boxHam_zero_diagonal,Anderson.siteOp_pauli_two]
    exact Matrix.commute_diagonal ..
  · apply Commute.sum_left
    intro k hk
    have hkG := (Finset.mem_sdiff.mp hk).2
    by_cases h : k.val+1 < L
    · let y : Fin L := ⟨k.val+1,h⟩
      have hki : k ≠ i := fun e => hkG (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,Or.inl e.symm⟩))
      have hyi : y ≠ i := fun e => hkG (hi (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h,Or.inr (congrArg Fin.val e.symm)⟩))
      simpa [cutBond,h,y] using (hop_commute_site hki hyi (pauli 2)).smul_left (J : ℂ)
    · simp [cutBond,h]

/-- Operator-norm interaction bound at a fixed site. The sum includes every
term whose declared support contains the site. -/
theorem sum_local_norm_le (E : Fin L → Op L) (i : Fin L) (r : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hn : ∀ k, ‖E k‖ ≤ B) :
    ∑ k ∈ ball i r, ‖E k‖ ≤ (2*r+1 : ℕ)*B := by
  calc
    _ ≤ ∑ _k ∈ ball i r, B := Finset.sum_le_sum fun k _ => hn k
    _ = ((ball i r).card : ℝ)*B := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast MFI.card_ball_le i r) hB

theorem commute_supported_disjoint {W Y : Finset (Fin L)} {A B : Op L}
    (hW : MFI.SupportedOn W A) (hY : MFI.SupportedOn Y B) (hd : Disjoint W Y) : Commute A B :=
  commute_of_fixed_disjoint hd
    (WeakLink.localize_eq_of_commute _ _ fun k hk P => (hW k hk P).symm)
    (WeakLink.localize_eq_of_commute _ _ fun k hk P => (hY k hk P).symm)

/-- Only errors intersecting the observable's ball enter its commutator. -/
theorem local_commutator_le (E : Fin L → Op L) (i : Fin L) (r : ℕ) {ρ : ℕ} {B : ℝ}
    (hs : ∀ k, MFI.SupportedOn (ball k ρ) (E k)) (hn : ∀ k, ‖E k‖ ≤ B)
    (Z : Op L) (hzs : MFI.SupportedOn (ball i r) Z) (hZ : ‖Z‖ ≤ 1) :
    ‖(∑ k, E k)*Z - Z*(∑ k, E k)‖ ≤ 2*((2*(r+ρ)+1 : ℕ) : ℝ)*B := by
  let C (k : Fin L) := E k * Z - Z * E k
  have hC (k : Fin L) : ‖C k‖ ≤ 2*‖E k‖ := by
    refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right hZ (norm_nonneg (E k))]
  have hz (k : Fin L) (_ : k ∈ Finset.univ) (hk : k ∉ ball i (r+ρ)) : C k = 0 := by
    apply sub_eq_zero.mpr (commute_supported_disjoint (hs k) hzs ?_).eq
    apply disjoint_ball
    simp [ball] at hk
    unfold Nat.dist
    omega
  change ‖(∑ k, E k)*Z - Z*(∑ k, E k)‖ ≤ _
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  change ‖∑ k, C k‖ ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ (ball i (r+ρ))) hz]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun k _ => hC k).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_local_norm_le E i (r+ρ) ((norm_nonneg _).trans (hn i)) hn)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_assoc ..).symm

theorem tail_eq_zero_of_sweep_support {U : unitaryGroup (Config L) ℂ} {R : ℕ}
    (hsite : ∀ k P, MFI.SupportedOn (ball k R) (inEigenbasis U (siteOp k P)))
    (i : Fin L) (a : Fin 3) {r : ℕ} (hr : R ≤ r) : tail U i a r = 0 := by
  let f := Unitary.conjStarAlgAut ℂ (Op L) U
  have hs : MFI.SupportedOn (ball i R) (lbit U i a) := by
    intro k hk P
    have hi : i ∉ ball k R := by simpa [ball,and_comm] using hk
    have hc := ((hsite k P i hi (pauli a)).symm).map f.symm.toRingEquiv.toRingHom
    change Commute (f.symm (f (siteOp k P))) (f.symm (siteOp i (pauli a))) at hc
    rw [f.symm_apply_apply] at hc
    exact hc
  have hs' := hs.mono (ball_subset_ball (by rw [Nat.dist_self]; omega) : ball i R ⊆ ball i r)
  simp [tail,WeakLink.localize_eq_of_commute _ _ fun k hk Q => (hs' k hk Q).symm,opNorm]

/-- One dressing works at all sites. All its Pauli tails vanish from radius
24 onward. At a site with both incident physical hoppings removed, its dressed
Z commutes with the full Hamiltonian up to a quadratic error. -/
theorem physical_first_sweep_spins {J Δ δ : ℝ} (hδ : 0 < δ) (hsmall : 76*|J| ≤ δ)
    (ω : Disorder) (o L : ℕ) :
    ∃ U : unitaryGroup (Config L) ℂ,
      (∀ i a r, 24 ≤ r → tail U i a r = 0) ∧
      ∀ i : Fin L, incidentHoppings i ⊆ goodHoppings J Δ ω o L δ →
        let H := boxHam J Δ ω o L
        let Z := lbit U i 2
        ‖H*Z-Z*H‖ ≤ 98*sweepError J δ := by
  obtain ⟨U,E,hU,hsite,hE⟩ := physical_first_sweep_local (Δ := Δ) hδ hsmall ω o L
  let f := Unitary.conjStarAlgAut ℂ (Op L) U
  refine ⟨U,?_,?_⟩
  · intro i a r hr
    exact tail_eq_zero_of_sweep_support hsite i a hr
  · intro i hi
    let Z := siteOp i (pauli 2)
    have he : inEigenbasis U (lbit U i 2) = Z := f.apply_symm_apply _
    have hcomm := partialHam_commute_z (J := J) (Δ := Δ) (ω := ω) (o := o) hi
    dsimp only
    rw [← norm_inEigenbasis U,inEigenbasis_sub,inEigenbasis_mul,inEigenbasis_mul,he,hU,add_mul,mul_add,
      show partialHam J Δ ω o _ * Z = Z * partialHam J Δ ω o _ from hcomm.eq,add_sub_add_left_eq_sub]
    have hs0 : MFI.SupportedOn (ball i 0) Z := by
      intro k hk P
      apply Anderson.siteOp_commute _ P (pauli 2)
      rintro rfl
      simp [ball] at hk
    convert local_commutator_le E i 0 (fun k => (hE k).1) (fun k => (hE k).2.1)
      Z hs0 (Anderson.norm_siteOp_pauli_le i 2) using 1
    norm_num

/-- LLA bounds the outer probability that a fixed site misses the quadratic
commutator estimate. The same choice of dressing has finite range everywhere. -/
theorem LLA.first_sweep_spins {J Δ δ ν C : ℝ} (lla : LLA J Δ ν C)
    (hδ : 0 < δ) (hsmall : 76*|J| ≤ δ) (o L : ℕ) :
    ∃ U : Disorder → unitaryGroup (Config L) ℂ,
      (∀ ω i a r, 24 ≤ r → tail (U ω) i a r = 0) ∧
      ∀ i : Fin L, law {ω | 98*sweepError J δ <
        ‖boxHam J Δ ω o L * lbit (U ω) i 2 - lbit (U ω) i 2 * boxHam J Δ ω o L‖} ≤
        2 * ENNReal.ofReal (δ^ν * (1+|C|)^4) := by
  classical
  choose U ht hc using physical_first_sweep_spins (Δ := Δ) hδ hsmall (o := o) (L := L)
  refine ⟨U,ht,?_⟩
  intro i
  let q := ENNReal.ofReal (δ^ν * (1+|C|)^4)
  have hsub : {ω | 98*sweepError J δ <
        ‖boxHam J Δ ω o L * lbit (U ω) i 2 - lbit (U ω) i 2 * boxHam J Δ ω o L‖} ⊆
      ⋃ k ∈ incidentHoppings i, {ω | k ∉ goodHoppings J Δ ω o L δ} := by
    intro ω hω
    by_contra h
    exact (not_lt_of_ge (hc ω i (fun k hk => by
      by_contra hbad; exact h (Set.mem_iUnion₂.mpr ⟨k,hk,hbad⟩)))) hω
  refine ((measure_mono hsub).trans (measure_biUnion_finset_le ..)).trans ?_
  calc
    _ ≤ ∑ _k ∈ incidentHoppings i, q := by
      apply Finset.sum_le_sum
      intro k hk
      have hm : bondWindowLength k ≤ 4 := by unfold bondWindowLength bondWindowStart; omega
      refine (lla.law_not_goodHopping_le hδ o (Finset.mem_filter.mp hk).2.1).trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hδ.le _)
      calc
        C^bondWindowLength k ≤ |C|^bondWindowLength k := by simpa only [abs_pow] using le_abs_self (C^bondWindowLength k)
        _ ≤ (1+|C|)^bondWindowLength k := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
        _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg C]) hm
    _ = ((incidentHoppings i).card : ℝ≥0∞)*q := by simp [nsmul_eq_mul]
    _ ≤ 2*q := by gcongr; exact_mod_cast card_incidentHoppings i

end BoundedMBL
