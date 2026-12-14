import imbrie.ext.bounded_mbl.SpectralWeights
import imbrie.ext.bounded_mbl.SpectralComparison

/-! # Returns at an exact level of a merged physical box -/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace BoundedMBL
variable {L : ℕ}

/-- The physical Hamiltonian differs from its prefix-charge pinching by
the single hopping across the cut. Boundary ZZ interactions remain. -/
theorem boxHam_sub_chargePinch_prefix (J Δ : ℝ) (ω : Disorder) (o : ℕ) (c : Fin L) :
    boxHam J Δ ω o L-chargePinch (Finset.Iic c) (boxHam J Δ ω o L)=cutBond J 0 c := by
  rw [chargePinch_boxHam,boxHam_eq_zero_add_hopping J Δ ω o,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin L,if j=c then cutBond J 0 c else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val+1<L
      · simp only [hj,↓reduceDIte,Finset.mem_Iic]
        by_cases eq : j=c
        · subst j
          have outside : ¬ (⟨c.val+1,hj⟩ : Fin L) ≤ c := by change ¬ c.val+1 ≤ c.val; omega
          simp [outside]
        · have side : j ≤ c ↔ (⟨j.val+1,hj⟩ : Fin L) ≤ c := by
            have ne : j.val ≠ c.val := fun h => eq (Fin.ext h)
            change j.val ≤ c.val ↔ j.val+1 ≤ c.val
            omega
          simp [side,eq]
      · by_cases eq : j=c
        · subst j; simp [cutBond,hj]
        · simp [cutBond,hj,eq]
    _ = _ := by simp

theorem prefix_trials_of_diagonalization (J Δ : ℝ) (ω : Disorder) (o : ℕ) (c : Fin L)
    (e : Config L → ℝ) (U : unitaryGroup (Config L) ℂ)
    (diag : MBL.Imbrie.inEigenbasis U (chargePinch (Finset.Iic c) (boxHam J Δ ω o L))=diagonal (fun s => (e s:ℂ))) :
    ∃ V : Op L,Vᴴ*V=1 ∧ ‖boxHam J Δ ω o L*V-V*diagonal (fun s => (e s:ℂ))‖ ≤ 2*|J| := by
  let H := boxHam J Δ ω o L
  let A := chargePinch (Finset.Iic c) H
  let V := (star U).val
  have exactA : A*V=V*diagonal (fun s => (e s:ℂ)) := by
    change (U:Op L)*A*V=diagonal (fun s => (e s:ℂ)) at diag
    rw [← diag,← Matrix.mul_assoc,← Matrix.mul_assoc V (U:Op L),
      show V*(U:Op L)=1 from Unitary.coe_star_mul_self _,one_mul]
  have res : ‖H*V-V*diagonal (fun s => (e s:ℂ))‖ ≤ 2*|J| := by
    rw [← exactA,← sub_mul,show H-A=cutBond J 0 c from boxHam_sub_chargePinch_prefix ..]
    change ‖cutBond J 0 c*(star U).val‖ ≤ _
    rw [CStarRing.norm_mul_coe_unitary]
    simpa using norm_cutBond_le J 0 c
  exact ⟨V,Unitary.coe_star_mul_self (star U),res⟩

private theorem prefix_charge_trials (J Δ : ℝ) (ω : Disorder) (o : ℕ) (c : Fin L) :
    let e := chargeEnergy J Δ o (Finset.Iic c) c ω
    ∃ V : Op L,Vᴴ*V=1 ∧ ‖boxHam J Δ ω o L*V-V*diagonal (fun s => (e s:ℂ))‖ ≤ 2*|J| := by
  intro energy
  obtain ⟨U,_,diag⟩ := chargeEnergy_exact J Δ o (Finset.Iic c) c ω
  exact prefix_trials_of_diagonalization J Δ ω o c energy U diag

/-- Each cut level has a nearby exact merged eigenvalue even at a
degeneracy. Distinct cut labels may choose the same level here. -/
theorem level_near_prefix_charge (J Δ : ℝ) (ω : Disorder) (o : ℕ) (c : Fin L) (s : Config L) :
    ∃ u,|boxEig J Δ ω o L u-chargeEnergy J Δ o (Finset.Iic c) c ω s| ≤ 2*|J| := by
  obtain ⟨V,hV,res⟩ := prefix_charge_trials J Δ ω o c
  exact box_level_of_residual V hV _ res s

/-- Gap-separated full-box levels can be matched simultaneously to all
cut levels within the norm of the restored hopping. -/
theorem match_prefix_charge (J Δ : ℝ) (ω : Disorder) (o : ℕ) (c : Fin L)
    {δ : ℝ} (hd : 0 < δ) (weak : 8*|J| ≤ δ) (sep : BoxSep J Δ ω o L δ) :
    ∃ σ : Config L ↪ Config L,∀ s,|boxEig J Δ ω o L (σ s)-chargeEnergy J Δ o (Finset.Iic c) c ω s| ≤ 2*|J| := by
  obtain ⟨V,hV,res⟩ := prefix_charge_trials J Δ ω o c
  exact sep.match_of_residual hd (by linarith) V hV _ res

/-- At a fixed prefix cut level, at least one physical eigenvalue lies
in the tested energy interval and all such nearby levels pass the same
Schur-entry bound. Its probability depends on the actual channel size. -/
theorem law_nearby_merged_returns (J Δ : ℝ) (o : ℕ) (c : Fin L) (s : Config L)
    (T : Finset (Config L)) {a : ℝ} (sgn : |a|=1)
    (side : ∀ u : T,2 ≤ a*(blockCharge (Finset.Iic c) u.val-blockCharge (Finset.Iic c) s))
    (x y : Config L) (K : ℕ) {t : ℝ} (ht : 0 < t) (window : 2*|J| ≤ ((2:ℝ)^K)⁻¹) :
    let S := Finset.Iic c
    let B := (cutBond J 0 c).submatrix id (fun j : T => j.val)
    let near (ω : Disorder) (u : Config L) := |boxEig J Δ ω o L u-chargeEnergy J Δ o S c ω s| ≤ 2*|J|
    law.real {ω | ¬ ((∃ u,near ω u) ∧ ∀ u,near ω u → ReturnBelow
      ((boxHam J Δ ω o L).submatrix (fun j : T => j.val) (fun j : T => j.val)
        - diagonal (fun _ => (boxEig J Δ ω o L u:ℂ))) B x y (2*t))} ≤
      T.card*(S.card*((2:ℝ)^K)⁻¹)+(2*J^2)*(1+3*S.card*K)/t := by
  intro S B near
  have est := law_bond_return_depth J Δ o S c (Finset.mem_Iic.mpr le_rfl)
    s T sgn side (fun _ => 0) measurable_const (fun _ _ => rfl) c x y K ht
  refine (measureReal_mono ?_).trans est
  intro ω fail pass
  apply fail ⟨level_near_prefix_charge J Δ ω o c s,?_⟩
  intro u hu
  have selected := pass.2 _ (hu.trans window)
  have cancel (e h : ℝ) : e+(h-e)=h := by ring
  simpa only [zero_add,chargeChannel,cancel] using selected

/-- On the joint spacing and return event there is one injection of all
cut energy labels into the physical spectrum, and the tested return
passes at the actual merged eigenvalue assigned to the chosen label. -/
theorem law_return_at_merged_energy (J Δ ν C : ℝ) (lla : LLA J Δ ν C) (o : ℕ)
    (c : Fin L) (s : Config L) (T : Finset (Config L)) {a : ℝ} (sgn : |a|=1)
    (side : ∀ u : T,2 ≤ a*(blockCharge (Finset.Iic c) u.val-blockCharge (Finset.Iic c) s))
    (x y : Config L) (k : ℕ) {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (separated : 8*|J| ≤ δ) (window : 2*|J| ≤ ((2:ℝ)^(L+k))⁻¹) :
    let S := Finset.Iic c
    let B := (cutBond J 0 c).submatrix id (fun j : T => j.val)
    law.real {ω | ¬ ∃ σ : Config L ↪ Config L,
      (∀ u,|boxEig J Δ ω o L (σ u)-chargeEnergy J Δ o S c ω u| ≤ 2*|J|) ∧
      ReturnBelow ((boxHam J Δ ω o L).submatrix (fun j : T => j.val) (fun j : T => j.val)
        - diagonal (fun _ => (boxEig J Δ ω o L (σ s):ℂ))) B x y (2*t)} ≤
      (ENNReal.ofReal (δ^ν*C^L)).toReal +
      (S.card*((2:ℝ)^k)⁻¹ + (2*J^2)*(1+3*S.card*(L+k:ℕ))/t) := by
  intro S B
  let gap := {ω | ¬ BoxSep J Δ ω o L δ}
  have pg : law.real gap ≤ _ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lla o L δ hd)
  let pass (ω : Disorder) (d t' : ℝ) := ReturnBelow (chargeChannel J Δ o S c s T d ω) B x y t'
  let bad := {ω | ¬ (pass ω 0 t ∧ ∀ d,|d| ≤ ((2:ℝ)^(L+k))⁻¹ → pass ω d (2*t))}
  have pr : law.real bad ≤ S.card*((2:ℝ)^k)⁻¹+(2*J^2)*(1+3*S.card*(L+k:ℕ))/t := by
    simpa only [zero_add] using law_bond_return_window J Δ o S c (Finset.mem_Iic.mpr le_rfl)
      s T sgn side (fun _ => 0) measurable_const (fun _ _ => rfl) c x y k ht
  apply (measureReal_mono (s₂ := gap ∪ bad) ?_).trans ((measureReal_union_le ..).trans (add_le_add pg pr))
  intro ω failure
  by_contra good
  have hs : BoxSep J Δ ω o L δ := by by_contra h; exact good (Or.inl h)
  have hw : pass ω 0 t ∧ ∀ d,|d| ≤ ((2:ℝ)^(L+k))⁻¹ → pass ω d (2*t) := by
    by_contra h; exact good (Or.inr h)
  obtain ⟨σ,close⟩ := match_prefix_charge J Δ ω o c hd separated hs
  apply failure ⟨σ,close,?_⟩
  have sel := hw.2 _ ((close s).trans window)
  have cancel (e h : ℝ) : e+(h-e)=h := by ring
  simpa only [pass,chargeChannel,S,cancel] using sel

end BoundedMBL
