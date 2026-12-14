import imbrie.ext.bounded_mbl.BondStep
import imbrie.ext.properties.light_cone.LightCone

/-! # A first rotation of all selected nonresonant hoppings -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

theorem entry_le_norm (A : Op L) (s t : Config L) : ‖A s t‖ ≤ ‖A‖ := by
  let v := EuclideanSpace.single t (1 : ℂ)
  simpa [v] using (PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℂ).symm (A.mulVec v)) s).trans
    (Matrix.l2_opNorm_mulVec A v)

/-- A rotation near the identity changes the diagonal energies only to second
order if the eliminated perturbation has zero diagonal. -/
theorem diagonal_shift_le {A T D : Op L} (S : unitaryGroup (Config L) ℂ)
    (hA : A.IsDiag) (hT : ∀ s, T s s = 0) (hD : D.IsDiag)
    (hrot : D = inEigenbasis S (A+T)) {u : ℝ} (hn : ‖(S : Op L)-1‖ ≤ u) (hu : u ≤ 1/2) :
    ‖D-A‖ ≤ 2*u*‖T‖ := by
  have hu0 := (norm_nonneg _).trans hn
  have hinter : (S : Op L)*(A+T) = D*(S : Op L) := by
    rw [hrot, inEigenbasis, Matrix.mul_assoc ((S : Op L)*(A+T)),
      show star (S : Op L)*(S : Op L) = 1 from Unitary.coe_star_mul_self S, mul_one]
  rw [← (hD.sub hA).diagonal_diag, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro s
  change ‖D s s - A s s‖ ≤ _
  have hs : ‖(S : Op L) s s - 1‖ ≤ u := by
    simpa using (entry_le_norm ((S : Op L)-1) s s).trans hn
  have hunit : 1/2 ≤ ‖(S : Op L) s s‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((S : Op L) s s)
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hentry : ((D s s - A s s) * (S : Op L) s s) = (((S : Op L)-1)*T) s s := by
    rw [mul_add, ← hA.diagonal_diag, ← hD.diagonal_diag] at hinter
    have he := congrArg (fun M : Op L => M s s) hinter
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diag_apply] at he
    rw [sub_mul ((S : Op L)) 1 T, one_mul, Matrix.sub_apply, hT, sub_zero]
    linear_combination -he
  have herr := (entry_le_norm (((S : Op L)-1)*T) s s).trans
    ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg T)))
  rw [← hentry, norm_mul] at herr
  nlinarith [mul_le_mul_of_nonneg_left hunit (norm_nonneg (D s s-A s s))]

theorem cutBond_zero_diag (J : ℝ) (k : Fin L) (s : Config L) : cutBond J 0 k s s = 0 := by
  by_cases hk : k.val+1 < L
  · let j : Fin L := ⟨k.val+1,hk⟩
    have hkj : k ≠ j := by intro e; have := congrArg Fin.val e; dsimp [j] at this; omega
    have hX (i : Fin 2) : pauli 0 i i = 0 := by fin_cases i <;> rfl
    have hY (i : Fin 2) : pauli 1 i i = 0 := by fin_cases i <;> rfl
    simp [cutBond,hk,hop,Anderson.siteOp_mul_siteOp_apply hkj,hX,hY,j]
  · simp [cutBond,hk]

/-- Keep the original fields and Ising interaction, and turn on exactly the
hoppings whose left endpoints belong to `active`. -/
def partialHam (J Δ : ℝ) (ω : Disorder) (o : ℕ) (active : Finset (Fin L)) : Op L :=
  boxHam 0 Δ ω o L + ∑ k ∈ active, cutBond J 0 k

theorem BondStep.erase_hopping_uniform {c : Composition L} {b : Fin c.length} {j : Fin L}
    {J Δ u : ℝ} {ω : Disorder} {o : ℕ} (step : BondStep c b j J Δ ω o u)
    (hu : u ≤ 1/2) :
    ∃ S : unitaryGroup (Config L) ℂ, MFI.SupportedOn (HeavyTail.blockSites c b) (S : Op L) ∧
      ‖(S : Op L)-1‖ ≤ u ∧ ∀ (active : Finset (Fin L)), j ∈ active →
      ‖inEigenbasis S (partialHam J Δ ω o active) - partialHam J Δ ω o (active.erase j)‖ ≤
        ((c.blocksFun b : ℝ)+2)*(4*|J| * u) := by
  obtain ⟨S,D,R,hd,hrot,hn,_,hR,_,hsum,hS⟩ := step
  have hbare : (boxHam 0 Δ ω o L).IsDiag := by rw [boxHam_zero_diagonal]; exact isDiag_diagonal _
  have hu0 := (norm_nonneg _).trans hn
  have hshift := diagonal_shift_le S hbare (cutBond_zero_diag J j) hd hrot hn hu
  have hT : ‖cutBond J 0 j‖ ≤ 2*|J| := by simpa using norm_cutBond_le J 0 j
  refine ⟨S,hS,hn,?_⟩
  intro active hj
  have hsum' : ∑ k ∈ active.erase j, ‖R k‖ ≤ ∑ k ∈ Finset.univ.erase j, ‖R k‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase j (Finset.subset_univ _))
      (by intros; positivity)
  have split : partialHam J Δ ω o active =
      (boxHam 0 Δ ω o L + cutBond J 0 j) + ∑ k ∈ active.erase j, cutBond J 0 k := by
    rw [partialHam, ← Finset.add_sum_erase active _ hj, add_assoc]
  have he : inEigenbasis S (partialHam J Δ ω o active) - partialHam J Δ ω o (active.erase j) =
      (D-boxHam 0 Δ ω o L) + ∑ k ∈ active.erase j, R k := by
    rw [split]
    simp only [partialHam, hrot, hR, inEigenbasis, mul_add, add_mul,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    abel
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add hshift ((norm_sum_le ..).trans (hsum'.trans hsum))).trans ?_)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hT (show 0 ≤ 2*u by positivity)]

theorem BondStep.erase_hopping {c : Composition L} {b : Fin c.length} {j : Fin L}
    {J Δ u : ℝ} {ω : Disorder} {o : ℕ} (step : BondStep c b j J Δ ω o u)
    (hu : u ≤ 1/2) (active : Finset (Fin L)) (hj : j ∈ active) :
    ∃ S : unitaryGroup (Config L) ℂ, MFI.SupportedOn (HeavyTail.blockSites c b) (S : Op L) ∧
      ‖inEigenbasis S (partialHam J Δ ω o active) - partialHam J Δ ω o (active.erase j)‖ ≤
        ((c.blocksFun b : ℝ)+2)*(4*|J| * u) := by
  obtain ⟨S,supp,_,bound⟩ := step.erase_hopping_uniform hu
  exact ⟨S,supp,bound active hj⟩

/-- Eliminate a finite set of good bonds, in any chain length. Windows may
overlap. Unitary conjugation preserves the errors from the earlier steps. -/
theorem first_sweep {J Δ u : ℝ} {ω : Disorder} {o : ℕ} (hu : u ≤ 1/2)
    (keep good : Finset (Fin L)) (hdis : Disjoint keep good)
    (steps : ∀ j ∈ good, ∃ (c : Composition L) (b : Fin c.length),
      c.blocksFun b ≤ 4 ∧ BondStep c b j J Δ ω o u) :
    ∃ U : unitaryGroup (Config L) ℂ,
      ‖inEigenbasis U (partialHam J Δ ω o (keep ∪ good)) - partialHam J Δ ω o keep‖ ≤
        good.card * (24*|J| * u) := by
  classical
  induction good using Finset.induction_on with
  | empty => exact ⟨1, by simp [inEigenbasis]⟩
  | @insert j g hj ih =>
    obtain ⟨c,b,hm,step⟩ := steps j (Finset.mem_insert_self ..)
    have hu0 : 0 ≤ u := by obtain ⟨S,_,_,_,_,hn,_⟩ := step; exact (norm_nonneg _).trans hn
    let active := keep ∪ insert j g
    have hmem : j ∈ active := Finset.mem_union_right _ (Finset.mem_insert_self ..)
    obtain ⟨S,_,hS⟩ := step.erase_hopping hu active hmem
    have hk : j ∉ keep := fun h => Finset.disjoint_left.mp hdis h (Finset.mem_insert_self ..)
    have herase : active.erase j = keep ∪ g := by
      ext k
      by_cases he : k = j
      · subst k; simp [hj,hk]
      · simp [active,he]
    rw [herase] at hS
    obtain ⟨V,hV⟩ := ih (hdis.mono_right (Finset.subset_insert ..))
      (fun k h => steps k (Finset.mem_insert_of_mem h))
    refine ⟨V*S,?_⟩
    have hframe : inEigenbasis (V*S) (partialHam J Δ ω o active) =
        inEigenbasis V (inEigenbasis S (partialHam J Δ ω o active)) := by
      simp only [inEigenbasis, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    rw [hframe]
    have ht := dist_triangle (inEigenbasis V (inEigenbasis S (partialHam J Δ ω o active)))
      (inEigenbasis V (partialHam J Δ ω o (keep ∪ g))) (partialHam J Δ ω o keep)
    simp only [dist_eq_norm] at ht
    rw [← inEigenbasis_sub, norm_inEigenbasis] at ht
    refine ht.trans ((add_le_add hS hV).trans ?_)
    rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    have hm' : (c.blocksFun b : ℝ) + 2 ≤ 6 := by exact_mod_cast (by omega : c.blocksFun b + 2 ≤ 6)
    nlinarith [mul_le_mul_of_nonneg_right hm' (show 0 ≤ 4*|J| * u by positivity)]

/-- Physical gaps on shielded windows of at most four sites suffice for a
first sweep on the full interacting chain. The unselected hoppings remain. -/
theorem first_sweep_of_boxSep {J Δ δ : ℝ} {ω : Disorder} {o : ℕ}
    (hδ : 0 < δ) (hsmall : 76*|J| ≤ δ) (good : Finset (Fin L))
    (windows : ∀ j ∈ good, ∃ (c : Composition L) (b : Fin c.length) (x : Fin (c.blocksFun b))
      (hx : x.val+1 < c.blocksFun b), c.embedding b x = j ∧ c.blocksFun b ≤ 4 ∧
        Shielded c b {x, ⟨x.val+1,hx⟩} ∧ BoxSep J Δ ω (o+c.sizeUpTo b) (c.blocksFun b) δ) :
    ∃ U : unitaryGroup (Config L) ℂ,
      ‖inEigenbasis U (boxHam J Δ ω o L) - partialHam J Δ ω o (Finset.univ \ good)‖ ≤
        good.card * (24*|J| * (32*|J|/(δ-12*|J|))) := by
  have hden : 0 < δ-12*|J| := by linarith [abs_nonneg J]
  have hu : 32*|J|/(δ-12*|J|) ≤ 1/2 := (div_le_iff₀ hden).mpr (by linarith)
  have hdis : Disjoint (Finset.univ \ good) good := Finset.sdiff_disjoint
  have h := first_sweep (J := J) (Δ := Δ) (ω := ω) (o := o) hu _ good hdis (by
    intro j hj
    obtain ⟨c,b,x,hx,rfl,hm,hF,hbox⟩ := windows j hj
    refine ⟨c,b,hm,?_⟩
    have hh := BoxSep.single_bond_step c b x hx hF hbox (η := 6*|J|) hδ
      (by have hm' : ((c.blocksFun b-1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : c.blocksFun b-1 ≤ 3)
          nlinarith [mul_le_mul_of_nonneg_right hm' (abs_nonneg J)])
      (by linarith [abs_nonneg J]) (by linarith [abs_nonneg J])
    simpa only [show 2*(6*|J|) = 12*|J| by ring] using hh)
  have huniv : (Finset.univ \ good) ∪ good = Finset.univ := by ext k; simp
  rw [huniv] at h
  simpa only [boxHam_eq_zero_add_hopping J Δ ω o, partialHam] using h

end BoundedMBL
