import imbrie.ext.bounded_mbl.BondWindow

/-! # Spatial support of the error from one physical sweep rotation -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Conjugation preserves a region if the gate is inside it or disjoint from it. -/
theorem supported_conjugate {W Z : Finset (Fin L)} {S : unitaryGroup (Config L) ℂ} {A : Op L}
    (hS : MFI.SupportedOn W (S : Op L)) (hA : MFI.SupportedOn Z A)
    (hz : W ⊆ Z ∨ Disjoint W Z) : MFI.SupportedOn Z (inEigenbasis S A) := by
  rcases hz with hin | hd
  · intro k hk P
    have hkW : k ∉ W := fun h => hk (hin h)
    have hs := congrArg Star.star (hS k hkW (Star.star P)).eq
    have hs' : Commute (siteOp k P) (star (S : Op L)) := by
      change siteOp k P * star (S : Op L) = star (S : Op L) * siteOp k P
      simpa only [star_mul, Anderson.star_siteOp, star_star] using hs.symm
    exact ((hS k hkW P).mul_right (hA k hk P)).mul_right hs'
  · have hc := commute_of_fixed_disjoint hd
      (WeakLink.localize_eq_of_commute _ W fun k hk P => (hS k hk P).symm)
      (WeakLink.localize_eq_of_commute _ Z fun k hk P => (hA k hk P).symm)
    rw [inEigenbasis,hc.eq,Matrix.mul_assoc,show (S : Op L)*star (S : Op L) = 1 from Unitary.coe_mul_star_self S,mul_one]
    exact hA

theorem supported_cut (k : Fin L) (J Δ : ℝ) : MFI.SupportedOn (ball k 1) (cutBond J Δ k) := by
  intro i hi P
  by_cases hk : k.val+1 < L
  · let y : Fin L := ⟨k.val+1,hk⟩
    have hki : i ≠ k := by intro e; subst i; simp [ball] at hi
    have hyi : i ≠ y := by intro e; subst i; simp [ball,y] at hi; omega
    have hp (a : Fin 3) := Commute.mul_right (Anderson.siteOp_commute hki P (pauli a))
      (Anderson.siteOp_commute hyi P (pauli a))
    exact (by simpa only [cutBond,hk,↓reduceDIte,hop,zz,y] using
      (((hp 0).add_right (hp 1)).smul_right (J : ℂ)).add_right ((hp 2).smul_right (Δ : ℂ)))
  · simp [cutBond,hk]

theorem supported_difference {d r : ℕ} {j k : Fin L} {S : unitaryGroup (Config L) ℂ} {A : Op L}
    (hS : MFI.SupportedOn (ball j d) (S : Op L)) (hA : MFI.SupportedOn (ball k r) A) :
    MFI.SupportedOn (ball j (d+2*r)) (inEigenbasis S A - A) := by
  by_cases hd : Disjoint (ball j d) (ball k r)
  · have hc := commute_of_fixed_disjoint hd
      (WeakLink.localize_eq_of_commute _ _ fun i hi P => (hS i hi P).symm)
      (WeakLink.localize_eq_of_commute _ _ fun i hi P => (hA i hi P).symm)
    have eq : inEigenbasis S A = A := by
      rw [inEigenbasis,hc.eq,Matrix.mul_assoc,show (S : Op L)*star (S : Op L) = 1 from Unitary.coe_mul_star_self S,mul_one]
    rw [eq,sub_self]
    exact fun _ _ _ => Commute.zero_right _
  · obtain ⟨y,hy,hy'⟩ := Finset.not_disjoint_iff.mp hd
    have sub : ball k r ⊆ ball j (d+2*r) := by
      intro x hx
      simp [ball] at hy hy' hx ⊢
      omega
    exact (supported_conjugate hS (hA.mono sub)
      (Or.inl (ball_subset_ball (by rw [Nat.dist_self]; omega)))).sub (hA.mono sub)

theorem partialHam_isHermitian (J Δ : ℝ) (ω : Disorder) (o : ℕ) (active : Finset (Fin L)) :
    (partialHam J Δ ω o active).IsHermitian := by
  apply (boxHam_isHermitian 0 Δ ω o L).add
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ => (cutBond_isHermitian J 0 k).eq

theorem partialHam_difference {d : ℕ} {j : Fin L} {S : unitaryGroup (Config L) ℂ}
    (hS : MFI.SupportedOn (ball j d) (S : Op L)) (J Δ : ℝ) (ω : Disorder) (o : ℕ)
    (active : Finset (Fin L)) :
    MFI.SupportedOn (ball j (d+2)) (inEigenbasis S (partialHam J Δ ω o active) - partialHam J Δ ω o active) := by
  let field (k : Fin L) := (ω (o+k.val) : ℂ) • siteOp k (pauli 2)
  let onsite (k : Fin L) := field k + cutBond 0 Δ k
  have hf (k : Fin L) : MFI.SupportedOn (ball k 1) (onsite k) := by
    intro i hi P
    have hik : i ≠ k := by intro e; subst i; simp [ball] at hi
    exact (Commute.smul_right (Anderson.siteOp_commute hik P (pauli 2)) (ω (o+k.val) : ℂ)).add_right (supported_cut k 0 Δ i hi P)
  have heq : partialHam J Δ ω o active = (∑ k, onsite k) + ∑ k ∈ active, cutBond J 0 k := rfl
  intro i hi P
  have h1 := Commute.sum_right Finset.univ _ (siteOp i P) fun k _ => supported_difference hS (hf k) i hi P
  have h2 := Commute.sum_right active _ (siteOp i P) fun k _ => supported_difference hS (supported_cut k J 0) i hi P
  have he : inEigenbasis S (partialHam J Δ ω o active) - partialHam J Δ ω o active =
      (∑ k, (inEigenbasis S (onsite k) - onsite k)) +
        ∑ k ∈ active, (inEigenbasis S (cutBond J 0 k) - cutBond J 0 k) := by
    simp only [heq,inEigenbasis,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
    abel
  rw [he]
  exact h1.add_right h2

/-- The operator-norm bound for the error created at a single passing bond. -/
def sweepError (J δ : ℝ) : ℝ := 24*|J| * (32*|J|/(δ-12*|J|))

/-- A passing bond can be removed from any active subset by a gate of radius
two. Its full error has radius four and a quadratic norm bound. -/
theorem goodHopping_local_step_near {J Δ δ : ℝ} {ω : Disorder} {o : ℕ}
    (hδ : 0 < δ) (hsmall : 76*|J| ≤ δ) {j : Fin L} (hg : j ∈ goodHoppings J Δ ω o L δ)
    (active : Finset (Fin L)) (hj : j ∈ active) :
    ∃ S : unitaryGroup (Config L) ℂ, MFI.SupportedOn (ball j 2) (S : Op L) ∧
      ‖S.val-1‖ ≤ 32*|J|/(δ-12*|J|) ∧
      let E := inEigenbasis S (partialHam J Δ ω o active) - partialHam J Δ ω o (active.erase j)
      MFI.SupportedOn (ball j 4) E ∧ ‖E‖ ≤ sweepError J δ := by
  classical
  obtain ⟨hphys,hbox⟩ := (Finset.mem_filter.mp hg).2
  obtain ⟨c,b,x,hx,he,ha,hm,h4,hF⟩ := bond_window hphys
  rw [← ha, ← hm] at hbox
  have hh := BoxSep.single_bond_step c b x hx hF hbox (η := 6*|J|) hδ
    (by have hn : ((c.blocksFun b-1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : c.blocksFun b-1 ≤ 3)
        nlinarith [mul_le_mul_of_nonneg_right hn (abs_nonneg J)])
    (by linarith [abs_nonneg J]) (by linarith [abs_nonneg J])
  rw [he,show 2*(6*|J|) = 12*|J| by ring] at hh
  have hden : 0 < δ-12*|J| := by linarith [abs_nonneg J]
  have hu : 32*|J|/(δ-12*|J|) ≤ 1/2 := (div_le_iff₀ hden).mpr (by linarith)
  obtain ⟨S,hS,near,bound⟩ := hh.erase_hopping_uniform hu
  have hn := bound active hj
  have hs : MFI.SupportedOn (ball j 2) (S : Op L) := hS.mono (by
    intro k hk
    have h := (HeavyTail.index_eq_iff c b k).mp (Finset.mem_filter.mp hk).2
    rw [ha,hm] at h
    simp only [bondWindowLength,bondWindowStart] at h
    simp [ball]; omega)
  refine ⟨S,hs,near,?_,hn.trans ?_⟩
  · have eq : partialHam J Δ ω o active = partialHam J Δ ω o (active.erase j) + cutBond J 0 j := by
      simp only [partialHam]
      rw [add_assoc,Finset.sum_erase_add _ _ hj]
    have heq : inEigenbasis S (partialHam J Δ ω o active) - partialHam J Δ ω o (active.erase j) =
        (inEigenbasis S (partialHam J Δ ω o active) - partialHam J Δ ω o active) + cutBond J 0 j := by
      rw [eq]; abel
    rw [heq]
    intro i hi P
    exact (partialHam_difference hs J Δ ω o active i hi P).add_right
      (((supported_cut j J 0).mono (ball_subset_ball (by rw [Nat.dist_self]; decide))) i hi P)
  · have hn' : (c.blocksFun b : ℝ)+2 ≤ 6 := by exact_mod_cast (by omega : c.blocksFun b+2 ≤ 6)
    unfold sweepError
    nlinarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ 4*|J| * (32*|J|/(δ-12*|J|)) by positivity)]

theorem goodHopping_local_step {J Δ δ : ℝ} {ω : Disorder} {o : ℕ}
    (hδ : 0 < δ) (hsmall : 76*|J| ≤ δ) {j : Fin L} (hg : j ∈ goodHoppings J Δ ω o L δ)
    (active : Finset (Fin L)) (hj : j ∈ active) :
    ∃ S : unitaryGroup (Config L) ℂ, MFI.SupportedOn (ball j 2) (S : Op L) ∧
      let E := inEigenbasis S (partialHam J Δ ω o active) - partialHam J Δ ω o (active.erase j)
      MFI.SupportedOn (ball j 4) E ∧ ‖E‖ ≤ sweepError J δ := by
  obtain ⟨S,supp,_,rest⟩ := goodHopping_local_step_near hδ hsmall hg active hj
  exact ⟨S,supp,rest⟩

end BoundedMBL
