import imbrie.ext.bounded_mbl.BlockCharge
import imbrie.ext.bounded_mbl.FrameResampling

/-! # Boundary charge disturbance for products of conserving local rotations -/

open MBL Matrix MBL.Imbrie NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

def regionZ (S : Finset (Fin L)) : Op L := ∑ i ∈ S,siteOp i (pauli 2)

theorem regionZ_diagonal (S : Finset (Fin L)) :
    regionZ S=diagonal (fun s => (blockCharge S s:ℂ)) := by
  ext s t
  by_cases eq : s=t
  · subst t
    have sign (b : Fin 2) : ((Anderson.zsign b).re:ℂ)=Anderson.zsign b := by fin_cases b <;> simp [Anderson.zsign]
    simp [regionZ,Matrix.sum_apply,blockCharge,Anderson.siteOp_pauli_two,sign]
  · simp [regionZ,Matrix.sum_apply,Anderson.siteOp_pauli_two,diagonal_apply_ne _ eq]

private theorem local_charge_commutator {X : Op L} {W : Finset (Fin L)} (supp : MFI.SupportedOn W X)
    (S : Finset (Fin L)) :
    X*regionZ S-regionZ S*X=∑ k ∈ S ∩ W,(X*siteOp k (pauli 2)-siteOp k (pauli 2)*X) := by
  rw [regionZ,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_subset Finset.inter_subset_left
  intro k hk hn
  have off : k ∉ W := fun h => hn (Finset.mem_inter.mpr ⟨hk,h⟩)
  exact sub_eq_zero.mpr (supp k off (pauli 2)).symm.eq

/-- For a prefix, a conserving interval term strictly away from the cut
commutes with its charge. Crossing terms pay at most their length in
the commutator estimate, absorbed by the positive spatial weight. -/
theorem Interaction.prefix_charge_commutator {κ : Type*} [Fintype κ] (A : Interaction L κ)
    (ints : A.Intervals) (conserve : ∀ x,Commute (A.term x) (regionZ Finset.univ))
    {μ b : ℝ} (hμ : 0 < μ) (bound : A.Bounded μ b) (c : Fin L) :
    ‖A.total*regionZ (Finset.Iic c)-regionZ (Finset.Iic c)*A.total‖ ≤ (2/μ)*b := by
  let S := Finset.Iic c
  let Q := regionZ S
  have term (x : κ) : ‖A.term x*Q-Q*A.term x‖ ≤
      (2/μ)*(if c ∈ A.region x then A.weight μ x else 0) := by
    let W := A.region x
    have eq := local_charge_commutator (A.supported x) S
    by_cases hc : c ∈ A.region x
    · rw [ite_eq_left hc]
      change ‖A.term x*regionZ S-regionZ S*A.term x‖ ≤ _
      rw [eq]
      have each (j : Fin L) : ‖A.term x*siteOp j (pauli 2)-siteOp j (pauli 2)*A.term x‖ ≤ 2*‖A.term x‖ := by
        refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
        have hz := Anderson.norm_siteOp_pauli_le j 2
        nlinarith only [mul_le_mul_of_nonneg_left hz (norm_nonneg (A.term x))]
      have sz : ((S ∩ W).card:ℝ) ≤ W.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      have budget : (W.card:ℝ) ≤ Real.exp (μ*W.card)/μ := by
        apply (le_div_iff₀ hμ).mpr
        linarith only [Real.add_one_le_exp (μ*W.card)]
      calc
        _ ≤ ∑ _j ∈ S ∩ W, 2*‖A.term x‖ := (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => each j)
        _ = (S ∩ W).card*(2*‖A.term x‖) := by simp [nsmul_eq_mul]
        _ ≤ (Real.exp (μ*W.card)/μ)*(2*‖A.term x‖) :=
          mul_le_mul_of_nonneg_right (sz.trans budget) (by positivity)
        _ = _ := by unfold weight; dsimp only [W]; ring
    · rw [ite_eq_right hc,mul_zero]
      by_cases zero : A.term x=0
      · simp [zero]
      by_cases inside : W ⊆ S
      · have e := local_charge_commutator (A.supported x) Finset.univ
        rw [Finset.univ_inter,sub_eq_zero.mpr (conserve x).eq] at e
        rw [Finset.inter_eq_right.mpr inside] at eq
        have zeroComm : A.term x*Q-Q*A.term x=0 := eq.trans e.symm
        rw [zeroComm,norm_zero]
      · have dis : Disjoint S W := by
          obtain ⟨r,hr,out⟩ := Finset.not_subset.mp inside
          apply Finset.disjoint_left.mpr
          intro j hj hw
          apply hc
          apply ints x zero j hw r hr
          exact Finset.mem_Icc.mpr ⟨Finset.mem_Iic.mp hj,(lt_of_not_ge (fun le => out (Finset.mem_Iic.mpr le))).le⟩
        rw [show S ∩ A.region x=∅ from Finset.disjoint_iff_inter_eq_empty.mp dis,Finset.sum_empty] at eq
        simp [Q,eq]
  unfold total
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun x _ => term x).trans
    (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (bound c) (by positivity)))

theorem frameProduct_prefix_charge {κ : ℕ → Type} [∀ j,Fintype (κ j)]
    (A : (j : ℕ) → Interaction L (κ j)) (U : ℕ → unitaryGroup (Config L) ℂ) (c : Fin L)
    (n : ℕ) (a : ℕ → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (ints : ∀ j < n,(A j).Intervals) (conserve : ∀ j < n,∀ x,Commute ((A j).term x) (regionZ Finset.univ))
    (bound : ∀ j < n,(A j).Bounded μ (a j)) (sk : ∀ j < n,star (A j).total= -(A j).total)
    (unit : ∀ j < n,(U j : Op L)=exp (A j).total) :
    let Q := regionZ (Finset.Iic c)
    ‖(frameProduct U n : Op L)*Q-Q*(frameProduct U n : Op L)‖ ≤ (2/μ)*∑ j ∈ Finset.range n,a j := by
  intro Q
  apply (frameProduct_intertwining_le _ _ U U n Q sk sk unit unit).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => (A j).prefix_charge_commutator (ints j (Finset.mem_range.mp hj))
    (conserve j (Finset.mem_range.mp hj)) hμ (bound j (Finset.mem_range.mp hj)) c

/-- Exact eigenframe secant for a common block field shift. A small
disturbance at a cut is usable if the two labels keep overlap. -/
theorem block_charge_level_secant (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (ω : Disorder) (h : ℝ)
    (U V : unitaryGroup (Config L) ℂ)
    (left : (inEigenbasis U (boxHam J Δ (shiftFields (regionFields o S) h ω) o L)).IsDiag)
    (right : (inEigenbasis V (boxHam J Δ ω o L)).IsDiag) (s : Config L) :
    let D := inEigenbasis U (boxHam J Δ (shiftFields (regionFields o S) h ω) o L)
    let E := inEigenbasis V (boxHam J Δ ω o L)
    ‖D s s-E s s-(h:ℂ)*(blockCharge S s:ℂ)‖ * ‖((U:Op L)*star (V:Op L)) s s‖ ≤
      |h| * ‖(U:Op L)*regionZ S-regionZ S*(U:Op L)‖ := by
  rw [regionZ_diagonal]
  apply diagonal_charge_secant_overlap _ _ U V left right s
  rw [boxHam_shiftFields,add_sub_cancel_left]
  ext u v
  by_cases e : u=v
  · subst v; simp
  · simp [diagonal_apply_ne _ e]

end BoundedMBL
