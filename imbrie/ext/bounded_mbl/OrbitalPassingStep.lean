import imbrie.ext.bounded_mbl.WeightedSpins
import imbrie.ext.bounded_mbl.FrameResampling
import imbrie.ext.bounded_mbl.OrbitalHoppingCollar

/-! # The common rotation of passing terms in the Anderson frame -/

open MBL Matrix NormedSpace Anderson MeasureTheory MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.FreeRotation

theorem pauli_motion {L : ℕ} {ι : Type*} [Fintype ι] (A : Interaction L ι)
    (P : unitaryGroup (Config L) ℂ) (fr : (P : Op L)=exp A.total)
    (sk : star A.total= -A.total) {μ a : ℝ} (hm : 0≤μ) (ha : 0≤a)
    (hA : A.Bounded μ a) (i : Fin L) (s : Fin 3) :
    ‖lbit P i s-siteOp i (pauli s)‖ ≤ 2*a := by
  let Z := siteOp i (pauli s)
  have supp : MFI.SupportedOn {i} Z := by
    intro j out Q
    apply Anderson.siteOp_commute
    exact fun eq => out (Finset.mem_singleton.mpr eq)
  have sum := norm_commutator_sum_touching A.term A.region A.supported supp
  have count := Interaction.touching_norm hm hA ({i} : Finset (Fin L))
  rw [Finset.card_singleton,Nat.cast_one,one_mul] at count
  have bound : ‖A.total*Z-Z*A.total‖ ≤ 2*a := sum.trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left count (by norm_num))
      (Anderson.norm_siteOp_pauli_le i s) (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have h := (exp_intertwining_le A.total A.total Z sk sk).trans bound
  rw [← fr] at h
  have id : (P : Op L)*(lbit P i s-Z) = Z*(P : Op L)-(P : Op L)*Z := by
    simp only [lbit,mul_sub,← Matrix.mul_assoc,Z]
    rw [show (P : Op L)*star (P : Op L)=1 from Unitary.coe_mul_star_self P,one_mul]
  rw [← CStarRing.norm_coe_unitary_mul P (lbit P i s-Z),id,norm_sub_rev]
  exact h

/-- Given the localized passing generator and hopping, one unitary transports
the failing matrix exactly, produces a smaller interval interaction, and
controls all physical Pauli displacements. The tail estimate is in the
intermediate orbital frame, before the Anderson padding estimate below. -/
theorem orbital_passing_step {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : unitaryGroup (Config L) ℂ) (H D fail : Op L) (A : Interaction L ι) (V : Interaction L κ)
    (split : inEigenbasis F H=D+V.total+fail)
    (cancel : A.total*D-D*A.total+V.total=0) (sk : star A.total= -A.total)
    (ia : A.Intervals) (iv : V.Intervals) (ne : ∀ k, (V.region k).Nonempty)
    {μ ν a b : ℝ} (hn : 0<ν) (hm : ν<μ) (ha : 0≤a) (hb : 0≤b)
    (hA : A.Bounded μ a) (hV : V.Bounded μ b) (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let k := 4*Real.exp 1*a/(μ-ν)
    ∃ (P : unitaryGroup (Config L) ℂ) (R : Interaction L (Finset (Fin L))),
      (P : Op L)=exp A.total ∧ inEigenbasis (P*F) H=D+inEigenbasis P fail+R.total ∧
      R.Intervals ∧ R.Bounded ν (b*k/(1-k)) ∧
      (∀ i s, ‖lbit (P*F) i s-lbit F i s‖≤2*a) ∧
      ∀ i s r, tail P i s r≤(2*Real.exp μ/(1-k))*Real.exp (-ν*r) := by
  intro k
  let E := Interaction.scaled 0 V
  have zero : E.total=0 := by simp [E,Interaction.scaled_total]
  have ez : E.Bounded μ 0 := by
    intro i
    change (Interaction.scaled 0 V).siteMass μ i ≤ 0
    rw [Interaction.scaled_mass (le_refl 0),zero_mul]
  obtain ⟨R,eq,bound,reg,terms⟩ := Interaction.elimination_interaction A V E D
    (cancel.trans zero.symm) ne ne hn.le hm ha hb (le_refl 0) hA hV ez small
  let inv := invertibleExpOfMemBall (𝕂 := ℂ) (x := A.total) (by rw [expSeries_radius_eq_top]; exact edist_lt_top ..)
  let P : unitaryGroup (Config L) ℂ := ⟨exp A.total,by
    change exp A.total ∈ unitary (Op L)
    rw [Unitary.mem_iff,star_exp,sk]
    exact ⟨inv.invOf_mul_self,inv.mul_invOf_self⟩⟩
  refine ⟨P,R,rfl,?_,?_,by simpa only [add_zero,k] using bound,?_,
    lbit_tail_of_generator A ia P rfl sk hn hm ha hA small⟩
  · have comp : inEigenbasis (P*F) H=inEigenbasis P (inEigenbasis F H) := by
      simp only [inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
    rw [comp,split]
    change exp A.total*(D+V.total+fail)*star (exp A.total)=D+exp A.total*fail*star (exp A.total)+R.total
    rw [star_exp,sk,mul_add,add_mul,eq]; abel
  · apply Interaction.resum_intervals _ _ R reg terms
    intro n x
    cases x with
    | inl x => exact Interaction.intervals_scaled (Interaction.nested_intervals ia iv n) _ x
    | inr x => exact Interaction.intervals_scaled (Interaction.nested_intervals ia (Interaction.intervals_scaled iv 0) n) _ x
  · intro i s
    have id : lbit (P*F) i s-lbit F i s =
        inEigenbasis (star F) (lbit P i s-siteOp i (pauli s)) := by
      simp only [lbit,inEigenbasis,Unitary.coe_star,star_star,Submonoid.coe_mul,star_mul,mul_sub,sub_mul,Matrix.mul_assoc]
    rw [id,norm_inEigenbasis]
    exact pauli_motion A P rfl sk (hn.trans hm).le ha hA i s

/-- Convert the intermediate exponential tail into a physical tail. The
random padding majorant is uniform over every admissible generator. -/
theorem orbital_passing_spin_law {n : ℕ} (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (x : Fin (n+1)) (b r : ℕ) {C ν : ℝ} :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω (P : unitaryGroup (Config (n+1)) ℂ) (s : Fin 3),
        tail P x s b≤C*Real.exp (-ν*b) →
        tail (P*(orbitalStart J 0 ω (n+1)).frame) x s (b+r)≤E ω) ∧
      (∫ ω,E ω ∂law) ≤ 2*(C*Real.exp (-ν*b))+
        8192*Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*(3/4:ℝ)^r := by
  obtain ⟨E,me,mi,h,avg⟩ := physical_padded_pauli_law J hJ small x b r
  let t := 2*(C*Real.exp (-ν*b))
  refine ⟨fun ω => t+E ω,measurable_const.add me,(integrable_const _).add mi,?_,?_⟩
  · intro ω P s near
    exact (h ω P s).trans (add_le_add_left (mul_le_mul_of_nonneg_left near (by norm_num : (0:ℝ)≤2)) _)
  · rw [integral_add (integrable_const _) mi,integral_const,probReal_univ,one_smul]
    exact add_le_add_right avg t

end BoundedMBL.FreeRotation

