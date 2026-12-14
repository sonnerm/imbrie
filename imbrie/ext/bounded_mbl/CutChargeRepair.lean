import imbrie.ext.bounded_mbl.MergedEnergy
import imbrie.ext.bounded_mbl.BoundaryCharge
import imbrie.ext.bounded_mbl.GapRepair

/-! # Charge disturbance of a matched frame at a separated physical cut -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
variable {L : ℕ}

/-- The commutator with prefix charge sees only the endpoint spin of the
removed bond, for arbitrary internal hopping and diagonal interactions. -/
theorem prefix_ham_charge (J Δ : ℝ) (o : ℕ) (ω : Disorder) (c : Fin L) :
    let H := boxHam J Δ ω o L
    let Q := regionZ (Finset.Iic c)
    ‖H*Q-Q*H‖ ≤ 4*|J| := by
  intro H Q
  let S := Finset.Iic c
  let B := cutBond J 0 c
  have comm : Commute (chargePinch S H) Q := by
    change _ * regionZ S = regionZ S * _
    rw [regionZ_diagonal]
    ext s t
    simp only [diagonal_mul,mul_diagonal,chargePinch,of_apply]
    split <;> simp_all [mul_comm]
  have eq : H=chargePinch S H+B := by
    have h : H-chargePinch S H=B := boxHam_sub_chargePinch_prefix ..
    rw [← h]; abel
  have same : H*Q-Q*H=B*Q-Q*B := by
    conv_lhs => rw [eq,add_mul,mul_add,comm.eq]
    abel
  rw [same]
  have endpoint : B*Q-Q*B=B*siteOp c (pauli 2)-siteOp c (pauli 2)*B := by
    change B*regionZ S-regionZ S*B=_
    rw [regionZ,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.sum_eq_single c]
    · intro i hi ne
      apply sub_eq_zero.mpr
      by_cases hc : c.val+1<L
      · let j : Fin L := ⟨c.val+1,hc⟩
        have ij : i≠j := by
          have le := Finset.mem_Iic.mp hi
          intro e
          change i.val ≤ c.val at le
          subst i
          dsimp only [j] at le
          omega
        have atSite (a : Fin 3) := Commute.mul_right (Anderson.siteOp_commute ne (pauli 2) (pauli a))
          (Anderson.siteOp_commute ij (pauli 2) (pauli a))
        exact (by simpa [B,cutBond,hc,hop,j] using
          (((atSite 0).add_right (atSite 1)).smul_right (J:ℂ)).symm.eq)
      · simp [B,cutBond,hc]
    · simp [S]
  rw [endpoint]
  have hb : ‖B‖ ≤ 2*|J| := by simpa [B] using norm_cutBond_le J 0 c
  have hz := Anderson.norm_siteOp_pauli_le (L := L) c 2
  refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans ?_)
  nlinarith only [mul_le_mul hb hz (norm_nonneg _) (by positivity : 0 ≤ 2*|J|)]

/-- A frame matched to a charge-preserving trial basis inherits charge control
from physical level spacing and the boundary commutator. -/
theorem matched_charge_disturbance (H : Op L) (q e : Config L → ℝ)
    (U P : unitaryGroup (Config L) ℂ) {δ : ℝ} (hd : 0<δ)
    (sep : ∀ s t, s≠t → δ ≤ |e s-e t|)
    (diag : inEigenbasis U H=diagonal (fun s => (e s:ℂ)))
    (near : ‖(U:Op L)-(P:Op L)‖ ≤ 1/4) :
    let Q := diagonal (fun s => (q s:ℂ))
    Commute (P:Op L) Q →
    ‖(U:Op L)*Q-Q*(U:Op L)‖ ≤ (6/δ)*‖H*Q-Q*H‖ := by
  intro Q pc
  let Y := inEigenbasis U Q
  let X := U*star P
  let R := Y-diagonal Y.diag
  have off : ‖R‖ ≤ (2/δ)*‖H*Q-Q*H‖ := by
    have h := norm_offdiag_le_commutator e hd sep Y
    rw [← diag,← inEigenbasis_mul,← inEigenbasis_mul,← inEigenbasis_sub,norm_inEigenbasis] at h
    exact h
  have xn : ‖(X:Op L)-1‖ ≤ 1/4 := by
    have eq : (X:Op L)-1=((U:Op L)-(P:Op L))*star (P:Op L) := by
      rw [sub_mul,show (P:Op L)*star (P:Op L)=1 from Unitary.coe_mul_star_self P]; rfl
    rw [eq,← Unitary.coe_star,CStarRing.norm_mul_coe_unitary]
    exact near
  have px : (X:Op L)*Q=Y*(X:Op L) := by
    have sp : star (P:Op L)*Q=Q*star (P:Op L) := by
      calc
        _ = star (P:Op L)*((P:Op L)*Q)*star (P:Op L) := by
          rw [pc.eq,Matrix.mul_assoc,Matrix.mul_assoc Q,show (P:Op L)*star (P:Op L)=1 from Unitary.coe_mul_star_self P,mul_one]
        _ = _ := by rw [← Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul]
    simp only [X,Submonoid.coe_mul,Unitary.coe_star,Y,inEigenbasis,Matrix.mul_assoc,sp,
      ← Matrix.mul_assoc (star (U:Op L)) (U:Op L),Unitary.coe_star_mul_self,one_mul]
  have dd : ‖diagonal Y.diag-Q‖ ≤ 2*‖R‖ := by
    rw [show Q=diagonal (fun s => (q s:ℂ)) from rfl,diagonal_sub,l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro s
    have hnear : ‖(X:Op L) s s-1‖ ≤ 1/4 := by simpa using (entry_le_norm ((X:Op L)-1) s s).trans xn
    have hov : 1/2 ≤ ‖(X:Op L) s s‖ := by
      have n := norm_sub_norm_le (1:ℂ) ((X:Op L) s s)
      rw [norm_one,norm_sub_rev] at n
      linarith
    have elem := congrArg (fun M : Op L => M s s) (show R*(X:Op L)=(X:Op L)*Q-diagonal Y.diag*(X:Op L) by
      rw [px]; exact sub_mul ..)
    change (R*(X:Op L)) s s=_ at elem
    simp only [Q,Matrix.sub_apply,mul_diagonal,diagonal_mul] at elem
    have lim := (entry_le_norm (R*(X:Op L)) s s).trans_eq (CStarRing.norm_mul_coe_unitary R X)
    rw [elem,mul_comm ((X:Op L) s s),← sub_mul,norm_mul,norm_sub_rev] at lim
    change ‖Y.diag s - (q s:ℂ)‖ ≤ _
    linarith only [lim,mul_le_mul_of_nonneg_left hov (norm_nonneg (Y.diag s-(q s:ℂ)))]
  have iden : (U:Op L)*Q-Q*(U:Op L)=(Y-Q)*(U:Op L) := by
    simp only [Y,inEigenbasis,sub_mul,Matrix.mul_assoc,Unitary.coe_star_mul_self,mul_one]
  rw [iden,CStarRing.norm_mul_coe_unitary]
  have tr := norm_add_le R (diagonal Y.diag-Q)
  rw [show R+(diagonal Y.diag-Q)=Y-Q by dsimp [R]; abel] at tr
  linarith only [tr,dd,off,show (6/δ)*‖H*Q-Q*H‖=3*((2/δ)*‖H*Q-Q*H‖) by ring]

/-- One exact cut basis serves as a trial basis on the entire shift line.
Restoring the missing physical bond costs only its norm. -/
theorem prefix_trial_line (J Δ : ℝ) (o : ℕ) (c : Fin L) (ω : Disorder) :
    let S := Finset.Iic c
    ∃ P : unitaryGroup (Config L) ℂ, Commute (P:Op L) (regionZ S) ∧
      ∀ h, let ν := shiftFields (regionFields o S) h ω
        ‖inEigenbasis P (boxHam J Δ ν o L) - diagonal (fun s => (chargeEnergy J Δ o S c ν s:ℂ))‖ ≤ 2*|J| := by
  intro S
  obtain ⟨P,sector,diag⟩ := chargeEnergy_exact J Δ o S c ω
  have pc : Commute (P:Op L) (regionZ S) := by
    rw [regionZ_diagonal]
    ext s t
    rw [diagonal_mul,mul_diagonal]
    by_cases eq : blockCharge S s=blockCharge S t
    · simp [eq,mul_comm]
    · simp [sector s t eq]
  refine ⟨P,pc,?_⟩
  intro h ν
  have z : diagonal (fun s : Config L => ((h*blockCharge S s:ℝ):ℂ))=(h:ℂ) • regionZ S := by
    rw [regionZ_diagonal]
    ext s t
    by_cases eq : s=t
    · subst t; simp
    · simp [diagonal_apply_ne _ eq]
  have conj : inEigenbasis P ((h:ℂ) • regionZ S)=(h:ℂ) • regionZ S := by
    simp only [inEigenbasis,Matrix.mul_smul,Matrix.smul_mul,pc.eq,Matrix.mul_assoc,
      show (P:Op L)*star (P:Op L)=1 from Unitary.coe_mul_star_self P,mul_one]
  simp only [ν,boxHam_shiftFields,chargeEnergy_shift J Δ o S c (Finset.mem_Iic.mpr le_rfl),
    Complex.ofReal_add,← diagonal_add]
  rw [show inEigenbasis P (boxHam J Δ ω o L+diagonal (fun s => ((h*blockCharge S s:ℝ):ℂ))) =
    inEigenbasis P (boxHam J Δ ω o L)+diagonal (fun s => ((h*blockCharge S s:ℝ):ℂ)) by
      rw [z,show inEigenbasis P (boxHam J Δ ω o L+(h:ℂ) • regionZ S)=
        inEigenbasis P (boxHam J Δ ω o L)+inEigenbasis P ((h:ℂ) • regionZ S) by simp only [inEigenbasis,mul_add,add_mul],conj]]
  rw [add_sub_add_right_eq_sub,← diag,← inEigenbasis_sub,norm_inEigenbasis,boxHam_sub_chargePinch_prefix]
  simpa using norm_cutBond_le J 0 c

end BoundedMBL
