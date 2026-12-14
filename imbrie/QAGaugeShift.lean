import imbrie.QUP4Mat

/-! # Exact passage of shifts through both table modes

A shift may be any real function of the exterior spins of a birth.
The norm of the remaining difference does not increase in either
mode. In the frozen mode it suffices that the common unitary commutes
with the shift.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel QUP4Mat
namespace QAGauge
variable {L : ℕ} {Q : Finset (Fin L)}

def shiftOp (f : Config L → ℝ) : Op L := diagonal fun x => (f x : ℂ)

theorem shiftOp_zero : shiftOp (0 : Config L → ℝ) = 0 := by
  ext x y
  simp [shiftOp,diagonal_apply]

theorem shiftOp_slice {f : Config L → ℝ} (hs : MFI.SupportedOn Qᶜ (shiftOp f)) :
    ∃ c : BHFibers.Outside Q → ℝ, ∀ e, BHFibers.slice Q (shiftOp f) e = (c e : ℂ) • 1 := by
  let z : BHFibers.Inside Q := fun _ => default
  refine ⟨fun e => f ((BHFibers.labels Q).symm (z,e)),?_⟩
  intro e
  ext x y
  simp only [BHFibers.slice,submatrix_apply,Matrix.smul_apply,one_apply,smul_eq_mul]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl,mul_one]
    have he := CrowdedRun.diagonal_reads hs ((BHFibers.labels Q).symm (x,e))
      ((BHFibers.labels Q).symm (z,e)) (by
        intro i hi
        simp [BHFibers.labels,Equiv.piEquivPiSubtypeProd,Finset.mem_compl.1 hi])
    rw [he,shiftOp,diagonal_apply_eq]
  · have hn : (BHFibers.labels Q).symm (x,e) ≠ (BHFibers.labels Q).symm (y,e) :=
      fun h' => h (congrArg Prod.fst ((BHFibers.labels Q).symm.injective h'))
    rw [ite_eq_right h,mul_zero,shiftOp,diagonal_apply_ne _ hn]

theorem canon_shift_le {f : Config L → ℝ} (hs : MFI.SupportedOn Qᶜ (shiftOp f)) {A A' : Op L}
    (hA : ∀ e, (BHFibers.slice Q A e).IsHermitian) (hA' : ∀ e, (BHFibers.slice Q A' e).IsHermitian) :
    ‖QUO2aRun.canonTab Q A' - QUO2aRun.canonTab Q A - shiftOp f‖ ≤ ‖A' - A - shiftOp f‖ := by
  obtain ⟨c,hc⟩ := shiftOp_slice hs
  have he : shiftOp f = BHFibers.join Q (fun e => (c e : ℂ) • 1) := by
    ext x y
    rw [BHFibers.entry]
    split
    next h =>
      rw [← hc]
      simp only [BHFibers.slice,submatrix_apply]
      rw [show (BHFibers.labels Q).symm (((BHFibers.labels Q) x).1,((BHFibers.labels Q) x).2) = x from
        (BHFibers.labels Q).symm_apply_apply x,h,Equiv.symm_apply_apply]
    next h =>
      exact diagonal_apply_ne _ fun he => h (he ▸ rfl)
  have hcan : QUO2aRun.canonTab Q A' - QUO2aRun.canonTab Q A - shiftOp f =
      BHFibers.join Q (fun e => diagonal fun a =>
        (((QUGaugeBorel.eig (BHFibers.slice Q A' e) a - QUGaugeBorel.eig (BHFibers.slice Q A e) a -
          c e : ℝ)) : ℂ)) := by
    rw [he]
    unfold QUO2aRun.canonTab
    ext x y
    simp only [Matrix.sub_apply,Matrix.smul_apply,BHFibers.entry,smul_eq_mul]
    split_ifs
    · simp only [diagonal_apply,one_apply]
      split_ifs <;> simp
    · simp
  rw [hcan]
  refine norm_join_le Q _ (norm_nonneg _) fun e => ?_
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  rw [Complex.norm_real,Real.norm_eq_abs,QUGaugeBorel.eig_of (hA' e),QUGaugeBorel.eig_of (hA e)]
  have hw := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le (hA' e) (hA e) (c e) a
  rw [← hc] at hw
  exact hw.trans (norm_slice_le Q (A' - A - shiftOp f) e)

end QAGauge
