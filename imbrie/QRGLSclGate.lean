import imbrie.QRGLScl
import imbrie.QRM11W

/-! # QRGLSclGate · proof of `QRGLScl.SclGateStmt` (the gates after the births scale). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX.PW PX.RS PX.RP

namespace QRGLScl.GateAux

variable {L : ℕ}

theorem rad_smul {t : ℝ} (ht : 0 < t) (ω : Disorder) (Q : Birth.Geometry.Ival) :
    rad (QRM11L.smulD t ω) Q = t * rad ω Q := by
  unfold rad Birth.Records.radius
  have : (∑ x ∈ Q.sites, (field (QRM11L.smulD t ω) x ^ 2 +
        transverse (QRM11L.smulD t ω) x ^ 2) +
      ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond (QRM11L.smulD t ω) k ^ 2) =
      t ^ 2 * (∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) +
      ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp [field, transverse, QRM11L.smulD]; ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      simp [bond, QRM11L.smulD]; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]

theorem gB_smul (W : I1WRun.WPar) {t : ℝ} (ht : 0 < t) (ω : Disorder) (o : ℤ) (k : ℕ) (S : PP.Iv) :
    I1WRun.gB W (QRM11L.smulD t ω) o L k S = t * I1WRun.gB W ω o L k S := by
  unfold I1WRun.gB
  rw [rad_smul ht]; ring

theorem gSum_smul (K : Op L) (B S : Finset (Fin L)) {t : ℝ} (ht : 0 < t) (g : ℝ) :
    I1WRun.gSum ((t : ℂ) • K) B S (t * g) = I1WRun.gSum K B S g := by
  unfold I1WRun.gSum I1Gate.gateSum
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun a' _ => ?_
  rw [QRM11W.lam_smul _ _ _ _ ht, QRM11W.lam_smul _ _ _ _ ht, ← mul_sub, mul_div_mul_left _ _ ht.ne']

theorem birthOp_rel {P P' : PX.Params} {Z Z' : GState L} {t : ℝ}
    (hb : P'.b = P.b) (e : I1QRel.RIso Z Z') (hv : SclVals t e) (C B : PP.Iv) :
    birthOp P' Z' C B = (t : ℂ) • birthOp P Z C B := by
  have hk : Z'.st.k = Z.st.k := e.k_eq
  unfold birthOp
  rw [smul_add, Finset.smul_sum]
  congr 1
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine (Fintype.sum_equiv e.ea _ _ fun j => ?_).symm
    simp only [QPMRBirthOp.asgAtom_iff e, hv.atom]
  · rw [← tsum_const_smul'', ← e.ep.tsum_eq]
    refine tsum_congr fun q => ?_
    simp only [QPMRBirthOp.asgPend_iff e hb, hv.pend]
    split_ifs <;> simp

end QRGLScl.GateAux

namespace QRGLScl
open GateAux

theorem sclGate (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : QRGLScl.SclGateStmt F par' γ := by
  intro L ω t ht Z Z' hZ g g' hg bs
  obtain ⟨e, hv⟩ := hZ
  have hk : Z'.st.k = Z.st.k := e.k_eq
  have hb : (F.Pr γ (QRM11L.smulD t ω)).b = (F.Pr γ ω).b := rfl
  unfold I1WRun.setGates
  induction bs generalizing g g' with
  | nil => exact hg
  | cons q bs ih =>
    simp only [List.foldl_cons]
    apply ih
    intro C
    by_cases hC : C = q.2.1
    · subst hC
      have hgb : I1WRun.gB (QPT1Def.WT F par' γ (QRM11L.smulD t ω)) (QRM11L.smulD t ω) 0 L Z'.st.k q.2.2 =
          t * I1WRun.gB (QPT1Def.WT F par' γ ω) ω 0 L Z.st.k q.2.2 := by
        rw [hk]; exact gB_smul _ ht _ _ _ _
      simp only [I1WRun.birthGate, Function.update_self]
      rw [hgb]
      refine Prod.ext ?_ rfl
      have hK := birthOp_rel (P := F.Pr γ ω) (P' := F.Pr γ (QRM11L.smulD t ω)) hb e hv q.1 q.2.1
      change par'.ϑ (I1WRun.gSum (birthOp (F.Pr γ (QRM11L.smulD t ω)) Z' q.1 q.2.1) _ _ _) =
        par'.ϑ (I1WRun.gSum (birthOp (F.Pr γ ω) Z q.1 q.2.1) _ _ _)
      rw [hK]
      exact congrArg _ (gSum_smul _ _ _ ht _)
    · simp only [Function.update_of_ne hC]
      exact hg C

end QRGLScl
