import imbrie.QAGaugeWindowCharge
import imbrie.QAGaugeWindowPV
import imbrie.QAGaugeWindowLow
import imbrie.QPTwoCopyAverage

/-! # Crowded cancellation inside the window

Every accepted shell is uncapped and all shells are accepted.
Summing before averaging removes all dependence on the core weights.
The low-frequency bound then applies to the localized reference.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel PX

namespace QAGauge

variable {L : ℕ} {U : I1WRun.WSt L} {P : Params} {i : U.Y.st.ord.idx}

theorem LocalRead.aggregate (h : LocalRead U.Y i) (par : I1FRun.Params)
    (hi : ¬ QUNv.lF P U.Y i) (hc : Weak.Crowded P U.Y.st i)
    (hd : I1TCover.RegDisj U.F) :
    I1WPass.Aghat P U.Y.st (I1WTRun.compPrimT par P U.F U.gt U.Y.st) i = invRef P U.Y i := by
  have ha : I1JPass.AdmittedF P U.Y.st i := of_not_not (fun hn => hi (.inr ⟨hc,hn⟩))
  have hs : Weak.acc P U.Y.st i = Weak.shells U.Y.st i := Finset.filter_true_of_mem ha
  unfold I1WPass.Aghat
  rw [hs]
  simp only [I1WPass.Ahat,I1WPass.cap,ite_eq_left hc,Complex.ofReal_one,one_smul]
  let cs : I1WPrim.Units L := I1WPrim.coreUnits U.F U.gt
  change ∑ t ∈ Weak.shells U.Y.st i, I1WPrim.shellS P cs U.Y.st i t = _
  unfold I1WPrim.shellS
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum,h.reconstruct P]
  rw [← Finset.sum_smul,← Complex.ofReal_sum,TwoCopyAverage.wt_sum cs
    (QRLE.units_disj U.F U.gt hd),Complex.ofReal_one,one_smul]

theorem LocalRead.correction_eq (h : LocalRead U.Y i) (par : I1FRun.Params)
    (hi : ¬ QUNv.lF P U.Y i) (hc : Weak.Crowded P U.Y.st i)
    (hd : I1TCover.RegDisj U.F) :
    correction P U par i = PX.comm (localInverse P.χ (Weak.win P U.Y.st i)
      (localRef U.Y i) (Weak.goff U.Y.st i)) (localRef U.Y i) := by
  unfold correction
  rw [h.aggregate par hi hc hd]
  rfl

theorem correctionFee_room (hP : P.Valid) {n : ℕ} (hn : 2 ≤ n)
    (hl : AHMultiplier.cost (AHMultiplier.residualBump P.χ) ≤ 16 * P.Cres) :
    (AHMultiplier.cost (AHMultiplier.residualBump P.χ)+1)*2 ≤ correctionFee P n := by
  have ht : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
    (by linarith : (3:ℝ) ≤ 1+n) 5) (zero_le_two.trans hP.Cres)
  unfold correctionFee
  linarith [hP.Cres]

theorem LocalRead.correction_size (h : LocalRead U.Y i) (par : I1FRun.Params)
    (hi : ¬ QUNv.lF P U.Y i) (hc : Weak.Crowded P U.Y.st i)
    (hd : I1TCover.RegDisj U.F) (hw : Weak.win P U.Y.st i ≠ 0)
    (hD : (localRef U.Y i).IsHermitian) (hdiag : (localRef U.Y i).IsDiag)
    (hP : P.Valid) (hn : 2 ≤ (U.Y.st.ord.entry i).grade)
    (hl : AHMultiplier.cost (AHMultiplier.residualBump P.χ) ≤ 16 * P.Cres)
    (ho : ‖(U.Y.st.ord.entry i).op‖ ≤ |(U.Y.st.ord.entry i).weight| * P.Γ ^ (U.Y.st.ord.entry i).grade) :
    ‖correction P U par i‖ ≤
      |correctionFee P (U.Y.st.ord.entry i).grade * (U.Y.st.ord.entry i).weight| *
        P.Γ ^ (U.Y.st.ord.entry i).grade := by
  rw [h.correction_eq par hi hc hd,abs_mul,mul_assoc]
  have hcost : 0 ≤ AHMultiplier.cost (AHMultiplier.residualBump P.χ) :=
    MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  refine (localLow_norm P.χ hw hD hdiag _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((NormR.norm_goff_le i).trans
    (mul_le_mul_of_nonneg_left ho zero_le_two)) (by positivity : 0 ≤ AHMultiplier.cost
      (AHMultiplier.residualBump P.χ) + 1)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((correctionFee_room hP hn hl).trans (le_abs_self _))
    ((norm_nonneg _).trans ho)

end QAGauge
