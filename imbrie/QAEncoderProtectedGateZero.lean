import imbrie.QAEncoderProtectedGate
import imbrie.QAGaugeGateShell

/-! # No movement of gates at the Type I pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open ImbrieModel QAGauge.Triangle

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
  {x y : QPT1Price.coords e → ℝ} {j : ℕ}

theorem free_shift {T : QUNv.TwoRun L} {V : Finset (Fin L)} {κ : Type}
    {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {δ : ℝ} {Wa : ℕ → ℝ}
    (hε : 0 ≤ T.W.P.ε) (hd : ∀ c, 0 ≤ dv c) (hδ : 0 ≤ δ) (hw : ∀ n, 0 ≤ Wa n)
    (h : ∀ a, (T.rA j).Y.st.part.phys (QULocNF.tbN T.W.P (T.rA j).Y.st (QUNv.lF T.W.P (T.rA j).Y) a) ⊆ V →
      gateShift T j a = 0) :
    GateShift T j V δ Wa S φ dv := by
  constructor
  · intro a hv
    rw [h a hv]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ =>
      mul_nonneg (QPS2.env_nonneg hδ hε _ _ _ _) (hd c))
  · intro a hv _
    rw [h a hv]
    refine mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (abs_nonneg _) ?_) ?_)
    · exact Finset.sum_nonneg fun c _ => mul_nonneg (QPS2.env_nonneg (hw _) hε _ _ _ _) (hd c)
    · refine List.prod_nonneg fun t ht => ?_
      obtain ⟨q,_,rfl⟩ := List.mem_map.1 ht
      exact mul_nonneg (abs_nonneg _) (pow_nonneg hε _)

theorem gate_shift_I (hs : QFTyIR3.StripNeedC Crec P)
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hr : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hx : x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hy : y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (hj : j < QPT1Price.jOf (QPRun.RuleFam.par (QXFinal3.F3g Crec P QUConst.qStar)) e)
    {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {δ : ℝ} {Wa : ℕ → ℝ}
    (hd : ∀ c, 0 ≤ dv c) (hδ : 0 ≤ δ) (hw : ∀ m, 0 ≤ Wa m) :
    GateShift (shifted (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y)
      j (Local.windows Crec P L e j) δ Wa S φ dv := by
  refine free_shift (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).1.le hd hδ hw ?_
  intro a ha
  rw [gateShift, shell_fixed hs hγ hr hx hy hj a ha, sub_self, norm_zero]

end Prices
end QAProtected
