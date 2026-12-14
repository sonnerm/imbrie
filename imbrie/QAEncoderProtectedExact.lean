import imbrie.QCIso
import imbrie.QPD7Gauge

/-! # Aligned rotations agree with the rule away from the changed sites -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RS

namespace QAProtected

namespace Prices
variable {F : QPRun.RuleFam} {p : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : QPRLK.RowKey''} {j : ℕ} {x y : QPT1Price.coords e → ℝ} {Ψ : QPGauge.Phase (Config L)}
local notation "ZA" => QUP3.ZAy F p γ L e r y j
local notation "ZG" => QUP3.ZGy F p γ L e n r x y (fun _ _ => false) j
local notation "A" => QUP3.runAy F p γ L e r y
local notation "G" => QUP3.runGy F p γ L e n r x y (fun _ _ => false)
local notation "o" => QUO2aRun.ownAt F γ L e y
local notation "g" => QUP3.provG F p γ L e n r x y
local notation "R" => QPD7.Rj F p γ L e r y j
local notation "B" => QUP3.bsj r j


theorem guard_data (hD : F.D L = QPDFull.Dfull L)
    (h : QPD7.ClockLoc F p γ L e r x y (fun _ _ => false) j)
    (hr : QPD7.GRelF Ψ (A j) (G j)) (ν : I1OpStep.TIx L B) :
    let b := (B).get ν.1
    let a := o j b ZA
    let t := g j b ZG
    let U := (I1OpStep.sPart L R).cell (I1OpStep.sCell R B ν)
    MFI.SupportedOn U a.val ∧ MFI.SupportedOn U t.val ∧
    (∀ V, MFI.SupportedOn V Ψ.U.val → Disjoint U V →
    QUO2b.Kb F p γ L e r.1 j b x = QUO2b.Kb F p γ L e r.1 j b y →
      t = a ∧ Commute a.val Ψ.U.val) := by
  intro b a t U
  obtain ⟨gs,W,he,_⟩ := QUP3.pass_rel p (QUP3.Wy F p γ e y) hr.1
  have ht := QPD7.provG_eval F p γ L e n r x y (fun _ _ => false) hD j Ψ gs W he b
  obtain ⟨hcl,hks⟩ := h.birthLoc ν
  have ha : MFI.SupportedOn U a.val := I1VFrame.sRot_supp _ _ _ hcl hks
  refine ⟨ha,?_,?_⟩
  · have hkg := QPD7.cj_supp_of_factorised h.coarsen hr.2.1 _ hks
    dsimp only [t]
    rw [ht]
    split
    · exact QPD7.rotAc_supp hcl (h.refLoc ν (by assumption)) hkg
    · exact I1VFrame.sRot_supp _ _ _ hcl (by rw [QUP3.birthOp_cjG]; exact hkg)
  · intro V hp hd hk
    refine ⟨?_,BoundedMBL.commute_supported_disjoint ha hp hd⟩
    have hfix := QCIso.conj_fix Ψ.U (BoundedMBL.commute_supported_disjoint hp hks hd.symm)
    change QPGauge.cj Ψ.U (birthOp (F.Pr γ (QPRLT1.ofBox e y)) ZA b.1 b.2.1) =
      birthOp (F.Pr γ (QPRLT1.ofBox e y)) ZA b.1 b.2.1 at hfix
    have hA : a = QPDFull.rotF (clip L b.2.1)
        (birthOp (F.Pr γ (QPRLT1.ofBox e y)) ZA b.1 b.2.1) := by
      change I1OpStep.sRot _ (F.D L) _ _ _ = _
      rw [hD,QPDFull.sRot_Dfull]
    have href : QUO2b.refB F p γ L e r.1 j b x = a := by
      rw [hA,QUP3.ZAy_eq]
      unfold QUO2b.refB
      rw [hD,QPDFull.sRot_Dfull]
      exact congrArg _ hk
    dsimp only [t]
    rw [ht,hA]
    split
    · rw [href,hA,hfix,QUO2b.rotAc_rotF]
    · rw [QPDFull.sRot_Dfull,QUP3.birthOp_cjG,hfix]

end Prices
end QAProtected
