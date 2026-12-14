import imbrie.QAEncoderProtectedExact
import imbrie.QAEncoderProtectedPhase

/-! # The aligned frame is supported only where the comparison has reached -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel

namespace QAProtected
namespace Prices

variable {F : QPRun.RuleFam} {p : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : QPRLK.RowKey''} {j : ℕ} {x y : QPT1Price.coords e → ℝ} {Ψ Φ : QPGauge.Phase (Config L)}
variable {K : ℕ → Finset (Fin L)}

theorem frame_next (hD : F.D L = QPDFull.Dfull L)
    (h : QPD7.ClockLoc F p γ L e r x y (fun _ _ => false) j)
    (hr : QPD7.GRelF Ψ (QUP3.runAy F p γ L e r y j) (QUP3.runGy F p γ L e n r x y (fun _ _ => false) j))
    (ht : QPD7.GRelF Φ (QUP3.runAy F p γ L e r y (j+1)) (QUP3.runGy F p γ L e n r x y (fun _ _ => false) (j+1)))
    (hp : MFI.SupportedOn (K j) Ψ.U.val) (hk : K j ⊆ K (j+1))
    (hc : ∀ ν : I1OpStep.TIx L (QUP3.bsj r j),
      let b := (QUP3.bsj r j).get ν.1
      let U := (I1OpStep.sPart L (QPD7.Rj F p γ L e r y j)).cell (I1OpStep.sCell (QPD7.Rj F p γ L e r y j) (QUP3.bsj r j) ν)
      ¬ U ⊆ K (j+1) → Disjoint U (K j) ∧
      QUO2b.Kb F p γ L e r.1 j b x = QUO2b.Kb F p γ L e r.1 j b y) :
    MFI.SupportedOn (K (j+1)) Φ.U.val := by
  have hs := QPD7.stepHypF_row F p γ L e n r x y (fun _ _ => false) hD j h
  have hg := guard_data hD h hr
  unfold QUP3.runAy QUP3.runGy at ht
  rw [QUO2aRun.wRunR_succ,QUO2aRun.wRunR_succ] at ht
  refine phase_step hr ht hs (QPD8b.supp_mono hp hk)
    (fun ν => (hg ν).1) (fun ν => (hg ν).2.1) ?_
  intro ν
  exact or_iff_not_imp_left.mpr fun hn =>
    (hg ν).2.2 (K j) hp (hc ν hn).1 (hc ν hn).2

theorem frame_start {a : I1WRun.WSt L} (hr : QPD7.GRelF Ψ a a) (U : Finset (Fin L)) :
    MFI.SupportedOn U Ψ.U.val := by
  have he := congrArg (fun M => M * star a.Y.st.S.val) (phase_eq hr.1)
  rw [Matrix.mul_assoc,Unitary.mul_star_self_of_mem a.Y.st.S.2,Matrix.mul_one] at he
  rw [← he]
  exact QPD8b.supp_one _

theorem frame_run (hD : F.D L = QPDFull.Dfull L)
    (h : ∀ j < QPT1Price.jOf F.par e, QPD7.ClockLoc F p γ L e r x y (fun _ _ => false) j)
    (hr : ∀ j < QPT1Price.jOf F.par e, ∃ Ψ : QPGauge.Phase (Config L),
      QPD7.GRelF Ψ (QUP3.runAy F p γ L e r y j) (QUP3.runGy F p γ L e n r x y (fun _ _ => false) j))
    (hk : ∀ j < QPT1Price.jOf F.par e, K j ⊆ K (j+1))
    (hc : ∀ j < QPT1Price.jOf F.par e, ∀ ν : I1OpStep.TIx L (QUP3.bsj r j),
      let b := (QUP3.bsj r j).get ν.1
      let R₁ := QPD7.Rj F p γ L e r y j
      let U := (I1OpStep.sPart L R₁).cell (I1OpStep.sCell R₁ (QUP3.bsj r j) ν)
      ¬ U ⊆ K (j+1) → Disjoint U (K j) ∧
      QUO2b.Kb F p γ L e r.1 j b x = QUO2b.Kb F p γ L e r.1 j b y)
    (hj : j < QPT1Price.jOf F.par e)
    (ht : QPD7.GRelF Ψ (QUP3.runAy F p γ L e r y j) (QUP3.runGy F p γ L e n r x y (fun _ _ => false) j)) :
    MFI.SupportedOn (K j) Ψ.U.val := by
  induction j generalizing Ψ with
  | zero =>
    unfold QUP3.runAy QUP3.runGy at ht
    rw [QUO2aRun.wRunR_zero,QUO2aRun.wRunR_zero] at ht
    exact frame_start ht _
  | succ j ih =>
    have hj' := Nat.lt_of_succ_lt hj
    obtain ⟨Φ,hΦ⟩ := hr j hj'
    exact frame_next hD (h _ hj') hΦ ht (ih hj' hΦ) (hk _ hj') (hc _ hj')

end Prices
end QAProtected
