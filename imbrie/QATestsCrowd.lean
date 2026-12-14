import imbrie.QATestsPersist

/-! # Witness refinement and the bounded-disorder schedule

One-step partition refinement along the witness run and the schedule
parameters of the bounded-disorder rule `F3g`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ}
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}

/-- Refinement at one step of the witness run. -/
theorem witness_refines_succ (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (s : ℕ) :
    (QPT1Def.runT F par' γ L ω μ H s).Y.st.part.Refines (QPT1Def.runT F par' γ L ω μ H (s+1)).Y.st.part := by
  have hd (k : ℕ) : (QPT1Def.runT F par' γ L ω μ H k).F.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [(QRCLS.runT_kF hw _).2]
    exact (I1Geom.fwf (QUGSep.admG_wit hw) _).cells_disjoint
  have hpart : I1TAdm.PartOK (QPT1Def.runT F par' γ L ω μ H s).Y.st (QPT1Def.runT F par' γ L ω μ H s).F := by
    cases s with
    | zero => exact fun c => Or.inr ⟨c, Partition.single_cell c⟩
    | succ s => exact (I1TAdm.partOK_partOf (L := L) _ (hd (s+1))).1
  exact partOf_refines L (QPT1Def.runT F par' γ L ω μ H s).F.cells _ (hd (s+1))
    (fun _ h => QRCLS.cells_coarsen s h) _ hpart

/-- The schedule and reset parameters of the bounded-disorder rule. -/
def Schedule (P : PX.Params) : Prop :=
  P.s = 3 ∧ P.kc = 1 ∧ P.a = QPConstEx.aT ∧ P.β = 39 / 40

theorem schedule_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
    (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (ω : Disorder) :
    Schedule ((QXFinal3.F3g Crec P q).Pr γ ω) := ⟨rfl, rfl, rfl, rfl⟩

end QATests
