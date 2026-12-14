import imbrie.QATestsSplitSeed

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open ImbrieModel PX PX.RS

variable {L : ℕ} {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {ω : Disorder} {j t : ℕ}
    {e : CD.Key} {r : QPT1Price.RowKey} {H : I1Hist.Hist} {μ : ℤ → Bool}

/-- State the refinement on the two prepass partitions. Keeping the
clock abstract also avoids unfolding an entire pass at each use. -/
theorem pre_refines (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (D : Diag L)
    (u : QPT1Price.coords e → ℝ) (ht : t ≤ j) :
    (QUGCbStmt.runLD F par' γ L e r D u t).Y.st.part.Refines
      (QPT1Def.runT F par' γ L ω μ H t).Y.st.part :=
  local_refines_witness hw D u ht

theorem strong_refines (hw : QPRLT1.RowWit F par' γ L e r ω H μ j) (D : Diag L)
    (u : QPT1Price.coords e → ℝ) (ht : t+1 ≤ j) :
    (QUGCbStmt.runLD F par' γ L e r D u (t+1)).Y.st.part.Refines
      (QRCLS.Sd F par' γ L ω μ H t).part :=
  pre_refines hw D u ht

theorem pieces_post (t : ℕ) {X : Partition L} {b d : ℕ} {B : Finset (Fin X.n)}
    (h : Pieces X (QRCLS.Sd F par' γ L ω μ H t).out.st b d B) :
    Pieces X (QPT1Def.runT F par' γ L ω μ H (t+1)).Y.st b d B := h

end QATests
