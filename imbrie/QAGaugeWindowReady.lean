import imbrie.QAGaugeWindowPV

/-! # Inputs for local low-frequency reconstruction on the two rows

The two samples share the symbol. Their positive window widths
may differ. Only the first sample must have diagonal references.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAGauge

variable {L : ℕ}

structure Ready (K V : Finset (Fin L)) (P : Params) (U : I1WRun.WSt L) : Prop where
  read : ∀ i, U.Y.st.part.phys (Weak.base U.Y.st i) ⊆ V → LocalRead U.Y i
  herm : I1WHerm.HermSt U.Y.st
  disj : I1TCover.RegDisj U.F
  win : ∀ i, U.Y.st.part.phys (Weak.base U.Y.st i) ⊆ V → 0 < Weak.win P U.Y.st i
  contact : ∀ i, layerSites U.Y.st i ⊆ V → ∀ j ∈ touching U.Y i, I1RLDefs.aSupp U.Y j ⊆ K

structure PairReady (T : QUNv.TwoRun L) (j : ℕ) (K V : Finset (Fin L)) : Prop where
  left : Ready K V T.W.P (T.rA j)
  right : Ready K V T.W'.P (T.rB j)
  diag : ∀ i, (T.rA j).Y.st.part.phys (Weak.base (T.rA j).Y.st i) ⊆ V →
    (localRef (T.rA j).Y i).IsDiag
  same : T.W'.P.χ = T.W.P.χ
  low : AHMultiplier.cost (AHMultiplier.residualBump T.W.P.χ) ≤ 16 * T.W.P.Cres
  grade : ∀ i, 2 ≤ ((T.rA j).Y.st.ord.entry i).grade

theorem low_Cres :
    AHMultiplier.cost (AHMultiplier.residualBump Birth.Stage.Cutoff.witness) ≤ 16 * QPConstEx.CresT := by
  unfold QPConstEx.CresT
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 16)).mp (le_max_right _ _)

end QAGauge
