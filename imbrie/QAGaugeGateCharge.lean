import imbrie.QAGaugeWindowFresh
import imbrie.QAGaugeWindowProfile

/-! # Two budgets for the moving gate term

Defines `profilePrice` (letter-profile budget) and `anchorPrice` (anchor budget).
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QAGauge.Triangle

variable {L : ℕ} {κ : Type}

def profilePrice (P : Params) (Y : GState L) (W : ℝ)
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (a : QULocNF.AccN P Y.st (QUNv.lF P Y)) : ℝ :=
  ∑ c ∈ S, QPS2.env W P.ε 157 (QULocNF.twN P Y.st (QUNv.lF P Y) a)
    (QULocNF.tgN P Y.st (QUNv.lF P Y) a) 0 (leastProfile P Y (φ c) a) * dv c

def anchorPrice (P : Params) (Y : GState L) (W : ℝ)
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (i : Y.st.ord.idx) : ℝ :=
  let g := Y.st.ord.entry i
  pay W P.ε 157 S φ dv g.weight g.grade g.anchor

end QAGauge.Triangle
