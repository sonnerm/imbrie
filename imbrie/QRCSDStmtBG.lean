import imbrie.QRCSDStmtB

/-! # QRCSDStmtBG · the local run as a parameter (D3 of `QR_CSDZF_log.md` §5)

Log: `QR_CSDLINK_log.md` §8. `LocFam` is a local run family (the states the passes act on, `Y`, and the pass
states, `pass`, from `(ω', μ', H', fl)`), the parameter that stands in for `LRunY` / `LRun`; the default instance
is `locC`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCSD

open ImbrieModel PX.PW QPRun

variable {L : ℕ}

/-- A local run: the states the passes act on (`Y p`) and the pass states (`pass k`, read by the charged set). -/
structure LocRun (L : ℕ) where
  Y : ℕ → GState L
  pass : ℕ → GState L

/-- A local run family, from the local sample, mask, history and filter (an instance may ignore the filter). -/
abbrev LocFam (_F : RuleFam) (_par' : I1FRun.Params) (_γ : ℝ) :=
  ∀ (L : ℕ), Disorder → (ℤ → Bool) → I1Hist.Hist → (ℕ → GState L → GState L) → LocRun L

/-- **The default instance**: the filtered completed run (`LRunY`, `LRun`). -/
def locC (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : LocFam F par' γ :=
  fun L ω' μ' H' fl => ⟨LRunY F par' γ L ω' μ' H' fl, LRun F par' γ L ω' μ' H' fl⟩

end QRCSD
