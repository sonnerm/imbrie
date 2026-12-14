import imbrie.QPDerJet
import imbrie.QPLabDiff

/-!
# First clock of `dr` at `F3` without the jet hypothesis

`QPDerJet.jet` proves `JetStmt` for every argument, so `QPDerPref3.JetAll` holds outright and
`dr_F3_clock0_of_jet` no longer needs it. Remaining hypotheses: `LabDiff` (the witness labels
differ on `Q` at clock 0) and the later-clock rows `hlate` (DRLATE, `QPDRL`).
-/

namespace QPDerClock0

open ImbrieModel

/-- `JetAll` holds for every family and coupling. -/
theorem jetAll (F : QPRun.RuleFam) (γ : ℝ) : QPDerPref3.JetAll F γ :=
  fun _ e _ d hd z _ => QPDerJet.jet _ _ _ _ _ _ _ e z d hd _ _

/-- **First clock of `dr` at `F3`**: only the later-clock rows remain as a hypothesis. -/
theorem dr_F3_clock0 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ)
    (hlate : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      QPT1Price.jOf (QXFinal3.F3 P q).par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe (QXFinal3.F3 P q) γ e r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe (QXFinal3.F3 P q) γ e n r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r))) :
    QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1 :=
  QPDerPref3.dr_F3_clock0_of_jet hγ (jetAll _ γ) (QPLabDiff.labDiff_F3 hγ) hlate

end QPDerClock0
