import imbrie.QPDerClock0
import imbrie.QPDRL
import imbrie.QPRun
import imbrie.QPT1Price

/-! # QUJetLab · `LabDiff` is a theorem; the first clock of `dr` at `F3` is closed

Round QA (against upstream), goal 12 (`dr`), prefix `QUJet`. Log: `QU_JET_log.md`.

Upstream's first-clock chain (`QPDerPref3.dr_F3_clock0_of_jet`, with `QPDerClock0.jetAll` for the jet
inventory) rested on one hypothesis, `QPDerPref3.LabDiff`: the labels of a witnessed first-clock row
differ at some site. **It holds for every family, every `par'` and every `γ`, without the clock
hypothesis**: it is the QUT1 round's `QUT1Zero.exists_pivot''` (the principal's booking lies in
`Q = resBox e` by `QPRLK.bookZ_sub_resBox`, and the two labels differ somewhere on it).

* `labDiff`: `QPDerPref3.LabDiff F par' γ`, unconditionally;
* `firstStmt_F3`: `QPDRL.FirstStmt (F3 P q) q.par1 γ` (the first-clock input of upstream's
  `QPDRL.drT1HypPair_F3`) for every `γ` in range, unconditionally;
* `dr_F3_of_late`: the field `Remaining3.dr` at `γ` from the later-clock rows `hlate` alone.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPT1Price

namespace QUJetLab

/-- **`LabDiff` holds for every family** (QUT1's `exists_pivot''`; the clock hypothesis is not used). -/
theorem labDiff (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : QPDerPref3.LabDiff F par' γ :=
  fun _ _ _ _ hne _ => by
    obtain ⟨d, -, hd⟩ := QUT1Zero.exists_pivot'' hne
    exact ⟨d, hd⟩

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- **The first-clock input of `dr` at `F3`, proved** (`QPDRL.FirstStmt`, i.e. the `hpre` of
`QUPreAe.drT1HypAe_of_clock0`). -/
theorem firstStmt_F3 (hγ : (QXFinal3.F3 P q).InRange γ) :
    QPDRL.FirstStmt (QXFinal3.F3 P q) q.par1 γ :=
  QPDerPref3.hpre_of_jet hγ (QPDerClock0.jetAll _ _) (labDiff _ _ _)

/-- **The field `Remaining3.dr` at `γ` from the later-clock rows alone.** -/
theorem dr_F3_of_late (hγ : (QXFinal3.F3 P q).InRange γ)
    (hlate : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe (QXFinal3.F3 P q) γ e r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe (QXFinal3.F3 P q) γ e n r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r))) :
    QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1 :=
  QPDerPref3.dr_F3_clock0_of_jet hγ (QPDerClock0.jetAll _ _) (labDiff _ _ _) hlate

end F3

end QUJetLab

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUJetLab
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

theorem firstStmt_F3g (hγ : (QXFinal3.F3g Crec P q).InRange γ) :
    QPDRL.FirstStmt (QXFinal3.F3g Crec P q) q.par1 γ :=
  QPDerPref3.hpre_of_jetg hγ (QPDerClock0.jetAll _ _) (labDiff _ _ _)

theorem dr_F3_of_lateg (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hlate : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3g Crec P q).par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe (QXFinal3.F3g Crec P q) γ e r.1
          (QPRLK.Dr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe (QXFinal3.F3g Crec P q) γ e n r.1
          (QPRLK.Dr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r))) :
    QPRLK.DRT1Hyp'' (QXFinal3.F3g Crec P q) q.par1 γ QXFinal2.K1 :=
  QPDerPref3.dr_F3_clock0_of_jetg hγ (QPDerClock0.jetAll _ _) (labDiff _ _ _) hlate

end QUJetLab
