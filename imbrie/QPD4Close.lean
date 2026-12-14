import imbrie.QUZkOp
import imbrie.QPExtHull
import imbrie.QPRun
import imbrie.QXFinal3

/-!
# D4/D5 closed at F3: `WitAgreeC` with no hypothesis

`QUZi.witAgreeC_qStar'` (zone route, `QU_ZK_log.md`) gives `QPD4.WitAgreeC` from `CanonLowC` alone (the
operator clauses are no longer needed: `QUZi.midLoc_F3B`); `QPExt.canonLowC_F3` (`QP_EXT_log.md`) proves
`CanonLowC` at F3. Together: the witness-agreement input of the canonical Type I price chain
(`QPD4.T1HypC''`) holds at F3 for every row key, in range `γ` and positive volume.
-/

namespace QPD4

open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QXFinal3

/-- **`WitAgreeC` at F3, no hypothesis** beyond the `γ` range and `0 < L`. -/
theorem witAgreeC_F3 {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) {L : ℕ}
    {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} (hL : 0 < L) :
    WitAgreeC (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r :=
  QUZi.witAgreeC_qStar' hγ hL (QPExt.canonLowC_F3 hγ)

end QPD4
