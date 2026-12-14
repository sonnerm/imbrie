import imbrie.QUZfStart
import imbrie.I1FTens
import imbrie.I1TCover
import imbrie.I1WRun

/-! # QUZf · block `QUZf` of D2 (zone form of the operator clause): headline statements

Paper plan `imbrie/QU_PLAN_COLLAR.md` (§3, §4 B2, F1–F5); log `imbrie/QU_ZF_log.md`. Definitions in
`QUZfDefs` (namespace `QUZ`), proofs in `QUZfSurr`, `QUZfSplit`, `QUZfStart` (namespace `QUZ.F`),
counterexamples to the plan as typed in `QUZfCex` (`QUZ.F.Cex`). This file restates the headlines in
namespace `QUZ` under the plan's names.
To reproduce the archived `QU_ZF_log.md` axiom check, include `imbrie/QUZfCex.lean` alongside `imbrie/QUZf.lean`.

* B2 `zc_start`; F1 `exact_zero`; F2 `frameRes_zero`; F3 `phys_zero`; F4 `splitT_localZ`;
* F5 as typed is FALSE (`F.Cex.not_F5`); repaired: `splitT_suppZ` (cellular interior of the zone);
* the plan's `gtZ` makes F1 false (`F.Cex.not_F1_plan`); `QUZ.gtZ` is the repaired definition. -/

set_option autoImplicit false

noncomputable section

namespace QUZ

open MBL ImbrieModel PX PX.RS I1FTens I1TCover I1WRun

variable {L : ℕ}

/-- **B2** (`F.zc_start`). -/
theorem zc_start {x : WSt L} (h0 : PX.GF.StartS x.Y) (hs : ∀ c, ∃ i, x.Y.st.part.cell c = {i})
    (hc : x.F.cores = []) (Z : Finset (Fin L)) : ZC Z x :=
  F.zc_start h0 hs hc Z

/-- **F1** (`F.exact_zero`). -/
theorem exact_zero {Z : Finset (Fin L)} {x : WSt L} (h : ZC Z x) (hr : RegF x) :
    I1VFrame.FA (zero Z x.Y.st) ∧ I1VFrame.FC (zero Z x.Y.st) ∧ I1WHerm.HermSt (zero Z x.Y.st) ∧
      I1VFrame.FBf (zero Z x.Y.st) x.F ∧ PX.DT.TabLoc (zero Z x.Y.st) x.F ∧
      PX.DT.GapInv (zero Z x.Y.st) x.F (gtZ Z x.Y.st x.F x.gt) ∧
      I1H5Frame.FrameInv (zero Z x.Y.st) x.F :=
  F.exact_zero h hr

/-- **F2** (`F.frameRes_zero`). -/
theorem frameRes_zero {Z : Finset (Fin L)} {x : WSt L} (h : ZC Z x) (hr : RegF x) :
    PX.DT.FrameRes ((zero Z x.Y.st).S : Op L) (coreList (zero Z x.Y.st) x.F (gtZ Z x.Y.st x.F x.gt))
      (PX.DT.eT (zero Z x.Y.st) x.F) :=
  F.frameRes_zero h hr

/-- **F3** (`F.phys_zero`, `F.physLocZ`). -/
theorem phys_zero {Z : Finset (Fin L)} {X : PX.State L} (hA : FAZ Z X) (bk : Finset (Fin X.part.n))
    (hbk : X.part.phys bk ⊆ Z) {M : Op L} (hM : Loc (X.part.phys bk) M) :
    I1OpPhys.phys X M = I1OpPhys.phys (zero Z X) M ∧ Loc (X.part.phys bk) (I1OpPhys.phys X M) :=
  ⟨F.phys_zero hA bk hbk hM, F.physLocZ hA bk hbk hM⟩

/-- **F4** (`F.splitT_localZ`). -/
theorem splitT_localZ (par : I1FRun.Params) {Z : Finset (Fin L)} {x : WSt L} (h : ZC Z x)
    (hr : RegF x) (bk : Finset (Fin x.Y.st.part.n)) (hbk : x.Y.st.part.phys bk ⊆ Z) {M : Op L}
    (hM : Loc (x.Y.st.part.phys bk) M)
    (h1 : ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ x.Y.st.part.phys bk).Nonempty → c.2 = 1) :
    I1WTRun.splitT par x.Y.st x.F x.gt M = PX.pinch M :=
  F.splitT_localZ par h hr bk hbk hM h1

/-- **F5, repaired** (`F.splitT_suppZ`): the plan's F5 with `Zᶜ` replaced by the complement of the
cellular interior `cellInt Z x.Y.st`. -/
theorem splitT_suppZ (par : I1FRun.Params) {Z : Finset (Fin L)} {x : WSt L} (h : ZC Z x)
    (hr : RegF x) (bk : Finset (Fin x.Y.st.part.n)) {M : Op L}
    (hM : Loc (x.Y.st.part.phys bk ∪ (cellInt Z x.Y.st)ᶜ) M) :
    Loc (x.Y.st.part.phys bk ∪ (cellInt Z x.Y.st)ᶜ) (I1WTRun.splitT par x.Y.st x.F x.gt M) :=
  F.splitT_suppZ par h hr bk hM

end QUZ
