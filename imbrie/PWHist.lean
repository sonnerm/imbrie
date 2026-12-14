import imbrie.PWDefs
import imbrie.PXHistPos

/-! # PW · `GHist` and the PX consumers of `Hist`

`GHist` (in `PWDefs`) replaces `Hist.pendFin : Finite X.pend.idx` by finiteness per grade. The PX
consumer `hist_budget` (6.44) does not read the pending stock except through the inequality
`resReg`, which survives dropping the stock (its terms are nonnegative). So a `GHist` state gives
a `Hist` of the same state *without its pending stock* (`State.dropPend`), and `hist_budget`
applies to that state, whose atoms, cells and registers are those of the original
(`ghist_budget`). No PX file is changed. -/

noncomputable section
open scoped Classical
open Finset

namespace PX.PW

open ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

/-- The state with the pending stock removed (everything else unchanged). -/
def _root_.PX.State.dropPend (X : State L) : State L :=
  { X with pend := ⟨Empty, fun e => e.elim⟩ }

theorem dropPend_j0 {X : State L} (h : J0 ω o X) : J0 ω o X.dropPend :=
  ⟨h.ord, fun e => e.elim, h.atom_herm, h.bare, h.pos⟩

theorem dropPend_j10 {X : State L} (h : J10 P X) : J10 P X.dropPend := ⟨h.ord, h.Npos, h.Nres⟩

/-- **A `GHist` state without its pending stock has a `Hist`** (needs `(J0).pend`: pending
weights are positive, so dropping them keeps `resReg`). -/
theorem GHist.dropPend {X : State L} (h0 : J0 ω o X) (h : GHist P ω o X) :
    Hist P ω o X.dropPend := by
  obtain ⟨-, hpos, R, hR⟩ := h
  refine ⟨inferInstanceAs (Finite Empty), hpos, ⟨⟨R.ι, R.fin, R.kind, R.owner⟩, ?_⟩⟩
  refine ⟨hR.ownerTable, hR.budget, hR.bareLoc, hR.bareInjR, hR.bareInjA, hR.bareDisj,
    hR.posData, hR.resData, hR.posReg, fun y p => ?_⟩
  have h1 := hR.resReg y p
  have h2 : 0 ≤ ∑' q, (X.pend.entry q).resW y p := tsum_nonneg fun q => by
    unfold PRecord.resW; split_ifs
    · exact (h0.pend q).2.2.1.le
    · exact le_rfl
  have e : ∑' q : X.dropPend.pend.idx, (X.dropPend.pend.entry q).resW y p = 0 :=
    tsum_empty (β := Empty)
  change ∑ r, (R.kind r).resW y p + ∑' q : X.dropPend.pend.idx,
    (X.dropPend.pend.entry q).resW y p ≤ X.Nres y p
  rw [e]
  linarith

/-- **6.44 for `GHist` states**: the budget clause of (J8), through `dropPend`. -/
theorem ghist_budget {X : State L} (θ0 : ℝ) (hP : P.Valid) (hS : P.Small θ0) (hC : 0 ≤ P.Cinvt)
    (hω : AJGood.UnitBox ω) (h0 : J0 ω o X) (h10 : J10 P X) (hH : GHist P ω o X)
    (c : Fin X.part.n) :
    ∑ j ∈ univ.filter (fun j => (X.atom j).IsTable ∧ (X.atom j).book = {c}), (X.atom j).raw ≤
      P.Cref * (X.part.cell c).card :=
  hist_budget P ω o θ0 hP hS hC hω (dropPend_j0 ω o h0) (dropPend_j10 P h10)
    (GHist.dropPend P ω o h0 hH) c

end PX.PW
