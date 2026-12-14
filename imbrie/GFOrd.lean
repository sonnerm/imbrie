import imbrie.GFO1Aux

/-!
# GFOrd · graded finiteness of the ordinary ledger along `wRunC` (GF round, optional)

Design: `GF_design.md` §4 (`i1z_summary.md` §4.3 item 16, second half). Work order: item O1.

`Weak.sel` selects nothing when the selected set is infinite (`PXWeak.sel`, the global finiteness test;
finding F5, `I1RPSelFin.selFin_needed`). None of the clauses of the roster invariant needs the selection
to be the selected set, so GF does not carry this. For consumers that compare passes (Lemma RL, LR11),
graded finiteness of the ordinary ledger along `wRunC` makes `Weak.sel` the full selected set at every
clock. Model: `PWWeakPres.gweak_gradedFinite`, `WordT.finite_grade` (words of a grade are finitely many
when the seeds of each grade are, and every shell has grade `≥ 1`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open ImbrieModel PX.PW PX.RS PX.FC

variable {L : ℕ}

/-- **O1b. Graded finiteness of the ordinary ledger along `wRunC`** from a graded-finite metadata
start (the released pending records of a grade are finitely many by the roster's `pendGF`). -/
theorem ordGF_wRunC {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} (hP : W.P.Valid) (hH : I1Geom.Adm W.par H)
    (hs : StartM W.P Y0 F0) (h0 : Y0.st.GradedFinite) (j : ℕ) :
    (wRunC par W D ω o Y0 F0 H j).Y.st.GradedFinite ∧
      (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.GradedFinite :=
  o1b par W D ω o Y0 F0 H hP hH hs h0 j

end PX.GF
