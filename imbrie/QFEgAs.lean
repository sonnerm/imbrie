import imbrie.QFEcFrzAsg
import imbrie.QFEgEnd
import imbrie.QFInrRegDef
import imbrie.QPRun
import imbrie.QUNearDef
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.ext.imbrie_lla_closure.LowGradePending

/-! # QFEgAs · hypotheses of the W4 sample chain at the all-frozen pair of a generic formal row

Round four, track `enggeo`, task `eg-as`. New file. Log: `imbrie/QF_EG_eg-as.md` (not written: the
delivery is the final message).

* (A) `asgFin_two`: `QFEcFrz.AsgFin` at every clock of `QFEcFrz.two ρ cn p x y`, from the four hypotheses
  `pendGF_provider_pass` asks at the first run (Astra's `ImbrieClosure.LowGradePending`, compiled in this tree).
* (B) `asgFin_two_of_regII` (from the register data `QFInrRegDef.RowRegII ρ x 0`) and `asgFin_row`
  (from `FC.LegalRunHyp` and the sortedness of `ρ.hist`): the producers of those four hypotheses at any row.
* (C) `asgSep_rIso`, `asgSep_two`: `QFEgEnd.AsgSep` at the post-pass state of the all-frozen run, from `BirthSep` of
  the own run (`QRRA.own_sep_loc_gen`) along the roster renaming through the formal pass state
  (`QRS5Z.sameRoster_runR`, used for both providers).
* (D) `two_ok_of_regII`: `QUNv.TwoRun.OK N` of the all-frozen two-run from `RowRegII ρ x N`, `RowRegII ρ y N`
  (port of `QFTyIFacts.frzTwo_ok_of_reg`), hence `NeFrz` (`QFEgEnd.neFrz_of_ok`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFEgAs

open ImbrieModel PX PX.PW PX.RS QUNear QPRun QUO2aRun QUO2a ImbrieClosure.LowGradePending

/-! ## (A) `AsgFin` at the all-frozen pair of a generic row -/

/-- **(A) `AsgFin` at the all-frozen pair of a generic formal row, from the four hypotheses of
`pendGF_provider_pass` at the first run.** (`D` is the rule argument of `pendGF_provider_pass`; it is
unconstrained there.) -/
theorem asgFin_two (ρ : QPFRow.FormalRow) (D : Diag ρ.L) (cn : TabMode) (p : Bix → Frm ρ.L)
    (x y : ρ.κ → ℝ) (j : ℕ)
    (hk : (QPFRow.start ρ x).st.k = 1)
    (hs : ρ.hist.Pairwise (fun β β' => β.k ≤ β'.k))
    (hP : (QPFRow.W ρ x).P.Valid)
    (hgf : I1QPass.PendGF (QPFRow.start ρ x).st) :
    QFEcFrz.AsgFin (QFEcFrz.two ρ cn p x y).W.P ((QFEcFrz.two ρ cn p x y).zA j)
      ((QFEcFrz.two ρ cn p x y).reg j) ((QFEcFrz.two ρ cn p x y).bs j)
      ((QFEcFrz.two ρ cn p x y).tA j) :=
  QFEcFrzAsg.asgFin_of_pendGF _ j
    (pendGF_provider_pass (W := QPFRow.W ρ x) D ρ.par' (frzProv p) cn (ρ.emb x) 0
      (Y0 := QPFRow.start ρ x) I1Geom.reg0 (H := ρ.hist) hk hs hP hgf j)

/-! ## (B) Producers of the four hypotheses -/

/-- **(B1) from the register data of the row at `x` (clock bound `0` suffices).** -/
theorem asgFin_two_of_regII (ρ : QPFRow.FormalRow) (cn : TabMode) (p : Bix → Frm ρ.L)
    (x y : ρ.κ → ℝ) (j : ℕ) (RR : QFInrRegDef.RowRegII ρ x 0) :
    QFEcFrz.AsgFin (QFEcFrz.two ρ cn p x y).W.P ((QFEcFrz.two ρ cn p x y).zA j)
      ((QFEcFrz.two ρ cn p x y).reg j) ((QFEcFrz.two ρ cn p x y).bs j)
      ((QFEcFrz.two ρ cn p x y).tA j) :=
  asgFin_two ρ (ρ.F.D ρ.L) cn p x y j RR.start.k RR.hs RR.valid RR.start.roster.st.pendGF

/-- **(B2) at any row: only `LegalRunHyp` of the rule family and the sortedness of the history.**
`hk` is `rfl`, `hP` is `PX.SJ.withRq_valid`, `hgf` is `QULh.minv_start` (the Type I pattern of
`pendGF_frozen`; the mask and the history are generic). -/
theorem asgFin_row (ρ : QPFRow.FormalRow) {C θ β : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (ρ.F.P ρ.γ) ρ.F.par (ρ.F.n ρ.γ) C θ β K)
    (hs : ρ.hist.Pairwise (fun β β' => β.k ≤ β'.k))
    (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) (j : ℕ) :
    QFEcFrz.AsgFin (QFEcFrz.two ρ cn p x y).W.P ((QFEcFrz.two ρ cn p x y).zA j)
      ((QFEcFrz.two ρ cn p x y).reg j) ((QFEcFrz.two ρ cn p x y).bs j)
      ((QFEcFrz.two ρ cn p x y).tA j) :=
  asgFin_two ρ (ρ.F.D ρ.L) cn p x y j rfl hs
    (PX.SJ.withRq_valid ρ.F.bp (ρ.F.P ρ.γ) (ρ.emb x) 0 hL.valid)
    (QULh.minv_start hL (ρ.emb x) ρ.mask (ρ.emb x) 0 (ρ.F.plus ρ.L)).pendGF

/-- **(B3) at the demoted Type II row `rowC`** (`QRM12N.rowC`, geo's row of record). -/
theorem asgFin_rowC (T : QPT2Cat.T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (L : ℕ) (e : CD.Key)
    (c : QPT2Cat.T2Class) (h : QPT2Cat.KRow) {C θ β : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K)
    (hs : c.hist.Pairwise (fun β β' => β.k ≤ β'.k))
    (cn : TabMode) (p : Bix → Frm L)
    (x y : (QRM12N.rowC T F γ sp L e c h).κ → ℝ) (j : ℕ) :
    QFEcFrz.AsgFin (QFEcFrz.two (QRM12N.rowC T F γ sp L e c h) cn p x y).W.P
      ((QFEcFrz.two (QRM12N.rowC T F γ sp L e c h) cn p x y).zA j)
      ((QFEcFrz.two (QRM12N.rowC T F γ sp L e c h) cn p x y).reg j)
      ((QFEcFrz.two (QRM12N.rowC T F γ sp L e c h) cn p x y).bs j)
      ((QFEcFrz.two (QRM12N.rowC T F γ sp L e c h) cn p x y).tA j) :=
  asgFin_row (QRM12N.rowC T F γ sp L e c h) hL hs cn p x y j

/-! ## (C) `AsgSep` at the all-frozen run -/

/-- `AsgSep` is carried by a renaming of rosters (the assignment reads names, bookings, cells, grades,
origins and the clock only: `QULe.asgAtom_rIso`, `QULe.asgPend_rIso`). -/
theorem asgSep_rIso {L : ℕ} {P P' : Params} (hb : P'.b = P.b) {Z Z' : GState L} (e : I1QRel.RIso Z Z')
    {bs : List QUO2aRun.Trip} (h : QFEgEnd.AsgSep P Z bs) : QFEgEnd.AsgSep P' Z' bs := by
  refine ⟨fun τ τ' j' h1 h2 => ?_, fun τ τ' q' h1 h2 => ?_⟩
  · obtain ⟨j, rfl⟩ := e.ea.surjective j'
    exact h.1 τ τ' j ((QULe.asgAtom_rIso e _ j).1 h1) ((QULe.asgAtom_rIso e _ j).1 h2)
  · obtain ⟨q, rfl⟩ := e.ep.surjective q'
    exact h.2 τ τ' q ((QULe.asgPend_rIso e hb _ q).1 h1) ((QULe.asgPend_rIso e hb _ q).1 h2)

/-- **(C) `AsgSep` at the post-pass state of the all-frozen run, at every clock before the row's**, from
`LocRunHypG` at `x` (which gives `BirthSep` of the own run) and the four hypotheses of
`sameRoster_runR`. -/
theorem asgSep_two (ρ : QPFRow.FormalRow) (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ)
    (hloc : QRD7.LocRunHypG ρ x) {j : ℕ} (hj : j < ρ.clock)
    (hk : (QPFRow.start ρ x).st.k = 1)
    (hs : ρ.hist.Pairwise (fun β β' => β.k ≤ β'.k))
    (hP : (QPFRow.W ρ x).P.Valid)
    (hgf : I1QPass.PendGF (QPFRow.start ρ x).st) :
    QFEgEnd.AsgSep (QFEcFrz.two ρ cn p x y).W.P ((QFEcFrz.two ρ cn p x y).zA j)
      ((QFEcFrz.two ρ cn p x y).bs j) := by
  have hBS := QFEgEnd.asgSep_of_birthSep (QRRA.own_sep_loc_gen ρ x hloc hj)
  obtain ⟨e1⟩ := (QRS5Z.sameRoster_runR (par := ρ.par') (W := QPFRow.W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (Y0 := QPFRow.start ρ x) (F0 := I1Geom.reg0) (H := ρ.hist)
    (R := frzProv p) (cn := cn) hk hs hP hgf j).2
  obtain ⟨e2⟩ := (QRS5Z.sameRoster_runR (par := ρ.par') (W := QPFRow.W ρ x) (D := ρ.F.D ρ.L)
    (ω := ρ.emb x) (o := 0) (Y0 := QPFRow.start ρ x) (F0 := I1Geom.reg0) (H := ρ.hist)
    (R := QPFRow.ownG ρ x) (cn := fun _ _ => false) hk hs hP hgf j).2
  exact asgSep_rIso rfl (e2.trans e1.symm) hBS

/-! ## (D) `OK` of the all-frozen two-run (hence `NeFrz`) -/

section Ok
variable (ρ : QPFRow.FormalRow)

/-- **The run invariants of ONE provider run of a generic row** (port of `QRS4F.okRun_of_reg`). -/
theorem okRun_of_regII {y : ρ.κ → ℝ} {N : ℕ} (RR : QFInrRegDef.RowRegII ρ y N)
    (R : Prov ρ.L) (cn : TabMode) {j : ℕ} (hj : j ≤ N) :
    I1RPPass.NearOK (QPFRow.W ρ y).P (UL ρ.L) (UL ρ.L) (QPFRow.runG ρ R cn y j).Y ∧
    (∀ q, ((QPFRow.runG ρ R cn y j).Y.ori q).I.Nonempty) ∧
    (∀ q, ((PX.FC.wPassC ρ.par' (QPFRow.W ρ y) (QPFRow.runG ρ R cn y j)).ori q).I.Nonempty) := by
  have hM : ∀ j ≤ N, QRS5P.RunMR ρ.par' (QPFRow.W ρ y) R cn (ρ.emb y) 0 (QPFRow.start ρ y)
      I1Geom.reg0 ρ.hist j :=
    QRS5P.runMR_of_reg (par := ρ.par') (W := QPFRow.W ρ y) (R := R) (cn := cn) (ω := ρ.emb y) (o := 0)
      (ρ.F.D ρ.L) RR.valid RR.start RR.hs RR.hA N RR.hfd RR.hck
  have hgf := QRS5P.gf_runR (par := ρ.par') (W := QPFRow.W ρ y) (R := R) (cn := cn) (ω := ρ.emb y)
    (o := 0) (F0 := I1Geom.reg0) (H := ρ.hist) RR.valid N (fun j hj => hM j hj.le)
    (QULj.gf_startStYm _ _ _ _ _ _ _) j hj
  refine ⟨QUNear.nearOK_univ (I1RPRun.selFin_of_gf hgf)
    (QRS5P.book_of_roster (hM j hj).roster)
    (QRS5P.pendBB_runR (QULe.pendBB_fstartY _ _ _ _ _ _ _) j), fun q => ((hM j hj).roster.p2.ival q).2,
    fun q => ((hM j hj).rosterZ.p2.ival q).2⟩

/-- **(D) `OK N` of the all-frozen two-run of a generic row from the register data at both samples**
(port of `QFTyIFacts.frzTwo_ok_of_reg`; any frames `p`, any modes `cn`). -/
theorem two_ok_of_regII {N : ℕ} {x y : ρ.κ → ℝ} (RX : QFInrRegDef.RowRegII ρ x N)
    (RY : QFInrRegDef.RowRegII ρ y N) (cn : TabMode) (p : Bix → Frm ρ.L) :
    (QFEcFrz.two ρ cn p x y).OK N := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · exact (okRun_of_regII ρ RX (frzProv p) cn hj.le).1
  · exact (okRun_of_regII ρ RY (frzProv p) cn hj.le).1
  · exact (okRun_of_regII ρ RX (frzProv p) cn hj.le).2.1
  · exact (okRun_of_regII ρ RY (frzProv p) cn hj.le).2.1
  · exact (okRun_of_regII ρ RX (frzProv p) cn hj.le).2.2
  · exact (okRun_of_regII ρ RY (frzProv p) cn hj.le).2.2

/-- **`NeFrz` from the register data at every pair point**, at the clock `ρ.clock`. -/
theorem neFrz_of_regII {cn : TabMode} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L}
    (hR : ∀ x y, Pr x y → QFInrRegDef.RowRegII ρ x ρ.clock ∧ QFInrRegDef.RowRegII ρ y ρ.clock) :
    QFEgEnd.NeFrz ρ cn Pr fr :=
  QFEgEnd.neFrz_of_ok ρ fun x y hxy => two_ok_of_regII ρ (hR x y hxy).1 (hR x y hxy).2 cn (fr x)

end Ok

end QFEgAs
-- rebuild marker 2
