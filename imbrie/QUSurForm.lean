import imbrie.QUSurLoc
import imbrie.QUGCdOut
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUSurForm · the roster clauses on the local FORMAL run, and QULh's `outC`, `outF` from `opIn`

Round of 2026-12-07 21:00, worker `QUSur`. Log: `imbrie/QU_SUR_log.md`.

QUGCd reduced QULh's `SuppOut` fields (`QULh.LocIn.outC`, `outF`) to `QUGCdRun.ClockLoc` of the local
completed run (`QUGCdOut.outC_rowWit`) and `QUGCdOut.FormalLoc` of the local formal run
(`QUGCdOut.outF_rowWit`). The roster clauses of `FormalLoc` (`CB`, `orig`, `one`, `G4`, `pendFin`) are
roster data of the formal state after the pass, which has the same roster as the completed state after
the pass (QULe's `sameRoster_run`, no admissibility); so they come from `QUSurMeta`, `QUSurOne` through
the renaming. Only the formal `opIn` (an operator clause: operators are not roster data) is left.

* `formD` (the local formal state after the formal pass), `OpInForm` (`FormalLoc.opIn` verbatim),
  `rIso_loc` (the renaming between the two states after the pass);
* **`formalLoc_of_opIn`**: `QUGCdOut.FormalLoc` of the local formal run at every clock `t ≤ j` (any input,
  any rule) from `LegalRunHyp`, `C_ph q₊ + 2 G ≤ A`, the row witness and the formal `opIn`;
* **`outC_of_opIn`**, **`outF_of_opIn`**: the fields `outC`, `outF` of `QULh.LocIn` verbatim (sample
  `QPLR.wL e ω`, rule `F.D L`, every clock `k ≤ j`), from the support start, `opIn` of the completed run
  (clocks `≤ k`) resp. the formal `opIn` (clocks `< k`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUSur

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun PX.FC
open QPRun QPT1Def QPT1Price QPRLT1

/-- **The local formal state after the formal pass of clock `t`** (rule `D`, input `x`). -/
abbrev formD (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (D : Diag L)
    (x : coords e → ℝ) (t : ℕ) : GState L :=
  I1JPass.gpassF (WT F par' γ (ofBox e x)).P (QPLR.fZ (WT F par' γ (ofBox e x)) D
    (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
    (decH r.1) t)

/-- **The formal operator clause of clock `t`** (the field `opIn` of `QUGCdOut.FormalLoc` verbatim). -/
def OpInForm (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (D : Diag L)
    (x : coords e → ℝ) (t : ℕ) : Prop :=
  ∀ (τ : TIx L (birthsAt (decH r.1) t)) (i : (formD F par' γ L e r D x t).st.aIdx),
    AsgAtom (formD F par' γ L e r D x t) (tB τ) i →
    ¬ ((formD F par' γ L e r D x t).st.atom i).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) ((formD F par' γ L e r D x t).st.atom i).op

section Form
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The completed and the formal state after the pass of clock `t` have the same roster** (QULe's
`sameRoster_run`; any input, any rule, every clock). -/
theorem rIso_loc {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (D : Diag L) (x : coords e → ℝ) (t : ℕ) :
    Nonempty (I1QRel.RIso (QUGCdStmt.passD F par' γ L e r D x t) (formD F par' γ L e r D x t)) :=
  (QULe.sameRoster_run (par := par') (W := WT F par' γ (ofBox e x)) (D := D) (ω := ofBox e x) (o := 0)
    (Y0 := FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := decH r.1) rfl (decH_sorted r.1)
    (PX.SJ.withRq_valid F.bp (F.P γ) (ofBox e x) 0 hL.valid)
    (QULh.minv_start hL (ofBox e x) (maskL e r) (ofBox e x) 0 (F.plus L)).pendGF t).2

/-- **`QUGCdOut.FormalLoc` of the local formal run** at every clock `t ≤ j` (any input, any rule): the
roster clauses through the renaming, the formal `opIn` as the only input. -/
theorem formalLoc_of_opIn {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ} (ht : t ≤ j)
    (hop : OpInForm F par' γ L e r D x t) :
    QUGCdOut.FormalLoc par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) t := by
  obtain ⟨e'⟩ := rIso_loc (par' := par') (r := r) hL D x t
  refine ⟨QUGCdReg.cb_runLD hW t, fun q' => ?_, hop, fun τ τ' i' ha ha' hnt => ?_,
    fun τ q' hq => ?_, fun τ => ?_⟩
  · obtain ⟨q, rfl⟩ := e'.ep.surjective q'
    have h := orig_loc hL hW D x (t := t) (by omega) q
    show ((formD F par' γ L e r D x t).geo.origin
      ((formD F par' γ L e r D x t).orig (e'.ep q))).I.Nonempty
    rw [(I1QRel.RIso.orig_meta e' q).2.1]
    exact h
  · obtain ⟨i, rfl⟩ := e'.ea.surjective i'
    exact one_loc hL hCA hW D x ht τ τ' i ((QULe.asgAtom_rIso e' _ i).1 ha)
      ((QULe.asgAtom_rIso e' _ i).1 ha') (fun h => hnt ((QULe.isTable_rIso e' i).2 h))
  · obtain ⟨q, rfl⟩ := e'.ep.surjective q'
    have h := g4_loc hL hW D x ht τ q ((QULe.asgPend_rIso e' rfl _ q).1 hq)
    rw [(I1RLDefs.rPendBook e' q).2]
    exact h
  · have hgf : I1QPass.PendGF (formD F par' γ L e r D x t).st :=
      QULe.pendGF_of_rIso e'.symm (runM_loc hL hW D x t (by omega)).rosterZ.st.pendGF
    set Z := formD F par' γ L e r D x t
    have hfin : {q | (Z.st.pend.entry q).grade < (F.Pr γ (ofBox e x)).b Z.st.k}.Finite := by
      have e1 : {q | (Z.st.pend.entry q).grade < (F.Pr γ (ofBox e x)).b Z.st.k} =
          ⋃ p ∈ Finset.range ((F.Pr γ (ofBox e x)).b Z.st.k), {q | (Z.st.pend.entry q).grade = p} := by
        ext q
        simp
      rw [e1]
      exact Set.Finite.biUnion (Finset.finite_toSet _) fun p _ => hgf p
    exact hfin.subset fun q hq => hq.1.1

/-- **QULh's `outC` (`QULh.LocIn.outC`) from `opIn` of the completed run** at the clocks `≤ k` and the
support start (sample `QPLR.wL e ω`, rule `F.D L`, any box, every clock `k ≤ j`). -/
theorem outC_of_opIn {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j)
    (h0 : GF.StartS (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)))
    {k : ℕ} (hk : k ≤ j)
    (hop : ∀ t ≤ k, OpInLoc F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) t)
    (Km : Finset (Fin L)) :
    QULh.SuppOut Km
      (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
        (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
          (decH r.1) k)) :=
  QUGCdOut.outC_rowWit h0 (fun t ht => clockLoc_upto hL hCA hW (F.D L) (QPT2Moment.sample (coords e) ω) h0
    (M := k + 1) (by omega) (fun s hs => hop s (by omega)) t (by omega)) Km

/-- **QULh's `outF` (`QULh.LocIn.outF`) from the formal `opIn`** at the clocks `< k` and the support start
(sample `QPLR.wL e ω`, rule `F.D L`, any box, every clock `k ≤ j + 1`). -/
theorem outF_of_opIn {C θ0 β' : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hW : RowWit F par' γ L e r ω H μ j)
    (h0 : GF.StartS (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)))
    {k : ℕ} (hk : k ≤ j + 1)
    (hop : ∀ t < k, OpInForm F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) t)
    (A : Finset (Fin L)) :
    QULh.SuppOut A
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)) :=
  QUGCdOut.outF_rowWit h0 (QUGCdReg2.pcoh_start _ _ _ _ _ _)
    (fun t ht => ⟨QUGCdReg.reg_runLD hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega),
      QUGCdReg.cells_runLD hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega)⟩)
    (fun t ht => formalLoc_of_opIn hL hCA hW (F.D L) (QPT2Moment.sample (coords e) ω) (by omega)
      (hop t ht)) A

end Form

end QUSur
