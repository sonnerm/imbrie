import imbrie.QPD7Reg
import imbrie.QUP3F3
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1TAdmOp
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUDRExt
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.QXFinal3

/-! # QPD7Supp · D7: (T), (UA), (FL) from upstream's support invariant GF SP2 along the local run

Roadmap item D7. Log: `QP_D7_log.md`.

The clock bundle `QPD7.ClockOwn` (about the local run at `y`) has six fields. Four of them, the ones behind
(T), (UA) and (FL), are support facts of the completed run that upstream's SP2 (`PX.GF.SP2`, `GFSP2Run.lean`)
already derives at every clock of `wRunC` for an `AdmC` history from an admissible start, exactly as in
`GF.SP2.runSC_succ` and `QUDRSupp.tabSupp_succ`:

* (F-a) after the pass: `PassSC.FA` (`SP2.pass_wRunC`);
* the coarsening `I1VCompose.Coarsen`: `I1TAdm.coarsen_of` (`PartOK` from the metadata run, disjoint cells);
* (BL) `I1VFrame.BirthLoc`: `I1TAdmOp.birthLoc_of` (`ClockH`, `TabCoh`, `OpH`, the new cell is the guard);
* (AD) diagonal atoms after the pass: `PassSC.s.diag` (upstream's (F-c)).

**`own_supp`** gives these four at every clock of the local run at `y ∈ Dr`, from `LegalRunHyp (F.P γ)` and
`QUDRExt.LocalAdm` at `y` (GF's start clauses for the free-mask start of the local run, and `AdmC` of the local
history: the inputs of `QUDRExt.atomSupp_runL_adm`, M3). NOT `QUDRSupp.LocalCanon`: its mask clause fails on the
soft-collar part of `Dr''` (`QUDRExt.mask_iff_collar`), so a hypothesis "`LocalCanon` on `Dr''`" would be false
in general. The two remaining fields are (S) (QUO2b's `SlicesOnGuard` at `F3`) and (TC) (void with the run's
tables).

**Caution.** `LocalAdm` itself is FALSE at every point of `Dr''` of some row shapes (`QUExt.not_localAdm_on_Dr`,
clause (A2) at the collar). The theorems below are correct but their hypothesis is not expected to hold on all
rows; the route to use is `QPD7Loc` (QUGCd's `LocRunHyp`, from `opIn` at `F3`). `supp_clock` (any `AdmC` run) is
reused by `QPD7Wit`.

**Headlines** (`F3 P q`, every `q`): **`gaugeStmt_routeA_F3_adm`** (route B with the aligned provider and
canonical tables on the tested births) from `LegalRunHyp`, `LocalAdm` on `Dr''`, `SlicesOnGuard` at the tested
births, `TabCanon`; **`gaugeStmt_routeART_F3_adm`** (run's tables) from the first three only.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPD7

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun I1TAdmOp
  PX.FC PX.GF QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUO2aRun QUP3

variable {L : ℕ}

section Gen
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **The four support facts behind (T), (UA), (FL) at clock `j` of `wRunC`**, from GF SP2's invariant at
clock `j` and its hypotheses: (F-a) after the pass, the coarsening, (BL), diagonal atoms after the pass. -/
theorem supp_clock (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) {j : ℕ} (hR : SP2.RunSC par W D ω o Y0 F0 H j)
    (hD : SP2.diagC par W D ω o Y0 F0 H j) :
    I1VFrame.FA (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st ∧
      I1VCompose.Coarsen (wPassC par W (wRunC par W D ω o Y0 F0 H j))
        (cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
          (birthsAt H j))) ∧
      I1VFrame.BirthLoc W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
        (cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
          (birthsAt H j))) (birthsAt H j) ∧
      I1VFrame.FC (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st := by
  have hH := (adm_of_admC hA).1
  have hZ := SP2.pass_wRunC hH hs hR hD
  have hO := opH_wRunC hA hS hP hs j (SP2.suppC_of hZ)
  have hM := runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j
  set x := wRunC par W D ω o Y0 F0 H j with hx
  have hC : I1TStep.ClockH x.F (birthsAt H j) := SP2.clockH_wRunC hH hs j
  have hd' := SP2.cells_succ (par := par) (D := D) (ω := ω) (o := o) hH hs j
  have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hC hd'
  have hloc := birthLoc_of hC hZ.tab hO hcell
  have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
    rcases hb : x.Y.st.isPart c with _ | _
    · obtain ⟨i, hi, -⟩ := hM.pcoh.free c hb
      exact Or.inr ⟨i, hi⟩
    · obtain ⟨d, hd, he⟩ := hM.pcoh.stored c hb
      exact Or.inl ⟨d, hd, he⟩
  have hco := I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k)
    (bs := birthsAt H j) hPO hd'
  exact ⟨hZ.FA, hco, hloc, fun k => hZ.s.diag k⟩

end Gen

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'')
  (y : coords e → ℝ)

/-- The local run as a provider copy is the local run `runL` (`QUO2aRun.runR_own`). -/
theorem runAy_eq (j : ℕ) : runAy F par' γ L e r y j = runL F par' γ L e r.1 y j :=
  runR_own F par' γ L e r.1 y j

/-- **(F-a), coarsening, (BL), (F-c) at every clock of the local run at `y`**, from `LegalRunHyp (F.P γ)`, `y ∈ Dr`
and `QUDRExt.LocalAdm` at `y`. -/
theorem own_supp {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hy : y ∈ Dr F par' γ L e r.1)
    (hc : QUDRExt.LocalAdm F par' γ L e r.1 y) (j : ℕ) :
    I1VFrame.FA (ZAy F par' γ L e r y j).st ∧
      I1VCompose.Coarsen (ZAy F par' γ L e r y j) (Rj F par' γ L e r y j) ∧
      I1VFrame.BirthLoc (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) (Rj F par' γ L e r y j) (bsj r j) ∧
      I1VFrame.FC (ZAy F par' γ L e r y j).st := by
  obtain ⟨-, hS, hP, hε⟩ := QUDRSupp.hyp_pr hL (QUDRSupp.unitBox_ofBox hy)
  have hA := hc.adm
  have hs := hc.startM
  have h0 := hc.startS
  have hD := gd_diag_wRunC (W := WT F par' γ (ofBox e y)) hA hS hP rfl hε hs h0 hc.startH
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl)
  have hR := SP2.runSC_upto hA hS hP hs h0.s h0.FA h0.herm h0.notab j (fun i _ => hD i) j le_rfl
  have key := supp_clock hA hS hP hs hR (hD j)
  have hrun : runAy F par' γ L e r y j =
      wRunC par' (WT F par' γ (ofBox e y)) (F.D L) (ofBox e y) 0
        (fstartY (F.Pr γ (ofBox e y)) (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L))
        I1Geom.reg0 (decH r.1.1) j := by
    rw [runAy_eq]
    rfl
  show I1VFrame.FA (wPassC par' (Wy F par' γ e y) (runAy F par' γ L e r y j)).st ∧
    I1VCompose.Coarsen (wPassC par' (Wy F par' γ e y) (runAy F par' γ L e r y j))
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)) ∧
    I1VFrame.BirthLoc (F.Pr γ (ofBox e y)) (wPassC par' (Wy F par' γ e y) (runAy F par' γ L e r y j))
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)) (bsj r j) ∧
    I1VFrame.FC (wPassC par' (Wy F par' γ e y) (runAy F par' γ L e r y j)).st
  rw [hrun]
  exact key

/-- **`ClockOwn` from upstream's support invariant**, (S) and (TC). -/
theorem clockOwn_of_adm {Cc θ0 β' : ℝ} {Kc : Count.Consts} (cn : TabMode)
    (hL : LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hy : y ∈ Dr F par' γ L e r.1)
    (hc : QUDRExt.LocalAdm F par' γ L e r.1 y) (j : ℕ) (hS : SimpleTested F par' γ L e r y j)
    (hTC : TabCanon F par' γ L e r y cn j) : ClockOwn F par' γ L e r y cn j := by
  obtain ⟨hfa, hco, hbl, hfc⟩ := own_supp F par' γ L e r y hL hy hc j
  exact ⟨hfa, hco, hbl, hS, diagUnassigned_of_FC F par' γ L e r y j hfc, hTC⟩

end Row

/-! ## P3b at route B, `F3 P q` -/

section F3
open QXFinal3

/-- **P3b at route B (`QUO2b.routeA`) at `F3 P q`**, any number of new tables per clock: from `LegalRunHyp`,
`LocalAdm` at every point of `Dr''`, QUO2b's `SlicesOnGuard` at the tested births and (TC). -/
theorem gaugeStmt_routeA_F3_adm (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hc : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, QUDRExt.LocalAdm (F3 P q) par' γ L e r.1 y)
    (hG : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ j < jOf (F3 P q).par e,
        ∀ τ : TIx L (bsj r j), QUO2a.Tst (F3 P q) γ L e r.1 (j, (bsj r j).get τ.1) →
          QUO2b.SlicesOnGuard (F3 P q) par' γ L e r.1 j ((bsj r j).get τ.1) y)
    (hTC : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ j < jOf (F3 P q).par e,
        TabCanon (F3 P q) par' γ L e r y (modeOf (QUO2a.Tst (F3 P q) γ L e r.1)) j) :
    QUO2a.GaugeStmt (F3 P q) par' γ (QUO2b.routeA (F3 P q) par' γ) :=
  gaugeStmt_routeA_own (F3 P q) par' γ (QUP3.F3_D P q) fun L e n r hr h0 y hy j hj =>
    clockOwn_of_adm (F3 P q) par' γ L e r y _ hL hy.1 (hc L e n r hr h0 y hy) j
      (simpleTested_of (F3 P q) par' γ L e n r y hy (QUP3.F3_eps_nonneg P q γ) j
        (hG L e n r hr h0 y hy j hj))
      (hTC L e n r hr h0 y hy j hj)

/-- **P3b for `QUO2b.routeART` at `F3 P q`** (run's tables), any number of new tables per clock: from
`LegalRunHyp`, `LocalAdm` on `Dr''` and `SlicesOnGuard` at the tested births. -/
theorem gaugeStmt_routeART_F3_adm (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ)
    {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hc : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, QUDRExt.LocalAdm (F3 P q) par' γ L e r.1 y)
    (hG : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ j < jOf (F3 P q).par e,
        ∀ τ : TIx L (bsj r j), QUO2a.Tst (F3 P q) γ L e r.1 (j, (bsj r j).get τ.1) →
          QUO2b.SlicesOnGuard (F3 P q) par' γ L e r.1 j ((bsj r j).get τ.1) y) :
    QUO2a.GaugeStmt (F3 P q) par' γ (QUO2b.routeART (F3 P q) par' γ) :=
  gaugeStmt_routeART_own (F3 P q) par' γ (QUP3.F3_D P q) fun L e n r hr h0 y hy j hj =>
    clockOwn_of_adm (F3 P q) par' γ L e r y _ hL hy.1 (hc L e n r hr h0 y hy) j
      (simpleTested_of (F3 P q) par' γ L e n r y hy (QUP3.F3_eps_nonneg P q γ) j
        (hG L e n r hr h0 y hy j hj))
      (tabCanon_false (F3 P q) par' γ L e r y j)

end F3

end QPD7
