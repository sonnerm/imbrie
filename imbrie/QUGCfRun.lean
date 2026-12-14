import imbrie.QUGCfStep
import imbrie.QUGCeZone
import imbrie.QUGCeGuard
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.I1RLRun
import imbrie.QULbSep
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUGCbStmt
import imbrie.QUGCeRun

/-! # QUGCfRun · the induction over passes for two PROVIDER runs; the row value; the zone

Round of 2026-12-07 21:00, extra worker `QUGCf`. Log: `imbrie/QU_GCF_log.md`.

`QUGCeRun.locRI` compares two completed runs `FC.wRunC` with two rules. Here the same induction for two
provider runs `QUO2aRun.wRunR` (same parameters, sample, start, history, table modes; two providers
`R1`, `R2` whose rotations are ANY unitaries with the supports `QUGCfStep.RotSupp`):

* `wRunR_FK`, `wRunR_cc`, `wRunR_part`: the register, the clock and the partition of a provider run are
  those of the completed run of any rule (the register reads only the clock and the births);
* `ClockT` (the pass of the first run against the second state, `QPLR.PassC`; the local Lemma G of the
  second run; `InterOK` of both intermediate states; QULb's `StepSt2R`; the supports `RotSupp` of both
  providers at `Km j`; the agreement `orc` of the two providers at the births whose guard meets `Km j`),
  `RunT`; **`locRT`**: `LocEq (K j)` between the two provider runs at every clock;
* `feR_eq_of_locEq`: the final read (`QPRLV2Row.eref_diff`): `FeR R1 = FeR R2`;
* the zone (QUGCe's boxes `Kz` at the point, reused verbatim): `ClockAT` (the analytic clock facts of
  the two provider runs, QUGCe's `ClockA` with `rq` derived from the equal partitions), `ZoneInT`;
  **`feR_eq_zone`**: two providers that agree on the TESTED births (frozen at the same frames, `hT`) give
  the same row value, from `ZoneInT`, `QPDRO1.ClockStmt` and the count; **`feR_eq_zone_F3`** at `F3`
  (`ClockStmt` and the count proved there). The births whose guard meets a comparison box are tested
  (`QUGCeZone.ringFar_zone`), so the ring rotations enter only through `RotSupp`;
* `ZoneInT6`: `ZoneInT` with its four clauses on the LOCAL run (guards in final cells, `PCoh`, disjoint
  stored cells, bookings) replaced by QUGCe's register clauses of `QUGCeGuard.ZoneIn6` (`0 < L`, GF's
  start, `Valid`, `hfd`, `hck`); **`zoneInT_of_6`** (QUGCe's `runM_of_reg`, `guard_in_cell`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QUGCfRun

open I1RLDefs QLRun PX.FC I1OpStep I1OpRun I1WRun QUO2aRun QUGCfStep

variable {L : ℕ}

/-! ## 1. The register of a provider run -/

section Reg
variable (par : I1FRun.Params) (W : WPar) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
  (H : I1Hist.Hist)

/-- **The register and the clock of a provider run are those of the completed run of any rule.** -/
theorem wRunR_FK (R : Prov L) (cn : TabMode) (D : Diag L) (j : ℕ) :
    (wRunR par W R cn ω o Y0 F0 H j).F = (wRunC par W D ω o Y0 F0 H j).F ∧
      (wRunR par W R cn ω o Y0 F0 H j).Y.st.k = (wRunC par W D ω o Y0 F0 H j).Y.st.k := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · show cc (commitBs (cfg W.par (wRunR par W R cn ω o Y0 F0 H j).Y.st.k)
          (wRunR par W R cn ω o Y0 F0 H j).F (birthsAt H j)) =
        cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
          (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j))
      rw [h1, h2]
    · show (wRunR par W R cn ω o Y0 F0 H j).Y.st.k + 1 = (wRunC par W D ω o Y0 F0 H j).Y.st.k + 1
      rw [h2]

/-- The register of a provider run in FH's form (`QPLR.wRunC_cc`). -/
theorem wRunR_cc (R : Prov L) (cn : TabMode) (D : Diag L) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (j : ℕ) :
    FH.Reg.cc (wRunR par W R cn ω o Y0 F0 H j).F =
      FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H j := by
  rw [(wRunR_FK par W ω o Y0 F0 H R cn D j).1]
  exact QPLR.wRunC_cc par W D ω o Y0 F0 H hk hs j

/-- **The partition of a provider run is that of the completed run of any rule.** -/
theorem wRunR_part (R : Prov L) (cn : TabMode) (D : Diag L) (j : ℕ) :
    (wRunR par W R cn ω o Y0 F0 H j).Y.st.part = (wRunC par W D ω o Y0 F0 H j).Y.st.part := by
  cases j with
  | zero => rfl
  | succ j =>
    have e1 : (wRunR par W R cn ω o Y0 F0 H (j + 1)).Y.st.part =
        PX.FH.oPart (L := L) (FH.Reg.cc (wRunR par W R cn ω o Y0 F0 H (j + 1)).F) := rfl
    have e2 : (wRunC par W D ω o Y0 F0 H (j + 1)).Y.st.part =
        PX.FH.oPart (L := L) (FH.Reg.cc (wRunC par W D ω o Y0 F0 H (j + 1)).F) := rfl
    rw [e1, e2, (wRunR_FK par W ω o Y0 F0 H R cn D (j + 1)).1]

end Reg

/-! ## 2. The clock induction for two provider runs -/

section Run
variable (par : I1FRun.Params) (W : WPar) (R1 R2 : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

open I1RLRun QULb in
/-- **The clock facts of two provider runs at clock `j`.** The pass of the first run against the second
state (`QPLR.PassC`), the local Lemma G of the second run, `InterOK` of both intermediate states, QULb's
`StepSt2R` at the value box `Km j`; the supports of the two providers' rotations at the intermediate
states (`RotSupp` at `Km j`: any unitaries on `clip S ∪ (Km j)ᶜ`, on the guard when it lies in `Km j`);
the agreement of the two providers at the births whose guard meets `Km j` (`orc`). Not the conclusion:
nothing about the states after the step. -/
structure ClockT (K Km : ℕ → Finset (Fin L)) (j : ℕ) : Prop where
  pass : QPLR.PassC par W (K j) (Km j) (wRunR par W R1 cn ω o Y0 F0 H j)
    (wRunR par W R2 cn ω o Y0 F0 H j).Y
  lg' : LocEq (Km j) (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunR par W R2 cn ω o Y0 F0 H j).Y)
  inter : InterOK (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
  inter' : InterOK (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
  step : StepSt2R W.P W.P (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
    (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)) (H.trips j) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (K (j + 1)) (Km j)
  rot : RotSupp (fun c => R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))) (H.trips j) (Km j)
  rot' : RotSupp (fun c => R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))) (H.trips j) (Km j)
  orc : ∀ c ∈ H.trips j, (clip L c.2.1).Nonempty → I1RLStepAux.NearK (Km j) c →
    R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)) =
      R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))

/-- **Two provider runs up to clock `N`**: start at PX clock `1`, sorted (A0) history, boxes
`K j ⊇ Km j ⊇ K (j + 1)`, `ClockT` at every clock `< N`. -/
structure RunT (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  hk : Y0.st.k = 1
  hs : H.Pairwise (fun β β' => β.k ≤ β'.k)
  hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  clock : ∀ j < N, ClockT par W R1 R2 cn ω o Y0 F0 H K Km j

open I1RLRun in
/-- **The induction over passes for two provider runs**: for `j ≤ N`,
`LocEq (K j) (wRunR R1 j).Y (wRunR R2 j).Y`. `D` is any rule (the registers are those of `wRunC`). -/
theorem locRT (D : Diag L) {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : RunT par W R1 R2 cn ω o Y0 F0 H K Km N) :
    ∀ j ≤ N, LocEq (K j) (wRunR par W R1 cn ω o Y0 F0 H j).Y (wRunR par W R2 cn ω o Y0 F0 H j).Y := by
  intro j
  induction j with
  | zero =>
    intro _
    exact LocEq.refl _ _
  | succ j ih =>
    intro hj
    have hc := h.clock j (by omega)
    have hpass := QUGCeStep.passLoc2 (h.mK j) hc.pass hc.lg' (ih (by omega))
    have hF : (wRunR par W R2 cn ω o Y0 F0 H (j + 1)).F = (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F :=
      (wRunR_FK par W ω o Y0 F0 H R2 cn D (j + 1)).1.trans
        (wRunR_FK par W ω o Y0 F0 H R1 cn D (j + 1)).1.symm
    have hx : FH.Reg.cc (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F =
        FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1) :=
      wRunR_cc par W ω o Y0 F0 H R1 cn D h.hk h.hs (j + 1)
    have hst : QULb.StepSt2R W.P W.P (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
        (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)) (H.trips j) (H.trips j)
        (FH.Reg.cc (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F)
        (FH.Reg.cc (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F) (K (j + 1)) (Km j) := by
      rw [hx]; exact hc.step
    have hloc := stepLocT D (cn j) (h.Km1 j) hpass hc.inter hc.inter' (trips_a0 h.hA j) hst hc.rot
      hc.rot' hc.orc
    have e1 : FH.stripW (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).Y =
        OutT W.P (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
          (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F (H.trips j)
          (fun c => R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))) (cn j) := rfl
    have e2 : FH.stripW (wRunR par W R2 cn ω o Y0 F0 H (j + 1)).Y =
        OutT W.P (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
          (wRunR par W R1 cn ω o Y0 F0 H (j + 1)).F (H.trips j)
          (fun c => R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))) (cn j) := by
      rw [← hF]
      rfl
    rw [← e1, ← e2] at hloc
    exact QPLR.locEq_trans (QPLR.locEq_stripW _ _)
      (QPLR.locEq_trans hloc (QPLR.locEq_stripW _ _).symm)

end Run

/-! ## 3. The row value of two provider runs -/

section Row
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt

variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **The final read**: if the two provider runs of a row at `y` agree inside `K` at the row's clock,
and in both row states every atom meeting the changed sites lies in `K` (and every atom is supported on
its support), the two row values agree. -/
theorem feR_eq_of_locEq (y : coords e → ℝ) (R1 R2 : Prov L) (cn : TabMode) (K : Finset (Fin L))
    (h : LocEq K (runR F par' γ L e r R1 cn y (jOf F.par e)).Y
      (runR F par' γ L e r R2 cn y (jOf F.par e)).Y)
    (hw : QPRLV2Row.WinClos K (chg r) (runR F par' γ L e r R1 cn y (jOf F.par e)).Y)
    (hw' : QPRLV2Row.WinClos K (chg r) (runR F par' γ L e r R2 cn y (jOf F.par e)).Y) :
    FeR F par' γ L e r R1 cn y = FeR F par' γ L e r R2 cn y := by
  have h12 : ∀ i, i ∉ chg (L := L) r → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i := by
    intro i hi
    by_contra hne
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
  unfold FeR
  exact (QPRLV2Row.eref_diff h hw hw' h12 h12 (fun _ _ => rfl) (fun _ _ => rfl)).symm

end Row

/-! ## 4. The zone -/

section Zone
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeRun QUGCeZone

open I1RLRun QULb in
/-- **The analytic clock facts of two provider runs at clock `j`** (QUGCe's `QUGCeZone.ClockA` for the
provider runs, without the window clause `rq`, which follows from the equal partitions; with the supports
`RotSupp` of both providers): local Lemma G of both runs, `SelFin`, `Book`, pending bookings in their
bases, record and atom supports, `InterOK`, record supports of the first intermediate state,
`GuardSepR` at `Km j` on both intermediate states. -/
structure ClockAT (par : I1FRun.Params) (W : WPar) (R1 R2 : Prov L) (cn : TabMode) (ω : Disorder)
    (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (K Km : ℕ → Finset (Fin L)) (j : ℕ) :
    Prop where
  lg : LocEq (Km j) (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunR par W R1 cn ω o Y0 F0 H j).Y)
  lg' : LocEq (Km j) (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunR par W R2 cn ω o Y0 F0 H j).Y)
  selFin : I1RPAcc.SelFin W.P (wRunR par W R1 cn ω o Y0 F0 H j).Y
  selFin' : I1RPAcc.SelFin W.P (wRunR par W R2 cn ω o Y0 F0 H j).Y
  book : I1RPShell.Book (wRunR par W R1 cn ω o Y0 F0 H j).Y
  book' : I1RPShell.Book (wRunR par W R2 cn ω o Y0 F0 H j).Y
  bb : ∀ q, ((wRunR par W R1 cn ω o Y0 F0 H j).Y.st.pend.entry q).book ⊆
    ((wRunR par W R1 cn ω o Y0 F0 H j).Y.st.pend.entry q).base
  bb' : ∀ q, ((wRunR par W R2 cn ω o Y0 F0 H j).Y.st.pend.entry q).book ⊆
    ((wRunR par W R2 cn ω o Y0 F0 H j).Y.st.pend.entry q).base
  osup : ∀ i, MFI.SupportedOn ((wRunR par W R1 cn ω o Y0 F0 H j).Y.st.part.phys
    ((wRunR par W R1 cn ω o Y0 F0 H j).Y.st.ord.entry i).book)
    ((wRunR par W R1 cn ω o Y0 F0 H j).Y.st.ord.entry i).op
  asup : ∀ a, MFI.SupportedOn ((wRunR par W R1 cn ω o Y0 F0 H j).Y.st.part.phys
    ((wRunR par W R1 cn ω o Y0 F0 H j).Y.st.atom a).book) ((wRunR par W R1 cn ω o Y0 F0 H j).Y.st.atom a).op
  asup' : ∀ a, MFI.SupportedOn ((wRunR par W R2 cn ω o Y0 F0 H j).Y.st.part.phys
    ((wRunR par W R2 cn ω o Y0 F0 H j).Y.st.atom a).book) ((wRunR par W R2 cn ω o Y0 F0 H j).Y.st.atom a).op
  inter : InterOK (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))
  inter' : InterOK (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))
  sosup : ∀ i, MFI.SupportedOn ((wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)).st.part.phys
    ((wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)).st.ord.entry i).book)
    ((wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)).st.ord.entry i).op
  spsup : ∀ q, MFI.SupportedOn ((wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)).st.part.phys
    ((wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)).st.pend.entry q).base)
    ((wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)).st.pend.entry q).op
  gs : GuardSepR W.P (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (Km j)
  gs' : GuardSepR W.P (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j)) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (Km j)
  rot : RotSupp (fun c => R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j))) (H.trips j) (Km j)
  rot' : RotSupp (fun c => R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))) (H.trips j) (Km j)

open I1RLRun QULb in
/-- **`ClockT` from the analytic facts, the geometric clauses and the near agreement.** -/
theorem ClockAT.toT {par : I1FRun.Params} {W : WPar} {R1 R2 : Prov L} {cn : TabMode} {ω : Disorder}
    {o : ℤ} {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {j : ℕ}
    (D : Diag L) (h : ClockAT par W R1 R2 cn ω o Y0 F0 H K Km j)
    (pc : I1RPShell.PosClos (Km j) (K j) (wRunR par W R1 cn ω o Y0 F0 H j).Y)
    (pc' : I1RPShell.PosClos (Km j) (K j) (wRunR par W R2 cn ω o Y0 F0 H j).Y)
    (ac : QLShell.AllClos (Km j) (K j) (wRunR par W R1 cn ω o Y0 F0 H j).Y)
    (ac' : QLShell.AllClos (Km j) (K j) (wRunR par W R2 cn ω o Y0 F0 H j).Y)
    (hbox : ∃ W', QPRLV2.BoxOK (H.trips j) (K (j + 1)) W' (Km j))
    (horc : ∀ c ∈ H.trips j, (clip L c.2.1).Nonempty → I1RLStepAux.NearK (Km j) c →
      R1 j c (wPassC par W (wRunR par W R1 cn ω o Y0 F0 H j)) =
        R2 j c (wPassC par W (wRunR par W R2 cn ω o Y0 F0 H j))) :
    ClockT par W R1 R2 cn ω o Y0 F0 H K Km j where
  pass :=
    { lg := h.lg
      nearC := ⟨h.selFin, h.book, pc, h.bb⟩
      nearF := ⟨h.selFin', h.book', pc', h.bb'⟩
      val := ⟨QLShell.SameVal.refl W.P, h.osup, h.asup, h.asup', ac, ac',
        QULfVal.rq_of_part W.P ((wRunR_part par W ω o Y0 F0 H R1 cn D j).trans
          (wRunR_part par W ω o Y0 F0 H R2 cn D j).symm)⟩ }
  lg' := h.lg'
  inter := h.inter
  inter' := h.inter'
  step := ⟨h.sosup, h.spsup, h.gs, h.gs', hbox⟩
  rot := h.rot
  rot' := h.rot'
  orc := horc

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- **What is left at a row, a point `y` and two providers `R1`, `R2`** (table modes `cn`) with QUGCe's
zone boxes at `y`: `ClockAT` at every clock before the row's; the spans of the atoms of both provider
runs in cells of the final partition (`3 a_{j+1}` at clock `j`); every guard of the local history before
the row's clock inside one cell of the final partition; the final state of the local run: `PCoh`,
disjoint stored cells, bookings of its records; every atom of both final provider states supported on its
support; (A0) of the local history. (QUGCeZone's `ZoneIn` for the provider runs.) -/
structure ZoneInT (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R1 R2 : Prov L) (cn : TabMode) : Prop where
  clock : ∀ j < jOf F.par e, ClockAT par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y)
    (fun j => Kz F par' γ L e r y (j + 1)) j
  span : ∀ j ≤ jOf F.par e,
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R1 cn y j).Y (3 * aR F γ e y (j + 1)) ∧
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R2 cn y j).Y (3 * aR F γ e y (j + 1))
  guards : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j,
    ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r y).cell f
  pcoh : PCoh (runL F par' γ L e r y (jOf F.par e)).Y.st (runL F par' γ L e r y (jOf F.par e)).F
  disj : (runL F par' γ L e r y (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c')
  bookF : ∀ i, (runL F par' γ L e r y (jOf F.par e)).Y.st.part.IsBooking
    ((runL F par' γ L e r y (jOf F.par e)).Y.st.ord.entry i).book
  asupF : ∀ a, MFI.SupportedOn (aSupp (runR F par' γ L e r R1 cn y (jOf F.par e)).Y a)
    ((runR F par' γ L e r R1 cn y (jOf F.par e)).Y.st.atom a).op
  asupF' : ∀ a, MFI.SupportedOn (aSupp (runR F par' γ L e r R2 cn y (jOf F.par e)).Y a)
    ((runR F par' γ L e r R2 cn y (jOf F.par e)).Y.st.atom a).op
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- The window clause of a provider run at the zone box, from the spans, the atom supports and the count
(the argument of `QUGCeZone.ringClockHyp_zone`). -/
theorem winClos_provider (hc : QPDRO1.ClockStmt F γ) {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' F par' γ L e n r) (hcount : CountOK F γ e y)
    (hP : PCoh (runL F par' γ L e r.1 y (jOf F.par e)).Y.st (runL F par' γ L e r.1 y (jOf F.par e)).F)
    (hd : (runL F par' γ L e r.1 y (jOf F.par e)).F.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hB : ∀ i, (runL F par' γ L e r.1 y (jOf F.par e)).Y.st.part.IsBooking
      ((runL F par' γ L e r.1 y (jOf F.par e)).Y.st.ord.entry i).book)
    (hg : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1.1).trips j,
      ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r.1 y).cell f)
    {Y : GState L} (hsp : AtomSpan (partF F par' γ L e r.1 y) Y (3 * aR F γ e y (jOf F.par e + 1)))
    (hasup : ∀ a, MFI.SupportedOn (aSupp Y a) (Y.st.atom a).op) :
    QPRLV2Row.WinClos (Kz F par' γ L e r.1 y (jOf F.par e)) (chg r.1) Y := by
  refine winClos_zone hsp hasup fun z hz c hcR => ?_
  have hfar := ringCell_far hc hne hy hP hd hB (fun j q hR => hg j hR.2.1 q hR.1) z hz c hcR
  have hk : (runL F par' γ L e r.1 y (jOf F.par e)).Y.st.k = jOf F.par e + 1 :=
    QPRLBox.clock_runT F par' γ L (ofBox e y) (maskL e r.1) (decH r.1.1) (jOf F.par e)
  rw [hk] at hfar
  have hC := hcount
  unfold CountOK at hC
  unfold aR at hC ⊢
  omega

/-- **Ring-birth inertness in provider form, at one row and one point.** Two providers that agree on the
TESTED births (both frozen at the same frames there: `hT`), with any rotations at the ring births (any
unitaries with the supports `RotSupp` at the zone boxes, a clause of `ZoneInT.clock`), give the same row
value at `y`, from `ZoneInT`, `QPDRO1.ClockStmt` and the count. The births whose guard meets a comparison
box are tested (`QUGCeZone.ringFar_zone`), so `hT` gives the near agreement of `ClockT`. -/
theorem feR_eq_zone (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (hcount : CountOK F γ e y) {R1 R2 : Prov L} {cn : TabMode}
    (hT : ∀ j q, Tested F γ L e r.1 y j q → ∀ Z Z' : GState L, R1 j q Z = R2 j q Z')
    (Z : ZoneInT F par' γ L e r.1 y R1 R2 cn) :
    FeR F par' γ L e r.1 R1 cn y = FeR F par' γ L e r.1 R2 cn y := by
  have hrun : RunT par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0 (startL F par' γ L e r.1 y)
      I1Geom.reg0 (decH r.1.1) (Kz F par' γ L e r.1 y) (fun j => Kz F par' γ L e r.1 y (j + 1))
      (jOf F.par e) :=
    { hk := rfl
      hs := decH_sorted r.1.1
      hA := Z.hA
      mK := fun j => Kz_succ_sub j
      Km1 := fun j => subset_rfl
      clock := fun j hj => by
        have hsp := Z.span j hj.le
        have e1 := rho_succ F γ e y j
        have hd := span_le_dec F γ e y j
        have pc : I1RPShell.PosClos (Kz F par' γ L e r.1 y (j + 1)) (Kz F par' γ L e r.1 y j)
            (runR F par' γ L e r.1 R1 cn y j).Y := by
          unfold Kz; rw [e1]; exact posClos_zone (atomSpan_mono hsp.1 hd)
        have pc' : I1RPShell.PosClos (Kz F par' γ L e r.1 y (j + 1)) (Kz F par' γ L e r.1 y j)
            (runR F par' γ L e r.1 R2 cn y j).Y := by
          unfold Kz; rw [e1]; exact posClos_zone (atomSpan_mono hsp.2 hd)
        have ac : QLShell.AllClos (Kz F par' γ L e r.1 y (j + 1)) (Kz F par' γ L e r.1 y j)
            (runR F par' γ L e r.1 R1 cn y j).Y := by
          unfold Kz; rw [e1]; exact allClos_zone (atomSpan_mono hsp.1 hd)
        have ac' : QLShell.AllClos (Kz F par' γ L e r.1 y (j + 1)) (Kz F par' γ L e r.1 y j)
            (runR F par' γ L e r.1 R2 cn y j).Y := by
          unfold Kz; rw [e1]; exact allClos_zone (atomSpan_mono hsp.2 hd)
        refine (Z.clock j hj).toT (F.D L) pc pc' ac ac'
          ⟨Kz F par' γ L e r.1 y (j + 1), boxOK_zone (Z.guards j hj)⟩ ?_
        intro c hc' _ hn
        have hcb : c ∈ I1OpRun.birthsAt (decH r.1.1) j := hc'
        rcases tested_or_ring F γ L e r.1 y hcb hj with ht | hr
        · exact hT j c ht _ _
        · exact absurd (ringFar_zone (F := F) (par' := par') r.1 y j c hr)
            (Finset.not_disjoint_iff_nonempty_inter.2 hn) }
  have hloc := locRT par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0 (startL F par' γ L e r.1 y)
    I1Geom.reg0 (decH r.1.1) (F.D L) hrun (jOf F.par e) le_rfl
  exact feR_eq_of_locEq F par' γ L e r.1 y R1 R2 cn _ hloc
    (winClos_provider hc hne hy hcount Z.pcoh Z.disj Z.bookF Z.guards (Z.span _ le_rfl).1 Z.asupF)
    (winClos_provider hc hne hy hcount Z.pcoh Z.disj Z.bookF Z.guards (Z.span _ le_rfl).2 Z.asupF')

/-- **The same at `F3`** (`ClockStmt` and the count proved there). -/
theorem feR_eq_zone_F3 (P : DisorderLaw) (q : QXFinal3.Par) {par' : I1FRun.Params} {γ : ℝ} {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty) {y : coords e → ℝ}
    (hy : y ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r) {R1 R2 : Prov L} {cn : TabMode}
    (hT : ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → ∀ Z Z' : GState L, R1 j q' Z = R2 j q' Z')
    (Z : ZoneInT (QXFinal3.F3 P q) par' γ L e r.1 y R1 R2 cn) :
    FeR (QXFinal3.F3 P q) par' γ L e r.1 R1 cn y = FeR (QXFinal3.F3 P q) par' γ L e r.1 R2 cn y :=
  feR_eq_zone (QPDRO1.clockStmt_F3 P q γ) hne hy (count_F3 P q γ e y) hT Z

/-- **The item-level invariant under the zone hypotheses.** Two providers that agree on the tested births
(frozen there, `hT`), under `ZoneInT`: at every clock `j ≤ jOf` the two provider runs agree on the items lying
in the zone box `Kz j`: the same names (atoms, ordinary and pending records, origins, cells, clock) and the same
operators (`LocEq`). `feR_eq_zone` reads it at `j = jOf`. -/
theorem locEq_zone {r : RowKey} {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode}
    (hT : ∀ j q, Tested F γ L e r y j q → ∀ Z Z' : GState L, R1 j q Z = R2 j q Z')
    (Z : ZoneInT F par' γ L e r y R1 R2 cn) :
    ∀ j ≤ jOf F.par e, LocEq (Kz F par' γ L e r y j) (runR F par' γ L e r R1 cn y j).Y
      (runR F par' γ L e r R2 cn y j).Y := by
  have hrun : RunT par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0 (startL F par' γ L e r y)
      I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y) (fun j => Kz F par' γ L e r y (j + 1))
      (jOf F.par e) :=
    { hk := rfl
      hs := decH_sorted r.1
      hA := Z.hA
      mK := fun j => Kz_succ_sub j
      Km1 := fun j => subset_rfl
      clock := fun j hj => by
        have hsp := Z.span j hj.le
        have e1 := rho_succ F γ e y j
        have hd := span_le_dec F γ e y j
        have pc : I1RPShell.PosClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
            (runR F par' γ L e r R1 cn y j).Y := by
          unfold Kz; rw [e1]; exact posClos_zone (atomSpan_mono hsp.1 hd)
        have pc' : I1RPShell.PosClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
            (runR F par' γ L e r R2 cn y j).Y := by
          unfold Kz; rw [e1]; exact posClos_zone (atomSpan_mono hsp.2 hd)
        have ac : QLShell.AllClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
            (runR F par' γ L e r R1 cn y j).Y := by
          unfold Kz; rw [e1]; exact allClos_zone (atomSpan_mono hsp.1 hd)
        have ac' : QLShell.AllClos (Kz F par' γ L e r y (j + 1)) (Kz F par' γ L e r y j)
            (runR F par' γ L e r R2 cn y j).Y := by
          unfold Kz; rw [e1]; exact allClos_zone (atomSpan_mono hsp.2 hd)
        refine (Z.clock j hj).toT (F.D L) pc pc' ac ac'
          ⟨Kz F par' γ L e r y (j + 1), boxOK_zone (Z.guards j hj)⟩ ?_
        intro c hc' _ hn
        have hcb : c ∈ I1OpRun.birthsAt (decH r.1) j := hc'
        rcases tested_or_ring F γ L e r y hcb hj with ht | hr
        · exact hT j c ht _ _
        · exact absurd (ringFar_zone (F := F) (par' := par') r y j c hr)
            (Finset.not_disjoint_iff_nonempty_inter.2 hn) }
  exact locRT par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0 (startL F par' γ L e r y)
    I1Geom.reg0 (decH r.1) (F.D L) hrun

end Zone

/-! ## 5. The local-run clauses in register form (the shape of `QUGCeGuard.ZoneIn6`) -/

section Zone6
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeRun QUGCeZone

/-- **`ZoneInT` with the clauses on the local run in register form**: the clauses `guards`, `pcoh`,
`disj`, `bookF` (all on the local run `runL`) are replaced by those of `QUGCeGuard.ZoneIn6`: `0 < L`,
GF's metadata start of the local start, `Valid`, disjoint stored cells of `fReg` up to the row's clock
(`hfd`) and `ClockH` before it (`hck`). The clauses on the two provider runs (`clock`, `span`, `asupF`,
`asupF'`) and (A0) are `ZoneInT`'s. -/
structure ZoneInT6 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R1 R2 : Prov L) (cn : TabMode) : Prop where
  hL : 0 < L
  start : PX.GF.StartM (F.Pr γ (ofBox e y)) (startL F par' γ L e r y) I1Geom.reg0
  valid : (F.Pr γ (ofBox e y)).Valid
  hfd : ∀ j ≤ jOf F.par e, (I1Geom.fReg F.par (decH r.1) j).cells.Pairwise (fun c c' => ¬ c.Meets c')
  hck : ∀ j < jOf F.par e,
    I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) j) (I1OpRun.birthsAt (decH r.1) j)
  clock : ∀ j < jOf F.par e, ClockAT par' (WT F par' γ (ofBox e y)) R1 R2 cn (ofBox e y) 0
    (startL F par' γ L e r y) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r y)
    (fun j => Kz F par' γ L e r y (j + 1)) j
  span : ∀ j ≤ jOf F.par e,
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R1 cn y j).Y (3 * aR F γ e y (j + 1)) ∧
    AtomSpan (partF F par' γ L e r y) (runR F par' γ L e r R2 cn y j).Y (3 * aR F γ e y (j + 1))
  asupF : ∀ a, MFI.SupportedOn (aSupp (runR F par' γ L e r R1 cn y (jOf F.par e)).Y a)
    ((runR F par' γ L e r R1 cn y (jOf F.par e)).Y.st.atom a).op
  asupF' : ∀ a, MFI.SupportedOn (aSupp (runR F par' γ L e r R2 cn y (jOf F.par e)).Y a)
    ((runR F par' γ L e r R2 cn y (jOf F.par e)).Y.st.atom a).op
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- **`ZoneInT` from `ZoneInT6`**: GF's invariant along the local run (`QUGCeRoster.runM_of_reg`) gives
`PCoh`, the bookings and the final disjointness; `QUGCeGuard.guard_in_cell` gives the guards. -/
theorem zoneInT_of_6 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode} (h : ZoneInT6 F par' γ L e r y R1 R2 cn) :
    ZoneInT F par' γ L e r y R1 R2 cn := by
  have hM := QUGCeRoster.runM_of_reg (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) h.valid h.start (decH_sorted r.1) h.hA (jOf F.par e) h.hfd h.hck
  have hF : (runLD F par' γ L e r (F.D L) y (jOf F.par e)).F.cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
    rw [runLD_eq, (hM (jOf F.par e) le_rfl).F]
    exact h.hfd _ le_rfl
  have hpc : PCoh (runLD F par' γ L e r (F.D L) y (jOf F.par e)).Y.st
      (runLD F par' γ L e r (F.D L) y (jOf F.par e)).F := by
    rw [runLD_eq]; exact (hM _ le_rfl).pcoh
  exact ⟨h.clock, h.span, QUGCeGuard.guard_in_cell h.hL h.start h.valid h.hA h.hfd h.hck, hpc, hF,
    (hM _ le_rfl).roster.st.ordBk, h.asupF, h.asupF', h.hA⟩

/-- **The item-level invariant from `ZoneInT6`.** -/
theorem locEq_zone6 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {y : coords e → ℝ} {R1 R2 : Prov L} {cn : TabMode}
    (hT : ∀ j q, Tested F γ L e r y j q → ∀ Z Z' : GState L, R1 j q Z = R2 j q Z')
    (h : ZoneInT6 F par' γ L e r y R1 R2 cn) :
    ∀ j ≤ jOf F.par e, LocEq (Kz F par' γ L e r y j) (runR F par' γ L e r R1 cn y j).Y
      (runR F par' γ L e r R2 cn y j).Y :=
  locEq_zone hT (zoneInT_of_6 h)

end Zone6

end QUGCfRun
