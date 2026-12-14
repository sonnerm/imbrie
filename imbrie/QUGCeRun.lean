import imbrie.QUGCeStep
import imbrie.QUGCbStmt
import imbrie.QPRLV2Row
import imbrie.QLRun
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUGCeRun · the induction over passes: two local runs with two rules, clock by clock

Round of 2026-12-07 20:00, row `QUGCe` (ring births: the induction over passes). Log:
`imbrie/QU_GCE_log.md`.

`QUGCbStmt.RingInertStmt` says: at a point of `Dr''`, the row value does not change when the frames of the
ring births are replaced (`D'` agrees with `F.D L` on the blocks of the tested births). The paper proof
(`QU_GCB_log.md` §1) is a clock induction: the dependence on the ring frames stays in a zone around the
ring cells that grows by one atom width per pass and not at all at a birth. Here the induction is done
in Lean on the actual completed runs, in the form of upstream's clock induction (`QPLR.locC`, QULb's
`locCR`), with the zone written as a family of boxes (`K j` = the sites where the two runs are compared at
clock `j`, `Km j` after the pass):

* `ClockRI0` (the clock facts of the two runs at clock `j`: the pass of the first run against the second
  state, `QPLR.PassC`; the local Lemma G of the second run; `InterOK` of both intermediate states; QULb's
  repaired `StepSt2R`), `ClockRI` (with the rule agreement `orc` on the births whose guard meets `Km j`),
  `RunRI`;
* **`locRI`**: `LocEq (K j)` between the two completed runs at every clock `j ≤ N` (the induction);
* **`feD_eq_of_locEq`**: the final read: `LocEq (K jOf)` and the window atoms of both row states inside
  `K jOf` give `FeD D' = Fe` (`QPRLV2Row.eref_diff`);
* `RingFar` (the guard of every ring birth of clock `j` misses `Km j`), **`orc_of_ringFar`**: then the rule
  agreement on the births near `Km j` follows from `TestedAgree` (a birth near `Km j` is tested);
* `RingClockHyp` (per row: boxes, `ClockRI0` at every clock, `RingFar`, the window clauses, (A0) of the
  local history) and **`ringInertStmt_of`**: `RingClockHyp F par' γ → RingInertStmt F par' γ`.

What is left is per clock and per run (`ClockRI0`); the box family that makes `RingFar`, the boxes of
`StepSt2R` and the closures hold is the zone of `QUGCeZone`, where the count enters. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS

namespace QUGCeRun

open PX.FC QLRun

variable {L : ℕ}

/-! ## 1. The clock induction for two rules -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D D' : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The clock facts of the two runs at clock `j`** (the rules `D`, `D'`; same parameters, sample,
start and history). Not trivially true: `pass.lg` fails at a core of gate `< 1` near a record booked in
`Km j`; `step.gs.asg` fails for a guard inside `Km j` with an assigned atom booked across it. Not the
conclusion: nothing about the rules. -/
structure ClockRI0 (K Km : ℕ → Finset (Fin L)) (j : ℕ) : Prop where
  pass : QPLR.PassC par W (K j) (Km j) (wRunC par W D ω o Y0 F0 H j) (wRunC par W D' ω o Y0 F0 H j).Y
  lg' : LocEq (Km j) (wPassC par W (wRunC par W D' ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunC par W D' ω o Y0 F0 H j).Y)
  inter : I1RLRun.InterOK (wPassC par W (wRunC par W D ω o Y0 F0 H j))
  inter' : I1RLRun.InterOK (wPassC par W (wRunC par W D' ω o Y0 F0 H j))
  step : QULb.StepSt2R W.P W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
    (wPassC par W (wRunC par W D' ω o Y0 F0 H j)) (H.trips j) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (K (j + 1)) (Km j)

/-- **`ClockRI0` and the agreement of the rules on the births whose guard meets `Km j`.** -/
structure ClockRI (K Km : ℕ → Finset (Fin L)) (j : ℕ) : Prop extends
    ClockRI0 par W D D' ω o Y0 F0 H K Km j where
  orc : ∀ c ∈ H.trips j, (clip L c.2.1).Nonempty → I1RLStepAux.NearK (Km j) c →
    D'.U (clip L c.2.1) = D.U (clip L c.2.1)

/-- **The two runs up to clock `N`**: start at PX clock `1`, sorted (A0) history, boxes
`K j ⊇ Km j ⊇ K (j + 1)`, `ClockRI` at every clock `< N`. -/
structure RunRI (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  hk : Y0.st.k = 1
  hs : H.Pairwise (fun β β' => β.k ≤ β'.k)
  hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  clock : ∀ j < N, ClockRI par W D D' ω o Y0 F0 H K Km j

/-- **The induction over passes** (Lemma RL (iv) between the two completed runs with the rules `D`,
`D'`): for `j ≤ N`, `LocEq (K j) (wRunC D j).Y (wRunC D' j).Y`. -/
theorem locRI {K Km : ℕ → Finset (Fin L)} {N : ℕ} (h : RunRI par W D D' ω o Y0 F0 H K Km N) :
    ∀ j ≤ N, LocEq (K j) (wRunC par W D ω o Y0 F0 H j).Y (wRunC par W D' ω o Y0 F0 H j).Y := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [FC.wRunC_zero, FC.wRunC_zero]
    exact LocEq.refl _ _
  | succ j ih =>
    intro hj
    have hc := h.clock j (by omega)
    have hpass := QUGCeStep.passLoc2 (h.mK j) hc.pass hc.lg' (ih (by omega))
    have hR := QPLR.wRunC_cc par W D ω o Y0 F0 H h.hk h.hs (j + 1)
    have hR' := QPLR.wRunC_cc par W D' ω o Y0 F0 H h.hk h.hs (j + 1)
    set x := FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1) with hx
    have hst := QUGCeStep.stepLocR2 (D := D) (D' := D') (wRunC par W D ω o Y0 F0 H (j + 1)).F
      (wRunC par W D' ω o Y0 F0 H (j + 1)).F (h.Km1 j) hpass hc.inter hc.inter'
      (I1RLRun.trips_a0 h.hA j) hc.step hc.orc
    have eL : I1RLStepIso.Out W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (H.trips j) x
        (wRunC par W D ω o Y0 F0 H (j + 1)).F =
        FH.stripW (wRunC par W D ω o Y0 F0 H (j + 1)).Y := by
      show FH.stripW (FH.opData W.P D _ (H.trips j) x _).out =
        FH.stripW (FH.opData W.P D _ (I1OpRun.birthsAt H j)
          (FH.Reg.cc (wRunC par W D ω o Y0 F0 H (j + 1)).F)
          (wRunC par W D ω o Y0 F0 H (j + 1)).F).out
      rw [hR]
      rfl
    have eL' : I1RLStepIso.Out W.P D' (wPassC par W (wRunC par W D' ω o Y0 F0 H j)) (H.trips j) x
        (wRunC par W D' ω o Y0 F0 H (j + 1)).F =
        FH.stripW (wRunC par W D' ω o Y0 F0 H (j + 1)).Y := by
      show FH.stripW (FH.opData W.P D' _ (H.trips j) x _).out =
        FH.stripW (FH.opData W.P D' _ (I1OpRun.birthsAt H j)
          (FH.Reg.cc (wRunC par W D' ω o Y0 F0 H (j + 1)).F)
          (wRunC par W D' ω o Y0 F0 H (j + 1)).F).out
      rw [hR']
      rfl
    rw [eL, eL'] at hst
    exact QPLR.locEq_trans (QPLR.locEq_stripW _ _)
      (QPLR.locEq_trans hst (QPLR.locEq_stripW _ _).symm)

end Run

/-! ## 2. The local runs of a row -/

section Local
open QPT1Price QPRLT1 QUGCbStmt

variable (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- The canonical start of the local run of a row at the input `x`. -/
abbrev startL (x : coords e → ℝ) : GState L :=
  FC.fstartY (QPT1Def.WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)

/-- The local run with the rule `D` is the completed run from `startL` along `decH r.1`. -/
theorem runLD_eq (D : Diag L) (x : coords e → ℝ) (j : ℕ) :
    runLD F par' γ L e r D x j =
      wRunC par' (QPT1Def.WT F par' γ (ofBox e x)) D (ofBox e x) 0 (startL F par' γ L e r x) I1Geom.reg0
        (decH r.1) j := rfl

/-- **The final read**: if the two local runs (rules `F.D L` and `D'`) agree inside `K` at the row's
clock, and in both row states every atom meeting the changed sites lies in `K` (and every atom is
supported on its support), the row values agree. -/
theorem feD_eq_of_locEq (x : coords e → ℝ) (D' : Diag L) (K : Finset (Fin L))
    (h : LocEq K (runLD F par' γ L e r (F.D L) x (jOf F.par e)).Y
      (runLD F par' γ L e r D' x (jOf F.par e)).Y)
    (hw : QPRLV2Row.WinClos K (chg r) (runLD F par' γ L e r (F.D L) x (jOf F.par e)).Y)
    (hw' : QPRLV2Row.WinClos K (chg r) (runLD F par' γ L e r D' x (jOf F.par e)).Y) :
    FeD F par' γ L e r D' x = QUT1Ref.Fe F par' γ L e r x := by
  have h12 : ∀ i, i ∉ chg (L := L) r → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i := by
    intro i hi
    by_contra hne
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
  rw [← FeD_self]
  unfold FeD
  exact QPRLV2Row.eref_diff h hw hw' h12 h12 (fun _ _ => rfl) (fun _ _ => rfl)

/-- **The ring births miss the value boxes**: the guard of every ring birth of clock `j` misses `Km j`. -/
def RingFar (x : coords e → ℝ) (Km : ℕ → Finset (Fin L)) : Prop :=
  ∀ j q, Ring F γ L e r x j q → Disjoint (clip L q.2.2) (Km j)

/-- **The rule agreement on the births near `Km j`, from `TestedAgree`**: a birth of clock `j < jOf`
whose guard meets `Km j` is not a ring birth (`RingFar`), hence tested. -/
theorem orc_of_ringFar (x : coords e → ℝ) (D' : Diag L) {Km : ℕ → Finset (Fin L)}
    (hag : TestedAgree F γ L e r x (F.D L) D') (hf : RingFar F γ L e r x Km) {j : ℕ}
    (hj : j < jOf F.par e) :
    ∀ c ∈ (decH r.1).trips j, (clip L c.2.1).Nonempty → I1RLStepAux.NearK (Km j) c →
      D'.U (clip L c.2.1) = (F.D L).U (clip L c.2.1) := by
  intro c hc _ hn
  have hc' : c ∈ I1OpRun.birthsAt (decH r.1) j := hc
  rcases tested_or_ring F γ L e r x hc' hj with ht | hr
  · exact hag j c ht
  · exact absurd (hf j c hr) (Finset.not_disjoint_iff_nonempty_inter.2 hn)

end Local

/-! ## 3. `RingInertStmt` from the clock facts -/

section Stmt
open QPT1Price QPRLT1 QUGCbStmt

/-- **The per-row hypothesis of the induction.** For every witnessed row, every point `x` of `Dr''` and
every rule `D'` agreeing with `F.D L` on the tested births, there are boxes `K j ⊇ Km j ⊇ K (j + 1)` such
that: the two local runs (rules `F.D L` and `D'`) satisfy `ClockRI0` at every clock before the row's; the
ring births miss the value boxes (`RingFar`); in both row states every atom meeting the changed sites lies
in `K jOf` and is supported on its support (`WinClos`); the local history is (A0) (`C ⊆ B ⊆ S`). -/
def RingClockHyp (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' F par' γ L e n r).Nonempty →
    ∀ x ∈ QPRLK.Dr'' F par' γ L e n r, ∀ D' : Diag L, TestedAgree F γ L e r.1 x (F.D L) D' →
      ∃ K Km : ℕ → Finset (Fin L), (∀ j, Km j ⊆ K j) ∧ (∀ j, K (j + 1) ⊆ Km j) ∧
        (∀ j < jOf F.par e, ClockRI0 par' (QPT1Def.WT F par' γ (ofBox e x)) (F.D L) D' (ofBox e x) 0
          (startL F par' γ L e r.1 x) I1Geom.reg0 (decH r.1.1) K Km j) ∧
        RingFar F γ L e r.1 x Km ∧
        QPRLV2Row.WinClos (K (jOf F.par e)) (chg r.1)
          (runLD F par' γ L e r.1 (F.D L) x (jOf F.par e)).Y ∧
        QPRLV2Row.WinClos (K (jOf F.par e)) (chg r.1)
          (runLD F par' γ L e r.1 D' x (jOf F.par e)).Y ∧
        ∀ β ∈ decH r.1.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- **`RingInertStmt` from the clock facts** (the induction over passes, `locRI`, and the final read,
`feD_eq_of_locEq`; the rule agreement from `TestedAgree` and `RingFar`). -/
theorem ringInertStmt_of {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (h : RingClockHyp F par' γ) : RingInertStmt F par' γ := by
  intro L e n r hne x hx D' hag
  obtain ⟨K, Km, hmK, hKm1, hcl, hfar, hw, hw', hA⟩ := h L e n r hne x hx D' hag
  have hrun : RunRI par' (QPT1Def.WT F par' γ (ofBox e x)) (F.D L) D' (ofBox e x) 0
      (startL F par' γ L e r.1 x) I1Geom.reg0 (decH r.1.1) K Km (jOf F.par e) :=
    { hk := rfl
      hs := decH_sorted r.1.1
      hA := hA
      mK := hmK
      Km1 := hKm1
      clock := fun j hj =>
        { toClockRI0 := hcl j hj
          orc := orc_of_ringFar F γ L e r.1 x D' hag hfar hj } }
  have hloc := locRI _ _ _ _ _ _ _ _ _ hrun (jOf F.par e) le_rfl
  exact feD_eq_of_locEq F par' γ L e r.1 x D' (K (jOf F.par e)) hloc hw hw'

end Stmt

end QUGCeRun
