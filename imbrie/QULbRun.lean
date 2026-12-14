import imbrie.QULbSep
import imbrie.QPLRTwo
import imbrie.QLRun
import imbrie.I1WRun
import imbrie.I1RLRun

/-! # QULbRun · the clock induction of LOCRUN with the repaired `StepSt2R` (worker QULb)

Round of 2026-12-07 19:00, item 3, row `QULb`; log `QU_LB_log.md`.

Twins of `QPLR.stepLoc`, `QPLR.CClock`, `QPLR.CRun`, `QPLR.CRunC`, `QPLR.locC`, `QPLR.midC` and
`QPLR.TwoRuns` (`loc`, `midLoc`, `birthLoc`), with the step field `StepSt2` replaced by
`QULb.StepSt2R` (`GuardSepR` at the value box `Km j` on both states). Everything parametric is reused
(`QPLR.PassC`, `QPLR.passLoc`, `QPLR.wRunC_cc`, the strip lemmas, `QPLR.birthLoc_chain`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.FC

namespace QULb

open QLRun I1WRun I1RLRun

variable {L : ℕ}

/-- **One strong step, same births, same cells, one oracle**, from `StepSt2R` (`QPLR.stepLoc`). -/
theorem stepLocR {P : Params} {D : RS.Diag L} {Z Z' : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {x : FH.CC} (R R' : PP.Reg) {K Kv : Finset (Fin L)} (hK : K ⊆ Kv) (h : LocEq Kv Z Z')
    (i1 : InterOK Z) (i2 : InterOK Z') (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hst : StepSt2R P P Z Z' bs bs x x K Kv) :
    LocEq K (I1RLStepIso.Out P D Z bs x R) (I1RLStepIso.Out P D Z' bs x R') := by
  obtain ⟨e, hv⟩ := h
  have hy : I1RLStep.Hyp P P Z Z' bs bs x x K :=
    { ha := rfl, p2 := i1.1, p2' := i2.1, bb := i1.2, bb' := i2.2, near := rfl, a0 := ha0,
      a0' := ha0, cells := fun _ _ _ => Iff.rfl }
  obtain ⟨W, hW⟩ := hst.box
  have hc := stepConj_ofR (D := D) R R' hy rfl e hv hst.gs hst.gs' hW
  exact ⟨I1RLStepIso.stepIso (D := D) (D' := D) R R' hy (e.mono hK),
    QLStep.stepVal_of _ _ hy _ (QPRLV2.valAgree_mono hv hK) hst.osup hst.psup hc⟩

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **`QPLR.CClock` with the step as `StepSt2R`** (`GuardSepR` at `Km j` on the completed and on the
formal intermediate state). -/
structure CClockR (K Km : ℕ → Finset (Fin L)) (j : ℕ) : Prop where
  pass : QPLR.PassC par W (K j) (Km j) (wRunC par W D ω o Y0 F0 H j) (QPLR.fZ W D Y0 F0 H j)
  interC : InterOK (wPassC par W (wRunC par W D ω o Y0 F0 H j))
  interF : InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j))
  step : StepSt2R W.P W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (H.trips j) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (K (j + 1)) (Km j)

/-- **`QPLR.CRun` with `CClockR`.** -/
structure CRunR (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  hk : Y0.st.k = 1
  hs : H.Pairwise (fun β β' => β.k ≤ β'.k)
  hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  clock : ∀ j < N, CClockR par W D ω o Y0 F0 H K Km j

/-- **`QPLR.CRunC` with `CClockR`.** -/
structure CRunCR (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  clock : ∀ j < N, CClockR par W D ω o Y0 F0 H K Km j

variable {par W D ω o Y0 F0 H}

theorem CRunR.ofC {K Km : ℕ → Finset (Fin L)} {N : ℕ} (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S)
    (h : CRunCR par W D ω o Y0 F0 H K Km N) : CRunR par W D ω o Y0 F0 H K Km N :=
  ⟨hk, hs, hA, h.mK, h.Km1, h.clock⟩

variable (par W D ω o Y0 F0 H)

/-- **Lemma RL (iv), completed run vs its formal run, with `CRunR`** (`QPLR.locC`). -/
theorem locCR {K Km : ℕ → Finset (Fin L)} {N : ℕ} (h : CRunR par W D ω o Y0 F0 H K Km N) :
    ∀ j ≤ N, LocEq (K j) (wRunC par W D ω o Y0 F0 H j).Y (QPLR.fZ W D Y0 F0 H j) := by
  intro j
  induction j with
  | zero => intro _; exact (QPLR.locEq_strip (K 0) Y0).symm
  | succ j ih =>
    intro hj
    have hc := h.clock j (Nat.lt_of_succ_le hj)
    have hpass := QPLR.passLoc (h.mK j) hc.pass (ih (Nat.le_of_succ_le hj))
    have hR := QPLR.wRunC_cc par W D ω o Y0 F0 H h.hk h.hs (j + 1)
    set x := FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)
    have hst := stepLocR (D := D) (wRunC par W D ω o Y0 F0 H (j + 1)).F x.toReg (h.Km1 j)
      hpass hc.interC hc.interF (trips_a0 h.hA j) hc.step
    have eL : I1RLStepIso.Out W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (H.trips j) x
        (wRunC par W D ω o Y0 F0 H (j + 1)).F =
        FH.stripW (wRunC par W D ω o Y0 F0 H (j + 1)).Y := by
      show FH.stripW (FH.opData W.P D _ (H.trips j) x _).out =
        FH.stripW (FH.opData W.P D _ (I1OpRun.birthsAt H j)
          (FH.Reg.cc (wRunC par W D ω o Y0 F0 H (j + 1)).F)
          (wRunC par W D ω o Y0 F0 H (j + 1)).F).out
      rw [hR]
      rfl
    exact QPLR.locEq_trans (QPLR.locEq_stripW (K (j + 1)) (wRunC par W D ω o Y0 F0 H (j + 1)).Y)
      (eL ▸ hst)

/-- **After the pass of clock `j < N`**, with `CRunR` (`QPLR.midC`). -/
theorem midCR {K Km : ℕ → Finset (Fin L)} {N : ℕ} (h : CRunR par W D ω o Y0 F0 H K Km N) (j : ℕ)
    (hj : j < N) :
    LocEq (Km j) (wPassC par W (wRunC par W D ω o Y0 F0 H j))
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) :=
  QPLR.passLoc (h.mK j) (h.clock j hj).pass (locCR par W D ω o Y0 F0 H h j hj.le)

end Run

/-- **The assigned items of a birth of clock `k` whose guard lies in `Km k` lie in `Km k`**, at the
state after the completed pass (from `GuardSepR.asg` of `CClockR.step`). -/
theorem asgIn_of_clockR {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {k : ℕ}
    (hc : CClockR par W D ω o Y0 F0 H K Km k) {c : PP.Iv × PP.Iv × PP.Iv} (hm : c ∈ H.trips k)
    (hB : (clip L c.2.1).Nonempty) (hS : clip L c.2.2 ⊆ Km k) :
    QPGLoc.AsgIn W.P (Km k) (wPassC par W (wRunC par W D ω o Y0 F0 H k)) c.1 c.2.1 :=
  QPRLV2.AsgIn.mono (hc.step.gs.asg c hm hB hS) hS

section Two
variable (par : I1FRun.Params) (W W' : WPar) (D : Diag L) (ω ω' : Disorder) (o : ℤ)
  (Y0 Y0' : GState L) (H H' : I1Hist.Hist)

/-- **`QPLR.TwoRuns` with both runs as `CRunR`.** -/
structure TwoRunsR (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  c : CRunR par W D ω o Y0 I1Geom.reg0 H K Km N
  c' : CRunR par W' D ω' o Y0' I1Geom.reg0 H' K Km N
  iv : ∀ k ≤ N, LocEq (K k) (QPLR.fZ W D Y0 I1Geom.reg0 H k) (QPLR.fZ W' D Y0' I1Geom.reg0 H' k)
  mid : ∀ k < N, LocEq (Km k) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
    (I1JPass.gpassF W'.P (QPLR.fZ W' D Y0' I1Geom.reg0 H' k))

variable {par W W' D ω ω' o Y0 Y0' H H'}

/-- **Clause (iv) between the two completed runs** (`QPLR.TwoRuns.loc`). -/
theorem TwoRunsR.loc {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : TwoRunsR par W W' D ω ω' o Y0 Y0' H H' K Km N) (k : ℕ) (hk : k ≤ N) :
    LocEq (K k) (wRunC par W D ω o Y0 I1Geom.reg0 H k).Y
      (wRunC par W' D ω' o Y0' I1Geom.reg0 H' k).Y :=
  QPLR.locEq_trans (locCR par W D ω o Y0 _ H h.c k hk)
    (QPLR.locEq_trans (h.iv k hk) (locCR par W' D ω' o Y0' _ H' h.c' k hk).symm)

/-- **After the completed pass of clock `k < N`** (`QPLR.TwoRuns.midLoc`). -/
theorem TwoRunsR.midLoc {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : TwoRunsR par W W' D ω ω' o Y0 Y0' H H' K Km N) (k : ℕ) (hk : k < N) :
    LocEq (Km k) (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k))
      (wPassC par W' (wRunC par W' D ω' o Y0' I1Geom.reg0 H' k)) :=
  QPLR.locEq_trans (midCR par W D ω o Y0 _ H h.c k hk)
    (QPLR.locEq_trans (h.mid k hk) (midCR par W' D ω' o Y0' _ H' h.c' k hk).symm)

/-- **GLOC's `BirthLoc`** at a birth of clock `k < N` in both histories, with `B` meeting the volume
and the guard inside `Km k` (`QPLR.TwoRuns.birthLoc`; the assignment from `GuardSepR.asg`, which is
asked exactly at such births). -/
theorem TwoRunsR.birthLoc {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : TwoRunsR par W W' D ω ω' o Y0 Y0' H H' K Km N) (k : ℕ) (hk : k < N)
    {c : PP.Iv × PP.Iv × PP.Iv} (hm : c ∈ H.trips k) (hm' : c ∈ H'.trips k)
    (hB : (clip L c.2.1).Nonempty) (hS : clip L c.2.2 ⊆ Km k) :
    QPGLoc.BirthLoc W.P W'.P (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k))
      (wPassC par W' (wRunC par W' D ω' o Y0' I1Geom.reg0 H' k)) c.1 c.2.1 :=
  QPLR.birthLoc_chain (midCR par W D ω o Y0 _ H h.c k hk) (h.mid k hk)
    (midCR par W' D ω' o Y0' _ H' h.c' k hk)
    (asgIn_of_clockR (h.c.clock k hk) hm hB hS) (asgIn_of_clockR (h.c'.clock k hk) hm' hB hS)

end Two

end QULb
