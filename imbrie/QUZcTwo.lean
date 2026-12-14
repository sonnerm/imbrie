import imbrie.QUZcClock
import imbrie.QLRun
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1RLRun
import imbrie.I1RLStepIso

/-! # QUZcTwo · the clock induction of LOCRUN in zone form (twins of `QULbRun`'s `CClockR`, `CRunR`, `CRunCR`,
`locCR`, `midCR`, `TwoRunsR`)

Block `QUZc`, round D2. Log: `imbrie/QU_ZC_log.md`.

Same statements as `QULbRun` with `QPLR.PassC` -> `PassCZ`, `StepSt2R` -> `StepSt2Z`, and the zones of the
four states of each clock as extra index families (`Zy`, `Zf`: completed / formal state before the pass;
`Zq`, `Zq'`: completed / formal intermediate state). The proofs are `QULbRun`'s with `QPLR.passLoc` ->
`passLocZ`, `stepLocR` -> `stepLocZ`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP

namespace QUZ.C

open QLRun
open PX.FC I1OpRun I1WRun

variable {L : ℕ}

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

open I1RLRun in
/-- **`QULb.CClockR` in zone form.** -/
structure CClockZ (K Km : ℕ → Finset (Fin L)) (j : ℕ) (Zy Zf Zq Zq' : Finset (Fin L)) : Prop where
  pass : PassCZ par W (K j) (Km j) Zy Zf (wRunC par W D ω o Y0 F0 H j) (QPLR.fZ W D Y0 F0 H j)
  interC : InterOK (wPassC par W (wRunC par W D ω o Y0 F0 H j))
  interF : InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j))
  step : StepSt2Z W.P W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (H.trips j) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (K (j + 1)) (Km j) Zq Zq'

/-- **`QULb.CRunR` in zone form.** -/
structure CRunZ (K Km : ℕ → Finset (Fin L)) (Zy Zf Zq Zq' : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  hk : Y0.st.k = 1
  hs : H.Pairwise (fun β β' => β.k ≤ β'.k)
  hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  clock : ∀ j < N, CClockZ par W D ω o Y0 F0 H K Km j (Zy j) (Zf j) (Zq j) (Zq' j)

/-- **`QULb.CRunCR` in zone form.** -/
structure CRunCZ (K Km : ℕ → Finset (Fin L)) (Zy Zf Zq Zq' : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ j, Km j ⊆ K j
  Km1 : ∀ j, K (j + 1) ⊆ Km j
  clock : ∀ j < N, CClockZ par W D ω o Y0 F0 H K Km j (Zy j) (Zf j) (Zq j) (Zq' j)

variable {par W D ω o Y0 F0 H}

theorem CRunZ.ofC {K Km : ℕ → Finset (Fin L)} {N : ℕ} {Zy Zf Zq Zq' : ℕ → Finset (Fin L)}
    (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S)
    (h : CRunCZ par W D ω o Y0 F0 H K Km Zy Zf Zq Zq' N) :
    CRunZ par W D ω o Y0 F0 H K Km Zy Zf Zq Zq' N :=
  ⟨hk, hs, hA, h.mK, h.Km1, h.clock⟩

variable (par W D ω o Y0 F0 H)

open I1RLStepIso I1RLRun in
/-- **`QULb.locCR` in zone form**: Lemma RL (iv), completed run vs its formal run. -/
theorem locCZ {K Km : ℕ → Finset (Fin L)} {N : ℕ} {Zy Zf Zq Zq' : ℕ → Finset (Fin L)}
    (h : CRunZ par W D ω o Y0 F0 H K Km Zy Zf Zq Zq' N) :
    ∀ j ≤ N, LocEq (K j) (wRunC par W D ω o Y0 F0 H j).Y (QPLR.fZ W D Y0 F0 H j) := by
  intro j
  induction j with
  | zero => intro _; exact (QPLR.locEq_strip (K 0) Y0).symm
  | succ j ih =>
    intro hj
    have hc := h.clock j (by omega)
    have hpass := passLocZ (h.mK j) hc.pass (ih (by omega))
    have hR := QPLR.wRunC_cc par W D ω o Y0 F0 H h.hk h.hs (j + 1)
    set x := FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1) with hx
    have hst := stepLocZ (D := D) (wRunC par W D ω o Y0 F0 H (j + 1)).F x.toReg (h.Km1 j)
      hpass hc.interC hc.interF (trips_a0 h.hA j) hc.step
    have eL : Out W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (H.trips j) x
        (wRunC par W D ω o Y0 F0 H (j + 1)).F =
        FH.stripW (wRunC par W D ω o Y0 F0 H (j + 1)).Y := by
      show FH.stripW (FH.opData W.P D _ (H.trips j) x _).out =
        FH.stripW (FH.opData W.P D _ (birthsAt H j)
          (FH.Reg.cc (wRunC par W D ω o Y0 F0 H (j + 1)).F)
          (wRunC par W D ω o Y0 F0 H (j + 1)).F).out
      rw [hR]
      rfl
    have hst' := (QLRun.LocEq.symm (eL ▸ hst))
    refine QLRun.LocEq.symm (QPLR.locEq_trans hst' ?_)
    exact (QPLR.locEq_stripW _ _).symm

/-- **`QULb.midCR` in zone form**: after the pass of clock `j < N`. -/
theorem midCZ {K Km : ℕ → Finset (Fin L)} {N : ℕ} {Zy Zf Zq Zq' : ℕ → Finset (Fin L)}
    (h : CRunZ par W D ω o Y0 F0 H K Km Zy Zf Zq Zq' N) (j : ℕ) (hj : j < N) :
    LocEq (Km j) (wPassC par W (wRunC par W D ω o Y0 F0 H j))
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) :=
  passLocZ (h.mK j) (h.clock j hj).pass (locCZ par W D ω o Y0 F0 H h j hj.le)

end Run

/-- **`QULb.asgIn_of_clockR` in zone form**: the assigned items of a birth of clock `k` whose guard lies in
`Km k` lie in `Km k`, at the state after the completed pass. -/
theorem asgIn_of_clockZ {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {k : ℕ}
    {Zy Zf Zq Zq' : Finset (Fin L)}
    (hc : CClockZ par W D ω o Y0 F0 H K Km k Zy Zf Zq Zq') {c : PP.Iv × PP.Iv × PP.Iv}
    (hm : c ∈ H.trips k) (hB : (clip L c.2.1).Nonempty) (hS : clip L c.2.2 ⊆ Km k) :
    QPGLoc.AsgIn W.P (Km k) (wPassC par W (wRunC par W D ω o Y0 F0 H k)) c.1 c.2.1 :=
  QPRLV2.AsgIn.mono (hc.step.gs.asg c hm hB hS) hS

section Two
variable (par : I1FRun.Params) (W W' : WPar) (D : Diag L) (ω ω' : Disorder) (o : ℤ)
  (Y0 Y0' : GState L) (H H' : I1Hist.Hist)

/-- **`QULb.TwoRunsR` in zone form** (both runs as `CRunZ`). -/
structure TwoRunsZ (K Km : ℕ → Finset (Fin L)) (Zy Zf Zq Zq' Zy' Zf' Zq2 Zq2' : ℕ → Finset (Fin L))
    (N : ℕ) : Prop where
  c : CRunZ par W D ω o Y0 I1Geom.reg0 H K Km Zy Zf Zq Zq' N
  c' : CRunZ par W' D ω' o Y0' I1Geom.reg0 H' K Km Zy' Zf' Zq2 Zq2' N
  iv : ∀ k ≤ N, LocEq (K k) (QPLR.fZ W D Y0 I1Geom.reg0 H k) (QPLR.fZ W' D Y0' I1Geom.reg0 H' k)
  mid : ∀ k < N, LocEq (Km k) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
    (I1JPass.gpassF W'.P (QPLR.fZ W' D Y0' I1Geom.reg0 H' k))

variable {par W W' D ω ω' o Y0 Y0' H H'}

/-- **Clause (iv) between the two completed runs** (`QULb.TwoRunsR.loc`). -/
theorem TwoRunsZ.loc {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    {Zy Zf Zq Zq' Zy' Zf' Zq2 Zq2' : ℕ → Finset (Fin L)}
    (h : TwoRunsZ par W W' D ω ω' o Y0 Y0' H H' K Km Zy Zf Zq Zq' Zy' Zf' Zq2 Zq2' N) (k : ℕ) (hk : k ≤ N) :
    LocEq (K k) (wRunC par W D ω o Y0 I1Geom.reg0 H k).Y
      (wRunC par W' D ω' o Y0' I1Geom.reg0 H' k).Y :=
  QPLR.locEq_trans (locCZ par W D ω o Y0 _ H h.c k hk)
    (QPLR.locEq_trans (h.iv k hk) (locCZ par W' D ω' o Y0' _ H' h.c' k hk).symm)

/-- **After the completed pass of clock `k < N`** (`QULb.TwoRunsR.midLoc`). -/
theorem TwoRunsZ.midLoc {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    {Zy Zf Zq Zq' Zy' Zf' Zq2 Zq2' : ℕ → Finset (Fin L)}
    (h : TwoRunsZ par W W' D ω ω' o Y0 Y0' H H' K Km Zy Zf Zq Zq' Zy' Zf' Zq2 Zq2' N) (k : ℕ) (hk : k < N) :
    LocEq (Km k) (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k))
      (wPassC par W' (wRunC par W' D ω' o Y0' I1Geom.reg0 H' k)) :=
  QPLR.locEq_trans (midCZ par W D ω o Y0 _ H h.c k hk)
    (QPLR.locEq_trans (h.mid k hk) (midCZ par W' D ω' o Y0' _ H' h.c' k hk).symm)

/-- **GLOC's `BirthLoc`** at a birth of clock `k < N` in both histories, `B` meeting the volume and the
guard inside `Km k` (`QULb.TwoRunsR.birthLoc`). -/
theorem TwoRunsZ.birthLoc {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    {Zy Zf Zq Zq' Zy' Zf' Zq2 Zq2' : ℕ → Finset (Fin L)}
    (h : TwoRunsZ par W W' D ω ω' o Y0 Y0' H H' K Km Zy Zf Zq Zq' Zy' Zf' Zq2 Zq2' N) (k : ℕ) (hk : k < N)
    {c : PP.Iv × PP.Iv × PP.Iv} (hm : c ∈ H.trips k) (hm' : c ∈ H'.trips k)
    (hB : (clip L c.2.1).Nonempty) (hS : clip L c.2.2 ⊆ Km k) :
    QPGLoc.BirthLoc W.P W'.P (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k))
      (wPassC par W' (wRunC par W' D ω' o Y0' I1Geom.reg0 H' k)) c.1 c.2.1 :=
  QPLR.birthLoc_chain (midCZ par W D ω o Y0 _ H h.c k hk) (h.mid k hk)
    (midCZ par W' D ω' o Y0' _ H' h.c' k hk)
    (asgIn_of_clockZ (h.c.clock k hk) hm hB hS) (asgIn_of_clockZ (h.c'.clock k hk) hm' hB hS)

end Two

/-- **`QULb.CRunCGR.toCRunCR` in zone form**: `CRunCZ` from `CRunCGZ`, given the history facts of the run's
history `l` and the margin (the `StepSt2Z` of each clock from `stepSt2Z_of`). -/
theorem CRunCGZ.toCRunCZ {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {l : FH.Hist} {K Km : ℕ → Finset (Fin L)} {N : ℕ} {Zy Zf Zq Zq' : ℕ → Finset (Fin L)}
    (h : CRunCGZ par W D ω o Y0 l K Km Zy Zf Zq Zq' N) (hl : QUGSep.SepList l)
    (hs : l.Pairwise (fun β β' => β.k ≤ β'.k)) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hd : ∀ k < N,
      (FH.fRegFrom (FH.FPar.ofReg W.par).a FH.CC.empty l (k + 1)).cells.Pairwise
        (fun c c' => ¬ c.Meets c'))
    (hlen : ∀ β ∈ l, β.k < N → β.S.len ≤ QUGSep.gk W.par β.k)
    (hm : ∀ k < N, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk W.par k)) :
    CRunCZ par W D ω o Y0 I1Geom.reg0 l K Km Zy Zf Zq Zq' N := by
  refine ⟨h.mK, h.Km1, fun k hk => ⟨(h.clock k hk).pass, (h.clock k hk).interC,
    (h.clock k hk).interF, ?_⟩⟩
  exact stepSt2Z_of (g := QUGSep.gk W.par k) hl hBS (hd k hk)
    (fun β hβ hβk => QUGSep.guard_mem_cells _ hs hl hβ (by omega))
    (fun β hβ hβk => hβk ▸ hlen β hβ (by omega)) (hm k hk) (h.clock k hk).rest

end QUZ.C
