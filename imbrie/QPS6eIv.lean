import imbrie.QPGhERun
import imbrie.QLRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QPFRowRing
import imbrie.I1RLStepIso
import imbrie.I1RLRun

/-! # QPS6eIv · ghost route (e)(B): where the filter enters Dan's two-run induction (generic part)

Truth check of the "structural mismatch" of `QP_S6EBR_log.md` (open item 2). Log: `QP_S6EIV_log.md`.

**What `QULt.ivmid2` reads of the class side.** Its second run `QULt.Z2` is the class's FORMAL run
(`QPLR.fZ`, i.e. `opRunF`); `midStep2`/`ivStep2` read, of the class clock `QULt.C2` (= `QULb.CClockGR` at the
class sample), only the fields about that formal run: `pass.nearF`, `pass.val.asup'`, `pass.val.clos'`,
`interF`, `rest.st'`. Nothing of the class's COMPLETED run (`frun` = `wRunC`) is read by `ivmid2`: the
completed-run fields of `C2` (`pass.lg`, `pass.nearC`, the unprimed `val` fields, `interC`, `rest.osup/psup/st`)
are cargo for the class's own completed-vs-formal induction (`QULb.locCR`), run afterwards.

So the filter of option (e), which acts on the completed pass (`QPGhE.zF`), does not meet `ivmid2` at all: the
formal comparison `ZF ↔ Z2` is unchanged, and neither a filtered formal run (i) nor a separate class-side Lemma
G (ii) is needed for it. The filter enters only the class's own induction: the filtered completed run `runF`
against the UNFILTERED class formal run `fZ`. One clock of it (`locF_succ`) is `QULb.locCR`'s step with one
extra input, the agreement of the filtered pass state with the unfiltered one on `Km k` (`hfix`); in the Type II
induction (`QPS6eIvT2`) `hfix` is derived from `mid` (Dan's `ivmid2` conclusion) and the real side's
isolation (`QPS6eBr.locEq_zeroBad_real`).

Contents (generic: any `par`, `W`, `D`, sample, start, register, history, filter `fl`):
* `runF` (the filtered completed run at the run's own provider and tables = `QPFRowRing.wRunF` at `ownProv`),
  `zS` (the state its births act on), `runF_succ` (one clock is `opStep` at the filtered state, as `wStepC` is at
  the unfiltered one), `runF_clock`, `runF_F`, `runF_cc` (register and clock do not see a clock-preserving
  filter);
* `CClockGF` (the clock of the filtered run against the formal run: `QULb.CClockGR` with the completed side at
  `runF`, the intermediate state the filtered `zS`), `CClockGF.toStepSt2R` (`QULb.CRunCGR.toCRunCR`'s history
  conversion);
* **`locF_succ`** (one clock), **`locF`** (all clocks, given `hfix` at each);
* the filter fields: `interOK_zeroSel_iff`, `stepRestR_zeroSel` (a skeleton zero-filter keeps `InterOK` and the
  first-state fields of `StepRestR`), so `CClockGF`'s `interC`/`rest` follow from the same fields at the
  unfiltered pass state of `runF` (`CClockGF.of_pre`);
* `cClockGF_id_iff`: at the identity filter `CClockGF` IS `QULb.CClockGR` (`runF` = `wRunC`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP
open QLRun PX.FC I1OpStep I1OpRun I1WRun QUO2aRun QPFRowRing

namespace QPS6eIv

variable {L : ℕ}

/-! ## 1. The filtered completed run at the run's own provider -/

section Gen
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist) (fl : ℕ → GState L → GState L)

/-- **The filtered completed run** (own provider, the run's tables): `QPFRowRing.wRunF` at `ownProv`. -/
abbrev runF (j : ℕ) : WSt L :=
  wRunF par W (ownProv W.P D) (fun _ _ => false) ω o fl Y0 F0 H j

/-- The state on which the births of clock `j` act in the filtered run. -/
abbrev zS (j : ℕ) : GState L := fl j (wPassC par W (runF par W D ω o Y0 F0 H fl j))

/-- **One clock of the filtered run is `opStep` at the filtered state** (`wStepC` with `wPassC x` replaced by
`fl j (wPassC x)`; `QUO2aRun.opStepT_own`). -/
theorem runF_succ (j : ℕ) : runF par W D ω o Y0 F0 H fl (j + 1) =
    ⟨(opStep W.P D (cfg W.par (runF par W D ω o Y0 F0 H fl j).Y.st.k) (zS par W D ω o Y0 F0 H fl j)
        (runF par W D ω o Y0 F0 H fl j).F (birthsAt H j)).1,
      (opStep W.P D (cfg W.par (runF par W D ω o Y0 F0 H fl j).Y.st.k) (zS par W D ω o Y0 F0 H fl j)
        (runF par W D ω o Y0 F0 H fl j).F (birthsAt H j)).2,
      setGates W ω o (zS par W D ω o Y0 F0 H fl j) (runF par W D ω o Y0 F0 H fl j).gt (birthsAt H j)⟩ := by
  show wStepF par W _ _ ω o fl j (birthsAt H j) _ = _
  unfold wStepF ownProv
  rw [opStepT_own]
  rfl

variable {fl}

/-- The clock of the filtered run (the filter keeps the clock). -/
theorem runF_clock (hkf : ∀ j (Z : GState L), (fl j Z).st.k = Z.st.k) (j : ℕ) :
    (runF par W D ω o Y0 F0 H fl j).Y.st.k = Y0.st.k + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [runF_succ]
    show (zS par W D ω o Y0 F0 H fl j).st.k + 1 = _
    rw [hkf]
    show (runF par W D ω o Y0 F0 H fl j).Y.st.k + 1 = _
    rw [ih]
    omega

/-- **The register of the filtered run is the register of the unfiltered one.** -/
theorem runF_F (hkf : ∀ j (Z : GState L), (fl j Z).st.k = Z.st.k) (j : ℕ) :
    (runF par W D ω o Y0 F0 H fl j).F = (wRunC par W D ω o Y0 F0 H j).F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [runF_succ]
    show cc (commitBs (cfg W.par (runF par W D ω o Y0 F0 H fl j).Y.st.k)
        (runF par W D ω o Y0 F0 H fl j).F (birthsAt H j)) =
      cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
        (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j))
    rw [ih, runF_clock par W D ω o Y0 F0 H hkf, QPLR.wRunC_clock]

/-- The register of the filtered run in `FH`'s form. -/
theorem runF_cc (hkf : ∀ j (Z : GState L), (fl j Z).st.k = Z.st.k) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (j : ℕ) :
    FH.Reg.cc (runF par W D ω o Y0 F0 H fl j).F =
      FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H j := by
  rw [runF_F par W D ω o Y0 F0 H hkf]
  exact QPLR.wRunC_cc par W D ω o Y0 F0 H hk hs j

/-! ## 2. One clock of the filtered completed run against the unfiltered formal run -/

open I1RLStepIso I1RLRun in
/-- **One clock of the class's own induction with the filter** (`QULb.locCR`'s step): `iv` at `j` between
the filtered completed run and the (unfiltered) formal run, the pass (`PassC` at the filtered run's state), the
filter invisible on `Km j` (`hfix`), `InterOK` on the two intermediate states and `StepSt2R` on them give
`iv` at `j + 1`. -/
theorem locF_succ (hkf : ∀ j (Z : GState L), (fl j Z).st.k = Z.st.k) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S)
    {K Km : ℕ → Finset (Fin L)} {j : ℕ} (hmK : Km j ⊆ K j) (hKm : K (j + 1) ⊆ Km j)
    (pass : QPLR.PassC par W (K j) (Km j) (runF par W D ω o Y0 F0 H fl j) (QPLR.fZ W D Y0 F0 H j))
    (interC : InterOK (zS par W D ω o Y0 F0 H fl j))
    (interF : InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)))
    (step : QULb.StepSt2R W.P W.P (zS par W D ω o Y0 F0 H fl j) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j))
      (H.trips j) (H.trips j) (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
      (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (K (j + 1)) (Km j))
    (hfix : LocEq (Km j) (zS par W D ω o Y0 F0 H fl j) (wPassC par W (runF par W D ω o Y0 F0 H fl j)))
    (ih : LocEq (K j) (runF par W D ω o Y0 F0 H fl j).Y (QPLR.fZ W D Y0 F0 H j)) :
    LocEq (K (j + 1)) (runF par W D ω o Y0 F0 H fl (j + 1)).Y (QPLR.fZ W D Y0 F0 H (j + 1)) := by
  have hpass := QPLR.passLoc hmK pass ih
  have hz := QPLR.locEq_trans hfix hpass
  have hR := runF_cc par W D ω o Y0 F0 H hkf hk hs (j + 1)
  set x := FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1) with hx
  have hst := QULb.stepLocR (D := D) (runF par W D ω o Y0 F0 H fl (j + 1)).F x.toReg hKm
    hz interC interF (trips_a0 hA j) step
  have eL : Out W.P D (zS par W D ω o Y0 F0 H fl j) (H.trips j) x
      (runF par W D ω o Y0 F0 H fl (j + 1)).F =
      FH.stripW (runF par W D ω o Y0 F0 H fl (j + 1)).Y := by
    rw [← hR, runF_succ]
    rfl
  have hst' := (QLRun.LocEq.symm (eL ▸ hst))
  refine QLRun.LocEq.symm (QPLR.locEq_trans hst' ?_)
  exact (QPLR.locEq_stripW _ _).symm

open I1RLRun in
/-- **The class's own induction with the filter, all clocks `≤ N`**, from the clocks below `N` and the filter
invisible on `Km j` at each of them. -/
theorem locF (hkf : ∀ j (Z : GState L), (fl j Z).st.k = Z.st.k) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hA : ∀ r ∈ H, r.C.Sub r.B ∧ r.B.Sub r.S)
    {K Km : ℕ → Finset (Fin L)} (hmK : ∀ j, Km j ⊆ K j) (hKm : ∀ j, K (j + 1) ⊆ Km j) {N : ℕ}
    (pass : ∀ j < N, QPLR.PassC par W (K j) (Km j) (runF par W D ω o Y0 F0 H fl j) (QPLR.fZ W D Y0 F0 H j))
    (interC : ∀ j < N, InterOK (zS par W D ω o Y0 F0 H fl j))
    (interF : ∀ j < N, InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)))
    (step : ∀ j < N, QULb.StepSt2R W.P W.P (zS par W D ω o Y0 F0 H fl j)
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j))
      (H.trips j) (H.trips j) (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
      (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (K (j + 1)) (Km j))
    (hfix : ∀ j < N, LocEq (Km j) (zS par W D ω o Y0 F0 H fl j) (wPassC par W (runF par W D ω o Y0 F0 H fl j))) :
    ∀ j ≤ N, LocEq (K j) (runF par W D ω o Y0 F0 H fl j).Y (QPLR.fZ W D Y0 F0 H j) := by
  intro j
  induction j with
  | zero => intro _; exact (QPLR.locEq_strip (K 0) Y0).symm
  | succ j ih =>
    intro hj
    exact locF_succ par W D ω o Y0 F0 H hkf hk hs hA (hmK j) (hKm j) (pass j (by omega))
      (interC j (by omega)) (interF j (by omega)) (step j (by omega)) (hfix j (by omega)) (ih (by omega))

end Gen

/-! ## 3. The clock of the filtered class run (the `CClockGR` twin) -/

section Clock
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (H : I1Hist.Hist) (fl : ℕ → GState L → GState L)

/-- **`QULb.CClockGR` for the filtered run**: the pass at the filtered run's state (`lg` = local Lemma G at
`runF k`), `InterOK` and the first-state fields of `StepRestR` at the FILTERED intermediate state `zS k`; the
formal-side fields (`pass.nearF`, `pass.val.asup'`, `pass.val.clos'`, `interF`, `rest.st'`) are word for word
those of `CClockGR` (the formal run is the unfiltered `fZ`). -/
structure CClockGF (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pass : QPLR.PassC par W (K k) (Km k) (runF par W D ω o Y0 I1Geom.reg0 H fl k)
    (QPLR.fZ W D Y0 I1Geom.reg0 H k)
  interC : I1RLRun.InterOK (zS par W D ω o Y0 I1Geom.reg0 H fl k)
  interF : I1RLRun.InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
  rest : QULb.StepRestR W.P (zS par W D ω o Y0 I1Geom.reg0 H fl k)
    (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) (H.trips k) (Km k)

/-- **At the identity filter, `CClockGF` is `QULb.CClockGR`** (the filtered run is `wRunC`,
`QPFRowRing.wRunF_id`, `QUO2aRun.wRunR_own`). -/
theorem cClockGF_id_iff (K Km : ℕ → Finset (Fin L)) (k : ℕ) :
    CClockGF par W D ω o Y0 H (fun _ => id) K Km k ↔ QULb.CClockGR par W D ω o Y0 H K Km k := by
  have e : runF par W D ω o Y0 I1Geom.reg0 H (fun _ => id) k = wRunC par W D ω o Y0 I1Geom.reg0 H k := by
    show wRunF par W _ _ ω o (fun _ => id) Y0 I1Geom.reg0 H k = _
    rw [wRunF_id, wRunR_own]
  constructor
  · intro h
    have hp := h.pass
    have hi := h.interC
    have hr := h.rest
    simp only [zS, id] at hi hr
    rw [e] at hp hi hr
    exact ⟨hp, hi, h.interF, hr⟩
  · intro h
    have hp := h.pass
    have hi := h.interC
    have hr := h.rest
    rw [← e] at hp hi hr
    exact ⟨hp, hi, h.interF, hr⟩

variable {fl}

/-- **Where the filter fixes the pass states of the unfiltered run, the filtered run is the unfiltered one**
(`QPFRowRing.wRunF_eq_of_fix`, `QUO2aRun.wRunR_own`). -/
theorem runF_eq_of_fix (F0 : PP.Reg)
    (hfix : ∀ j, fl j (wPassC par W (wRunC par W D ω o Y0 F0 H j)) = wPassC par W (wRunC par W D ω o Y0 F0 H j))
    (k : ℕ) : runF par W D ω o Y0 F0 H fl k = wRunC par W D ω o Y0 F0 H k := by
  show wRunF par W _ _ ω o fl Y0 F0 H k = _
  rw [wRunF_eq_of_fix par W _ _ ω o fl Y0 F0 H k (fun j _ => by rw [wRunR_own]; exact hfix j), wRunR_own]

/-- **Where the filter fixes the pass states of the unfiltered run, `CClockGF` is `QULb.CClockGR`.** -/
theorem cClockGF_iff_of_fix
    (hfix : ∀ j, fl j (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H j)) =
      wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H j))
    (K Km : ℕ → Finset (Fin L)) (k : ℕ) :
    CClockGF par W D ω o Y0 H fl K Km k ↔ QULb.CClockGR par W D ω o Y0 H K Km k := by
  have e := runF_eq_of_fix par W D ω o Y0 H I1Geom.reg0 hfix k
  have ez : zS par W D ω o Y0 I1Geom.reg0 H fl k = wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k) := by
    show fl k (wPassC par W (runF par W D ω o Y0 I1Geom.reg0 H fl k)) = _
    rw [e]
    exact hfix k
  constructor
  · intro h
    have hp := h.pass
    have hi := h.interC
    have hr := h.rest
    rw [e] at hp
    rw [ez] at hi hr
    exact ⟨hp, hi, h.interF, hr⟩
  · intro h
    have hp := h.pass
    have hi := h.interC
    have hr := h.rest
    rw [← e] at hp
    rw [← ez] at hi hr
    exact ⟨hp, hi, h.interF, hr⟩

variable {par W D ω o Y0 H}

/-- **`StepSt2R` from `CClockGF`** with the history facts of `QULb.CRunCGR.toCRunCR`. -/
theorem CClockGF.toStepSt2R {K Km : ℕ → Finset (Fin L)} {k : ℕ}
    (h : CClockGF par W D ω o Y0 H fl K Km k) (hl : QUGSep.SepList H)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hBS : ∀ β ∈ H, β.B.Sub β.S)
    (hd : (FH.fRegFrom (FH.FPar.ofReg W.par).a FH.CC.empty H (k + 1)).cells.Pairwise
      (fun c c' => ¬ c.Meets c'))
    (hlen : ∀ β ∈ H, β.k = k → β.S.len ≤ QUGSep.gk W.par β.k)
    (hm : QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk W.par k)) :
    QULb.StepSt2R W.P W.P (zS par W D ω o Y0 I1Geom.reg0 H fl k)
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) (H.trips k) (H.trips k)
      (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc I1Geom.reg0) H (k + 1))
      (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc I1Geom.reg0) H (k + 1)) (K (k + 1)) (Km k) :=
  QULb.stepSt2R_of (g := QUGSep.gk W.par k) hl hBS hd
    (fun β hβ hβk => QUGSep.guard_mem_cells _ hs hl hβ (by omega))
    (fun β hβ hβk => hβk ▸ hlen β hβ hβk) hm h.rest

end Clock

/-! ## 4. The filter fields: a skeleton zero-filter keeps `InterOK` and `StepRestR`'s first-state fields -/

section Filt

/-- `InterOK` reads no operator. -/
theorem interOK_setPend_iff (Z : GState L) (A : Z.st.pend.idx → Op L) :
    I1RLRun.InterOK (setPend Z A) ↔ I1RLRun.InterOK Z :=
  ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨⟨a, b, c⟩, d⟩⟩

/-- `InterOK` of a zero-filtered state. -/
theorem interOK_zeroSel_iff (S : (Z : GState L) → Z.st.pend.idx → Prop) (Z : GState L) :
    I1RLRun.InterOK (QPGhE.zeroSel S Z) ↔ I1RLRun.InterOK Z :=
  interOK_setPend_iff Z _

/-- `AsgIn` survives zeroing pending operators (it constrains nonzero pending records only). -/
theorem asgIn_zeroSel {P : Params} {K : Finset (Fin L)} (S : (Z : GState L) → Z.st.pend.idx → Prop)
    {Z : GState L} {C B : PP.Iv} (h : QPGLoc.AsgIn P K Z C B) : QPGLoc.AsgIn P K (QPGhE.zeroSel S Z) C B := by
  refine ⟨fun j hj => h.atom j hj, fun q hq hne => ?_⟩
  have hne' : (Z.st.pend.entry q).op ≠ 0 := by
    intro h0
    apply hne
    show (if S Z q then (0 : Op L) else (Z.st.pend.entry q).op) = 0
    split_ifs <;> simp [h0]
  exact h.pend q hq hne'

/-- The op of a zero-filtered pending record is `0` or the old op. -/
theorem zeroSel_op (S : (Z : GState L) → Z.st.pend.idx → Prop) (Z : GState L) (q : Z.st.pend.idx) :
    ((QPGhE.zeroSel S Z).st.pend.entry q).op = 0 ∨
      ((QPGhE.zeroSel S Z).st.pend.entry q).op = (Z.st.pend.entry q).op := by
  show (if S Z q then (0 : Op L) else (Z.st.pend.entry q).op) = 0 ∨
    (if S Z q then (0 : Op L) else (Z.st.pend.entry q).op) = (Z.st.pend.entry q).op
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `AsgStR` survives a zero-filter. -/
theorem asgStR_zeroSel {P : Params} (S : (Z : GState L) → Z.st.pend.idx → Prop) {Z : GState L}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} {V : Finset (Fin L)} (h : QULb.AsgStR P Z bs V) :
    QULb.AsgStR P (QPGhE.zeroSel S Z) bs V := by
  refine ⟨fun c hc hB hV => asgIn_zeroSel S (h.asg c hc hB hV),
    fun c hc hB => asgIn_zeroSel S (h.out c hc hB), fun j => h.aop j, fun q => ?_⟩
  rcases zeroSel_op S Z q with h0 | h0
  · rw [h0]
    exact ImbrieModel.IntervalAverage.supportedOn_zero _
  · rw [h0]
    exact h.pop q

/-- **`StepRestR` survives a zero-filter of its first state.** -/
theorem stepRestR_zeroSel {P : Params} (S : (Z : GState L) → Z.st.pend.idx → Prop) {Z Z' : GState L}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} {V : Finset (Fin L)} (h : QULb.StepRestR P Z Z' bs V) :
    QULb.StepRestR P (QPGhE.zeroSel S Z) Z' bs V := by
  refine ⟨fun i => h.osup i, fun q => ?_, asgStR_zeroSel S h.st, h.st'⟩
  rcases zeroSel_op S Z q with h0 | h0
  · rw [h0]
    exact ImbrieModel.IntervalAverage.supportedOn_zero _
  · rw [h0]
    exact h.psup q

variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {H : I1Hist.Hist}

/-- **`CClockGF` at a zero-filter from `CClockGR`-shaped facts at the filtered run's UNFILTERED pass state**:
`interC` and `rest` are asked at `wPassC (runF k)` (no filter in them); only `pass` (Lemma G etc.) is at the
filtered run's own state `runF k`. -/
theorem CClockGF.of_pre (S : ℕ → (Z : GState L) → Z.st.pend.idx → Prop) {K Km : ℕ → Finset (Fin L)} {k : ℕ}
    (pass : QPLR.PassC par W (K k) (Km k)
      (runF par W D ω o Y0 I1Geom.reg0 H (fun j => QPGhE.zeroSel (S j)) k) (QPLR.fZ W D Y0 I1Geom.reg0 H k))
    (interC : I1RLRun.InterOK
      (wPassC par W (runF par W D ω o Y0 I1Geom.reg0 H (fun j => QPGhE.zeroSel (S j)) k)))
    (interF : I1RLRun.InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)))
    (rest : QULb.StepRestR W.P
      (wPassC par W (runF par W D ω o Y0 I1Geom.reg0 H (fun j => QPGhE.zeroSel (S j)) k))
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) (H.trips k) (Km k)) :
    CClockGF par W D ω o Y0 H (fun j => QPGhE.zeroSel (S j)) K Km k :=
  ⟨pass, (interOK_zeroSel_iff (S k) _).2 interC, interF, stepRestR_zeroSel (S k) rest⟩

end Filt

end QPS6eIv
