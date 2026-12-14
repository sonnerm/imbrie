import imbrie.QPGaugeRun
import imbrie.QXFinal3
import imbrie.QPT1Price
import imbrie.QPT1Def
import imbrie.QPRLT1
import imbrie.QPRLKey

/-!
# QUGaugeMeas · the field `meas` of `Remaining3` from gauge invariance and a Borel run

Round "upstream" (2026-12-07), worker QUGauge, parts (b) and (c). Log: `QU_GAUGE_log.md`.

**The window and what it reads** (`QXFinal3.Meas''`, RL3's `meas''`). For a row `(L, e, n, r)` the
window is `Win = {x ∈ Dr'' | |Fr''(x)| ≤ t_I}`. It reads, of the local run
`runL = runT … (ofBox e x) (maskL e r.1) (decH r.1.1) = FC.wRunPC …` (the completed formal run along
the row's history, NOT upstream's `runStW`):
* at the row's clock `jOf e`: the state `.Y.st` through `IsPrin''` (selection `Weak.sel`, grades,
  physical bookings, the box `boxG` with the register `.F`) and through `Fr''` (`dL`, the diagonal
  entries of the near atoms, `PN.enear`) — `prinR`, `valR` below, both `QPGauge.Invariant`;
* at every clock `j` with a birth: the state after the completed pass (`passL`), through the clock
  `k` and the eigenvalues of the slices of the birth matrices (`BirthTestsIn`, `GapOK`) —
  `gapOK_gauge`;
* the coordinates of `ofBox e x` (unit blocks, the mask clause, the radii in `g_B`).

**The one gauge hypothesis** `RunGaugeW F D'` is the conclusion of upstream's `QPGauge.run_gauge`
(with upstream's relation `QPGauge.GaugeEq`), stated for the run the window reads: at a sample where
every birth of the local history rotates only blocks with simple spectrum (`SimpRun`, read on the
`D'`-run), the local runs of `F` and of `F` with the rule `D'` are gauge-related at every clock,
before and after the completed pass. Upstream's `GaugeRunHyp`/`run_gauge` are about `runStW`
(passes `gpassZ`, step `safeDataZ`, gated births) and do NOT give it: `FC.wPassC` reads the frame
`S = ∏ gates` (`I1WTRun.splitT`, `I1OpPhys.phys`), which `GaugeEq` forgets, and `opStep` commits the
history's births ungated (log §3).

**Proved here.**
* `win_iff_of_gauge`: under `RunGaugeW F D'`, at `x ∈ SimpRun`, `x ∈ Win F ↔ x ∈ Win F[D := D']`
  (through `prinR_invariant`, `valR_invariant`, `gapOK_gauge`, `wRunC_F_k`);
* the clock and the register of the local run do not depend on `D` (`wRunC_F_k`, `passL_k`);
* `measurableSet_simpRun`, `measurableSet_tests_simp`: the simple-spectrum set and the birth tests
  are Borel once the birth matrices of the run are Borel while every earlier birth was simple
  (`RunBorel.ops`, the clock induction for the operators); the coordinate clauses are Borel
  (`measurableSet_coord`, `measurableSet_mask`);
* **`meas''_of`**, **`meas_F3`**, **`meas_field`**: `Meas''` (at `F3`, every `γ` of the range) from
  `RunGaugeW F diagB`, `RunBorel` of the Borel family `F[D := diagB]` and `DegWin`.

**What stays a hypothesis.** `RunGaugeW` (the gauge invariance of the completed formal run);
`RunBorel.ops` (the birth matrices of the `diagB`-run are Borel while gated) and `RunBorel.pv` (the
principal and its value at the row's clock are Borel on the simple set): the clock induction of the
`diagB`-run, which needs a skeleton transport (index types vary with the sample); `DegWin` (the window
on samples where a birth rotates a degenerate block, where gauge invariance FAILS: upstream's F1,
`QPGauge.degenerate_gauge_breaks`). Non-vacuity: `runGaugeW_self`, `simpRun_nil`, `degWin_nil`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MeasureTheory

namespace QUGaugeMeas

open ImbrieModel QPT1Price QPT1Def QPRLT1 QPRLK

/-! ## Families with another diagonalisation rule -/

/-- The family `F` with the diagonalisation rule `D` (everything else unchanged). -/
def withD (F : QPRun.RuleFam) (D : ∀ L, PX.RS.Diag L) : QPRun.RuleFam := { F with D := D }

/-- The Borel rule of `QUGaugeBorel` at every volume. -/
def diagBF : ∀ L, PX.RS.Diag L := fun L => QUGaugeBorel.diagB L

/-! ## The objects the window reads -/

/-- **The window of `Meas''`** for the row `(L, e, n, r)`. -/
def Win (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : RowKey'') : Set (coords e → ℝ) :=
  {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n}

/-- **The state after the completed pass** at clock `j` of the local run (read by `BirthTestsIn`). -/
def passL (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (j : ℕ) : PX.PW.GState L :=
  PX.FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x j)

/-- **The birth matrix** of the birth `q` at clock `j` of the local run (`opStep` rotates its slices). -/
def bopL (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (j : ℕ) (q : PP.Iv × PP.Iv × PP.Iv) : MBL.Op L :=
  PX.RS.birthOp (F.Pr γ (ofBox e x)) (passL F par' γ L e r x j) q.1 q.2.1

/-- **Every birth at a clock `< j`** of the local history rotates only blocks with simple spectrum. -/
def SimpBefore (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey) (x : coords e → ℝ) (j : ℕ) : Prop :=
  ∀ j' < j, ∀ q ∈ I1OpRun.birthsAt (decH r.1) j',
    QUGaugeBorel.SimpleSlices (PX.RS.clip L q.2.1) (bopL F par' γ L e r x j' q)

/-- **Every birth** of the local history rotates only blocks with simple spectrum (all slices,
all clocks). -/
def SimpRun (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) : Prop :=
  ∀ j, ∀ q ∈ I1OpRun.birthsAt (decH r.1) j,
    QUGaugeBorel.SimpleSlices (PX.RS.clip L q.2.1) (bopL F par' γ L e r x j q)

/-! ## The one gauge hypothesis -/

/-- **Gauge invariance of the run the window reads** (the conclusion of upstream's
`QPGauge.run_gauge`, with upstream's relation `QPGauge.GaugeEq`, for the completed formal run
`FC.wRunPC` along the row's history): at a sample where every birth of the local history of the
`D'`-run has simple spectrum, the local runs of `F` and of `withD F D'` are gauge-related at every
clock, before (`state`) and after (`pass`) the completed pass. Upstream proves this shape for
`runStW` from `GaugeRunHyp`; for `wRunPC` it is open (log §3). -/
structure RunGaugeW (F : QPRun.RuleFam) (D' : ∀ L, PX.RS.Diag L) (par' : I1FRun.Params)
    (γ : ℝ) : Prop where
  state : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ),
    SimpRun (withD F D') par' γ L e r x → ∀ j, ∃ p : QPGauge.Phase (MBL.Config L),
      QPGauge.GaugeEq p (runL F par' γ L e r x j).Y (runL (withD F D') par' γ L e r x j).Y
  pass : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ),
    SimpRun (withD F D') par' γ L e r x → ∀ j, ∃ p : QPGauge.Phase (MBL.Config L),
      QPGauge.GaugeEq p (passL F par' γ L e r x j) (passL (withD F D') par' γ L e r x j)

/-- **Not vacuous**: the hypothesis holds for the trivial change of rule (`D' = F.D`). -/
theorem runGaugeW_self (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) :
    RunGaugeW F F.D par' γ :=
  ⟨fun _ _ _ _ _ _ => ⟨QPGauge.Phase.one, QPGauge.gaugeEq_refl _⟩,
    fun _ _ _ _ _ _ => ⟨QPGauge.Phase.one, QPGauge.gaugeEq_refl _⟩⟩

/-- At FIN3's parameter choice `q3` (`par1 = fpT`) the three real functions of the completed run
(`cut`, `ψ`, the gate `ϑ`) are continuous, hence Borel: a necessary input of any proof of
`RunBorel` (for a non-Borel `ϑ` the gate values `χ_B = ϑ(𝖲_B)` need not be Borel in the sample). -/
theorem fpT_borel : Measurable QPConstEx.fpT.cut ∧ Measurable QPConstEx.fpT.ψ ∧
    Measurable QPConstEx.fpT.ϑ := by
  refine ⟨?_, ?_, ?_⟩
  · show Measurable fun _ : ℝ => (1 : ℝ)
    exact measurable_const
  · show Measurable fun x : ℝ => max 0 (1 - |x|)
    exact (continuous_const.max (continuous_const.sub continuous_abs)).measurable
  · exact I1GateDer.cutoff_contDiff.continuous.measurable

/-! ## The clock and the register do not depend on the rule -/

section Clock
variable {L : ℕ}

/-- Along the completed formal run, the register does not depend on the diagonalisation rule and
the clock is `k₀ + j`. -/
theorem wRunC_F_k (par' : I1FRun.Params) (W : I1WRun.WPar) (D D' : PX.RS.Diag L) (ω : Disorder)
    (o : ℤ) (Y0 : PX.PW.GState L) (F0 : PP.Reg) (H : I1Hist.Hist) :
    ∀ j, (PX.FC.wRunC par' W D' ω o Y0 F0 H j).F = (PX.FC.wRunC par' W D ω o Y0 F0 H j).F ∧
      (PX.FC.wRunC par' W D ω o Y0 F0 H j).Y.st.k = Y0.st.k + j ∧
      (PX.FC.wRunC par' W D' ω o Y0 F0 H j).Y.st.k = Y0.st.k + j := by
  intro j
  induction j with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨hF, hk, hk'⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · show I1OpStep.cc (I1OpStep.commitBs (PX.RS.cfg W.par (PX.FC.wRunC par' W D' ω o Y0 F0 H j).Y.st.k)
          (PX.FC.wRunC par' W D' ω o Y0 F0 H j).F (I1OpRun.birthsAt H j)) =
        I1OpStep.cc (I1OpStep.commitBs (PX.RS.cfg W.par (PX.FC.wRunC par' W D ω o Y0 F0 H j).Y.st.k)
          (PX.FC.wRunC par' W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j))
      rw [hF, hk, hk']
    · show (PX.FC.wRunC par' W D ω o Y0 F0 H j).Y.st.k + 1 = Y0.st.k + (j + 1)
      rw [hk]
      rfl
    · show (PX.FC.wRunC par' W D' ω o Y0 F0 H j).Y.st.k + 1 = Y0.st.k + (j + 1)
      rw [hk']
      rfl

/-- The register of the local run does not depend on the rule. -/
theorem runL_F (F : QPRun.RuleFam) (D' : ∀ L, PX.RS.Diag L) (par' : I1FRun.Params) (γ : ℝ)
    (e : CD.Key) (r : RowKey) (x : coords e → ℝ) (j : ℕ) :
    (runL (withD F D') par' γ L e r x j).F = (runL F par' γ L e r x j).F :=
  (wRunC_F_k par' _ (F.D L) (D' L) _ 0 _ I1Geom.reg0 _ j).1

/-- The clock of the local run at step `j` is `j + 1`. -/
theorem runL_k (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (j : ℕ) : (runL F par' γ L e r x j).Y.st.k = 1 + j :=
  (wRunC_F_k par' _ (F.D L) (F.D L) _ 0 _ I1Geom.reg0 _ j).2.1

/-- The completed pass keeps the clock. -/
theorem passL_k (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (j : ℕ) : (passL F par' γ L e r x j).st.k = 1 + j :=
  runL_k F par' γ e r x j

end Clock

/-! ## The readouts of the window are gauge invariant (upstream's `QPGauge.Invariant`) -/

section Readouts
variable {L : ℕ}

theorem enear_cjOps (p : QPGauge.Phase (MBL.Config L)) (Y : PX.PW.GState L) (i : Y.st.ord.idx)
    (u : MBL.Config L) : PX.PN.enear (QPGauge.cjOps p Y).st i u = PX.PN.enear Y.st i u := by
  unfold PX.PN.enear
  refine Finset.sum_congr rfl fun j _ => ?_
  show ((QPGauge.cj p.U (Y.st.atom j).op) u u).re = ((Y.st.atom j).op u u).re
  rw [QPGauge.cj_diag_entry]

/-- The principal readout: a principal with booking `B` exists (register `R`). -/
def prinR (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (e : CD.Key) (n : ℕ) (R : PP.Reg)
    (B : Finset ℤ) (Y : PX.PW.GState L) : Prop :=
  ∃ i, IsPrin'' F γ ω e n Y.st R B i

/-- The value readout: `Fr''`'s formula on a state (labels `u`, `v`). -/
def valR (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (e : CD.Key) (n : ℕ) (R : PP.Reg)
    (B : Finset ℤ) (u v : MBL.Config L) (Y : PX.PW.GState L) : ℝ :=
  if h : ∃ i, IsPrin'' F γ ω e n Y.st R B i then
    PX.PN.enear Y.st h.choose u - PX.PN.enear Y.st h.choose v
  else 0

theorem prinR_invariant (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (e : CD.Key) (n : ℕ)
    (R : PP.Reg) (B : Finset ℤ) : QPGauge.Invariant (prinR (L := L) F γ ω e n R B) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem valR_invariant (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (e : CD.Key) (n : ℕ)
    (R : PP.Reg) (B : Finset ℤ) (u v : MBL.Config L) :
    QPGauge.Invariant (valR F γ ω e n R B u v) := by
  refine ⟨fun _ => rfl, fun p Y => ?_⟩
  unfold valR
  by_cases h : ∃ i, IsPrin'' F γ ω e n Y.st R B i
  · have h' : ∃ i, IsPrin'' F γ ω e n (QPGauge.cjOps p Y).st R B i := h
    rw [dite_eq_left h', dite_eq_left h]
    exact congrArg₂ (· - ·) (enear_cjOps p Y (Classical.choose h) u)
      (enear_cjOps p Y (Classical.choose h) v)
  · have h' : ¬ ∃ i, IsPrin'' F γ ω e n (QPGauge.cjOps p Y).st R B i := h
    rw [dite_eq_right h', dite_eq_right h]

/-- The spectrum read by the gap test is invariant under a phase conjugation. -/
theorem lam_cj (p : QPGauge.Phase (MBL.Config L)) (K : MBL.Op L) (B S : Finset (Fin L))
    (y : I1FEmb.Cfg (S \ B)) : I1WRun.lam (QPGauge.cj p.U K) B S y = I1WRun.lam K B S y := by
  unfold I1WRun.lam
  rw [QPGauge.slice_cj]
  by_cases hA : (BHFibers.slice B K (I1WRun.ctxOut B S y)).IsHermitian
  · have hB : (QPGauge.cj (p.restr B (I1WRun.ctxOut B S y)).U
        (BHFibers.slice B K (I1WRun.ctxOut B S y))).IsHermitian := QPGauge.cj_isHermitian _ hA
    rw [dite_eq_left hB, dite_eq_left hA]
    exact QPGauge.eigenvalues_cj hA _ hB
  · have hB : ¬ (QPGauge.cj (p.restr B (I1WRun.ctxOut B S y)).U
        (BHFibers.slice B K (I1WRun.ctxOut B S y))).IsHermitian := by
      intro h
      apply hA
      have := QPGauge.cj_isHermitian (star (p.restr B (I1WRun.ctxOut B S y)).U) h
      rwa [QPGauge.cj_star_cj] at this
    rw [dite_eq_right hB, dite_eq_right hA]

/-- **The gap test of a birth has the same value on gauge-related states.** -/
theorem gapOK_gauge {p : QPGauge.Phase (MBL.Config L)} {Z Z' : PX.PW.GState L}
    (h : QPGauge.GaugeEq p Z Z') (W : I1WRun.WPar) (ω : Disorder) (o : ℤ)
    (q : PP.Iv × PP.Iv × PP.Iv) : I1WAgree.GapOK W ω o Z' q ↔ I1WAgree.GapOK W ω o Z q := by
  unfold I1WAgree.GapOK
  rw [QPGauge.k_gauge h, QPGauge.birthOp_gauge W.P h]
  simp only [lam_cj]

end Readouts

/-! ## The window agrees on gauge-related runs -/

section Agree
variable {F : QPRun.RuleFam} {D' : ∀ L, PX.RS.Diag L} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ}
  {e : CD.Key}

theorem tests_iff_of_gauge (hG : RunGaugeW F D' par' γ) {r : RowKey} {x : coords e → ℝ}
    (hS : SimpRun (withD F D') par' γ L e r x) :
    BirthTestsIn (withD F D') par' γ L (ofBox e x) (maskL e r) (decH r.1) e ↔
      BirthTestsIn F par' γ L (ofBox e x) (maskL e r) (decH r.1) e := by
  unfold BirthTestsIn
  refine forall_congr' fun j => forall_congr' fun q => forall_congr' fun _ => ?_
  obtain ⟨p, hp⟩ := hG.pass L e r x hS j
  have hk := QPGauge.k_gauge hp
  change ((I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
        (passL (withD F D') par' γ L e r x j).st.k q.2.2).sites ⊆ resBox e →
      I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0
        (passL (withD F D') par' γ L e r x j) q) ↔
    ((I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (passL F par' γ L e r x j).st.k q.2.2).sites ⊆
        resBox e →
      I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0 (passL F par' γ L e r x j) q)
  rw [hk, gapOK_gauge hp]

theorem prin_iff_of_gauge (hG : RunGaugeW F D' par' γ) {n : ℕ} {r : RowKey''}
    {x : coords e → ℝ} (hS : SimpRun (withD F D') par' γ L e r.1 x) :
    (∃ i, IsPrin'' (withD F D') γ (ofBox e x) e n
        (runL (withD F D') par' γ L e r.1 x (jOf F.par e)).Y.st
        (runL (withD F D') par' γ L e r.1 x (jOf F.par e)).F r.2 i) ↔
      ∃ i, IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
        (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i := by
  obtain ⟨p, hp⟩ := hG.state L e r.1 x hS (jOf F.par e)
  have hR := runL_F (L := L) F D' par' γ e r.1 x (jOf F.par e)
  have hinv := (prinR_invariant F γ (ofBox e x) e n
    (runL F par' γ L e r.1 x (jOf F.par e)).F r.2).eq hp
  change prinR F γ (ofBox e x) e n (runL (withD F D') par' γ L e r.1 x (jOf F.par e)).F r.2
      (runL (withD F D') par' γ L e r.1 x (jOf F.par e)).Y ↔
    prinR F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).F r.2
      (runL F par' γ L e r.1 x (jOf F.par e)).Y
  rw [hR, hinv]

theorem Fr''_eq_of_gauge (hG : RunGaugeW F D' par' γ) {n : ℕ} {r : RowKey''}
    {x : coords e → ℝ} (hS : SimpRun (withD F D') par' γ L e r.1 x) :
    Fr'' (withD F D') par' γ L e n r x = Fr'' F par' γ L e n r x := by
  obtain ⟨p, hp⟩ := hG.state L e r.1 x hS (jOf F.par e)
  have hR := runL_F (L := L) F D' par' γ e r.1 x (jOf F.par e)
  have hinv := (valR_invariant F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).F r.2
    (labL r.1.2.2.1) (labL r.1.2.2.2)).eq hp
  change valR F γ (ofBox e x) e n (runL (withD F D') par' γ L e r.1 x (jOf F.par e)).F r.2
      (labL r.1.2.2.1) (labL r.1.2.2.2) (runL (withD F D') par' γ L e r.1 x (jOf F.par e)).Y =
    valR F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).F r.2
      (labL r.1.2.2.1) (labL r.1.2.2.2) (runL F par' γ L e r.1 x (jOf F.par e)).Y
  rw [hR, hinv]

/-- **The window agrees on gauge-related runs**: under `RunGaugeW F D'`, at a sample where every
birth of the `D'`-run is simple, the sample is in the window of `F` iff it is in the window of
`F` with the rule `D'`. -/
theorem win_iff_of_gauge (hG : RunGaugeW F D' par' γ) {n : ℕ} {r : RowKey''}
    {x : coords e → ℝ} (hS : SimpRun (withD F D') par' γ L e r.1 x) :
    x ∈ Win (withD F D') par' γ L e n r ↔ x ∈ Win F par' γ L e n r := by
  have ht := tests_iff_of_gauge hG hS
  have hp := prin_iff_of_gauge hG (n := n) (r := r) hS
  have hv := Fr''_eq_of_gauge hG (n := n) (r := r) hS
  change ((((∀ y ∈ CD.box e, QPCyl.BlockUnit (ofBox e x) y) ∧
      (∀ y ∈ resBox e, (y ∈ r.1.2.1 ↔ (F.n γ).τ0 ≤ |transverse (ofBox e x) y|)) ∧
      BirthTestsIn (withD F D') par' γ L (ofBox e x) (maskL e r.1) (decH r.1.1) e) ∧
      ∃ i, IsPrin'' (withD F D') γ (ofBox e x) e n
        (runL (withD F D') par' γ L e r.1 x (jOf F.par e)).Y.st
        (runL (withD F D') par' γ L e r.1 x (jOf F.par e)).F r.2 i) ∧
      |Fr'' (withD F D') par' γ L e n r x - 0| ≤ tI F γ n) ↔
    ((((∀ y ∈ CD.box e, QPCyl.BlockUnit (ofBox e x) y) ∧
      (∀ y ∈ resBox e, (y ∈ r.1.2.1 ↔ (F.n γ).τ0 ≤ |transverse (ofBox e x) y|)) ∧
      BirthTestsIn F par' γ L (ofBox e x) (maskL e r.1) (decH r.1.1) e) ∧
      ∃ i, IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
        (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i) ∧
      |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n)
  rw [ht, hp, hv]

end Agree

/-! ## Measurability: coordinates, gap tests, the simple-spectrum sets -/

section Meas
variable {L : ℕ}

theorem measurableSet_forall_mem_list {α β : Type*} [MeasurableSpace α] (l : List β)
    {P : β → α → Prop} (h : ∀ q ∈ l, MeasurableSet {x | P q x}) :
    MeasurableSet {x | ∀ q ∈ l, P q x} := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have e : {x | ∀ q' ∈ q :: l, P q' x} = {x | P q x} ∩ {x | ∀ q' ∈ l, P q' x} := by
      ext x
      simp
    rw [e]
    exact (h q (by simp)).inter (ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

theorem measurableSet_forall_mem_finset {α β : Type*} [MeasurableSpace α] (s : Finset β)
    {P : β → α → Prop} (h : ∀ q ∈ s, MeasurableSet {x | P q x}) :
    MeasurableSet {x | ∀ q ∈ s, P q x} := by
  have e : {x | ∀ q ∈ s, P q x} = {x | ∀ q ∈ s.toList, P q x} := by
    ext x
    simp
  rw [e]
  exact measurableSet_forall_mem_list _ fun q hq => h q (Finset.mem_toList.1 hq)

theorem measurable_field_ofBox (e : CD.Key) (z : ℤ) :
    Measurable fun x : coords e → ℝ => field (ofBox e x) z := by
  by_cases hz : z ∈ CD.box e
  · have h : (fun x : coords e → ℝ => field (ofBox e x) z) =
        fun x => x ⟨(z, 0), QPT2Cat.mem_crd hz 0⟩ := by
      funext x
      exact dite_eq_left hz
    rw [h]
    exact measurable_pi_apply _
  · have h : (fun x : coords e → ℝ => field (ofBox e x) z) = fun _ => 0 := by
      funext x
      exact dite_eq_right hz
    rw [h]
    exact measurable_const

theorem measurable_transverse_ofBox (e : CD.Key) (z : ℤ) :
    Measurable fun x : coords e → ℝ => transverse (ofBox e x) z := by
  by_cases hz : z ∈ CD.box e
  · have h : (fun x : coords e → ℝ => transverse (ofBox e x) z) =
        fun x => x ⟨(z, 1), QPT2Cat.mem_crd hz 1⟩ := by
      funext x
      exact dite_eq_left hz
    rw [h]
    exact measurable_pi_apply _
  · have h : (fun x : coords e → ℝ => transverse (ofBox e x) z) = fun _ => 1 := by
      funext x
      exact dite_eq_right hz
    rw [h]
    exact measurable_const

theorem measurable_bond_ofBox (e : CD.Key) (z : ℤ) :
    Measurable fun x : coords e → ℝ => bond (ofBox e x) z := by
  by_cases hz : z ∈ CD.box e
  · have h : (fun x : coords e → ℝ => bond (ofBox e x) z) =
        fun x => x ⟨(z, 2), QPT2Cat.mem_crd hz 2⟩ := by
      funext x
      exact dite_eq_left hz
    rw [h]
    exact measurable_pi_apply _
  · have h : (fun x : coords e → ℝ => bond (ofBox e x) z) = fun _ => 0 := by
      funext x
      exact dite_eq_right hz
    rw [h]
    exact measurable_const

theorem measurable_rad_ofBox (e : CD.Key) (Q : Birth.Geometry.Ival) :
    Measurable fun x : coords e → ℝ => PX.RP.rad (ofBox e x) Q := by
  unfold PX.RP.rad Birth.Records.radius
  refine Measurable.sqrt (Measurable.add ?_ ?_)
  · exact Finset.measurable_sum _ fun z _ =>
      ((measurable_field_ofBox e z).pow_const 2).add ((measurable_transverse_ofBox e z).pow_const 2)
  · exact Finset.measurable_sum _ fun z _ => (measurable_bond_ofBox e z).pow_const 2

/-- **The coordinate clause of `Dr` (unit blocks) is Borel.** -/
theorem measurableSet_coord (e : CD.Key) :
    MeasurableSet {x : coords e → ℝ | ∀ y ∈ CD.box e, QPCyl.BlockUnit (ofBox e x) y} := by
  refine measurableSet_forall_mem_finset _ fun y _ => ?_
  unfold QPCyl.BlockUnit
  refine (measurableSet_le (continuous_abs.measurable.comp (measurable_field_ofBox e y))
    measurable_const).inter ((measurableSet_le (continuous_abs.measurable.comp
      (measurable_transverse_ofBox e y)) measurable_const).inter (measurableSet_le
        (continuous_abs.measurable.comp (measurable_bond_ofBox e y)) measurable_const))

/-- **The mask clause of `Dr` is Borel.** -/
theorem measurableSet_mask (e : CD.Key) (τ : ℝ) (μQ : Finset ℤ) :
    MeasurableSet {x : coords e → ℝ | ∀ y ∈ resBox e, (y ∈ μQ ↔ τ ≤ |transverse (ofBox e x) y|)} := by
  refine measurableSet_forall_mem_finset _ fun y _ => ?_
  have hm : MeasurableSet {x : coords e → ℝ | τ ≤ |transverse (ofBox e x) y|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (measurable_transverse_ofBox e y))
  by_cases hy : y ∈ μQ
  · have e1 : {x : coords e → ℝ | (y ∈ μQ ↔ τ ≤ |transverse (ofBox e x) y|)} =
        {x | τ ≤ |transverse (ofBox e x) y|} := by
      ext x
      simp [hy]
    rw [e1]
    exact hm
  · have e1 : {x : coords e → ℝ | (y ∈ μQ ↔ τ ≤ |transverse (ofBox e x) y|)} =
        {x | τ ≤ |transverse (ofBox e x) y|}ᶜ := by
      ext x
      simp [hy]
    rw [e1]
    exact hm.compl

theorem lam_eq_eig (K : MBL.Op L) (B S : Finset (Fin L)) (y : I1FEmb.Cfg (S \ B)) :
    I1WRun.lam K B S y = QUGaugeBorel.eig (BHFibers.slice B K (I1WRun.ctxOut B S y)) := rfl

/-- **The gap test is Borel** along an entrywise measurable family of birth matrices and a
measurable threshold. -/
theorem measurableSet_gap {Ω : Type*} [MeasurableSpace Ω] {K : Ω → MBL.Op L}
    (hK : QUGaugeBorel.EMeas K) {g : Ω → ℝ} (hg : Measurable g) (B S : Finset (Fin L)) :
    MeasurableSet {ω | 0 < g ω ∧ ∀ y a a', a ≠ a' →
      2 * g ω ≤ |I1WRun.lam (K ω) B S y a - I1WRun.lam (K ω) B S y a'|} := by
  have e : {ω | 0 < g ω ∧ ∀ y a a', a ≠ a' →
      2 * g ω ≤ |I1WRun.lam (K ω) B S y a - I1WRun.lam (K ω) B S y a'|} =
      {ω | 0 < g ω} ∩ ⋂ y, ⋂ a, ⋂ a', {ω | a ≠ a' →
        2 * g ω ≤ |I1WRun.lam (K ω) B S y a - I1WRun.lam (K ω) B S y a'|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  refine (measurableSet_lt measurable_const hg).inter
    (MeasurableSet.iInter fun y => MeasurableSet.iInter fun a => MeasurableSet.iInter fun a' => ?_)
  have hs := QUGaugeBorel.emeas_slice B hK (I1WRun.ctxOut B S y)
  have hm : MeasurableSet {ω | 2 * g ω ≤
      |I1WRun.lam (K ω) B S y a - I1WRun.lam (K ω) B S y a'|} := by
    simp only [lam_eq_eig]
    exact measurableSet_le (measurable_const.mul hg) (continuous_abs.measurable.comp
      ((QUGaugeBorel.measurable_eig hs a).sub (QUGaugeBorel.measurable_eig hs a')))
  by_cases haa : a = a'
  · have e1 : {ω | a ≠ a' → 2 * g ω ≤ |I1WRun.lam (K ω) B S y a - I1WRun.lam (K ω) B S y a'|} =
        Set.univ := by
      ext ω
      simp [haa]
    rw [e1]
    exact MeasurableSet.univ
  · have e1 : {ω | a ≠ a' → 2 * g ω ≤ |I1WRun.lam (K ω) B S y a - I1WRun.lam (K ω) B S y a'|} =
        {ω | 2 * g ω ≤ |I1WRun.lam (K ω) B S y a - I1WRun.lam (K ω) B S y a'|} := by
      ext ω
      simp [haa]
    rw [e1]
    exact hm

end Meas

/-! ## The Borel run: the remaining hypotheses and what follows from them -/

section Borel
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- The birth matrix glued with `0` off the set where every earlier birth was simple. -/
def bopG (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (j : ℕ) (q : PP.Iv × PP.Iv × PP.Iv) (x : coords e → ℝ) : MBL.Op L :=
  if SimpBefore F par' γ L e r x j then bopL F par' γ L e r x j q else 0

/-- **The Borel run** (the clock induction of the local run of the family `F`, to be used at the
Borel family `withD F3 diagBF`): `ops` — the birth matrices are entrywise Borel in the input on the
set where every earlier birth was simple (where the rule is evaluated only at simple blocks, so a
Borel rule keeps the run Borel); `pv` — at the row's clock, the principal with booking `B` and its
value are Borel on the simple-spectrum set. -/
structure RunBorel (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (n : ℕ) (r : RowKey'') : Prop where
  ops : ∀ j, ∀ q ∈ I1OpRun.birthsAt (decH r.1.1) j,
    QUGaugeBorel.EMeas (bopG F par' γ L e r.1 j q)
  pv : MeasurableSet ({x | SimpRun F par' γ L e r.1 x} ∩
    {x | (∃ i, IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
        (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i) ∧
      |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})

theorem simpBefore_zero (r : RowKey) (x : coords e → ℝ) : SimpBefore F par' γ L e r x 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem simpBefore_succ (r : RowKey) (x : coords e → ℝ) (j : ℕ) :
    SimpBefore F par' γ L e r x (j + 1) ↔ SimpBefore F par' γ L e r x j ∧
      ∀ q ∈ I1OpRun.birthsAt (decH r.1) j,
        QUGaugeBorel.SimpleSlices (PX.RS.clip L q.2.1) (bopL F par' γ L e r x j q) := by
  constructor
  · intro h
    exact ⟨fun j' hj' => h j' (Nat.lt_succ_of_lt hj'), h j (Nat.lt_succ_self j)⟩
  · rintro ⟨h1, h2⟩ j' hj'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
    · exact h1 j' h
    · subst h
      exact h2

theorem simpRun_iff (r : RowKey) (x : coords e → ℝ) :
    SimpRun F par' γ L e r x ↔ ∀ j, SimpBefore F par' γ L e r x (j + 1) := by
  constructor
  · intro h j j' _ q hq
    exact h j' q hq
  · intro h j q hq
    exact h j j (Nat.lt_succ_self j) q hq

theorem simpBefore_of_simpRun {r : RowKey} {x : coords e → ℝ} (h : SimpRun F par' γ L e r x)
    (j : ℕ) : SimpBefore F par' γ L e r x j :=
  fun j' _ q hq => h j' q hq

/-- **The sets "every earlier birth was simple" are Borel** (induction over the clock). -/
theorem measurableSet_simpBefore {n : ℕ} {r : RowKey''} (hR : RunBorel F par' γ L e n r) :
    ∀ j, MeasurableSet {x | SimpBefore F par' γ L e r.1 x j} := by
  intro j
  induction j with
  | zero =>
    have e0 : {x | SimpBefore F par' γ L e r.1 x 0} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact simpBefore_zero r.1 x
    rw [e0]
    exact MeasurableSet.univ
  | succ j ih =>
    have e1 : {x | SimpBefore F par' γ L e r.1 x (j + 1)} =
        {x | SimpBefore F par' γ L e r.1 x j} ∩
          {x | ∀ q ∈ I1OpRun.birthsAt (decH r.1.1) j,
            QUGaugeBorel.SimpleSlices (PX.RS.clip L q.2.1) (bopG F par' γ L e r.1 j q x)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [simpBefore_succ]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun q hq => ?_⟩
        rw [bopG, ite_eq_left h1]
        exact h2 q hq
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun q hq => ?_⟩
        have := h2 q hq
        rwa [bopG, ite_eq_left h1] at this
    rw [e1]
    exact ih.inter (measurableSet_forall_mem_list _ fun q hq =>
      QUGaugeBorel.measurableSet_simpleSlices _ (hR.ops j q hq))

/-- **The simple-spectrum set of the run is Borel.** -/
theorem measurableSet_simpRun {n : ℕ} {r : RowKey''} (hR : RunBorel F par' γ L e n r) :
    MeasurableSet {x | SimpRun F par' γ L e r.1 x} := by
  have e1 : {x | SimpRun F par' γ L e r.1 x} =
      ⋂ j, {x | SimpBefore F par' γ L e r.1 x (j + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact simpRun_iff r.1 x
  rw [e1]
  exact MeasurableSet.iInter fun j => measurableSet_simpBefore hR (j + 1)

/-- The threshold of the gap test at clock `j` (the clock is `1 + j`, `passL_k`). -/
def gBL (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (j : ℕ)
    (q : PP.Iv × PP.Iv × PP.Iv) (x : coords e → ℝ) : ℝ :=
  I1WRun.gB (WT F par' γ (ofBox e x)) (ofBox e x) 0 L (1 + j) q.2.2

theorem measurable_gBL (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (j : ℕ) (q : PP.Iv × PP.Iv × PP.Iv) : Measurable (gBL F par' γ L e j q) := by
  have h : gBL F par' γ L e j q = fun x =>
      PX.RP.rad (ofBox e x) (I1WRun.boxS F.bp (F.P γ) 0 L (1 + j) q.2.2) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (1 + j)) / 2 := rfl
  rw [h]
  exact ((measurable_rad_ofBox e _).mul measurable_const).div_const _

/-- **The birth tests are Borel on the simple-spectrum set** (from `RunBorel.ops`). -/
theorem measurableSet_tests_simp {n : ℕ} {r : RowKey''} (hR : RunBorel F par' γ L e n r) :
    MeasurableSet ({x | BirthTestsIn F par' γ L (ofBox e x) (maskL e r.1) (decH r.1.1) e} ∩
      {x | SimpRun F par' γ L e r.1 x}) := by
  -- the clause of a birth does not depend on the input
  have hclause : ∀ (j : ℕ) (q : PP.Iv × PP.Iv × PP.Iv) (x : coords e → ℝ),
      ((I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (passL F par' γ L e r.1 x j).st.k q.2.2).sites ⊆
        resBox e ↔ (I1WRun.boxS F.bp (F.P γ) 0 L (1 + j) q.2.2).sites ⊆ resBox e) := by
    intro j q x
    rw [passL_k]
    exact Iff.rfl
  -- on the set where every earlier birth was simple, the gap test reads the glued matrix
  have hgap : ∀ (j : ℕ) (q : PP.Iv × PP.Iv × PP.Iv) (x : coords e → ℝ),
      SimpBefore F par' γ L e r.1 x j →
      (I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0 (passL F par' γ L e r.1 x j) q ↔
        (0 < gBL F par' γ L e j q x ∧ ∀ y a a', a ≠ a' → 2 * gBL F par' γ L e j q x ≤
          |I1WRun.lam (bopG F par' γ L e r.1 j q x) (PX.RS.clip L q.2.1) (PX.RS.clip L q.2.2) y a -
            I1WRun.lam (bopG F par' γ L e r.1 j q x) (PX.RS.clip L q.2.1) (PX.RS.clip L q.2.2)
              y a'|)) := by
    intro j q x hb
    have hg : bopG F par' γ L e r.1 j q x = bopL F par' γ L e r.1 x j q := by
      rw [bopG, ite_eq_left hb]
    rw [hg]
    unfold I1WAgree.GapOK gBL
    rw [passL_k]
    exact Iff.rfl
  have e1 : {x | BirthTestsIn F par' γ L (ofBox e x) (maskL e r.1) (decH r.1.1) e} ∩
      {x | SimpRun F par' γ L e r.1 x} =
      (⋂ j, {x | ∀ q ∈ I1OpRun.birthsAt (decH r.1.1) j,
        (I1WRun.boxS F.bp (F.P γ) 0 L (1 + j) q.2.2).sites ⊆ resBox e →
          (0 < gBL F par' γ L e j q x ∧ ∀ y a a', a ≠ a' → 2 * gBL F par' γ L e j q x ≤
            |I1WRun.lam (bopG F par' γ L e r.1 j q x) (PX.RS.clip L q.2.1) (PX.RS.clip L q.2.2)
                y a -
              I1WRun.lam (bopG F par' γ L e r.1 j q x) (PX.RS.clip L q.2.1)
                (PX.RS.clip L q.2.2) y a'|)}) ∩ {x | SimpRun F par' γ L e r.1 x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hT, hS⟩
      refine ⟨fun j q hq hc => ?_, hS⟩
      have hb := simpBefore_of_simpRun hS j
      exact (hgap j q x hb).1 (hT j q hq ((hclause j q x).2 hc))
    · rintro ⟨hT, hS⟩
      refine ⟨fun j q hq hc => ?_, hS⟩
      have hb := simpBefore_of_simpRun hS j
      exact (hgap j q x hb).2 (hT j q hq ((hclause j q x).1 hc))
  rw [e1]
  refine (MeasurableSet.iInter fun j => measurableSet_forall_mem_list _ fun q hq => ?_).inter
    (measurableSet_simpRun hR)
  by_cases hc : (I1WRun.boxS F.bp (F.P γ) 0 L (1 + j) q.2.2).sites ⊆ resBox e
  · simp only [hc, true_implies]
    exact measurableSet_gap (hR.ops j q hq) (measurable_gBL F par' γ L e j q) _ _
  · simp only [hc, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

/-- **The window is Borel on the simple-spectrum set**, from `RunBorel`. -/
theorem measurableSet_win_simp {n : ℕ} {r : RowKey''} (hR : RunBorel F par' γ L e n r) :
    MeasurableSet (Win F par' γ L e n r ∩ {x | SimpRun F par' γ L e r.1 x}) := by
  have e1 : Win F par' γ L e n r ∩ {x | SimpRun F par' γ L e r.1 x} =
      {x : coords e → ℝ | ∀ y ∈ CD.box e, QPCyl.BlockUnit (ofBox e x) y} ∩
      {x : coords e → ℝ | ∀ y ∈ resBox e, (y ∈ r.1.2.1 ↔ (F.n γ).τ0 ≤ |transverse (ofBox e x) y|)} ∩
      ({x | BirthTestsIn F par' γ L (ofBox e x) (maskL e r.1) (decH r.1.1) e} ∩
        {x | SimpRun F par' γ L e r.1 x}) ∩
      ({x | SimpRun F par' γ L e r.1 x} ∩
        {x | (∃ i, IsPrin'' F γ (ofBox e x) e n (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
            (runL F par' γ L e r.1 x (jOf F.par e)).F r.2 i) ∧
          |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n}) := by
    ext x
    simp only [Win, Dr'', Dr, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [e1]
  exact (((measurableSet_coord e).inter (measurableSet_mask e _ _)).inter
    (measurableSet_tests_simp hR)).inter hR.pv

end Borel

/-! ## `Meas''` -/

/-- **The degenerate part of the window**: the samples of the window at which some birth of the
local history of the Borel run rotates a block with a repeated eigenvalue. Gauge invariance fails
there (upstream's finding F1, `QPGauge.degenerate_gauge_breaks`), so this is not reduced. -/
def DegWin (F : QPRun.RuleFam) (D' : ∀ L, PX.RS.Diag L) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (n : ℕ) (r : RowKey'') : Prop :=
  MeasurableSet (Win F par' γ L e n r ∩ {x | ¬ SimpRun (withD F D') par' γ L e r.1 x})

/-- **`Meas''` from gauge invariance and a Borel run.** -/
theorem meas''_of (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (hG : RunGaugeW F diagBF par' γ)
    (hR : ∀ L e n r, RunBorel (withD F diagBF) par' γ L e n r)
    (hD : ∀ L e n r, DegWin F diagBF par' γ L e n r) : QXFinal3.Meas'' F par' γ := by
  intro L e n r
  have e1 : {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} =
      (Win (withD F diagBF) par' γ L e n r ∩ {x | SimpRun (withD F diagBF) par' γ L e r.1 x}) ∪
        (Win F par' γ L e n r ∩ {x | ¬ SimpRun (withD F diagBF) par' γ L e r.1 x}) := by
    ext x
    by_cases hS : SimpRun (withD F diagBF) par' γ L e r.1 x
    · have hw := win_iff_of_gauge hG (n := n) (r := r) hS
      constructor
      · intro hx
        exact Or.inl ⟨hw.2 hx, hS⟩
      · rintro (⟨hx, -⟩ | ⟨-, hx⟩)
        · exact hw.1 hx
        · exact absurd hS hx
    · constructor
      · intro hx
        exact Or.inr ⟨hx, hS⟩
      · rintro (⟨-, hx⟩ | ⟨hx, -⟩)
        · exact absurd hx hS
        · exact hx
  rw [e1]
  exact (measurableSet_win_simp (hR L e n r)).union (hD L e n r)

/-- **`Meas''` at FIN3's family** `F3 P q`, one coupling. -/
theorem meas_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ)
    (hG : RunGaugeW (QXFinal3.F3 P q) diagBF q.par1 γ)
    (hR : ∀ L e n r, RunBorel (withD (QXFinal3.F3 P q) diagBF) q.par1 γ L e n r)
    (hD : ∀ L e n r, DegWin (QXFinal3.F3 P q) diagBF q.par1 γ L e n r) :
    QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ :=
  meas''_of _ _ _ hG hR hD

/-- **The reduction of the field `meas` of `Remaining3`**, on the range. -/
structure MeasRed (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  /-- gauge invariance of the completed formal run between `Diag.spectral` and `diagB` -/
  gauge : ∀ γ, (QXFinal3.F3 P q).InRange γ → RunGaugeW (QXFinal3.F3 P q) diagBF q.par1 γ
  /-- the run of the Borel family is Borel (clock induction for the birth matrices; principal and
  value at the row's clock) -/
  borel : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    ∀ L e n r, RunBorel (withD (QXFinal3.F3 P q) diagBF) q.par1 γ L e n r
  /-- the window on the degenerate samples (F1) -/
  deg : ∀ γ, (QXFinal3.F3 P q).InRange γ → ∀ L e n r, DegWin (QXFinal3.F3 P q) diagBF q.par1 γ L e n r

/-- **The field `meas` of `QXFinal3.Remaining3`** from `MeasRed`. -/
theorem meas_field {P : DisorderLaw} {q : QXFinal3.Par} (h : MeasRed P q) :
    ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ :=
  fun γ hγ => meas_F3 P q γ (h.gauge γ hγ) (h.borel γ hγ) (h.deg γ hγ)

/-! ## Non-vacuity at rows without births -/

theorem decH_empty : decH (∅ : Finset QPT1PriceCount.Code) = [] := by
  unfold decH
  rw [Finset.toList_empty, List.map_nil, List.mergeSort_nil]

theorem birthsAt_nil (j : ℕ) : I1OpRun.birthsAt ([] : I1Hist.Hist) j = [] := rfl

/-- A row whose history has no birth: every sample is in the simple-spectrum set. -/
theorem simpRun_nil (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    {r : RowKey} (hr : r.1 = ∅) (x : coords e → ℝ) : SimpRun F par' γ L e r x := by
  intro j q hq
  rw [hr, decH_empty, birthsAt_nil] at hq
  exact absurd hq (List.not_mem_nil)

/-- A row whose history has no birth has no degenerate part. -/
theorem degWin_nil (F : QPRun.RuleFam) (D' : ∀ L, PX.RS.Diag L) (par' : I1FRun.Params) (γ : ℝ)
    (L : ℕ) (e : CD.Key) (n : ℕ) {r : RowKey''} (hr : r.1.1 = ∅) : DegWin F D' par' γ L e n r := by
  have e1 : Win F par' γ L e n r ∩ {x | ¬ SimpRun (withD F D') par' γ L e r.1 x} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact fun _ => simpRun_nil _ par' γ L e hr x
  unfold DegWin
  rw [e1]
  exact MeasurableSet.empty

/-- At a row without births, `RunBorel.ops` holds vacuously. -/
theorem runBorel_ops_nil {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
    {r : RowKey''} (hr : r.1.1 = ∅) :
    ∀ j, ∀ q ∈ I1OpRun.birthsAt (decH r.1.1) j, QUGaugeBorel.EMeas (bopG F par' γ L e r.1 j q) := by
  intro j q hq
  rw [hr, decH_empty, birthsAt_nil] at hq
  exact absurd hq (List.not_mem_nil)

end QUGaugeMeas
