import imbrie.QPD7Gauge
import imbrie.I1OpStep
import imbrie.QUO2aRun
import imbrie.QUP3Gauge
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QPD7Reg · D7: the register of a step does not depend on the point; `RefLoc` from (BL) at `x`

Roadmap item D7. Log: `QP_D7_log.md`.

The register `regAt W bs a = cc (commitBs (cfg W.par a.Y.st.k) a.F bs)` of a clock reads the run only through
its clock counter `k` and its register `F`, and both evolve combinatorially: the pass keeps `k`, the step sets
`k + 1`, and `F` is committed by `cc ∘ commitBs` from `k`, `F` and the births. So two copies of the run with the
same `W.par`, the same start counter and the same start register have the same register at every clock, whatever
the providers, the table modes, the samples (`wRunR_kF`). At a row: `Rj` is the same at every point (`Rj_point`).

Consequence: the named hypothesis `QPD7.RefLoc` (the reference of the aligned provider of base `x` on the birth's
cell at `y`) follows from (BL) of the local run at `x` (`refLoc_of_BL`), so the clock bundle reduces to statements
about the local run alone (`ClockOwn`, **`gaugeStmt_routeA_own`**, **`gaugeStmt_routeART_own`**).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPD7

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep QUO2aRun QUP3
open QPRun QPT1Price QPRLT1 QPRLK

variable {L : ℕ}

theorem wStepR_k (par : I1FRun.Params) (W : I1WRun.WPar) (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
    (j : ℕ) (bs : List Trip) (x : I1WRun.WSt L) :
    (wStepR par W R cn ω o j bs x).Y.st.k = x.Y.st.k + 1 := rfl

theorem wStepR_F (par : I1FRun.Params) (W : I1WRun.WPar) (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
    (j : ℕ) (bs : List Trip) (x : I1WRun.WSt L) :
    (wStepR par W R cn ω o j bs x).F = cc (commitBs (cfg W.par x.Y.st.k) x.F bs) := rfl

/-- **Counter and register of the copy are combinatorial**: two copies with the same `W.par`, the same start
counter and the same start register agree on both at every clock (any providers, modes, samples, offsets). -/
theorem wRunR_kF (par par2 : I1FRun.Params) (W W2 : I1WRun.WPar) (hW : W.par = W2.par)
    (R R2 : Prov L) (cn cn2 : TabMode) (ω ω2 : Disorder) (o o2 : ℤ) (Y0 Y02 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) (hk : (I1WRun.wStart Y0 F0).Y.st.k = (I1WRun.wStart Y02 F0).Y.st.k) (j : ℕ) :
    (wRunR par W R cn ω o Y0 F0 H j).Y.st.k = (wRunR par2 W2 R2 cn2 ω2 o2 Y02 F0 H j).Y.st.k ∧
      (wRunR par W R cn ω o Y0 F0 H j).F = (wRunR par2 W2 R2 cn2 ω2 o2 Y02 F0 H j).F := by
  induction j with
  | zero => exact ⟨hk, rfl⟩
  | succ j ih =>
    rw [wRunR_succ, wRunR_succ, wStepR_k, wStepR_k, wStepR_F, wStepR_F, ih.1, ih.2, hW]
    exact ⟨rfl, rfl⟩

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')

/-- **The register of the step of a clock is the same at every point of the row.** -/
theorem Rj_point (x y : coords e → ℝ) (j : ℕ) : Rj F par' γ L e r x j = Rj F par' γ L e r y j := by
  have h := wRunR_kF par' par' (Wy F par' γ e x) (Wy F par' γ e y) rfl (ownAt F γ L e x) (ownAt F γ L e y)
    (fun _ _ => false) (fun _ _ => false) (ofBox e x) (ofBox e y) 0 0 (Y0y F par' γ L e r x)
    (Y0y F par' γ L e r y) I1Geom.reg0 (decH r.1.1) rfl j
  unfold Rj regAt
  rw [h.1, h.2]
  rfl

/-- **`RefLoc` from (BL) of the local run at `x`** (the reference `refB … x` is the local run's own rotation at
`x`, supported on its new cell by `I1VFrame.sRot_supp`; the cell is the same at `y` by `Rj_point`). -/
theorem refLoc_of_BL (x y : coords e → ℝ) (j : ℕ)
    (h : I1VFrame.BirthLoc (F.Pr γ (ofBox e x)) (ZAy F par' γ L e r x j) (Rj F par' γ L e r x j) (bsj r j)) :
    RefLoc F par' γ L e r x y j := by
  intro τ _
  rw [← Rj_point F par' γ L e r x y j]
  obtain ⟨hcl, hK⟩ := h τ
  have hs := I1VFrame.sRot_supp (F.Pr γ (ofBox e x)) (F.D L) (ZAy F par' γ L e r x j) hcl hK
  rw [ZAy_eq] at hs
  exact hs

variable (y : coords e → ℝ) (cn : TabMode)

/-- **The clock bundle about the local run at `y` alone**: (F-a) of the post-pass state, the coarsening, (BL),
(S), (AD), (TC). -/
structure ClockOwn (j : ℕ) : Prop where
  fa : I1VFrame.FA (ZAy F par' γ L e r y j).st
  coarsen : I1VCompose.Coarsen (ZAy F par' γ L e r y j) (Rj F par' γ L e r y j)
  birthLoc : I1VFrame.BirthLoc (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) (Rj F par' γ L e r y j)
    (bsj r j)
  simple : SimpleTested F par' γ L e r y j
  diagUA : DiagUnassigned F par' γ L e r y j
  tabCanon : TabCanon F par' γ L e r y cn j

theorem clockLoc_of_own (x : coords e → ℝ) (j : ℕ) (hx : ClockOwn F par' γ L e r x cn j)
    (hy : ClockOwn F par' γ L e r y cn j) : ClockLoc F par' γ L e r x y cn j :=
  ⟨hy.fa, hy.coarsen, hy.birthLoc, refLoc_of_BL F par' γ L e r x y j hx.birthLoc, hy.simple, hy.diagUA,
    hy.tabCanon⟩

end Row

/-- **P3b at route B (`QUO2b.routeA`), any number of new tables per clock**, from the rule `D_full` and, at
every point `y` of `Dr''` and every clock before the row's, the bundle `ClockOwn` about the local run at `y`. -/
theorem gaugeStmt_routeA_own (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (hD : ∀ L, F.D L = QPDFull.Dfull L)
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ y ∈ Dr'' F par' γ L e n r, ∀ j < jOf F.par e,
        ClockOwn F par' γ L e r y (modeOf (QUO2a.Tst F γ L e r.1)) j) :
    QUO2a.GaugeStmt F par' γ (QUO2b.routeA F par' γ) :=
  gaugeStmt_routeA_loc F par' γ hD fun L e n r hr h0 x hx y hy j hj =>
    clockLoc_of_own F par' γ L e r y _ x j (h L e n r hr h0 x hx j hj) (h L e n r hr h0 y hy j hj)

/-- **P3b for `QUO2b.routeART`** (run's tables), from `D_full` and `ClockOwn` with the run's tables. -/
theorem gaugeStmt_routeART_own (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (hD : ∀ L, F.D L = QPDFull.Dfull L)
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ y ∈ Dr'' F par' γ L e n r, ∀ j < jOf F.par e, ClockOwn F par' γ L e r y (fun _ _ => false) j) :
    QUO2a.GaugeStmt F par' γ (QUO2b.routeART F par' γ) :=
  gaugeStmt_routeART_loc F par' γ hD fun L e n r hr h0 x hx y hy j hj =>
    clockLoc_of_own F par' γ L e r y _ x j (h L e n r hr h0 x hx j hj) (h L e n r hr h0 y hy j hj)

end QPD7
