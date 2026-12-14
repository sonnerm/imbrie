import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPFRowRing
import imbrie.QPMR
import imbrie.QPMR2
import imbrie.QPRLT1
import imbrie.QPS8Bad
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QUO2aRun

/-! # QPS8Run · S8: the filtered run (`zeroBad`) is piecewise presented

Round of 2026-12-08. Log: `QP_S8_log.md`. New file; no existing file edited.

* `step_wpresF`: `QPMR.step_wpres` with the pass state of the clock replaced by an arbitrary family `Zf`
  presented on the piece (the births act on `Zf`, the gates are read on `Zf`).
* `runHF`: the filtered formal run in the coordinates of the box `coords e` (own provider, canonical tables,
  filter `zeroBad (F.P γ) (tst k)` at clock `k`), the box-coordinate version of `QPGhE.frunF` at the filter
  `zeroCls`.
* `runHF_wpm`: it is piecewise presented at every clock, for every tested-birth family `tst` (the piece
  structure is that of `QPMR2.runH_wpm`; after each completed pass the BAD records are zeroed, which keeps the
  presentation, `QPS8.presZeroBad`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QUO2aRun I1OpRun I1WRun QPFRowRing QPMR QPT1Def QPT1Price QPRLT1 QPMR2

namespace QPS8

variable {L : ℕ}

/-- **`QPMR.step_wpres` at an arbitrary presented pass-state family `Zf`.** -/
theorem step_wpresF (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (hT : TsumStmt) (hPar : ParBorel par') (hDB : DBorel (F.D L))
    (hB : BirthOpStmt L) (hS : StepStmt L) (hG : GateStmt F par' γ L e)
    (bs : List Trip) (T : Set (coords e → ℝ))
    (w : (coords e → ℝ) → I1WRun.WSt L) (p : WPres T w) (T' : Set (coords e → ℝ))
    (hT' : MeasurableSet T') (hsub : T' ⊆ T) (Zf : (coords e → ℝ) → GState L) (q : Pres T' Zf) :
    Nonempty (WPres T' fun x =>
      (⟨(I1OpStep.opStep (F.Pr γ (ofBox e x)) (F.D L) (cfg F.par (w x).Y.st.k) (Zf x) (w x).F bs).1,
        (I1OpStep.opStep (F.Pr γ (ofBox e x)) (F.D L) (cfg F.par (w x).Y.st.k) (Zf x) (w x).F bs).2,
        I1WRun.setGates (WT F par' γ (ofBox e x)) (ofBox e x) 0 (Zf x) (w x).gt bs⟩ :
        I1WRun.WSt L)) := by
  have hk : ∀ x : T', (w x).Y.st.k = p.pres.Y₀.st.k := fun x =>
    (p.pres.e (Set.inclusion hsub x)).k_eq
  have hF : ∀ x : T', (w x).F = p.F₀ := fun x => p.hF (Set.inclusion hsub x)
  obtain ⟨qs⟩ := hS hT hB T' Zf (F.P γ)
    (fun x => F.Pr γ (ofBox e x)) (F.D L) (rqVar_Pr F γ _) hDB (cfg F.par p.pres.Y₀.st.k) p.F₀ bs
    hT' q
  refine ⟨⟨qs.congr fun x => ?_, I1OpStep.cc (I1OpStep.commitBs (cfg F.par p.pres.Y₀.st.k) p.F₀ bs),
    fun x => ?_, fun C => ?_⟩⟩
  · show _ = (I1OpStep.opStep (F.Pr γ (ofBox e x)) (F.D L) (cfg F.par (w x).Y.st.k)
      (Zf x) (w x).F bs).1
    rw [hk x, hF x]
  · show (I1OpStep.opStep (F.Pr γ (ofBox e x)) (F.D L) (cfg F.par (w x).Y.st.k)
      (Zf x) (w x).F bs).2 = _
    rw [hk x, hF x]; rfl
  · exact hG hT hB hPar T' _ (fun x => (w x).gt) bs hT' q
      (fun C => (p.gt C).comp (measurable_inclusion' hsub)) C

/-- **The filtered formal run in box coordinates**: the run of `QPMR2.runH` (own provider, canonical tables)
with the filter `zeroBad (F.Pr γ (ofBox e y)) (tst k)` applied to the pass state of clock `k` before its
births act. -/
def runHF (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (H : I1Hist.Hist) (tst : ℕ → List Trip) (y : coords e → ℝ) : ℕ → I1WRun.WSt L :=
  wRunF par' (WT F par' γ (ofBox e y)) (ownProv (WT F par' γ (ofBox e y)).P (F.D L))
    (fun _ _ => false) (ofBox e y) 0 (fun k => zeroBad (F.Pr γ (ofBox e y)) (tst k))
    (FC.fstartY (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r) (ofBox e y) 0 L (F.plus L))
    I1Geom.reg0 H

/-- At the run's own provider and tables, one filtered clock is `opStep` on the filtered pass state. -/
theorem wStepF_own (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (fl : ℕ → GState L → GState L) (j : ℕ) (bs : List Trip) (x : I1WRun.WSt L) :
    wStepF par W (ownProv W.P D) (fun _ _ => false) ω o fl j bs x =
      ⟨(I1OpStep.opStep W.P D (cfg W.par x.Y.st.k) (fl j (FC.wPassC par W x)) x.F bs).1,
        (I1OpStep.opStep W.P D (cfg W.par x.Y.st.k) (fl j (FC.wPassC par W x)) x.F bs).2,
        I1WRun.setGates W ω o (fl j (FC.wPassC par W x)) x.gt bs⟩ := by
  unfold wStepF ownProv
  rw [opStepT_own]

theorem runHF_zero (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (H : I1Hist.Hist) (tst : ℕ → List Trip) (y : coords e → ℝ) :
    runHF F par' γ L e r H tst y 0 = runH F par' γ L e r H y 0 := rfl

theorem runHF_succ (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (H : I1Hist.Hist) (tst : ℕ → List Trip) (y : coords e → ℝ) (j : ℕ) :
    runHF F par' γ L e r H tst y (j + 1) =
      wStepF par' (WT F par' γ (ofBox e y)) (ownProv (WT F par' γ (ofBox e y)).P (F.D L))
        (fun _ _ => false) (ofBox e y) 0 (fun k => zeroBad (F.Pr γ (ofBox e y)) (tst k)) j
        (birthsAt H j) (runHF F par' γ L e r H tst y j) := rfl

/-- **The filtered run is piecewise presented at every clock**, for every tested-birth family. -/
theorem runHF_wpm (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (h : Pieces F par' γ) (hPar : ParBorel par') (hDB : DBorel (F.D L)) (r : RowKey)
    (H : I1Hist.Hist) (tst : ℕ → List Trip) :
    ∀ j, WPMOn (Set.univ : Set (coords e → ℝ)) fun y => runHF F par' γ L e r H tst y j
  | 0 => by
    have : (fun y : coords e → ℝ => runHF F par' γ L e r H tst y 0) =
        fun y => runH F par' γ L e r H y 0 := funext fun y => runHF_zero F par' γ L e r H tst y
    rw [this]
    exact runH_wpm F par' γ L e h hPar hDB r H 0
  | j + 1 => by
    refine (runHF_wpm F par' γ L e h hPar hDB r H tst j).bind fun T hTm _ ⟨p⟩ => ?_
    refine (pass_pm F par' γ e h.tsum h.pv hPar (h.cpass L) (h.primD L e) (h.primA L e) T _ hTm
      p).bind fun T' hT' hsub ⟨q⟩ => ?_
    have q' : Pres T' fun x => zeroBad (F.Pr γ (ofBox e x)) (tst j)
        (FC.wPassC par' (WT F par' γ (ofBox e x)) (runHF F par' γ L e r H tst x j)) :=
      (presZeroBad q (F.P γ) (tst j)).congr fun x =>
        (zeroBad_congr_b (P := F.P γ) (P' := F.Pr γ (ofBox e x)) rfl _ _).symm
    obtain ⟨r'⟩ := step_wpresF F par' γ L e h.tsum hPar hDB (h.birthOp L) (h.step L) (h.gate L e)
      (birthsAt H j) T (fun x => runHF F par' γ L e r H tst x j) p T' hT' hsub _ q'
    refine Piecewise.of hT' (Eq.subst (motive := fun f => Nonempty (WPres T' f)) ?_ ⟨r'⟩)
    funext x
    exact ((runHF_succ F par' γ L e r H tst x j).trans
      (wStepF_own par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0 _ j (birthsAt H j)
        (runHF F par' γ L e r H tst x j))).symm

end QPS8
