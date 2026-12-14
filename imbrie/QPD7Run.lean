import imbrie.QUP3Step
import imbrie.QPGaugeAlg
import imbrie.QPGaugeRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUO2aRun
import imbrie.QUP3Pass

/-! # QPD7Run · D7: the gauge relation along the run with a FACTORISED phase

Roadmap item D7 (`QA_ROADMAP.md`). Log: `QP_D7_log.md`.

QUP3's induction (`QUP3.run_rel`) carries `GRel Ψ a g` (second run = `Ψ`-conjugate of the first, frames
`Ψ`-related) and asks, at every clock, the gauge part of `QUP3.StepHyp` for EVERY phase `Ψ` relating the
post-pass states, and the frame law of the second run as a fixed hypothesis. Neither can be discharged at a
clock with several new tables: the total rotation `Tall = ∏_c T_c` is a product of non-commuting factors
unless each `T_c` is supported on its cell AND the phase is factorised along the cells
(`QPGauge.tall_gauge`), and the second run's rotations are supported on their cells only when the phase is.

Here the relation carries the two invariants that make that possible:

* `GRelF Ψ a g`: `GRel Ψ a g`, `Ψ` factorised along the first run's partition (`QPGauge.Factorised`), and the
  second run's gates supported on their cells (upstream's (F-a) `I1VFrame.FA`);
* `StepHypF`: the clock hypotheses, asked only for a factorised `Ψ` with (F-a) on the second post-pass
  state; they return a new phase factorised along the step's partition `sPart L R'`, the frame law of the
  second run and (F-a) of its output;
* **`wStepR_relF`**, **`run_relF`**, **`eref_runF`**: the induction along `QUO2aRun.wRunR`; the reference
  energies of the two runs agree.

Everything else (pass covariance, outputs) is QUP3's (`pass_rel`, `outR_m`, `outS_m`, `eq_cjG_of_physG`,
`setGates_cjG`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPD7

open MBL Matrix ImbrieModel PX PX.PW PX.RS QPGauge I1OpStep I1OpRun QUO2aRun QUP3

variable {L : ℕ}

/-- **The factorised gauge relation**: `GRel Ψ a g`, the phase factorised along the first run's partition,
and the second run's gates supported on their cells. -/
def GRelF (Ψ : Phase (Config L)) (a g : I1WRun.WSt L) : Prop :=
  GRel Ψ a g ∧ Factorised a.Y.st.part Ψ ∧ I1VFrame.FA g.Y.st

/-- The completed pass keeps the gates: (F-a) passes through it. -/
theorem FA_wPassC (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L)
    (h : I1VFrame.FA x.Y.st) : I1VFrame.FA (PX.FC.wPassC par W x).st := h

section Clock
variable (par : I1FRun.Params) (W : I1WRun.WPar) (RA RG : Prov L) (cnG : TabMode) (ω : Disorder)
  (o : ℤ) (j : ℕ) (bs : List Trip)

/-- **The clock hypotheses, factorised form.** For every phase `Ψ` relating the post-pass states, factorised
along the first run's partition, with the second post-pass state's gates on their cells: a phase `Ψ'`
factorised along the step's partition with (T), (UA), (TC) as in `QUP3.StepHyp`, the frame law of the second
run and (F-a) of the second run's output. The frame law of the first run as in `QUP3.StepHyp`. -/
structure StepHypF (Za Zg : GState L) (R' : PP.Reg) : Prop where
  gauge : ∀ Ψ : Phase (Config L), PRel Ψ Za Zg → Factorised Za.st.part Ψ → I1VFrame.FA Zg.st →
    ∃ Ψ' : Phase (Config L), Factorised (sPart L R') Ψ' ∧
      ((stepDataT W.P Zg R' bs (fun i => RG j (bs.get i) Zg)).Tall : Op L) =
        Ψ'.U.val * ((stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)).Tall : Op L) *
          star Ψ.U.val ∧
      (∀ x, (stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)).asgA x = none →
        cj Ψ.U (Za.st.atom x).op = cj Ψ'.U (Za.st.atom x).op) ∧
      (∀ τ : TIx L bs, cnG j (bs.get τ.1) = true →
        canonTab (clip L (tB τ))
            (cj Ψ.U ((stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)).Atab τ)) =
          cj Ψ'.U ((stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)).Ftab τ)) ∧
      ((outR (stepDataT W.P Zg R' bs (fun i => RG j (bs.get i) Zg))
          (fun τ => cnG j (bs.get τ.1))).st.S : Op L) =
        ((stepDataT W.P Zg R' bs (fun i => RG j (bs.get i) Zg)).Tall : Op L) * (Zg.st.S : Op L) ∧
      I1VFrame.FA (outR (stepDataT W.P Zg R' bs (fun i => RG j (bs.get i) Zg))
          (fun τ => cnG j (bs.get τ.1))).st
  frameA : ((outR (stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)) (fun _ => false)).st.S :
      Op L) = ((stepDataT W.P Za R' bs (fun i => RA j (bs.get i) Za)).Tall : Op L) * (Za.st.S : Op L)

/-- **One clock of the copy keeps the factorised relation.** -/
theorem wStepR_relF {Ψ : Phase (Config L)} {a g : I1WRun.WSt L} (h : GRelF Ψ a g)
    (hs : StepHypF W RA RG cnG j bs (PX.FC.wPassC par W a) (PX.FC.wPassC par W g) (regAt W bs a)) :
    ∃ Ψ' : Phase (Config L),
      GRelF Ψ' (wStepR par W RA (fun _ _ => false) ω o j bs a) (wStepR par W RG cnG ω o j bs g) := by
  obtain ⟨hG, hfac, hFAg⟩ := h
  have hp := pass_rel par W hG
  obtain ⟨⟨_, _, hY, -⟩, hF, hgt⟩ := hG
  have hfacZ : Factorised (PX.FC.wPassC par W a).st.part Ψ := hfac
  obtain ⟨Ψ', hfac', hT, hUA, hTC, hFG, hFAo⟩ :=
    hs.gauge Ψ hp hfacZ (FA_wPassC par W g hFAg)
  obtain ⟨gs, U, hZ, hS⟩ := hp
  have hR : regAt W bs g = regAt W bs a := by
    unfold regAt
    rw [hF, hY]
    rfl
  have eG : (wStepR par W RG cnG ω o j bs g).Y =
      outR (stepDataT W.P (PX.FC.wPassC par W g) (regAt W bs g) bs
        (fun i => RG j (bs.get i) (PX.FC.wPassC par W g))) (fun τ => cnG j (bs.get τ.1)) := rfl
  have hFA' : I1VFrame.FA (wStepR par W RG cnG ω o j bs g).Y.st := by
    rw [eG, hR]
    exact hFAo
  rw [hZ] at hT hFG
  have hm : ∀ A, cj Ψ.U A = cj Ψ.U A := fun _ => rfl
  have hout := outR_m (m := cj Ψ.U) W.P (regAt W bs a) bs (PX.FC.wPassC par W a) gs U Ψ hm
    (fun i => RA j (bs.get i) (PX.FC.wPassC par W a))
    (fun i => RG j (bs.get i) (cjG Ψ (PX.FC.wPassC par W a) gs U))
    (fun i => cnG j (bs.get i)) hT hUA hTC
  have hSo := outS_m (m := cj Ψ.U) W.P (regAt W bs a) bs (PX.FC.wPassC par W a) gs U Ψ
    (fun i => RA j (bs.get i) (PX.FC.wPassC par W a))
    (fun i => RG j (bs.get i) (cjG Ψ (PX.FC.wPassC par W a) gs U))
    (fun i => cnG j (bs.get i)) hT hS hs.frameA hFG
  obtain ⟨gs', U', heq⟩ := eq_cjG_of_physG Ψ' hout
  refine ⟨Ψ', ⟨⟨gs', U', ?_, ?_⟩, ?_, ?_⟩, hfac', hFA'⟩
  · rw [eG, hR, hZ]
    exact heq
  · exact (congrArg (fun Z : GState L => (Z.st.S : Op L)) heq).symm.trans hSo
  · exact hR
  · show I1WRun.setGates W ω o (PX.FC.wPassC par W g) g.gt bs =
      I1WRun.setGates W ω o (PX.FC.wPassC par W a) a.gt bs
    rw [hZ, hgt, setGates_cjG]

end Clock

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (RA RG : Prov L) (cnG : TabMode) (ω : Disorder)
  (o : ℤ) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The two runs are related by a factorised phase at every clock up to `N`**, given (F-a) of the common
start and the factorised clock hypotheses at every clock before `N`. -/
theorem run_relF (N : ℕ) (h0 : I1VFrame.FA Y0.st)
    (hs : ∀ j < N, StepHypF W RA RG cnG j (I1OpRun.birthsAt H j) (ZA par W RA ω o Y0 F0 H j)
      (ZG par W RG cnG ω o Y0 F0 H j)
      (regAt W (I1OpRun.birthsAt H j) (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H j))) :
    ∀ j ≤ N, ∃ Ψ : Phase (Config L),
      GRelF Ψ (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H j) (wRunR par W RG cnG ω o Y0 F0 H j) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨Phase.one, grel_refl _, factorised_one _, h0⟩
  | succ j ih =>
    intro hj
    obtain ⟨Ψ, hΨ⟩ := ih (by omega)
    rw [wRunR_succ, wRunR_succ]
    exact wStepR_relF par W RA RG cnG ω o j (I1OpRun.birthsAt H j) hΨ (hs j (by omega))

/-- **The row values agree** (factorised form): the reference energies of the two runs at clock `N`
coincide. -/
theorem eref_runF (N : ℕ) (h0 : I1VFrame.FA Y0.st)
    (hs : ∀ j < N, StepHypF W RA RG cnG j (I1OpRun.birthsAt H j) (ZA par W RA ω o Y0 F0 H j)
      (ZG par W RG cnG ω o Y0 F0 H j)
      (regAt W (I1OpRun.birthsAt H j) (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H j)))
    (z : Config L) :
    Weak.eref (wRunR par W RG cnG ω o Y0 F0 H N).Y.st z =
      Weak.eref (wRunR par W RA (fun _ _ => false) ω o Y0 F0 H N).Y.st z := by
  obtain ⟨Ψ, ⟨⟨gs, U, hY, -⟩, -, -⟩, -, -⟩ := run_relF par W RA RG cnG ω o Y0 F0 H N h0 hs N le_rfl
  rw [hY, eref_cjG]

end Run

end QPD7
