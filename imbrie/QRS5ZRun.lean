import imbrie.QUO2aRun
import imbrie.QUZp2Pass
import imbrie.I1WRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUZfDefs

/-! # QRS5ZRun · the zone bundle `ZC` along a PROVIDER run, one-clock input named

Round of 2026-12-09, item S5Z, prefix `QRS5Z`. Log: `imbrie/QR_S5Z_log.md`.

`QUZi.zc_run` carries `QUZ.ZC` along the completed run `FC.wRunC`; its clock is `QUZ.zc_clock`: the pass
(`zc_pass`, generic in the state) and the step (`zc_wStepC`, which reads the RULE's rotations `sRot`, the
diagonal-ness of the new tables and their frames). Here:

* `bareF_outT`, `bareF_runR`: `BareF` along ANY provider run (the step of any rotations and any table
  modes: bare atoms are carried, new atoms are tables);
* `ZCStepP`: the ONE-CLOCK input that does not port (the zone bundle through a PROVIDER step), a named
  Prop with the reason in the log;
* `ClockZP`, **`zc_runP`**: `ZC (K k)` at every clock `≤ N` and `ZC (Km k)` after every pass `< N` of a
  provider run, from `ZC (K 0)`, `BareF` of the start and `ClockZP` below `N`;
* `zpass_of_zc`, `lg_of_zc`: `ZPassR` of a provider run and local Lemma G of its pass from `ZC` along it. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QRS5Z

open I1WRun I1OpStep I1OpRun PX.FC QUO2aRun QUZ

variable {L : ℕ}

/-- **`BareF` through a provider step** (any rotations, any table modes): the carried atoms are the old
ones with their bookings rebooked, the new atoms are tables. -/
theorem bareF_outT (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) (hb : BareF Z.st) :
    BareF (outR (stepDataT P Z R' bs t) cn).st := by
  rintro (j | τ) src hk
  · obtain ⟨h1, h2, h3⟩ := hb j.1 src hk
    exact ⟨h1, h2, h3.trans (Z.st.part.phys_subset_rebook _ _)⟩
  · change (outAtom (stepDataT P Z R' bs t) cn (.inr τ)).kind = AtomKind.bare src at hk
    unfold outAtom at hk
    cases h : cn τ <;> simp [h] at hk <;> cases hk

section Run
variable (par : I1FRun.Params) (W : WPar) (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **`BareF` along ANY provider run**, before and after each pass, from the start. -/
theorem bareF_runR (h0 : BareF Y0.st) :
    ∀ k, BareF (wRunR par W R cn ω o Y0 F0 H k).Y.st ∧
      BareF (wPassC par W (wRunR par W R cn ω o Y0 F0 H k)).st := by
  intro k
  induction k with
  | zero => exact ⟨h0, bareF_pass W.P _ _ _ h0⟩
  | succ k ih =>
    have h := bareF_outT W.P (wPassC par W (wRunR par W R cn ω o Y0 F0 H k))
      (cc (commitBs (cfg W.par (wRunR par W R cn ω o Y0 F0 H k).Y.st.k)
        (wRunR par W R cn ω o Y0 F0 H k).F (birthsAt H k)))
      (birthsAt H k)
      (fun i => R k ((birthsAt H k).get i) (wPassC par W (wRunR par W R cn ω o Y0 F0 H k)))
      (fun τ => cn k ((birthsAt H k).get τ.1)) ih.2
    exact ⟨h, bareF_pass W.P _ _ _ h⟩

/-- **The one-clock input that is NOT ported: the zone bundle through a provider step.** `ZC V` of the
state after the completed pass of clock `k` gives `ZC (zoneStep V bs)` of the provider's next state.
(`QUZ.zc_wStepC` proves it for the rule's own rotations; the clauses `dg`, `j5`, `tab`, `gap`, `fr` read
`sRot` (diagonal tables, frames `FacOK`), and the clause `fa` the support of the new gates.) -/
def ZCStepP (K : Finset (Fin L)) (k : ℕ) : Prop :=
  ZC K ⟨wPassC par W (wRunR par W R cn ω o Y0 F0 H k), (wRunR par W R cn ω o Y0 F0 H k).F,
      (wRunR par W R cn ω o Y0 F0 H k).gt⟩ →
    ZC (QUSv.zoneStep K (birthsAt H k)) (wRunR par W R cn ω o Y0 F0 H (k + 1))

/-- **The hypotheses of one clock `k` of the zone run of a provider** (as `QUZi.ClockZ`, with the step
replaced by the named input `ZCStepP`). -/
structure ClockZP (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pm : PassMeta (cellInt (K k) (wRunR par W R cn ω o Y0 F0 H k).Y.st) (wRunR par W R cn ω o Y0 F0 H k)
  pass : Km k ⊆ zonePassR W.P (cellInt (K k) (wRunR par W R cn ω o Y0 F0 H k).Y.st)
    (wRunR par W R cn ω o Y0 F0 H k).Y
  gate : GateOne (Km k) (wRunR par W R cn ω o Y0 F0 H k)
  step : ZCStepP par W R cn ω o Y0 F0 H (Km k) k
  next : K (k + 1) ⊆ QUSv.zoneStep (Km k) (birthsAt H k)

/-- **`QRS5Z.zc_runP`: the zone bundle along a provider run.** `ZC (K k)` before the pass of every clock
`k ≤ N`, `ZC (Km k)` after the pass of every clock `k < N`. -/
theorem zc_runP (K Km : ℕ → Finset (Fin L)) (N : ℕ)
    (h0 : ZC (K 0) (wRunR par W R cn ω o Y0 F0 H 0)) (hb : BareF Y0.st)
    (hc : ∀ k < N, ClockZP par W R cn ω o Y0 F0 H K Km k) :
    (∀ k ≤ N, ZC (K k) (wRunR par W R cn ω o Y0 F0 H k)) ∧
      (∀ k < N, ZC (Km k) ⟨wPassC par W (wRunR par W R cn ω o Y0 F0 H k),
        (wRunR par W R cn ω o Y0 F0 H k).F, (wRunR par W R cn ω o Y0 F0 H k).gt⟩) := by
  have hrun : ∀ k ≤ N, ZC (K k) (wRunR par W R cn ω o Y0 F0 H k) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hck := hc k (by omega)
      have hp := zc_pass par W (ih (by omega)).cellInt hck.pm (bareF_runR par W R cn ω o Y0 F0 H hb k).1
        hck.pass hck.gate
      exact (hck.step hp).anti hck.next
  exact ⟨hrun, fun k hk => zc_pass par W (hrun k hk.le).cellInt (hc k hk).pm
    (bareF_runR par W R cn ω o Y0 F0 H hb k).1 (hc k hk).pass (hc k hk).gate⟩

end Run

end QRS5Z
