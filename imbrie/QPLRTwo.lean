import imbrie.QPLRRun
import imbrie.QLRun

/-! # QPLRTwo · two completed runs: clause (iv) and `BirthLoc` (package LOCRUN)

Log: `QP_LOCRUN_log.md` §1.

`TwoRuns`: two completed runs `wRunC` (same `par`, same register parameters `W.par`, one oracle `D`),
each with the clock hypotheses `CRun` against its own formal run (`QPLRRun`), and RLV's two
conclusions between the formal runs (`iv`: `LocEq (K k)` at the clocks, `mid`: `LocEq (Km k)` after
the passes).

* `TwoRuns.loc`: `LocEq (K k)` between the two completed states (clause (iv) on the completed runs);
* `TwoRuns.birthLoc`: GLOC's `BirthLoc` at a birth of clock `k` present in both histories whose guard
  lies in `Km k` (the assignment facts come from `GuardSep.asg` inside `CClock.step`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS

namespace QPLR

open QLRun PX.FC

variable {L : ℕ}

/-- **The assigned items of a birth of clock `k` lie in a box containing its guard**, at the state
after the completed pass (from `GuardSep.asg` of `CClock.step`). -/
theorem asgIn_of_clock {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {k : ℕ}
    (hc : CClock par W D ω o Y0 F0 H K Km k) {c : PP.Iv × PP.Iv × PP.Iv} (hm : c ∈ H.trips k)
    (hB : (clip L c.2.1).Nonempty) {Kv : Finset (Fin L)} (hS : clip L c.2.2 ⊆ Kv) :
    QPGLoc.AsgIn W.P Kv (wPassC par W (wRunC par W D ω o Y0 F0 H k)) c.1 c.2.1 :=
  QPRLV2.AsgIn.mono (hc.step.gs.asg c hm hB) hS

/-- **`BirthLoc` from three values-relations on one box and the assignment on both sides.** -/
theorem birthLoc_chain {P P' : Params} {X X' Z Z' : GState L} {Kv : Finset (Fin L)} {C B : PP.Iv}
    (hW : LocEq Kv X Z) (hF : LocEq Kv Z Z') (hL : LocEq Kv X' Z') (a : QPGLoc.AsgIn P Kv X C B)
    (a' : QPGLoc.AsgIn P' Kv X' C B) : QPGLoc.BirthLoc P P' X X' C B := by
  obtain ⟨e, hv⟩ := locEq_trans hW (locEq_trans hF hL.symm)
  exact ⟨Kv, e, hv, a, a'⟩

section Two
variable (par : I1FRun.Params) (W W' : I1WRun.WPar) (D : Diag L) (ω ω' : Disorder) (o : ℤ)
  (Y0 Y0' : GState L) (H H' : I1Hist.Hist)

/-- **Two completed runs, each against its formal run, and the formal runs against each other**,
up to clock `N` (boxes `K k ⊇ Km k ⊇ K (k+1)`, shared). Non-vacuity: every field is a statement on
actual states of the runs; `iv`, `mid` are RLV's conclusions; for `H = H'`,
`W = W'`, `Y0 = Y0'` they hold by `LocEq.refl`. -/
structure TwoRuns (K Km : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  c : CRun par W D ω o Y0 I1Geom.reg0 H K Km N
  c' : CRun par W' D ω' o Y0' I1Geom.reg0 H' K Km N
  iv : ∀ k ≤ N, LocEq (K k) (fZ W D Y0 I1Geom.reg0 H k) (fZ W' D Y0' I1Geom.reg0 H' k)
  mid : ∀ k < N, LocEq (Km k) (I1JPass.gpassF W.P (fZ W D Y0 I1Geom.reg0 H k))
    (I1JPass.gpassF W'.P (fZ W' D Y0' I1Geom.reg0 H' k))

variable {par W W' D ω ω' o Y0 Y0' H H'}

/-- **Clause (iv) between the two completed runs.** -/
theorem TwoRuns.loc {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : TwoRuns par W W' D ω ω' o Y0 Y0' H H' K Km N) (k : ℕ) (hk : k ≤ N) :
    LocEq (K k) (wRunC par W D ω o Y0 I1Geom.reg0 H k).Y
      (wRunC par W' D ω' o Y0' I1Geom.reg0 H' k).Y :=
  locEq_trans (locC par W D ω o Y0 _ H h.c k hk)
    (locEq_trans (h.iv k hk) (locC par W' D ω' o Y0' _ H' h.c' k hk).symm)

/-- **GLOC's `BirthLoc`** at a birth `c` of clock `k < N` in both histories, with `B` meeting the
volume and the guard inside `Km k`. -/
theorem TwoRuns.birthLoc {K Km : ℕ → Finset (Fin L)} {N : ℕ}
    (h : TwoRuns par W W' D ω ω' o Y0 Y0' H H' K Km N) (k : ℕ) (hk : k < N)
    {c : PP.Iv × PP.Iv × PP.Iv} (hm : c ∈ H.trips k) (hm' : c ∈ H'.trips k)
    (hB : (clip L c.2.1).Nonempty) (hS : clip L c.2.2 ⊆ Km k) :
    QPGLoc.BirthLoc W.P W'.P (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k))
      (wPassC par W' (wRunC par W' D ω' o Y0' I1Geom.reg0 H' k)) c.1 c.2.1 :=
  birthLoc_chain (midC par W D ω o Y0 _ H h.c k hk) (h.mid k hk)
    (midC par W' D ω' o Y0' _ H' h.c' k hk)
    (asgIn_of_clock (h.c.clock k hk) hm hB hS) (asgIn_of_clock (h.c'.clock k hk) hm' hB hS)

end Two

end QPLR
