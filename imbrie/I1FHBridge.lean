import imbrie.FHTier2
import imbrie.I1NV
import imbrie.I1OpStep
import imbrie.I1OpRun

/-! # I1FHBridge · where the round's layers attach to the maintainer's formal run `FH*` (rebase R1, R-4)

Round `i1c`, rebase R1. Log `I1FH_rebase_log.md`. A leaf: no file imports it.

Upstream's formal run (`FHDefs`, `FHRun`, `FHTier1`, `FHTier2`, namespace `PX.FH`) and the round's
foundation (`I1Geom`, `I1Hist*`, `I1Op*`) act on the same Lean objects. After the rebase the round's
records and histories ARE upstream's; this file states the remaining identifications and attaches the
round's tier-3 headline to upstream's Lemma R.

1. **The same notions** (all `rfl`): the births of clock `j` of a history (`birthsAt_FH`:
   upstream's `Hist.trips`); the round's step datum is upstream's `opData` (`stepData_FH`);
   upstream's `stripW` forgets what the round's `strip` keeps (`stripW_strip_FH`: the clipped view of
   the cores).
2. **One step**: the round's `opStep` at the (ZN) pass is upstream's `opStep` after `stripW`
   (`opStep_FH`), with the cells and cores of the round's register after the step.
3. **The run**: from a start at PX clock `1`, along a history sorted by clock, the round's formal run
   `I1OpRun.formalRun` is upstream's `opRun` after `stripW`, and its register is upstream's `fRegFrom`
   (`formalRun_FH`); the history of `PX.RP.runStW` is upstream's `PX.FH.runHist` (`runHist_FH`); hence
   upstream's T2-2 at every clock `≤ n` along the `n`-step history is the `stripW` image of the round's
   `I1OpRun.agreement_runStW` (`lemmaR_of_agreement_FH`, proved from the round's theorem, not from
   upstream's).
4. **The headline** (`wRunT_rule_FH`): under the hypotheses of `I1WTRule.wRunT_rule'` (Theorem A for
   the corrected completed run `𝔚`, tier 3), the corrected run from the prefix at the rule's mask,
   driven by upstream's history of the rule's run `PX.FH.runHist` (`N` clocks), is at every clock
   `j ≤ N` upstream's formal run `PX.FH.opRun` after `stripW` (composed with upstream's T2-2
   `PX.FH.lemmaR`, gated by `SJ.rule_run_from_prefix`), its register is upstream's formal register
   `PX.FH.fReg` on `(cells, cores)`, and every current core has `χ_B = 1`. Upstream's `legal_lemmaR`
   (T2-4, at `SL.PSJ`) is not composed: `wRunT_rule'` needs `SB.Hyp`, which is not known at `PSJ`.
5. **Non-vacuity with a birth** (`nv_hist_FH`, `nv_wRunT_rule_FH`): at T10's sample (`I1NV`: `SJ.PJ`,
   `NVP.parP1`, the hard one-site sample `ωh`, `bpB`) every hypothesis of the headline holds
   (`I1NV.hyp_h`), upstream's history of the rule's run has the birth `([0,0], [-28,28], [-28,28])` at
   clock `0`, and the headline at clock `1` is about the state after it.

What is between this file and upstream's run: the round's objects carry more (the register with the
state, the clipped core view in `strip`, the completed run's labels and gates); every statement here
forgets that through `stripW` and `PX.FH.Reg.cc`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1FHBridge

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## 1. The same notions -/

/-- The births of clock `j` of a history are upstream's `Hist.trips`. -/
theorem birthsAt_FH (H : I1Hist.Hist) (j : ℕ) : birthsAt H j = PX.FH.Hist.trips H j := rfl

/-- Upstream's `stripW` forgets what the round's `strip` keeps (the clipped view of the cores). -/
theorem stripW_strip_FH (Y : GState L) : PX.FH.stripW (strip Y) = PX.FH.stripW Y := rfl

/-- The round's step datum is upstream's `opData` (both are `RP.ruleDataG` with the births and the
register supplied from outside). -/
theorem stepData_FH (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    stepData P D Z R' bs = PX.FH.opData P D Z bs (PX.FH.Reg.cc R') R' := rfl

/-! ## 2. One step -/

/-- **The round's `opStep` at the (ZN) pass is upstream's `opStep` after `stripW`**, with the cells and
cores of the round's register after the step. -/
theorem opStep_FH (P : PX.Params) (D : Diag L) (c : PP.StepCfg) (Y : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    PX.FH.stripW (opStep P D c (gpassZ P Y) F bs).1 =
      PX.FH.opStep P D bs (PX.FH.Reg.cc (commitBs c F bs)) Y := by
  show PX.FH.stripW (stepData P D (gpassZ P Y) (cc (commitBs c F bs)) bs).out =
    PX.FH.stripW (PX.FH.opData P D (gpassZ P Y) bs (PX.FH.Reg.cc (commitBs c F bs))
      (PX.FH.Reg.cc (commitBs c F bs)).toReg).out
  rw [stepData_FH]
  exact PX.FH.strip_opData P D _ _ _ _ _

/-! ## 3. The run -/

/-- The records of one clock act on `(cells, cores)` as upstream's `stepCC` of their triples. -/
theorem applyRecs_clock_FH (a : ℕ → ℕ) (j : ℕ) :
    ∀ (l : I1Hist.Hist) (y : PX.FH.CC), (∀ r ∈ l, r.k = j) →
      PX.FH.applyRecs a y l = PX.FH.stepCC (a j) y (l.map PX.FH.BirthRec.trip) := by
  intro l
  induction l with
  | nil => intro y _; rfl
  | cons r l ih =>
    intro y h
    have hr : r.k = j := h r List.mem_cons_self
    show PX.FH.applyRecs a (PX.FH.commitCC (a r.k) y r.B r.S) l =
      PX.FH.stepCC (a j) (PX.FH.commitCC (a j) y r.B r.S) (l.map PX.FH.BirthRec.trip)
    rw [hr]
    exact ih _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

/-- Upstream's formal register along a history sorted by clock: the records of clock `j` act after
those of the clocks `< j`. -/
theorem fRegFrom_succ_FH (a : ℕ → ℕ) (x0 : PX.FH.CC) {H : I1Hist.Hist}
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (j : ℕ) :
    PX.FH.fRegFrom a x0 H (j + 1) = PX.FH.stepCC (a j) (PX.FH.fRegFrom a x0 H j) (H.trips j) := by
  unfold PX.FH.fRegFrom PX.FH.Hist.before
  rw [filter_lt_succ hs j, PX.FH.applyRecs_append]
  exact applyRecs_clock_FH a j _ _ (fun r hr => by simpa using (List.mem_filter.1 hr).2)

/-- **The round's formal run is upstream's `opRun` after `stripW`**, and its register is upstream's
formal register `fRegFrom` on `(cells, cores)`: from a start at PX clock `1` (tags `FPar.ofReg par`),
the (ZN) pass, along any history sorted by clock. -/
theorem formalRun_FH (P : PX.Params) (par : PP.RegParams) (D : Diag L) (Y0 : GState L)
    (F0 : PP.Reg) (hk : Y0.st.k = 1) {H : I1Hist.Hist} (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) :
    ∀ j, PX.FH.stripW (formalRun P par D (gpassZ P) Y0 F0 H j).1 =
        PX.FH.opRun P D (PX.FH.FPar.ofReg par).a (PX.FH.stripW Y0) (PX.FH.Reg.cc F0) H j ∧
      PX.FH.Reg.cc (formalRun P par D (gpassZ P) Y0 F0 H j).2 =
        PX.FH.fRegFrom (PX.FH.FPar.ofReg par).a (PX.FH.Reg.cc F0) H j := by
  intro j
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    have e : PX.FH.Hist.before H 0 = [] := List.filter_eq_nil_iff.2 (fun r _ => by simp)
    show PX.FH.Reg.cc F0 = PX.FH.applyRecs _ _ (PX.FH.Hist.before H 0)
    rw [e]
    rfl
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hclk : cfg par (formalRun P par D (gpassZ P) Y0 F0 H j).1.st.k = par.cfg j := by
      rw [formalRun_clock P par D (gpassZ P) (fun _ => rfl) Y0 F0 H j, hk]
      exact (congrArg (cfg par) (Nat.add_comm 1 j)).trans (cfg_succ par j)
    have hreg : PX.FH.Reg.cc (commitBs (par.cfg j) (formalRun P par D (gpassZ P) Y0 F0 H j).2
        (birthsAt H j)) = PX.FH.fRegFrom (PX.FH.FPar.ofReg par).a (PX.FH.Reg.cc F0) H (j + 1) :=
      (commitBs_FH (par.cfg j) (birthsAt H j) _).trans
        ((congrArg (fun x => PX.FH.stepCC (par.cfg j).a x (birthsAt H j)) ih2).trans
          (fRegFrom_succ_FH (PX.FH.FPar.ofReg par).a (PX.FH.Reg.cc F0) hs j).symm)
    constructor
    · show PX.FH.stripW (opStep P D (cfg par (formalRun P par D (gpassZ P) Y0 F0 H j).1.st.k)
          (gpassZ P (formalRun P par D (gpassZ P) Y0 F0 H j).1)
          (formalRun P par D (gpassZ P) Y0 F0 H j).2 (birthsAt H j)).1 =
        PX.FH.opStep P D (H.trips j)
          (PX.FH.fRegFrom (PX.FH.FPar.ofReg par).a (PX.FH.Reg.cc F0) H (j + 1))
          (PX.FH.opRun P D (PX.FH.FPar.ofReg par).a (PX.FH.stripW Y0) (PX.FH.Reg.cc F0) H j)
      rw [hclk, opStep_FH, hreg, ← ih1, PX.FH.opStep_strip, birthsAt_FH]
    · show PX.FH.Reg.cc (cc (commitBs (cfg par (formalRun P par D (gpassZ P) Y0 F0 H j).1.st.k)
          (formalRun P par D (gpassZ P) Y0 F0 H j).2 (birthsAt H j))) =
        PX.FH.fRegFrom (PX.FH.FPar.ofReg par).a (PX.FH.Reg.cc F0) H (j + 1)
      rw [hclk]
      exact hreg

/-- **The history of the rule's run `PX.RP.runStW` is upstream's** `PX.FH.runHist`. -/
theorem runHist_FH (P : PX.Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg) :
    ∀ n, runHist P par (gpassZ P) gate (runStW P par D gate Y0 R0) n =
      PX.FH.runHist P par D gate Y0 R0 n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show runHist P par (gpassZ P) gate (runStW P par D gate Y0 R0) n ++
        recsAt n (runBs P par (gpassZ P) gate (runStW P par D gate Y0 R0) n) =
      PX.FH.histOf (fun i => (regLogG P par gate (gpassZ P) (runStW P par D gate Y0 R0 i).1
        (runStW P par D gate Y0 R0 i).2).2) n ++
        PX.FH.atClock n (PX.FH.birthsOf (regLogG P par gate (gpassZ P)
          (runStW P par D gate Y0 R0 n).1 (runStW P par D gate Y0 R0 n).2).2)
    rw [ih]
    rfl

/-- **Upstream's Lemma R (T2-2) is the `stripW` image of the round's agreement**: from a start at PX
clock `1`, if the rule's datum is gated at the steps `< n`, the state of the rule's run at every step
`j ≤ n`, with upstream's `stripW`, is upstream's formal run along upstream's `n`-step history of the
run, and the `(cells, cores)` of its register are upstream's formal register. Proved from the round's
`I1OpRun.agreement_runStW` with `formalRun_FH`, `runHist_FH` (not from `PX.FH.lemmaR`). -/
theorem lemmaR_of_agreement_FH (P : PX.Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg) (hk : Y0.st.k = 1) (n : ℕ)
    (hg : ∀ j < n, IsGated P (ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
      (runStW P par D gate Y0 R0 j).2)) :
    ∀ j ≤ n, PX.FH.stripW (runStW P par D gate Y0 R0 j).1 =
        PX.FH.opRun P D (PX.FH.FPar.ofReg par).a (PX.FH.stripW Y0) (PX.FH.Reg.cc R0)
          (PX.FH.runHist P par D gate Y0 R0 n) j ∧
      PX.FH.Reg.cc (runStW P par D gate Y0 R0 j).2 =
        PX.FH.fRegFrom (PX.FH.FPar.ofReg par).a (PX.FH.Reg.cc R0) (PX.FH.runHist P par D gate Y0 R0 n) j := by
  intro j hj
  have ha := agreement_runStW P par D gate Y0 R0 n hg j hj
  have hF := formalRun_FH P par D Y0 R0 hk
    (runHist_sorted P par (gpassZ P) gate (runStW P par D gate Y0 R0) n) j
  rw [runHist_FH] at hF
  have h1 : strip (runStW P par D gate Y0 R0 j).1 =
      (formalRun P par D (gpassZ P) Y0 R0
        (runHist P par (gpassZ P) gate (runStW P par D gate Y0 R0) n) j).1 := congrArg Prod.fst ha
  have h2 : cc (runStW P par D gate Y0 R0 j).2 =
      (formalRun P par D (gpassZ P) Y0 R0
        (runHist P par (gpassZ P) gate (runStW P par D gate Y0 R0) n) j).2 := congrArg Prod.snd ha
  rw [runHist_FH] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [← stripW_strip_FH, h1]
    exact hF.1
  · have e : PX.FH.Reg.cc (runStW P par D gate Y0 R0 j).2 =
        PX.FH.Reg.cc (cc (runStW P par D gate Y0 R0 j).2) := rfl
    rw [e, h2]
    exact hF.2

/-! ## 4. The headline: the corrected completed run against upstream's formal run -/

section Rule
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
  {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts) (h : SB.Hyp P par n C ω)
  (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
  (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (par' : I1FRun.Params)
include h hSm hK hϑ hτ hε

/-- **The corrected completed run `𝔚` at the rule's own history, against upstream's formal run**
(R-4; `I1WTRule.wRunT_rule'` composed with upstream's T2-2 `PX.FH.lemmaR`). Under the hypotheses of
`wRunT_rule'` (`SB.Hyp`, `Small`, `Compat`, `ϑ = 1` on `(−∞, 1/4]`, `τ_0 > 0`, `ε > 0`), the corrected
run `wRunPT` from the prefix at the rule's mask, driven by upstream's `N`-clock history of the rule's
run from `SB.start` (`PX.FH.runHist`, which is the round's `rH`), satisfies at every clock `j ≤ N`:
its state with upstream's `stripW` is upstream's formal run `PX.FH.opRun` from the stripped start and
the empty formal register, along the same history; its register is upstream's formal register
`PX.FH.fReg` on `(cells, cores)`; every current core has `χ_B = 1`. -/
theorem wRunT_rule_FH (j : ℕ) (hj : j ≤ N) :
    let Pr := RT.withRq bp P ω o
    let gate : GateRule L := ruleGate bp Pr ω o
    let Y0 := SB.start Pr n ω o L par plus
    let R0 := SB.startReg Pr n ω o L par
    PX.FH.stripW (I1WTRun.wRunPT par' (I1MRule.rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
        (PX.FH.runHist Pr par D gate Y0 R0 N) j).Y =
      PX.FH.opRun Pr D (PX.FH.FPar.ofReg par).a (PX.FH.stripW Y0) PX.FH.CC.empty
        (PX.FH.runHist Pr par D gate Y0 R0 N) j ∧
    PX.FH.Reg.cc (I1WTRun.wRunPT par' (I1MRule.rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
        (PX.FH.runHist Pr par D gate Y0 R0 N) j).F =
      PX.FH.fReg (PX.FH.FPar.ofReg par).a (PX.FH.runHist Pr par D gate Y0 R0 N) j ∧
    I1WAgree.AllOneSt (I1WTRun.wRunPT par' (I1MRule.rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
        (PX.FH.runHist Pr par D gate Y0 R0 N) j) := by
  intro Pr gate Y0 R0
  -- the round's tier-3 headline
  obtain ⟨hW, hone⟩ :=
    I1WTRule.wRunT_rule' (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' j hj
  have hH : I1MRule.rH bp P par n ω o plus D N = PX.FH.runHist Pr par D gate Y0 R0 N :=
    runHist_FH Pr par D gate Y0 R0 N
  rw [hH] at hW hone
  have hY : (I1WTRun.wRunPT par' (I1MRule.rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
      (PX.FH.runHist Pr par D gate Y0 R0 N) j).Y = strip (runStW Pr par D gate Y0 R0 j).1 :=
    (congrArg Prod.fst hW).symm
  have hF : (I1WTRun.wRunPT par' (I1MRule.rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
      (PX.FH.runHist Pr par D gate Y0 R0 N) j).F = cc (runStW Pr par D gate Y0 R0 j).2 :=
    (congrArg Prod.snd hW).symm
  -- gating along the rule's run, the start's clock and register
  have hg : ∀ i, IsGated Pr (ruleDataG Pr par D gate (gpassZ Pr) (runStW Pr par D gate Y0 R0 i).1
      (runStW Pr par D gate Y0 R0 i).2) :=
    fun i => (PX.SJ.rule_run_from_prefix (o := o) bp plus D θ0 K h hSm hK i).2.2.2.2.1
  have hk : Y0.st.k = 1 := (PX.SJ.rule_run_from_prefix (o := o) bp plus D θ0 K h hSm hK 0).1
  have hR0 : PX.FH.Reg.cc R0 = PX.FH.CC.empty := PX.FH.startReg_cc Pr n ω o L par
  have ha : (fun i => par.a (Y0.st.k + i)) = (PX.FH.FPar.ofReg par).a := by
    funext i
    rw [hk, Nat.add_comm]
    rfl
  -- upstream's runHist at `N` and at `j` agree below `j`
  have hbef : ∀ t ≤ j, (PX.FH.runHist Pr par D gate Y0 R0 N).before t =
      (PX.FH.runHist Pr par D gate Y0 R0 j).before t :=
    fun t ht => PX.FH.histOf_before_le _ t j ht N hj
  refine ⟨?_, ?_, hone⟩
  · -- composed with upstream's Lemma R (T2-2)
    rw [hY, stripW_strip_FH, PX.FH.lemmaR Pr par D gate Y0 R0 j (fun i _ => hg i), ha, hR0]
    exact (PX.FH.opRun_congr Pr D _ _ _ _ _ j hbef).symm
  · -- the register: the round's agreement and `formalRun_FH`
    rw [hF]
    have h2 := (lemmaR_of_agreement_FH Pr par D gate Y0 R0 hk N (fun i _ => hg i) j hj).2
    rw [hR0] at h2
    exact h2

end Rule

/-! ## 5. Non-vacuity of the headline, with a birth (T10's sample, `I1NV`) -/

/-- **Upstream's history of the rule's run has a birth** at T10's sample (`I1NV.nv_birth`): at `SJ.PJ`,
`NVP.parP1`, the hard one-site sample `ωh`, the box constants `bpB`, the record of clock `0` is
`([0,0], [-28,28], [-28,28])`. -/
theorem nv_hist_FH :
    PX.FH.Hist.trips (PX.FH.runHist (RT.withRq I1NV.bpB SJ.PJ I1NVGate.ωh 0) NVP.parP1 (Diag.spectral 1)
      (ruleGate I1NV.bpB (RT.withRq I1NV.bpB SJ.PJ I1NVGate.ωh 0) I1NVGate.ωh 0)
      (SB.start (RT.withRq I1NV.bpB SJ.PJ I1NVGate.ωh 0) SJ.nJ I1NVGate.ωh 0 1 NVP.parP1 0)
      (SB.startReg (RT.withRq I1NV.bpB SJ.PJ I1NVGate.ωh 0) SJ.nJ I1NVGate.ωh 0 1 NVP.parP1) 1) 0 =
      [(I1NVReg.I00, I1NVReg.B28, I1NVReg.B28)] := by
  rw [← runHist_FH, ← birthsAt_FH]
  exact I1NV.nv_birth.1

/-- **Every hypothesis of `wRunT_rule_FH` holds at that sample** (`I1NV.hyp_h`; `N = 1`,
`ϑ = I1FInst.theta0`, `par' = I1FInst.par0`, `τ_0 = 1/2`): at clock `1`, after the birth of
`nv_hist_FH`, the corrected run along upstream's history is upstream's formal run after `stripW`, its
register is upstream's formal register, and its gate is one. -/
theorem nv_wRunT_rule_FH :
    let Pr := RT.withRq I1NV.bpB SJ.PJ I1NVGate.ωh 0
    let gate : GateRule 1 := ruleGate I1NV.bpB Pr I1NVGate.ωh 0
    let Y0 := SB.start Pr SJ.nJ I1NVGate.ωh 0 1 NVP.parP1 0
    let R0 := SB.startReg Pr SJ.nJ I1NVGate.ωh 0 1 NVP.parP1
    (PX.FH.runHist Pr NVP.parP1 (Diag.spectral 1) gate Y0 R0 1).trips 0 =
        [(I1NVReg.I00, I1NVReg.B28, I1NVReg.B28)] ∧
      PX.FH.stripW (I1WTRun.wRunPT I1FInst.par0 (I1MRule.rW I1NV.bpB SJ.PJ NVP.parP1 I1NVGate.ωh 0 I1FInst.theta0)
          (Diag.spectral 1) SJ.nJ (SB.mask SJ.nJ I1NVGate.ωh) I1NVGate.ωh 0 0
          (PX.FH.runHist Pr NVP.parP1 (Diag.spectral 1) gate Y0 R0 1) 1).Y =
        PX.FH.opRun Pr (Diag.spectral 1) (PX.FH.FPar.ofReg NVP.parP1).a (PX.FH.stripW Y0) PX.FH.CC.empty
          (PX.FH.runHist Pr NVP.parP1 (Diag.spectral 1) gate Y0 R0 1) 1 ∧
      PX.FH.Reg.cc (I1WTRun.wRunPT I1FInst.par0 (I1MRule.rW I1NV.bpB SJ.PJ NVP.parP1 I1NVGate.ωh 0 I1FInst.theta0)
          (Diag.spectral 1) SJ.nJ (SB.mask SJ.nJ I1NVGate.ωh) I1NVGate.ωh 0 0
          (PX.FH.runHist Pr NVP.parP1 (Diag.spectral 1) gate Y0 R0 1) 1).F =
        PX.FH.fReg (PX.FH.FPar.ofReg NVP.parP1).a (PX.FH.runHist Pr NVP.parP1 (Diag.spectral 1) gate Y0 R0 1) 1 := by
  intro Pr gate Y0 R0
  have hW := wRunT_rule_FH (o := 0) I1NV.bpB (0 : MBL.Config 1) (Diag.spectral 1) RunInst.θ0
    RunInst.K0 I1NV.hyp_h.1 I1NV.hyp_h.2.1 I1NV.hyp_h.2.2.1 1 I1FInst.theta0 I1FInst.par0.ϑ_one
    (by norm_num [I1NV.bpB]) I1NV.hyp_h.2.2.2 I1FInst.par0 1 le_rfl
  exact ⟨nv_hist_FH, hW.1, hW.2.1⟩

end I1FHBridge
