import imbrie.I1WRun
import imbrie.I1ActGate
import imbrie.I1OpStep
import imbrie.I1OpRun

/-!
# I1WAgree: the completed formal run on the gated set (FR Lemma G) and along the rule's run (Theorem A)

Source: `imbrie/formal_run.md` (FR) §6.1: **Lemma G** ("if every birth of `H` has every gap of every
`K_B^η` at least `s_B` (in the formal run), then `𝔚_{H,μ}(ω) = Op^{ex}(H, μ; ω)`: every `χ_B = 1`,
`T_B` is the pinching …, `𝒯_k = 𝒫`, every completed plus state is pure"), **Theorem A** (b)–(d) (on
the actual run every gate is one and the actual state is the formal state of the actual history).
Log: `I1W_log.md`.

* `GapOK`, `Gated`: the hypothesis of Lemma G (`g_B > 0`, every gap of every block `≥ 2g_B = s_B`),
  read at the exact formal run `I1OpRun.formalRun` (FR's `Op^{ex}`).
* **`wRun_eq`** (Lemma G): on the gated set the completed run is the exact run `formalRun`,
  state and register, at every clock (in the working frame, hence in physical values), and every
  current core has `χ_B = 1`.
* **`wRun_rule`** (Theorem A, tier-3 part, composed with `I1OpStart.agreement_rule`): the rule's
  actual run from the prefix at the rule's window and gate, stripped, is the completed run `𝔚`
  from the prefix at the rule's mask and the run's own history, with every gate one. The gated
  condition is discharged by the gate of the rule (`I1ActGate.strongRegLog_gate`,
  `RP.ruleGate_pass`: every committed birth passed `gap ≥ r_{Q_B}ε^{κ_Ba} = 2g_B` and the mask
  clause `r_{Q_B} ≥ τ_0`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1WAgree

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun

variable {L : ℕ}

/-! ## Agreement on the gated set (FR Lemma G) -/

/-- Every current core of a state has gate one. -/
abbrev AllOneSt (x : WSt L) : Prop := I1WPrim.AllOne (I1WPrim.coreUnits (L := L) x.F x.gt)

/-- **The gated condition of a birth** (FR Lemma G's hypothesis, at one birth): `g_B > 0` and every
gap of every block of `K_B` is `≥ 2g_B = s_B`. -/
def GapOK (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) (q : PP.Iv × PP.Iv × PP.Iv) : Prop :=
  0 < gB W ω o L Z.st.k q.2.2 ∧
    ∀ y a a', a ≠ a' → 2 * gB W ω o L Z.st.k q.2.2 ≤
      |lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) y a -
        lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) y a'|

/-- **The gated set** of a history: every birth of every clock satisfies `GapOK` at the state after
the weak pass of the exact formal run (`I1OpRun.formalRun`, FR's `Op^{ex}`). -/
def Gated (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) : Prop :=
  ∀ j, ∀ q ∈ birthsAt H j,
    GapOK W ω o (gpassZ W.P (formalRun W.P W.par D (gpassZ W.P) Y0 F0 H j).1) q

theorem birthGate_one {W : WPar} (hϑ : ∀ s, s ≤ 1 / 4 → W.ϑ s = 1) {ω : Disorder} {o : ℤ}
    {Z : GState L} {q : PP.Iv × PP.Iv × PP.Iv} (h : GapOK W ω o Z q) :
    (birthGate W ω o Z q).1 = 1 :=
  gateOf_eq_one hϑ h.1 h.2

/-- **(Gap′)**: every birth of `H` has gate one (`χ_B = 1`) at the state after the weak pass of the
exact formal run. It is what the proof of Lemma G uses (`i1z_leftovers.md` Proposition G: "The proof
uses (Gap) only through (Gap′)"); it is weaker than `Gated`. -/
def GatedOne (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) : Prop :=
  ∀ j, ∀ q ∈ birthsAt H j,
    (birthGate W ω o (gpassZ W.P (formalRun W.P W.par D (gpassZ W.P) Y0 F0 H j).1) q).1 = 1

/-- (Gap) gives (Gap′) (`I1Gate.gate_eq_one`, `p_B` of IS (G)). -/
theorem gatedOne_of_gated {W : WPar} (hϑ : ∀ s, s ≤ 1 / 4 → W.ϑ s = 1) {D : Diag L}
    {ω : Disorder} {o : ℤ} {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist}
    (hG : Gated W D ω o Y0 F0 H) : GatedOne W D ω o Y0 F0 H :=
  fun j q hq => birthGate_one hϑ (hG j q hq)

/-- A core after the commits of `bs` was a core before, or is the core of one of the births. -/
theorem mem_cores_commitBs (c : PP.StepCfg) :
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (F : PP.Reg) (P : PP.Core),
      P ∈ (commitBs c F bs).cores → P ∈ F.cores ∨ ∃ q ∈ bs, P.iv = q.2.1 := by
  intro bs
  induction bs with
  | nil => intro F P h; exact Or.inl h
  | cons q bs ih =>
    intro F P h
    rcases ih (F.commitOne c q.1 q.2.1 q.2.2) P h with h1 | ⟨q', hq', he⟩
    · simp only [PP.Reg.commitOne, List.mem_append, List.mem_filter, List.mem_singleton] at h1
      rcases h1 with ⟨h1, -⟩ | rfl
      · exact Or.inl h1
      · exact Or.inr ⟨q, List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨q', List.mem_cons_of_mem _ hq', he⟩

theorem setGates_of_not_mem (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) :
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (gt : PP.Iv → ℝ × ℝ) (key : PP.Iv),
      (∀ q ∈ bs, q.2.1 ≠ key) → setGates W ω o Z gt bs key = gt key := by
  intro bs
  induction bs with
  | nil => intro gt key _; rfl
  | cons q bs ih =>
    intro gt key h
    show setGates W ω o Z (Function.update gt q.2.1 (birthGate W ω o Z q)) bs key = gt key
    rw [ih _ key (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')),
      Function.update_of_ne (h q List.mem_cons_self).symm]

theorem setGates_of_mem (W : WPar) (ω : Disorder) (o : ℤ) (Z : GState L) :
    ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (gt : PP.Iv → ℝ × ℝ) (key : PP.Iv),
      (∃ q ∈ bs, q.2.1 = key) → ∃ q ∈ bs, setGates W ω o Z gt bs key = birthGate W ω o Z q := by
  intro bs
  induction bs with
  | nil => intro gt key h; obtain ⟨q, hq, -⟩ := h; exact absurd hq List.not_mem_nil
  | cons q bs ih =>
    intro gt key h
    show ∃ q' ∈ q :: bs,
      setGates W ω o Z (Function.update gt q.2.1 (birthGate W ω o Z q)) bs key = birthGate W ω o Z q'
    by_cases hb : ∃ q' ∈ bs, q'.2.1 = key
    · obtain ⟨q', hq', he⟩ := ih _ key hb
      exact ⟨q', List.mem_cons_of_mem _ hq', he⟩
    · push Not at hb
      refine ⟨q, List.mem_cons_self, ?_⟩
      rw [setGates_of_not_mem W ω o Z bs _ key hb]
      obtain ⟨q0, hq0, he⟩ := h
      rcases List.mem_cons.mp hq0 with rfl | hq0
      · rw [← he, Function.update_self]
      · exact absurd he (hb q0 hq0)

/-- **FR Lemma G for the completed run, under (Gap′)** (Theorem A's tier-3 step). If every birth of
`H` has gate one at the exact formal run (`GatedOne`), then at every clock the completed formal run
`𝔚` is the exact formal run `I1OpRun.formalRun` (state and formal register, in the working frame,
hence in physical values), and every current core has `χ_B = 1`. Hypotheses, named for comparison
with `i1z_leftovers.md` §6: (W-start) the start has no core; (W-Gap′) `GatedOne`. Not used: (A1)–(A5),
`ω ∈ 𝔇_μ`, the frame conditions (F-a)–(F-c), the order of `D`, the admission test (both sides are
the same Lean objects in the same frame with the same `D`). -/
theorem wRun_eq_one {W : WPar} (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (hF0 : (cc F0).cores = []) (H : I1Hist.Hist)
    (hG : GatedOne W D ω o Y0 F0 H) :
    ∀ j, (wRun W D ω o Y0 F0 H j).Y = (formalRun W.P W.par D (gpassZ W.P) Y0 F0 H j).1 ∧
      (wRun W D ω o Y0 F0 H j).F = (formalRun W.P W.par D (gpassZ W.P) Y0 F0 H j).2 ∧
      AllOneSt (wRun W D ω o Y0 F0 H j) := by
  intro j
  induction j with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    show ∀ u ∈ I1WPrim.coreUnits (L := L) (cc F0) _, u.2 = 1
    intro u hu
    simp only [I1WPrim.coreUnits, hF0, List.map_nil] at hu
    exact absurd hu List.not_mem_nil
  | succ j ih =>
    obtain ⟨hY, hF, h1⟩ := ih
    set x := wRun W D ω o Y0 F0 H j with hx
    have hpass : wPass W x = gpassZ W.P (formalRun W.P W.par D (gpassZ W.P) Y0 F0 H j).1 := by
      unfold wPass
      rw [I1WPrim.cpassZ_allOne W.P h1, hY]
    have hstep : opStep W.P D (cfg W.par x.Y.st.k) (wPass W x) x.F (birthsAt H j) =
        formalRun W.P W.par D (gpassZ W.P) Y0 F0 H (j + 1) := by
      rw [formalRun_succ, hpass, hY, hF]
      rfl
    refine ⟨congrArg Prod.fst hstep, congrArg Prod.snd hstep, ?_⟩
    show ∀ u ∈ I1WPrim.coreUnits (L := L) (wRun W D ω o Y0 F0 H (j + 1)).F
      (wRun W D ω o Y0 F0 H (j + 1)).gt, u.2 = 1
    intro u hu
    simp only [I1WPrim.coreUnits, wRun_succ, wStep, List.mem_map] at hu
    obtain ⟨c, hc, rfl⟩ := hu
    rw [← hx] at hc ⊢
    show (setGates W ω o (wPass W x) x.gt (birthsAt H j) c.iv).1 = 1
    by_cases hnew : ∃ q ∈ birthsAt H j, q.2.1 = c.iv
    · obtain ⟨q, hq, he⟩ := setGates_of_mem W ω o (wPass W x) (birthsAt H j) x.gt c.iv hnew
      rw [he, hpass]
      exact hG j q hq
    · push Not at hnew
      rw [setGates_of_not_mem W ω o (wPass W x) (birthsAt H j) x.gt c.iv hnew]
      have hc' : c ∈ (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cores := hc
      rcases mem_cores_commitBs _ _ _ c hc' with hold | ⟨q, hq, he⟩
      · exact h1 _ (List.mem_map.mpr ⟨c, hold, rfl⟩)
      · exact absurd he.symm (hnew q hq)

/-- **FR Lemma G for the completed run** (Proposition G of `i1z_leftovers.md` §6, in Lean on the Lean
objects). If every birth of `H` is gated (`Gated`, = (Gap) at the exact run: `g_B > 0` and every gap
of every block `≥ 2g_B`), then at every clock `𝔚` is the exact formal run and every current core has
`χ_B = 1`. Hypotheses: (W-ϑ) `ϑ = 1` on `(−∞, 1/4]`; (W-start); (W-Gap) `Gated`. -/
theorem wRun_eq {W : WPar} (hϑ : ∀ s, s ≤ 1 / 4 → W.ϑ s = 1) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (hF0 : (cc F0).cores = []) (H : I1Hist.Hist)
    (hG : Gated W D ω o Y0 F0 H) :
    ∀ j, (wRun W D ω o Y0 F0 H j).Y = (formalRun W.P W.par D (gpassZ W.P) Y0 F0 H j).1 ∧
      (wRun W D ω o Y0 F0 H j).F = (formalRun W.P W.par D (gpassZ W.P) Y0 F0 H j).2 ∧
      AllOneSt (wRun W D ω o Y0 F0 H j) :=
  wRun_eq_one D ω o Y0 F0 hF0 H (gatedOne_of_gated hϑ hG)

/-! ## The rule's run is the completed formal run at its own history (Theorem A) -/

/-- The births of the register step carry the oracle's guard. -/
theorem births_guard (c : PP.StepCfg) (or : PP.Oracle) (R : PP.Reg)
    {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ births (PP.strongRegLog c or R).2) :
    q.2.2 = or.guard q.2.1 := by
  obtain ⟨Rl, mid, cs, hlog, hmid, -⟩ := I1Hist.strongRegLog_spec c or R
  rw [hlog, births_append, births_nobirth mid hmid, List.nil_append, births_commit] at hq
  obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
  rfl

/-- `ε^x > 0`. -/
theorem eps_pow_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < ε ^ x := Real.rpow_pos_of_pos hε x

/-- A birth of the rule's step satisfies `GapOK` at the state after the pass (the gate passed at
the threshold `s_B = 2 g_B`, and the mask clause gives `r_{Q_B} ≥ τ_0 > 0`). -/
theorem gapOK_rule_step (bp : BoxPar) (P : PX.Params) (par : PP.RegParams) (ϑ : ℝ → ℝ)
    (ω : Disorder) (o : ℤ) (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (Y : GState L) (R : PP.Reg)
    {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ bsG P par (ruleGate bp P ω o) (gpassZ P) Y R) :
    GapOK ⟨P, par, bp, ϑ⟩ ω o (gpassZ P Y) q := by
  have hmem : q ∈ births (PP.strongRegLog (cfg par Y.st.k)
      (oracleG P (ruleGate bp P ω o) (gpassZ P) Y R) R).2 := hq
  have hgate := I1ActGate.strongRegLog_gate _ _ _ q.1 q.2.1 q.2.2 (I1ActGate.mem_births hmem)
  have hS := births_guard _ _ _ hmem
  rw [oracleG_eq] at hgate hS
  obtain ⟨hrad, hgap⟩ := ruleGate_pass bp P hτ.le hgate
  have hS' : q.2.2 = guardIv (gpassZ P Y) R q.2.1 := hS
  have hbox : boxS bp P o L (gpassZ P Y).st.k q.2.2 = boxB bp P o (gpassZ P Y) R q.2.1 := by
    rw [hS']
    rfl
  have h2g : 2 * gB ⟨P, par, bp, ϑ⟩ ω o L (gpassZ P Y).st.k q.2.2 =
      thrB bp P ω o (gpassZ P Y) R q.2.1 := by
    unfold gB thrB
    simp only
    rw [hbox]
    ring
  refine ⟨?_, fun y a a' haa => ?_⟩
  · have h1 : 0 < thrB bp P ω o (gpassZ P Y) R q.2.1 :=
      mul_pos (lt_of_lt_of_le hτ hrad) (eps_pow_pos hε _)
    linarith
  · rw [h2g]
    obtain ⟨hh, hgap'⟩ := hgap (ctxOut (clip L q.2.1) (clip L q.2.2) y)
    have hl : lam (birthOp P (gpassZ P Y) q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) y =
        hh.eigenvalues := by
      unfold lam
      simp only [hh, ↓reduceDIte]
    rw [hl]
    exact hgap' a a' haa

/-- **Theorem A for the completed run, from the prefix, at the rule's window and gate.** Under the
hypotheses of `SJ.rule_run_from_prefix` (as in `I1OpStart.agreement_rule`), with `τ_0 > 0`, `ε > 0`
and a gate function `ϑ = 1` on `(−∞, 1/4]`: at every step `j ≤ N` the rule's actual run, stripped, is
the completed formal run `𝔚` from the prefix at the rule's mask and the run's own history, and
every current core of `𝔚` has `χ_B = 1`. -/
theorem wRun_rule (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Birth.Stage.Numerics} {C : ℝ}
    {ω : Disorder} {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts)
    (h : SB.Hyp P par n C ω) (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ)
    (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1) (hτ : 0 < bp.τ0) (hε : 0 < P.ε) :
    ∀ j ≤ N,
      stripPair (runStW (RT.withRq bp P ω o) par D (ruleGate bp (RT.withRq bp P ω o) ω o)
          (SB.start (RT.withRq bp P ω o) n ω o L par plus)
          (SB.startReg (RT.withRq bp P ω o) n ω o L par) j) =
        ((wRunP ⟨RT.withRq bp P ω o, par, bp, ϑ⟩ D n (SB.mask n ω) ω o plus
            (runHist (RT.withRq bp P ω o) par (gpassZ (RT.withRq bp P ω o))
              (ruleGate bp (RT.withRq bp P ω o) ω o)
              (runStW (RT.withRq bp P ω o) par D (ruleGate bp (RT.withRq bp P ω o) ω o)
                (SB.start (RT.withRq bp P ω o) n ω o L par plus)
                (SB.startReg (RT.withRq bp P ω o) n ω o L par)) N) j).Y,
          (wRunP ⟨RT.withRq bp P ω o, par, bp, ϑ⟩ D n (SB.mask n ω) ω o plus
            (runHist (RT.withRq bp P ω o) par (gpassZ (RT.withRq bp P ω o))
              (ruleGate bp (RT.withRq bp P ω o) ω o)
              (runStW (RT.withRq bp P ω o) par D (ruleGate bp (RT.withRq bp P ω o) ω o)
                (SB.start (RT.withRq bp P ω o) n ω o L par plus)
                (SB.startReg (RT.withRq bp P ω o) n ω o L par)) N) j).F) ∧
      AllOneSt (wRunP ⟨RT.withRq bp P ω o, par, bp, ϑ⟩ D n (SB.mask n ω) ω o plus
            (runHist (RT.withRq bp P ω o) par (gpassZ (RT.withRq bp P ω o))
              (ruleGate bp (RT.withRq bp P ω o) ω o)
              (runStW (RT.withRq bp P ω o) par D (ruleGate bp (RT.withRq bp P ω o) ω o)
                (SB.start (RT.withRq bp P ω o) n ω o L par plus)
                (SB.startReg (RT.withRq bp P ω o) n ω o L par)) N) j) := by
  set Pr := RT.withRq bp P ω o with hPr
  set gate : GateRule L := ruleGate bp Pr ω o with hgate
  set X := runStW Pr par D gate (SB.start Pr n ω o L par plus) (SB.startReg Pr n ω o L par)
    with hX
  set H := runHist Pr par (gpassZ Pr) gate X N with hH
  set W : WPar := ⟨Pr, par, bp, ϑ⟩ with hW
  have hA := I1OpStart.agreement_rule bp (o := o) plus D θ0 K h hSm hK N
  have hG : Gated W D ω o (I1OpStart.fstart Pr n ω o L (SB.mask n ω) plus) I1Geom.reg0 H := by
    intro j q hq
    rcases Nat.lt_or_ge j N with hj | hj
    · rw [hH, birthsAt_runHist Pr par (gpassZ Pr) gate X N j hj] at hq
      have hj' := hA j hj.le
      have hf : (formalRun Pr par D (gpassZ Pr) (I1OpStart.fstart Pr n ω o L (SB.mask n ω) plus)
          I1Geom.reg0 H j).1 = strip (X j).1 := (congrArg Prod.fst hj').symm
      show GapOK W ω o (gpassZ Pr (formalRun Pr par D (gpassZ Pr)
        (I1OpStart.fstart Pr n ω o L (SB.mask n ω) plus) I1Geom.reg0 H j).1) q
      rw [hf, strip_gpassZ]
      exact gapOK_rule_step bp Pr par ϑ ω o hτ hε (X j).1 (X j).2 hq
    · have hnil : birthsAt H j = [] :=
        birthsAt_of_lt fun β hβ => lt_of_lt_of_le (runHist_clock Pr par (gpassZ Pr) gate X N β hβ) hj
      rw [hnil] at hq
      exact absurd hq List.not_mem_nil
  have hE := wRun_eq (W := W) hϑ D ω o (I1OpStart.fstart Pr n ω o L (SB.mask n ω) plus) I1Geom.reg0 rfl H hG
  intro j hj
  obtain ⟨h1, h2, h3⟩ := hE j
  refine ⟨?_, h3⟩
  rw [hA j hj]
  exact Prod.ext h1.symm h2.symm

end I1WAgree
