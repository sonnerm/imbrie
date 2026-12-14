import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2RL
import imbrie.QPBXMEx
import imbrie.QXFinal
import imbrie.QPConstExT2
import imbrie.QPBXMProv

/-! # QUDelRun · the canonical run on cap-failure samples: gated steps, no fallback, gates one

Round QA against upstream (2026-12-07), worker QUDel. Log: `imbrie/QU_DEL_log.md`.

**The flag** (`BX_workorder.md` §2.6, DEL, "FLAG (risk 1)"): `CapFail` does not mention gates, so
the deletion step takes `LegalRunHyp` as an input, and "the `else` (fallback) branch of `safeDataZ`
must be shown unused on the CapFail samples" (the same `safeDataZ` fallback is listed open for
`prin.val`).

**Answer: the fallback is never taken, at any clock, on any unit-box sample, under `LegalRunHyp`.**
A cap failure carries the unit box (`CapFail`'s first clause). No property of the cap failure beyond
the unit box is used, and no counterexample exists: `FC.rule_run_legalY_of` (T1 for general
parameters) already gives `IsGated` of the rule's data and `safeDataZ = ruleDataG` at every clock of
the canonical run from `startY`. This file states that, together with the other run facts the BX
ladder reads, ONCE, as the structure `RunFacts T F γ L ω`:

* `unit`, `clock`, `ginv`, `rinv`, `wfreg`, `hard` (a hard site in every booking), `win` (the
  window of the shared pass is the rule's `thrG`);
* `gated`, `safe`, `next`: the rule's step `ruleStep` is gated, it is the step taken (`takenStep`,
  i.e. `safeDataZ`), and the next state is its output;
* `noRef`: no record is refused;
* `st_eq`, `allOne`, `gap`: Theorem A (`QPT2RL.runAt_st_eq_fullRun`): the actual state after `k`
  steps is the state of the completed formal run at the full data (`QPT2RL.fullRun`, horizon
  `N ≥ k`), every current core of that run has gate one, and every birth of the actual history
  passes `GapOK` there (`QPT1Cover.gapOK_hA`).

Headlines: `runFacts` (from `LegalRunHyp`, `ϑ = 1` on `(−∞, 1/4]`, `0 < τ₀`, `UnitBox ω`),
`runFacts_of_capFail` (the unit box from `CapFail`), `runFacts_FX` (at upstream's family `FX ρ₀ εx`
on its range, no hypothesis but the unit box; `QXFinal3.F3 P q` and `T3 P q` are instances of
`FX` and `T2of`, so it applies there verbatim). For the expansions of `QPBXMEx` and the provenance of
`QPBXMProv`: `exAt_succ_heq`, `provAt_succ_heq` (the step of `exAt`/`provAt` at clock `k` is the
rule's step, as a heterogeneous equality because the index types of the state depend on the step).

**Local samples** (for RL, Types I and II): `unitBox_ext` (the extension `ext Q ω` of a unit sample
is a unit sample: off `Q` its blocks are `(0, 1, 0)`), `unitBox_ofSample` (a local input with unit
blocks on `Q`), hence `runFacts_ext`, `runFacts_ext_of_capFail`, `runFacts_ofSample`: the fallback
of `safeDataZ` is never taken along the rule's run at a local sample either (upstream's RLV2 log §2
item 3 and RLCOV log §4 item 3 list this as open). -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2RL QPT2Cover

namespace QUDelRun

/-! ## The two step data of the canonical run -/

/-- **The rule's strong step** at clock `k` of the canonical run (the gated branch of
`safeDataZ`). -/
abbrev ruleStep (F : RuleFam) (γ : ℝ) (ω : Disorder) (L k : ℕ) :
    GData (gpassZ (F.Pr γ ω) (F.runAt γ ω L k).1) :=
  ruleDataG (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (gpassZ (F.Pr γ ω)) (F.runAt γ ω L k).1
    (F.runAt γ ω L k).2

/-- **The step data the canonical run takes** at clock `k`: `safeDataZ`, the rule's step if it is
gated, else the fallback. -/
abbrev takenStep (F : RuleFam) (γ : ℝ) (ω : Disorder) (L k : ℕ) :
    GData (gpassZ (F.Pr γ ω) (F.runAt γ ω L k).1) :=
  safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) (F.runAt γ ω L k).1 (F.runAt γ ω L k).2

/-- The step taken is `safeDataZ` (definitional; the first component of `RP.runStW`). -/
theorem runAt_succ (F : RuleFam) (γ : ℝ) (ω : Disorder) (L k : ℕ) :
    (F.runAt γ ω L (k + 1)).1 = (takenStep F γ ω L k).out := rfl

/-! ## The run facts -/

/-- **The facts of the canonical run that the BX ladder reads** (DEL, REC, WEIGHT; RLV, GLOC), on
one sample `ω`, at every clock. -/
structure RunFacts (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) : Prop where
  /-- the sample is in the unit box (from `CapFail`) -/
  unit : AJGood.UnitBox ω
  /-- after `k` steps the PX clock is `k + 1` -/
  clock : ∀ k, (F.runAt γ ω L k).1.st.k = k + 1
  /-- the state invariant `GInv` -/
  ginv : ∀ k, GInv (F.Pr γ ω) ω 0 (F.runAt γ ω L k).1
  /-- the register invariant `RInv` -/
  rinv : ∀ k, RInv F.par (F.runAt γ ω L k).1 (F.runAt γ ω L k).2
  /-- the register is well formed -/
  wfreg : ∀ k, PP.WFReg F.par k (F.runAt γ ω L k).2
  /-- a hard site in every booking (the `HardInv` of the rule, `RT.HardBooked`) -/
  hard : ∀ k, RT.HardBooked (F.n γ).τ0 ω 0 (F.runAt γ ω L k).1.st
  /-- the window of the shared pass is the rule's `thrG = r_{Q_g} ε^{κ p_g}` -/
  win : ∀ k (i : (F.runAt γ ω L k).1.st.ord.idx),
    Weak.win (F.Pr γ ω) (F.runAt γ ω L k).1.st i =
      thrG F.bp (F.P γ) ω 0 (F.runAt γ ω L k).2 (F.runAt γ ω L k).1.st i
  /-- **the rule's step is gated** at every clock -/
  gated : ∀ k, IsGated (F.Pr γ ω) (ruleStep F γ ω L k)
  /-- **the fallback branch is never taken**: the step taken is the rule's step -/
  safe : ∀ k, takenStep F γ ω L k = ruleStep F γ ω L k
  /-- the next state is the output of the rule's step -/
  next : ∀ k, (F.runAt γ ω L (k + 1)).1 = (ruleStep F γ ω L k).out
  /-- no record is refused (Theorem NR) -/
  noRef : ∀ k (i : (F.runAt γ ω L k).1.st.ord.idx),
    ¬ Weak.IsLong (F.Pr γ ω) (F.runAt γ ω L k).1.st i
  /-- **Theorem A**: the actual state is the completed formal run's state at the full data -/
  st_eq : ∀ N k, k ≤ N → (F.runAt γ ω L k).1.st = (fullRun T F γ L ω N k).Y.st
  /-- **gates one**: every current core of the completed formal run at the full data has gate one -/
  allOne : ∀ N k, k ≤ N → I1WAgree.AllOneSt (fullRun T F γ L ω N k)
  /-- every birth of the actual history passes its gap test in the completed run at the full data -/
  gap : ∀ N k, ∀ q ∈ I1OpRun.birthsAt (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) N) k,
    I1WAgree.GapOK (wpar T F γ ω) ω 0 (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω N k)) q

variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- **The run facts on every unit-box sample** under `LegalRunHyp`, `ϑ = 1` on `(−∞, 1/4]`,
`0 < τ₀`. In particular the fallback branch of `safeDataZ` is never taken. -/
theorem runFacts {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {L : ℕ} {ω : Disorder}
    (hω : AJGood.UnitBox ω) : RunFacts T F γ L ω := by
  have hR := FC.rule_run_legalY_of h F.bp ω hω 0 (F.plus L) (F.D L)
  have hsafe : ∀ k, takenStep F γ ω L k = ruleStep F γ ω L k := fun k =>
    (hR.1 k).1.1.2.2.2.2.2.1
  refine ⟨hω, fun k => (hR.1 k).1.1.1, fun k => (hR.1 k).1.1.2.1, fun k => (hR.1 k).1.1.2.2.1,
    fun k => (hR.1 k).1.1.2.2.2.1, fun k => (hR.1 k).1.2.2, fun k => (hR.1 k).1.1.2.2.2.2.2.2,
    fun k => (hR.1 k).1.1.2.2.2.2.1, hsafe, fun k => ?_, fun k i => (hR.1 k).2.2.1 i,
    fun N k hk => (runAt_st_eq_fullRun (T := T) h hϑ hτ hω N k hk).1,
    fun N k hk => (runAt_st_eq_fullRun (T := T) h hϑ hτ hω N k hk).2, fun N k q hq => ?_⟩
  · rw [runAt_succ, hsafe k]
  · have hNR : ∀ i' < N, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
        (FC.rXY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
      fun i' hi' => FC.noRefRun_of h F.bp ω hω (F.plus L) (F.D L) N i' hi'
    exact QPT1Cover.gapOK_hA F.bp (F.plus L) (F.D L) θ0 K (h.hypY hω) h.small_θ h.compat N T.ϑ
      hϑ hτ h.valid.ε_pos T.fp hNR k q hq

/-- **On every cap-failure sample** (DEL's flag): the unit box is the first clause of `CapFail`. -/
theorem runFacts_of_capFail {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) :
    RunFacts T F γ L ω :=
  runFacts h hϑ hτ hf.1

/-- **At upstream's family `FX ρ₀ εx` on its range**, for every Type II parameter `T2of ρ₀ fp E_enc`
(the form of `QXFinal3.F3 P q`, `T3 P q`): no hypothesis but the unit box. -/
theorem runFacts_FX {ρ0 : ℝ≥0} {εx : ℝ} (hγ : (QXFinal.FX ρ0 εx).InRange γ) (fp : I1FRun.Params)
    (Eenc : ℝ) {L : ℕ} {ω : Disorder} (hω : AJGood.UnitBox ω) :
    RunFacts (QPConstEx.T2of ρ0 fp Eenc) (QXFinal.FX ρ0 εx) γ L ω :=
  runFacts (QXFinal.legal_X ρ0 hγ) (QPConstEx.T2of_ϑ_one ρ0 fp Eenc) (QPConstEx.τT_pos ρ0) hω

/-- **The same at a cap failure at `FX`.** -/
theorem runFacts_FX_of_capFail {ρ0 : ℝ≥0} {εx : ℝ} (hγ : (QXFinal.FX ρ0 εx).InRange γ)
    (fp : I1FRun.Params) (Eenc : ℝ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal.FX ρ0 εx) γ ω L j).ord.idx} {t : ShellIx (St (QXFinal.FX ρ0 εx) γ ω L j).aIdx}
    (hf : CapFail (QXFinal.FX ρ0 εx) γ L ω j i t) :
    RunFacts (QPConstEx.T2of ρ0 fp Eenc) (QXFinal.FX ρ0 εx) γ L ω :=
  runFacts_FX hγ fp Eenc hf.1

/-! ## The expressions and the provenance follow the rule's step -/

/-- **`exAt` at clock `k + 1` is the rule's step of `exAt` at clock `k`** (heterogeneous: the index
types of the state after the step are those of the step data). -/
theorem exAt_succ_heq {L : ℕ} {ω : Disorder} (R : RunFacts T F γ L ω) (k : ℕ) :
    HEq (QPBXM.exAt F γ ω L (k + 1))
      (((QPBXM.exAt F γ ω L k).pass (F.Pr γ ω)).step (ruleStep F γ ω L k)) := by
  have e : QPBXM.exAt F γ ω L (k + 1) =
      ((QPBXM.exAt F γ ω L k).pass (F.Pr γ ω)).step (takenStep F γ ω L k) := rfl
  rw [e]
  exact congr_arg_heq (fun g => ((QPBXM.exAt F γ ω L k).pass (F.Pr γ ω)).step g) (R.safe k)

/-- **`provAt` at clock `k + 1` is the rule's step of `provAt` at clock `k`.** -/
theorem provAt_succ_heq {L : ℕ} {ω : Disorder} (R : RunFacts T F γ L ω) (k : ℕ) :
    HEq (QPBXM.provAt F γ ω L (k + 1))
      (((QPBXM.provAt F γ ω L k).pass (F.Pr γ ω)).step (ruleStep F γ ω L k)) := by
  have e : QPBXM.provAt F γ ω L (k + 1) =
      ((QPBXM.provAt F γ ω L k).pass (F.Pr γ ω)).step (takenStep F γ ω L k) := rfl
  rw [e]
  exact congr_arg_heq (fun g => ((QPBXM.provAt F γ ω L k).pass (F.Pr γ ω)).step g) (R.safe k)

/-! ## Local samples are unit samples: the facts at `ext Q ω` and at local inputs

Lemma RL compares the run at the sample with runs at local samples (`ext Q ω` for Type II,
`ofBox e x = ofSample (box e) x` for Type I). Upstream's RLV2 log (§2 item 3) and RLCOV log (§4
item 3) list "the `safeDataZ` fallback excluded for `ext Q ω`" as open, because it is excluded only
under `UnitBox`, "not known for `ext Q ω` off `Q`". It is known: off `Q` every block of a local
sample is `(0, 1, 0)`. So the run facts hold at every local sample of a unit sample. -/

/-- **A local input with unit blocks on `Q` is a unit sample** (off `Q` the blocks are
`(0, 1, 0)`). -/
theorem unitBox_ofSample (Q : Finset ℤ) (x : crd Q → ℝ)
    (hx : ∀ z ∈ Q, QPCyl.BlockUnit (ofSample Q x) z) : AJGood.UnitBox (ofSample Q x) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩ <;> by_cases hz : z ∈ Q
  · exact (hx z hz).2.1
  · simp [ofSample, transverse, hz]
  · exact (hx z hz).1
  · simp [ofSample, field, hz]
  · exact (hx z hz).2.2
  · simp [ofSample, bond, hz]

/-- **The extension of a unit sample is a unit sample.** -/
theorem unitBox_ext (Q : Finset ℤ) {ω : Disorder} (hω : AJGood.UnitBox ω) :
    AJGood.UnitBox (ext Q ω) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩ <;> by_cases hz : z ∈ Q
  · rw [← (blockEq_ext Q ω z hz).2.1]; exact hω.1 z
  · rw [ext_apply]; simp [transverse, hz]
  · rw [← (blockEq_ext Q ω z hz).1]; exact hω.2.1 z
  · rw [ext_apply]; simp [field, hz]
  · rw [← (blockEq_ext Q ω z hz).2.2]; exact hω.2.2 z
  · rw [ext_apply]; simp [bond, hz]

/-- **The run facts at the local sample `ext Q ω` of a unit sample** (in particular the fallback of
`safeDataZ` is never taken along the rule's run at `ext Q ω`). -/
theorem runFacts_ext {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (Q : Finset ℤ) {L : ℕ} {ω : Disorder}
    (hω : AJGood.UnitBox ω) : RunFacts T F γ L (ext Q ω) :=
  runFacts h hϑ hτ (unitBox_ext Q hω)

/-- **The same at a cap failure**, for every set `Q` (e.g. the class box `Qu (key …)`). -/
theorem runFacts_ext_of_capFail {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (Q : Finset ℤ) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) : RunFacts T F γ L (ext Q ω) :=
  runFacts_ext h hϑ hτ Q hf.1

/-- **The run facts at a local input with unit blocks on `Q`** (Type I's `ofBox e x` on `Dr`, whose
first clause is the unit box on `box e`; Type II's `ofSample Q x` on `D_c`). -/
theorem runFacts_ofSample {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (Q : Finset ℤ) (x : crd Q → ℝ)
    (hx : ∀ z ∈ Q, QPCyl.BlockUnit (ofSample Q x) z) {L : ℕ} : RunFacts T F γ L (ofSample Q x) :=
  runFacts h hϑ hτ (unitBox_ofSample Q x hx)

end QUDelRun
