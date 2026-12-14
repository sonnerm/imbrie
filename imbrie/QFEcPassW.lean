import imbrie.QFEcFrz
import imbrie.QPS2JRun
import imbrie.I1OpStep
import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.I1RPPass
import imbrie.QRS4CInv
import imbrie.QULocNF
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvItem
import imbrie.QUNvNF
import imbrie.QUNvRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QFEcPassW · the pass leaf of the frozen engine with a clock-indexed envelope constant, and its residual

QA workflow, round four, track `engcore`, PLAN call (no separate memo: this header is the record). New file;
no existing file edited. The frozen invariant `QFEcFrz.Inv`, the frozen conclusion `QFEcFrz.EngOut` and the row-level
statements `QFEcFrz.EngL` / `Eng` are NOT changed. What changes is the LEAF the pass has to prove.

**Why.** `QFEcFrz.Pass` carries `Inv W` to `Inv W` with the SAME envelope constant `W`. The one-sample pass of
record (`QPS2.PassRes`, `QPS2.word_env`) carries `ItemInv W` to `ItemInv W'` with `W' = (1 + θ) W`: an output
whose seed saturates its envelope gains the shell part. With `W` fixed the leaf asks more than the template
proves. Here the leaf is weakened to `PassW` (constants `Wa j` before and `Wz j` after the pass of clock `j`),
and the frozen conclusion is recovered at any `Wt` above all of them (`engOut_of_W`).

* `env_mono_W`, **`inv_mono`**: `Inv` is monotone in `W` and in the ledger entries of tables.
* `PassW`, `EngInW`, `EngOutW`, **`engineW`**: the clock induction with clock-indexed constants (the step is
  `QFEcFrz.step` at `Wz j`); `pass_const`: `QFEcFrz.Pass` is `PassW` at constant sequences;
  **`engOut_of_W`**: `EngOutW` gives the frozen `QFEcFrz.EngOut` at `Wt`.
* `ledAW`, `ledCW`, `stepFacts_ledCW`, `EngInCW`, **`engineCW`**: the canonical additive ledger with the
  constant `Wz j` at the step of clock `j`; its budget leaf is `AsgFin` again.
* `InvB` (the body of `Inv` at given coefficients), `colU`, **`PRes`** (the pass residual of one clock, two
  parameter records `P`, `P'`, generic columns, table ledger; the two-sample form of `QPS2.PassRes`),
  **`inv_of_res`**, **`passW_of_res`**: `PRes` at every clock gives `PassW` at any ledger whose entries after
  a pass are `ledgPass` of the entries before it (true for `ledC` and `ledCW` by `rfl`).
* **`passMod_tri`**: the moduli of a pass through intermediate values: a state part (one parameter record,
  two states) plus a parameter part (one state, two parameter records) give `QPS2.PassMod`.

* Row level: `EngLeavesW` (the leaves of record with clock-indexed constants), **`engL_of_leavesW`** (the
  frozen `QFEcFrz.EngL` at `Wt` and the ledger selector `ledCW`), **`eng_of_leavesW`** (the frozen statement
  of record `QFEcFrz.Eng` at `Wt`, given `LedMonoStmt`).

Statement left to a worker of round four (a `Prop`, to be proved in its own file): `LedMonoStmt` (the
canonical ledger is monotone in the constants).

Not proved here: `PRes` at any clock of any run (the analytic core), `Start`, `StepBase`, `AsgFin`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFEcPassW

open MBL Matrix PX PX.PW PX.RS I1RLDefs I1QNat I1OpStep QUNear QUNv QUO2aRun QUO2a QRS4C QULocNF I1RPPass

variable {L : ℕ}

/-! ## 1. Monotonicity of the invariant -/

theorem env_mono_W {W W' ε us : ℝ} (hε : 0 ≤ ε) (hWW : W ≤ W') (α : ℝ) (p Pb : ℕ) (f : ℝ) :
    QPS2.env W ε us α p Pb f ≤ QPS2.env W' ε us α p Pb f := by
  unfold QPS2.env
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWW (abs_nonneg _))
    (Real.rpow_nonneg hε _)

/-- The bound of an atom is monotone in `W` and in the ledger entry of a table. -/
theorem aBd_mono {W W' ε us : ℝ} (hε : 0 ≤ ε) (hWW : W ≤ W') {κ : Type} (φ : κ → Fin L → ℝ)
    (Y : GState L) {tb tb' : κ → Y.st.aIdx → ℝ} {c : κ} {j : Y.st.aIdx}
    (htb : (Y.st.atom j).IsTable → tb c j ≤ tb' c j) :
    QFEcFrz.aBd W ε us φ Y tb c j ≤ QFEcFrz.aBd W' ε us φ Y tb' c j := by
  by_cases ht : (Y.st.atom j).IsTable
  · rw [QFEcFrz.aBd_tab ht, QFEcFrz.aBd_tab ht]
    exact htb ht
  · rw [QFEcFrz.aBd_ntab ht, QFEcFrz.aBd_ntab ht]
    exact env_mono_W hε hWW _ _ _ _

/-- **`Inv` is monotone in the envelope constant and in the ledger entries of tables** (same correspondence,
same sectors). -/
theorem inv_mono {W W' ε us : ℝ} (hε : 0 ≤ ε) (hWW : W ≤ W') {κ : Type} {S : Finset κ}
    {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {σ : Sec} {Y Y' : GState L} {tb tb' : κ → Y.st.aIdx → ℝ}
    {e : LocIso (UL L) Y Y'}
    (htb : ∀ c ∈ S, ∀ j, (Y.st.atom j).IsTable → tb c j ≤ tb' c j)
    (h : QFEcFrz.Inv W ε us S φ dv σ tb e) : QFEcFrz.Inv W' ε us S φ dv σ tb' e := by
  obtain ⟨ua, uo, up, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨ua, uo, up, h1, h2, h3, h4, h5, h6,
    fun c hc j => (h7 c hc j).trans (aBd_mono hε hWW φ Y (htb c hc j)),
    fun c hc i => (h8 c hc i).trans (env_mono_W hε hWW _ _ _ _),
    fun c hc q => (h9 c hc q).trans (env_mono_W hε hWW _ _ _ _), h10, h11, h12⟩

/-! ## 2. The engine with clock-indexed constants -/

section Run
variable (T : TwoRun L)

/-- **LEAF (the pass with clock-indexed constants; replaces `QFEcFrz.Pass` as the leaf to prove).** At every
clock `j < N` the completed pass carries `Inv` at the constant `Wa j` and the ledger `Λ.a j` to `Inv` at the
constant `Wz j` and the ledger `Λ.z j`. -/
def PassW {N : ℕ} (ok : T.OK N) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ) : Prop :=
  ∀ j (hj : j < N) (e1 : LocIso (UL L) (T.rA j).Y (T.rB j).Y),
    QFEcFrz.Inv (Wa j) ε us S φ dv (pl.σ j) (Λ.a j) e1 →
    QFEcFrz.Inv (Wz j) ε us S φ dv (pl.σP j) (Λ.z j)
      (passIsoN (TwoRun.ctx ok j hj e1) (T.πA j) (T.πB j))

/-- The frozen pass leaf is the leaf with constant sequences. -/
theorem pass_const {N : ℕ} (ok : T.OK N) (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ) :
    QFEcFrz.Pass T ok W ε us S φ dv pl Λ ↔ PassW T ok (fun _ => W) (fun _ => W) ε us S φ dv pl Λ :=
  Iff.rfl

/-- **The leaves of a two-run with clock-indexed constants**: `OK`, the plan arithmetic, the constants
(`0 ≤ Wz j ≤ Wa (j+1)`), the start at `Wa 0`, the pass `PassW`, the step facts at `Wz j`. -/
def EngInW (N : ℕ) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ) : Prop :=
  ∃ ok : T.OK N, pl.Step N ∧ (∀ j, j < N → 0 ≤ Wz j ∧ Wz j ≤ Wa (j + 1)) ∧
    QFEcFrz.Start T (Wa 0) ε us S φ dv (pl.σ 0) Λ ∧ PassW T ok Wa Wz ε us S φ dv pl Λ ∧
    ∀ j, j < N → QFEcFrz.StepFacts T (Wz j) ε us S φ Λ j

/-- The run-level conclusion with clock-indexed constants. -/
def EngOutW (N : ℕ) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ) : Prop :=
  (∀ j, j ≤ N → ∃ e : LocIso (UL L) (T.rA j).Y (T.rB j).Y,
    QFEcFrz.Inv (Wa j) ε us S φ dv (pl.σ j) (Λ.a j) e) ∧
  ∀ j, j < N → ∃ e1 : LocIso (UL L) (T.zA j) (T.zB j),
    QFEcFrz.Inv (Wz j) ε us S φ dv (pl.σP j) (Λ.z j) e1

/-- **The engine with clock-indexed constants** (the induction of `QFEcFrz.engine`; the step is
`QFEcFrz.step` at `Wz j`, then `inv_mono` to `Wa (j+1)`). -/
theorem engineW (N : ℕ) (Wa Wz : ℕ → ℝ) {ε us : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ)
    (hin : EngInW T N Wa Wz ε us S φ dv pl Λ) : EngOutW T N Wa Wz ε us S φ dv pl Λ := by
  obtain ⟨ok, har, hWs, ⟨e0, h0⟩, hp, hf⟩ := hin
  have hrun : ∀ j, j ≤ N → ∃ e : LocIso (UL L) (T.rA j).Y (T.rB j).Y,
      QFEcFrz.Inv (Wa j) ε us S φ dv (pl.σ j) (Λ.a j) e ∧ (T.rB j).F = (T.rA j).F := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨e0, h0, rfl⟩
    | succ j ih =>
      intro hjN
      have hj : j < N := Nat.lt_of_succ_le hjN
      obtain ⟨e, he, hF⟩ := ih hj.le
      have hk : (T.rB j).Y.st.k = (T.rA j).Y.st.k := e.k_eq
      have hR : cc (commitBs (cfg T.W'.par (T.rB j).Y.st.k) (T.rB j).F (T.bs j)) = T.reg j := by
        rw [T.hpar, hk, hF]
      have hfj := hf j hj
      obtain ⟨g1, g2, g3⟩ := har j hj
      have h2 : ∀ tb : Fin (T.bs j).length → unitaryGroup (Config L) ℂ, tb = T.tA j →
          QFEcFrz.Inv (Wz j) ε us S φ dv (pl.σ (j + 1)) (Λ.a (j + 1))
            (stepIsoU T.hm (passIsoN (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j)) (ok.nePA j hj)
              (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) tb (T.cnj j)) := by
        rintro _ rfl
        exact QFEcFrz.step T.hm _ (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) (T.cnj j)
          (Wz j) ε us (hWs j hj).1 hε hε1 hus S φ dv (pl.σP j) (pl.σ (j + 1)) (Λ.z j) (Λ.a (j + 1))
          hfj.base.herm hfj.base.herm' hfj.carry hfj.budget g1 g2 g3 (hp j hj e he)
      have key : ∀ RB : PP.Reg, RB = T.reg j →
          ∃ e' : LocIso (UL L) (T.rA (j + 1)).Y
            (QUO2aRun.outR (QUO2aRun.stepDataT T.W'.P (T.zB j) RB (T.bs j) (T.tB j)) (T.cnj j)),
            QFEcFrz.Inv (Wz j) ε us S φ dv (pl.σ (j + 1)) (Λ.a (j + 1)) e' := by
        rintro _ rfl
        exact ⟨_, h2 _ hfj.base.rot⟩
      obtain ⟨e', he'⟩ := key _ hR
      exact ⟨e', inv_mono hε (hWs j hj).2 (fun _ _ _ _ => le_rfl) he', hR⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨e, he, -⟩ := hrun j hj
    exact ⟨e, he⟩
  · obtain ⟨e, he, -⟩ := hrun j hj.le
    exact ⟨passIsoN (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j), hp j hj e he⟩

/-- **The frozen conclusion from the clock-indexed one**: at any `Wt` above all the constants. -/
theorem engOut_of_W {N : ℕ} {Wa Wz : ℕ → ℝ} {Wt ε us : ℝ} (hε : 0 ≤ ε) {κ : Type} {S : Finset κ}
    {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {pl : SPlan} {Λ : QFEcFrz.TLedg T κ}
    (hWa : ∀ j, j ≤ N → Wa j ≤ Wt) (hWz : ∀ j, j < N → Wz j ≤ Wt)
    (h : EngOutW T N Wa Wz ε us S φ dv pl Λ) : QFEcFrz.EngOut T N Wt ε us S φ dv pl Λ := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨e, he⟩ := h.1 j hj
    exact ⟨e, inv_mono hε (hWa j hj) (fun _ _ _ _ => le_rfl) he⟩
  · obtain ⟨e, he⟩ := h.2 j hj
    exact ⟨e, inv_mono hε (hWz j hj) (fun _ _ _ _ => le_rfl) he⟩

end Run

/-! ## 3. The canonical ledger with clock-indexed constants -/

/-- The canonical additive ledger before the pass of each clock, with the constant `Wz j` at the step of
clock `j` (`QFEcFrz.ledA` when `Wz` is constant). -/
def ledAW (T : TwoRun L) {κ : Type} (Wz : ℕ → ℝ) (ε us : ℝ) (φ : κ → Fin L → ℝ) :
    ∀ j : ℕ, κ → (T.rA j).Y.st.aIdx → ℝ
  | 0 => fun _ _ => 0
  | j + 1 => QFEcFrz.ledgNext T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) (Wz j) ε us φ
      (QFEcFrz.stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j))
      (QFEcFrz.ledgPass (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
        (ledAW T Wz ε us φ j))

/-- The canonical table ledger of a two-run with clock-indexed constants. -/
def ledCW (T : TwoRun L) {κ : Type} (Wz : ℕ → ℝ) (ε us : ℝ) (φ : κ → Fin L → ℝ) : QFEcFrz.TLedg T κ :=
  ⟨ledAW T Wz ε us φ, fun j =>
    QFEcFrz.ledgPass (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st) (ledAW T Wz ε us φ j)⟩

/-- At `ledCW` the step facts of a clock at the constant `Wz j` are the base facts and `AsgFin`. -/
theorem stepFacts_ledCW (T : TwoRun L) {κ : Type} (Wz : ℕ → ℝ) (ε us : ℝ) (S : Finset κ)
    (φ : κ → Fin L → ℝ) (j : ℕ) (hb : QFEcFrz.StepBase T j)
    (hfin : QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)) :
    QFEcFrz.StepFacts T (Wz j) ε us S φ (ledCW T Wz ε us φ) j :=
  ⟨hb, QFEcFrz.carry_ledgNext T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) (Wz j) ε us S φ _ _,
    QFEcFrz.budget_ledgNext T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) (Wz j) ε us S φ _
      (QFEcFrz.cover_stockC T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) hfin) _⟩

/-- **The leaves at the canonical ledger with clock-indexed constants.** -/
def EngInCW (T : TwoRun L) (N : ℕ) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) : Prop :=
  ∃ ok : T.OK N, pl.Step N ∧ (∀ j, j < N → 0 ≤ Wz j ∧ Wz j ≤ Wa (j + 1)) ∧
    QFEcFrz.Start T (Wa 0) ε us S φ dv (pl.σ 0) (ledCW T Wz ε us φ) ∧
    PassW T ok Wa Wz ε us S φ dv pl (ledCW T Wz ε us φ) ∧
    ∀ j, j < N → QFEcFrz.StepBase T j ∧ QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)

/-- **The engine at the canonical ledger with clock-indexed constants**: the frozen conclusion
`QFEcFrz.EngOut` at any `Wt` above the constants, at the ledger `ledCW`. -/
theorem engineCW (T : TwoRun L) (N : ℕ) (Wa Wz : ℕ → ℝ) {Wt ε us : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hus : 0 ≤ us) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan)
    (hWa : ∀ j, j ≤ N → Wa j ≤ Wt) (hWz : ∀ j, j < N → Wz j ≤ Wt)
    (h : EngInCW T N Wa Wz ε us S φ dv pl) :
    QFEcFrz.EngOut T N Wt ε us S φ dv pl (ledCW T Wz ε us φ) := by
  obtain ⟨ok, har, hWs, hst, hp, hf⟩ := h
  exact engOut_of_W T hε hWa hWz (engineW T N Wa Wz hε hε1 hus S φ dv pl _
    ⟨ok, har, hWs, hst, hp, fun j hj => stepFacts_ledCW T Wz ε us S φ j (hf j hj).1 (hf j hj).2⟩)

/-- **STATEMENT FOR A WORKER (`QFEcLedMono`).** The canonical ledger is monotone in the constants: if
`0 ≤ ε` and `Wz j ≤ Wt` for every `j`, every entry of `ledAW T Wz` is at most the entry of the frozen
`QFEcFrz.ledA T Wt`. With `inv_mono` this turns `engineCW` into the frozen statement of record at
`QFEcFrz.ledC T Wt`. -/
def LedMonoStmt (L : ℕ) : Prop :=
  ∀ (T : TwoRun L) {κ : Type} (Wz : ℕ → ℝ) (Wt ε us : ℝ) (φ : κ → Fin L → ℝ), 0 ≤ ε →
    (∀ j, Wz j ≤ Wt) → ∀ (j : ℕ) (c : κ) (x : (T.rA j).Y.st.aIdx),
      ledAW T Wz ε us φ j c x ≤ QFEcFrz.ledA T Wt ε us φ j c x

/-! ## 4. The pass residual of one clock -/

section Res
variable {Y Y' : GState L} {P P' : Params}

/-- The body of `QFEcFrz.Inv` at a given correspondence and coefficients. -/
def InvB (W ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ : Sec)
    (tb : κ → Y.st.aIdx → ℝ) (e : LocIso (UL L) Y Y') (ua : κ → Y.st.aIdx → ℝ)
    (uo : κ → Y.st.ord.idx → ℝ) (up : κ → PSub (UL L) Y → ℝ) : Prop :=
    (∀ c j, 0 ≤ ua c j) ∧ (∀ c i, 0 ≤ uo c i) ∧ (∀ c q, 0 ≤ up c q) ∧
    (∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op‖ ≤ ∑ c ∈ S, ua c j * dv c) ∧
    (∀ i, ‖(Y'.st.ord.entry (eoU e i)).op - (Y.st.ord.entry i).op‖ ≤ ∑ c ∈ S, uo c i * dv c) ∧
    (∀ q, ‖(Y'.st.pend.entry (e.ep q).1).op - (Y.st.pend.entry q.1).op‖ ≤ ∑ c ∈ S, up c q * dv c) ∧
    (∀ c ∈ S, ∀ j, ua c j ≤ QFEcFrz.aBd W ε us φ Y tb c j) ∧
    (∀ c ∈ S, ∀ i, uo c i ≤ QPS2.env W ε us (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade 0
      (φ c (Y.st.ord.entry i).anchor)) ∧
    (∀ c ∈ S, ∀ q, up c q ≤ QPS2.env W ε us (Y.st.pend.entry q.1).weight (Y.st.pend.entry q.1).grade 0
      (φ c (Y.st.pend.entry q.1).anchor)) ∧
    (∀ c ∈ S, ∑ j, ua c j ≤ σ.a) ∧
    (∀ c ∈ S, ∀ s : Finset Y.st.ord.idx, ∑ i ∈ s, uo c i ≤ σ.o) ∧
    (∀ c ∈ S, ∀ s : Finset (PSub (UL L) Y), ∑ q ∈ s, up c q ≤ σ.p)

theorem inv_iff {W ε us : ℝ} {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {σ : Sec}
    {tb : κ → Y.st.aIdx → ℝ} {e : LocIso (UL L) Y Y'} :
    QFEcFrz.Inv W ε us S φ dv σ tb e ↔ ∃ ua uo up, InvB W ε us S φ dv σ tb e ua uo up :=
  Iff.rfl

/-- The columns of a pass, generic column type: the invariant's old coefficients and the new split, shell
and residual columns (`QPS2.passU` is typed at birth columns). -/
def colU {κ : Type} (ua : κ → Y.st.aIdx → ℝ) (uo : κ → Y.st.ord.idx → ℝ)
    (upU : κ → Y.st.pend.idx → ℝ) (cd : κ → Y.st.ord.idx → ℝ)
    (cr : κ → AccN P Y.st (lF P Y) → ℝ) (cR : κ → Y.st.ord.idx → ℝ) : κ → QPS2.PCol P Y :=
  fun c => ⟨ua c, uo c, upU c, cd c, cr c, cR c⟩

/-- **The pass residual of one clock of the engine** (two parameter records, generic columns, a table
ledger): for every correspondence and coefficients satisfying the invariant's body at `W` before the pass,
new columns for the split, shell and residual moduli and sizes with
* the non-old fields of `QUNv.Hyp` for the combined bounds (`QPS2.PassMod`, at the context `P`, `P'`),
* the envelopes of the explicit outputs at `W'`: atoms at `QFEcFrz.aBd` of the state after the pass and the
  ledger `ledgPass tb` (an old table keeps its entry; a promoted atom is not a table), records at `QPS2.env`,
* the sectors `σ'` of the explicit outputs. -/
def PRes (hm : SameMeta P P') (hY : NearOK P (UL L) (UL L) Y) (hY' : NearOK P' (UL L) (UL L) Y')
    (hne : ∀ q, (Y.ori q).I.Nonempty) (hne' : ∀ q, (Y'.ori q).I.Nonempty)
    (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st) (W W' ε us : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (σ σ' : Sec) (tb : κ → Y.st.aIdx → ℝ) : Prop :=
  ∀ (e : LocIso (UL L) Y Y') ua uo up, InvB W ε us S φ dv σ tb e ua uo up →
    ∃ (cd : κ → Y.st.ord.idx → ℝ) (cr : κ → AccN P Y.st (lF P Y) → ℝ) (cR : κ → Y.st.ord.idx → ℝ)
      (Sz : QPS2.PSz P Y),
      (∀ c i, 0 ≤ cd c i) ∧ (∀ c x, 0 ≤ cr c x) ∧ (∀ c i, 0 ≤ cR c i) ∧ Sz.Nonneg ∧
      QPS2.PassMod (⟨hm, hY, hY', e, hne, hne'⟩ : PCtx P P' Y Y') π π'
        ((QPS2.PCol.lin S dv
          (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR)).bds Sz) ∧
      (∀ c ∈ S, ∀ j,
        QPS2.outA π (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) Sz c j ≤
          QFEcFrz.aBd W' ε us φ (PX.FC.cpassC P Y π (lF P Y))
            (QFEcFrz.ledgPass (P := P) π (lF P Y) tb) c j) ∧
      (∀ c ∈ S, ∀ i,
        QPS2.outO π (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) Sz c i ≤
          QPS2.env W' ε us ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry i).weight
            ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry i).grade 0
            (φ c ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry i).anchor)) ∧
      (∀ c ∈ S, ∀ q : PSub (UL L) (PX.FC.cpassC P Y π (lF P Y)),
        QPS2.outP π (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) Sz c q.1 ≤
          QPS2.env W' ε us ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry q.1).weight
            ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry q.1).grade 0
            (φ c ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry q.1).anchor)) ∧
      (∀ c ∈ S, ∑ j,
        QPS2.outA π (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) Sz c j ≤
          σ'.a) ∧
      (∀ c ∈ S, ∀ s : Finset (PX.FC.cpassC P Y π (lF P Y)).st.ord.idx, ∑ i ∈ s,
        QPS2.outO π (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) Sz c i ≤
          σ'.o) ∧
      (∀ c ∈ S, ∀ s : Finset (PSub (UL L) (PX.FC.cpassC P Y π (lF P Y))), ∑ q ∈ s,
        QPS2.outP π (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) Sz c q.1 ≤
          σ'.p)

/-- **The pass of one clock from its residual**: `Inv` at `W` and the ledger `tb` before the pass gives
`Inv` at `W'` and the ledger `ledgPass tb` after it, along `passIsoN` (`QPS2.pass_cols` with `QUNv.Hyp`
assembled from the invariant's old items and `PassMod`). -/
theorem inv_of_res {hm : SameMeta P P'} {hY : NearOK P (UL L) (UL L) Y}
    {hY' : NearOK P' (UL L) (UL L) Y'} {hne : ∀ q, (Y.ori q).I.Nonempty}
    {hne' : ∀ q, (Y'.ori q).I.Nonempty} {π : I1WPass.Prim Y.st} {π' : I1WPass.Prim Y'.st}
    {W W' ε us : ℝ} {κ : Type} {S : Finset κ} {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {σ σ' : Sec}
    {tb : κ → Y.st.aIdx → ℝ}
    (hres : PRes hm hY hY' hne hne' π π' W W' ε us S φ dv σ σ' tb) (e : LocIso (UL L) Y Y')
    (h : QFEcFrz.Inv W ε us S φ dv σ tb e) :
    QFEcFrz.Inv W' ε us S φ dv σ' (QFEcFrz.ledgPass (P := P) π (lF P Y) tb)
      (passIsoN (⟨hm, hY, hY', e, hne, hne'⟩ : PCtx P P' Y Y') π π') := by
  obtain ⟨ua, uo, up, hB⟩ := h
  obtain ⟨cd, cr, cR, Sz, hcd, hcr, hcR, hSz, hmod, hEA, hEO, hEP, hSA, hSO, hSP⟩ := hres e ua uo up hB
  obtain ⟨h1, h2, h3, hA, hO, hP, -⟩ := hB
  have hU : ∀ b, (colU (P := P) ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR
      b).Nonneg := fun b => ⟨h1 b, h2 b, fun q => h3 b _, hcd b, hcr b, hcR b⟩
  have hH : Hyp (⟨hm, hY, hY', e, hne, hne'⟩ : PCtx P P' Y Y') π π'
      ((QPS2.PCol.lin S dv
        (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR)).bds Sz) :=
    ⟨fun j => by
        show ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op - 0‖ ≤ ∑ c ∈ S, ua c j * dv c
        rw [sub_zero]
        exact hA j,
      hO, hmod.ordN, fun q => hP ⟨q, Finset.subset_univ _, hne q⟩, hmod.pendN, hmod.split,
      hmod.splitN, hmod.shell, hmod.maj, hmod.maj', hmod.res, hmod.resN⟩
  obtain ⟨oA, oO, oP⟩ := QPS2.pass_cols (⟨hm, hY, hY', e, hne, hne'⟩ : PCtx P P' Y Y') π π' S dv
    (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) Sz hH
  exact ⟨QPS2.outA π (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) Sz,
    QPS2.outO π (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR) Sz,
    fun b q => QPS2.outP π (colU ua uo (fun c q => up c ⟨q, Finset.subset_univ _, hne q⟩) cd cr cR)
      Sz b q.1,
    fun b j => QPS2.bA_nonneg (hU b) _, fun b i => QPS2.bO_nonneg (hU b) hSz _,
    fun b q => QPS2.bP_nonneg (hU b) hSz _, oA, oO, oP, hEA, hEO, hEP, hSA, hSO, hSP⟩

/-- **The moduli of a pass split through intermediate values** (the triangle behind "fixed-parameter
residual plus one-pass sample sensitivity"). `gdH`, `ahH`, `RH` are any intermediate split, capped shells
and residuals (for a two-run: those of the primitives of the SECOND run's parameters, register and gates
at the FIRST run's state). If the partner is within `(η1d, r1, R1)` of the intermediate (the state part: one
parameter record, two states) and the intermediate within `(η2d, r2, R2)` of the first run's values (the
parameter part: one state, two parameter records), then `QPS2.PassMod` holds for every `B` whose split,
shell and residual bounds dominate the sums. The sizes are those of `B`. -/
theorem passMod_tri (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
    (B : Bds P Y) (gdH : Y.st.ord.idx → Op L) (ahH : AccN P Y.st (lF P Y) → Op L)
    (RH : Y.st.ord.idx → Op L) (η1d η2d R1 R2 : Y.st.ord.idx → ℝ)
    (r1 r2 : AccN P Y.st (lF P Y) → ℝ)
    (hordN : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op‖ ≤ B.No i)
    (hpendN : ∀ q, ‖(Y'.st.pend.entry (epU c.e c.hne c.hne' q)).op‖ ≤ B.Np q)
    (hsplitN : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i)‖ ≤ B.Nd i)
    (hmaj : ∀ x, ‖ah π x‖ ≤ B.Ms x) (hmaj' : ∀ x, ‖ah π' (eAccU c x)‖ ≤ B.Ms x)
    (hresN : ∀ i, i ∈ Weak.sel P Y.st → ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i)‖ ≤ B.NR i)
    (hs1 : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i) - gdH i‖ ≤ η1d i)
    (hs2 : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖gdH i - π.gd i‖ ≤ η2d i)
    (hd : ∀ i, η1d i + η2d i ≤ B.ηd i)
    (hx1 : ∀ x, ‖ah π' (eAccU c x) - ahH x‖ ≤ r1 x * B.Ms x)
    (hx2 : ∀ x, ‖ahH x - ah π x‖ ≤ r2 x * B.Ms x)
    (hr : ∀ x, r1 x + r2 x ≤ B.rs x)
    (hR1 : ∀ i, i ∈ Weak.sel P Y.st → ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i) - RH i‖ ≤ R1 i)
    (hR2 : ∀ i, i ∈ Weak.sel P Y.st → ‖RH i - RN P Y.st (lF P Y) π i‖ ≤ R2 i)
    (hR : ∀ i, R1 i + R2 i ≤ B.ηR i) : QPS2.PassMod c π π' B where
  ordN := hordN
  pendN := hpendN
  split := fun i hi =>
    (norm_sub_le_norm_sub_add_norm_sub _ (gdH i) _).trans ((add_le_add (hs1 i hi) (hs2 i hi)).trans (hd i))
  splitN := hsplitN
  shell := fun x => by
    have hM : 0 ≤ B.Ms x := (norm_nonneg _).trans (hmaj x)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (ahH x) _).trans ?_
    refine (add_le_add (hx1 x) (hx2 x)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hr x) hM
  maj := hmaj
  maj' := hmaj'
  res := fun i hi =>
    (norm_sub_le_norm_sub_add_norm_sub _ (RH i) _).trans ((add_le_add (hR1 i hi) (hR2 i hi)).trans (hR i))
  resN := hresN

end Res

/-- **The pass leaf of a two-run from the residuals of its clocks**, at any ledger whose entries after the
pass of a clock are `ledgPass` of the entries before it (`ledC`, `ledCW`: `rfl`). -/
theorem passW_of_res (T : TwoRun L) {N : ℕ} (ok : T.OK N) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type}
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ)
    (hz : ∀ j, j < N → Λ.z j =
      QFEcFrz.ledgPass (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st) (Λ.a j))
    (hres : ∀ j (hj : j < N), PRes T.hm (ok.okA j hj) (ok.okB j hj) (ok.neA j hj) (ok.neB j hj)
      (T.πA j) (T.πB j) (Wa j) (Wz j) ε us S φ dv (pl.σ j) (pl.σP j) (Λ.a j)) :
    PassW T ok Wa Wz ε us S φ dv pl Λ := by
  intro j hj e1 he1
  rw [hz j hj]
  exact inv_of_res (hres j hj) e1 he1

/-- The pass leaf at the canonical ledger with clock-indexed constants, from the residuals. -/
theorem passW_ledCW_of_res (T : TwoRun L) {N : ℕ} (ok : T.OK N) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type}
    (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan)
    (hres : ∀ j (hj : j < N), PRes T.hm (ok.okA j hj) (ok.okB j hj) (ok.neA j hj) (ok.neB j hj)
      (T.πA j) (T.πB j) (Wa j) (Wz j) ε us S φ dv (pl.σ j) (pl.σP j) (ledAW T Wz ε us φ j)) :
    PassW T ok Wa Wz ε us S φ dv pl (ledCW T Wz ε us φ) :=
  passW_of_res T ok Wa Wz ε us S φ dv pl (ledCW T Wz ε us φ) (fun _ _ => rfl) hres

/-! ## 5. The row level -/

section Row
variable (ρ : QPFRow.FormalRow)

/-- **The row-level leaves with clock-indexed constants**: at every pair of `Pr`, constants `Wa x y j`
(before the pass of clock `j`) and `Wz x y j` (after it) below `Wt`, and a plan with the leaves `EngInCW` of
the all-frozen pair at the canonical ledger `ledCW`. -/
def EngLeavesW (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ) (Wt ε us : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ) : Prop :=
  ∀ x y, Pr x y → (∀ j, j ≤ ρ.clock → Wa x y j ≤ Wt) ∧ (∀ j, j < ρ.clock → Wz x y j ≤ Wt) ∧
    ∃ pl : SPlan, EngInCW (QFEcFrz.two ρ cn (fr x) x y) ρ.clock (Wa x y) (Wz x y) ε us S φ
      (fun k => |x k - y k|) pl

/-- **The frozen row-level conclusion `QFEcFrz.EngL` at `Wt`** from the leaves with clock-indexed constants,
at the ledger selector `ledCW` (both consumer checks of `QFEcFrzChk` take any ledger selector). -/
theorem engL_of_leavesW {cn : TabMode} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L} {Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ} {Wt ε us : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) {φ : ρ.κ → Fin ρ.L → ℝ}
    (h : EngLeavesW ρ cn Pr S fr Wa Wz Wt ε us φ) :
    QFEcFrz.EngL ρ cn Pr S fr Wt ε us φ
      (fun x y => ledCW (QFEcFrz.two ρ cn (fr x) x y) (Wz x y) ε us φ) := by
  intro x y hxy
  obtain ⟨hWa, hWz, pl, hpl⟩ := h x y hxy
  exact ⟨pl, engineCW _ _ (Wa x y) (Wz x y) hε hε1 hus S φ _ pl hWa hWz hpl⟩

/-- **The frozen statement of record `QFEcFrz.Eng` at `Wt`** from the leaves with clock-indexed constants,
given the monotonicity of the canonical ledger (`LedMonoStmt`, a worker's statement) and `Wz x y j ≤ Wt` at
every clock. -/
theorem eng_of_leavesW (hmono : LedMonoStmt ρ.L) {cn : TabMode}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L}
    {Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ} {Wt ε us : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    {φ : ρ.κ → Fin ρ.L → ℝ} (hW : ∀ x y, Pr x y → ∀ j, Wz x y j ≤ Wt)
    (h : EngLeavesW ρ cn Pr S fr Wa Wz Wt ε us φ) : QFEcFrz.Eng ρ cn Pr S fr Wt ε us φ := by
  intro x y hxy
  obtain ⟨pl, h1, h2⟩ := engL_of_leavesW ρ hε hε1 hus h x y hxy
  refine ⟨pl, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨e, he⟩ := h1 j hj
    exact ⟨e, inv_mono hε le_rfl
      (fun c _ i _ => hmono _ (Wz x y) Wt ε us φ hε (hW x y hxy) j c i) he⟩
  · obtain ⟨e, he⟩ := h2 j hj
    refine ⟨e, inv_mono hε le_rfl (fun c _ i _ => ?_) he⟩
    rcases i with i | i
    · exact hmono _ (Wz x y) Wt ε us φ hε (hW x y hxy) j c i
    · exact le_rfl

end Row

end QFEcPassW
