import imbrie.QFEcLedMono
import imbrie.QFEcMod
import imbrie.QFEcSplit
import imbrie.QFEcFrzAsg
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.QFEcFrzChk
import imbrie.QFEgNeed
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPFRowRad
import imbrie.QPRLKey
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4C
import imbrie.QRS4CInv
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvNF
import imbrie.QUNvRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QFEcAuditR4 · audit of round four, track `engcore`: the leaves of record and their consumer checks

QA workflow, round four, track `engcore`, AUDIT call (the lead's own file). New file; no existing file edited.
The frozen invariant `QFEcFrz.Inv`, the frozen conclusion `QFEcFrz.EngOut` and the statements of record
`QFEcFrz.EngL` / `QFEcFrz.Eng` are NOT changed. Two repairs of the LEAVES, and the consumer checks of the
workers' results.

1. `ledMonoN`: the canonical ledger at clock `j` reads the constants `Wz i` of the clocks `i < j` only. So the
   hypothesis `∀ j, Wz x y j ≤ Wt` (all clocks) of `QFEcLedMono.eng_of_leavesW'` and of the two consumer checks
   `sampHP_of_leavesW`, `frozenGR_of_leavesW` is not needed: `QFEcPassW.EngLeavesW` already carries the bound
   below the row's clock. **`eng_of_leavesW0`**, **`sampHP_of_leavesW0`**, **`frozenGR_of_leavesW0`**.
2. The pass leaf WITH HISTORY. The completed primitives of clock `j` read the gates `(T.rA j).gt`,
   `(T.rB j).gt`, which were set at the births of the clocks `< j` from the states after the pass of those
   clocks. A clock-local pass leaf (`QFEcPassW.PassW`: the invariant before the pass of clock `j` gives the
   invariant after it) cannot use what the induction already knows about the earlier clocks. `PassH` is the
   same leaf with two more hypotheses: the conclusion of the engine below clock `j` (`QFEcPassW.EngOutW T j`)
   and the equality of the registers at clock `j`. **`engineH`**: the engine with this weaker leaf (same
   conclusion). `passH_of_passW`: the old leaf implies the new one.
3. The leaves of record of the round, in modulus form: `EngInM` / **`EngLeavesM`** (start, per clock
   `QFEcMod.Mod` under the history hypotheses, `StepBase`, `AsgFin`), and **`eng_of_leavesM`**: they give the
   frozen statement of record `QFEcFrz.Eng`. Consumer checks at both ends: **`sampHP_of_leavesM`** (Type I),
   **`frozenGR_of_leavesM`** (geo, W6).
4. Checks of the workers' side results at the row of record: `asgFin_two_rowI` (the budget leaf at a Type I
   row, from `QFEcFrzAsg`), `split_two`, **`split_two_fpT`** (the split modulus at a row whose filter
   parameters are `QPConstEx.fpT`: both hypotheses of `QFEcSplit.twoRun_split` hold there).

Not proved here: `QFEcMod.Mod` at any clock of any run, `QFEcFrz.Start` off the diagonal, `StepBase.herm`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFEcAuditR4

open MBL Matrix ImbrieModel PX PX.RS I1RLDefs I1OpStep QUNear QUNv QPRun QPT1Price QPRLK QUO2aRun QUO2a
  QRS4C

variable {L : ℕ}

/-! ## 1. The canonical ledger reads the constants below its clock -/

/-- **Bounded monotonicity of the canonical ledger**: the entries at clock `j` are monotone in the constants
`Wz i`, `i < j` (`QFEcLedMono.ledMono` asks the bound at every clock). -/
theorem ledMonoN (T : TwoRun L) {κ : Type} (Wz : ℕ → ℝ) (Wt ε us : ℝ) (φ : κ → Fin L → ℝ) (hε : 0 ≤ ε) :
    ∀ j : ℕ, (∀ i, i < j → Wz i ≤ Wt) → ∀ (c : κ) (x : (T.rA j).Y.st.aIdx),
      QFEcPassW.ledAW T Wz ε us φ j c x ≤ QFEcFrz.ledA T Wt ε us φ j c x := by
  intro j
  induction j with
  | zero => intro _ c x; exact le_rfl
  | succ j ih =>
    intro hW c x
    exact QFEcLedMono.ledgNext_mono T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) hε
      (hW j (Nat.lt_succ_self j)) φ _
      (fun c' y => QFEcLedMono.ledgPass_mono (P := T.W.P) (T.πA j)
        (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
        (fun c'' z => ih (fun i hi => hW i (Nat.lt_succ_of_lt hi)) c'' z) c' y) c x

/-! ## 2. The pass leaf with history, and the engine -/

section Run
variable (T : TwoRun L)

/-- **LEAF OF RECORD (the pass, with history).** `QFEcPassW.PassW` with two more hypotheses at clock `j`: the
conclusion of the engine below `j` (the invariant before the pass of every clock `≤ j` and after the pass of
every clock `< j`: what bounds the difference of the gates the primitives of clock `j` read) and the equality
of the two registers at clock `j`. -/
def PassH {N : ℕ} (ok : T.OK N) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ) : Prop :=
  ∀ j (hj : j < N), QFEcPassW.EngOutW T j Wa Wz ε us S φ dv pl Λ → (T.rB j).F = (T.rA j).F →
    ∀ e1 : LocIso (UL L) (T.rA j).Y (T.rB j).Y,
      QFEcFrz.Inv (Wa j) ε us S φ dv (pl.σ j) (Λ.a j) e1 →
      QFEcFrz.Inv (Wz j) ε us S φ dv (pl.σP j) (Λ.z j)
        (passIsoN (TwoRun.ctx ok j hj e1) (T.πA j) (T.πB j))

/-- The clock-local leaf implies the leaf with history. -/
theorem passH_of_passW {N : ℕ} (ok : T.OK N) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ)
    (h : QFEcPassW.PassW T ok Wa Wz ε us S φ dv pl Λ) : PassH T ok Wa Wz ε us S φ dv pl Λ :=
  fun j hj _ _ e1 he1 => h j hj e1 he1

/-- The leaves of a two-run with clock-indexed constants and the pass leaf with history. -/
def EngInH (N : ℕ) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ)
    (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ) : Prop :=
  ∃ ok : T.OK N, pl.Step N ∧ (∀ j, j < N → 0 ≤ Wz j ∧ Wz j ≤ Wa (j + 1)) ∧
    QFEcFrz.Start T (Wa 0) ε us S φ dv (pl.σ 0) Λ ∧ PassH T ok Wa Wz ε us S φ dv pl Λ ∧
    ∀ j, j < N → QFEcFrz.StepFacts T (Wz j) ε us S φ Λ j

/-- **The engine with the pass leaf with history** (the induction of `QFEcPassW.engineW`, carrying the
conclusion below the clock). -/
theorem engineH (N : ℕ) (Wa Wz : ℕ → ℝ) {ε us : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) (Λ : QFEcFrz.TLedg T κ)
    (hin : EngInH T N Wa Wz ε us S φ dv pl Λ) : QFEcPassW.EngOutW T N Wa Wz ε us S φ dv pl Λ := by
  obtain ⟨ok, har, hWs, ⟨e0, h0⟩, hp, hf⟩ := hin
  have hrun : ∀ j, j ≤ N →
      QFEcPassW.EngOutW T j Wa Wz ε us S φ dv pl Λ ∧ (T.rB j).F = (T.rA j).F := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨⟨fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, rfl⟩
      have hi0 : i = 0 := Nat.le_zero.1 hi
      subst hi0
      exact ⟨e0, h0⟩
    | succ j ih =>
      intro hjN
      have hj : j < N := Nat.lt_of_succ_le hjN
      obtain ⟨hout, hF⟩ := ih hj.le
      obtain ⟨e, he⟩ := hout.1 j le_rfl
      have hpass := hp j hj hout hF e he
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
          hfj.base.herm hfj.base.herm' hfj.carry hfj.budget g1 g2 g3 hpass
      have key : ∀ RB : PP.Reg, RB = T.reg j →
          ∃ e' : LocIso (UL L) (T.rA (j + 1)).Y
            (QUO2aRun.outR (QUO2aRun.stepDataT T.W'.P (T.zB j) RB (T.bs j) (T.tB j)) (T.cnj j)),
            QFEcFrz.Inv (Wz j) ε us S φ dv (pl.σ (j + 1)) (Λ.a (j + 1)) e' := by
        rintro _ rfl
        exact ⟨_, h2 _ hfj.base.rot⟩
      obtain ⟨e', he'⟩ := key _ hR
      have hnext : ∃ e2 : LocIso (UL L) (T.rA (j + 1)).Y (T.rB (j + 1)).Y,
          QFEcFrz.Inv (Wa (j + 1)) ε us S φ dv (pl.σ (j + 1)) (Λ.a (j + 1)) e2 ∧
            (T.rB (j + 1)).F = (T.rA (j + 1)).F :=
        ⟨e', QFEcPassW.inv_mono hε (hWs j hj).2 (fun _ _ _ _ => le_rfl) he', hR⟩
      obtain ⟨e2, he2, hF2⟩ := hnext
      have hafter : ∃ e1 : LocIso (UL L) (T.zA j) (T.zB j),
          QFEcFrz.Inv (Wz j) ε us S φ dv (pl.σP j) (Λ.z j) e1 :=
        ⟨passIsoN (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j), hpass⟩
      refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, hF2⟩
      · rcases Nat.lt_or_ge i (j + 1) with h | h
        · exact hout.1 i (Nat.lt_succ_iff.1 h)
        · have hij : i = j + 1 := le_antisymm hi h
          subst hij
          exact ⟨e2, he2⟩
      · rcases Nat.lt_or_ge i j with h | h
        · exact hout.2 i h
        · have hij : i = j := le_antisymm (Nat.lt_succ_iff.1 hi) h
          subst hij
          exact hafter
  exact (hrun N le_rfl).1

end Run

/-- **The leaves at the canonical ledger with clock-indexed constants and the pass leaf with history.** -/
def EngInCH (T : TwoRun L) (N : ℕ) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) : Prop :=
  ∃ ok : T.OK N, pl.Step N ∧ (∀ j, j < N → 0 ≤ Wz j ∧ Wz j ≤ Wa (j + 1)) ∧
    QFEcFrz.Start T (Wa 0) ε us S φ dv (pl.σ 0) (QFEcPassW.ledCW T Wz ε us φ) ∧
    PassH T ok Wa Wz ε us S φ dv pl (QFEcPassW.ledCW T Wz ε us φ) ∧
    ∀ j, j < N → QFEcFrz.StepBase T j ∧ QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)

theorem engInCH_of_CW {T : TwoRun L} {N : ℕ} {Wa Wz : ℕ → ℝ} {ε us : ℝ} {κ : Type} {S : Finset κ}
    {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {pl : SPlan}
    (h : QFEcPassW.EngInCW T N Wa Wz ε us S φ dv pl) : EngInCH T N Wa Wz ε us S φ dv pl := by
  obtain ⟨ok, har, hWs, hst, hp, hf⟩ := h
  exact ⟨ok, har, hWs, hst, passH_of_passW T ok Wa Wz ε us S φ dv pl _ hp, hf⟩

/-- **The engine at the canonical ledger, pass leaf with history**: the frozen conclusion `QFEcFrz.EngOut`
at any `Wt` above the constants, at the ledger `ledCW`. -/
theorem engineCH (T : TwoRun L) (N : ℕ) (Wa Wz : ℕ → ℝ) {Wt ε us : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hus : 0 ≤ us) {κ : Type} (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan)
    (hWa : ∀ j, j ≤ N → Wa j ≤ Wt) (hWz : ∀ j, j < N → Wz j ≤ Wt)
    (h : EngInCH T N Wa Wz ε us S φ dv pl) :
    QFEcFrz.EngOut T N Wt ε us S φ dv pl (QFEcPassW.ledCW T Wz ε us φ) := by
  obtain ⟨ok, har, hWs, hst, hp, hf⟩ := h
  exact QFEcPassW.engOut_of_W T hε hWa hWz (engineH T N Wa Wz hε hε1 hus S φ dv pl _
    ⟨ok, har, hWs, hst, hp,
      fun j hj => QFEcPassW.stepFacts_ledCW T Wz ε us S φ j (hf j hj).1 (hf j hj).2⟩)

/-! ## 3. The leaves in modulus form -/

/-- **The leaves of a two-run in modulus form** (the leaves of record of round four): `OK`, the plan
arithmetic, the constants, the start, and per clock `j < N`: the named scalar leaves `QFEcMod.Mod` of the
pass of clock `j` (with some `W1 θ Γ`), UNDER the conclusion of the engine below `j` and the equality of the
registers at `j`; `StepBase`; `AsgFin`. -/
def EngInM (T : TwoRun L) (N : ℕ) (Wa Wz : ℕ → ℝ) (ε us : ℝ) {κ : Type} (S : Finset κ)
    (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (pl : SPlan) : Prop :=
  ∃ ok : T.OK N, pl.Step N ∧ (∀ j, j < N → 0 ≤ Wz j ∧ Wz j ≤ Wa (j + 1)) ∧
    QFEcFrz.Start T (Wa 0) ε us S φ dv (pl.σ 0) (QFEcPassW.ledCW T Wz ε us φ) ∧
    (∀ j (hj : j < N),
      QFEcPassW.EngOutW T j Wa Wz ε us S φ dv pl (QFEcPassW.ledCW T Wz ε us φ) →
      (T.rB j).F = (T.rA j).F →
      ∃ W1 θ Γ : ℝ, QFEcMod.Mod T.hm (ok.okA j hj) (ok.okB j hj) (ok.neA j hj) (ok.neB j hj)
        (T.πA j) (T.πB j) (Wa j) W1 (Wz j) ε us θ Γ S φ dv (pl.σ j) (pl.σP j)
        (QFEcPassW.ledAW T Wz ε us φ j)) ∧
    ∀ j, j < N → QFEcFrz.StepBase T j ∧ QFEcFrz.AsgFin T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)

/-- The leaves in modulus form give the leaves with the pass leaf with history (`QFEcMod.pRes_of_mod`,
`QFEcPassW.inv_of_res`). -/
theorem engInCH_of_M {T : TwoRun L} {N : ℕ} {Wa Wz : ℕ → ℝ} {ε us : ℝ} {κ : Type} {S : Finset κ}
    {φ : κ → Fin L → ℝ} {dv : κ → ℝ} {pl : SPlan}
    (h : EngInM T N Wa Wz ε us S φ dv pl) : EngInCH T N Wa Wz ε us S φ dv pl := by
  obtain ⟨ok, har, hWs, hst, hmod, hf⟩ := h
  refine ⟨ok, har, hWs, hst, ?_, hf⟩
  intro j hj hout hF e1 he1
  obtain ⟨W1, θ, Γ, hM⟩ := hmod j hj hout hF
  show QFEcFrz.Inv (Wz j) ε us S φ dv (pl.σP j)
    (QFEcFrz.ledgPass (P := T.W.P) (T.πA j) (I1JPass.IsLongF T.W.P (T.rA j).Y.st)
      (QFEcPassW.ledAW T Wz ε us φ j))
    (passIsoN (TwoRun.ctx ok j hj e1) (T.πA j) (T.πB j))
  exact QFEcPassW.inv_of_res (QFEcMod.pRes_of_mod hM) e1 he1

/-! ## 4. The row level -/

section Row
variable (ρ : QPFRow.FormalRow)

/-- **The row-level leaves, pass leaf with history** (`QFEcPassW.EngLeavesW` with `EngInCH`). -/
def EngLeavesH (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ) (Wt ε us : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ) : Prop :=
  ∀ x y, Pr x y → (∀ j, j ≤ ρ.clock → Wa x y j ≤ Wt) ∧ (∀ j, j < ρ.clock → Wz x y j ≤ Wt) ∧
    ∃ pl : SPlan, EngInCH (QFEcFrz.two ρ cn (fr x) x y) ρ.clock (Wa x y) (Wz x y) ε us S φ
      (fun k => |x k - y k|) pl

/-- **THE LEAVES OF RECORD OF ROUND FOUR (row level, modulus form)**: at every pair of `Pr`, constants below
`Wt` and a plan with the leaves `EngInM` of the all-frozen pair. -/
def EngLeavesM (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ) (Wt ε us : ℝ)
    (φ : ρ.κ → Fin ρ.L → ℝ) : Prop :=
  ∀ x y, Pr x y → (∀ j, j ≤ ρ.clock → Wa x y j ≤ Wt) ∧ (∀ j, j < ρ.clock → Wz x y j ≤ Wt) ∧
    ∃ pl : SPlan, EngInM (QFEcFrz.two ρ cn (fr x) x y) ρ.clock (Wa x y) (Wz x y) ε us S φ
      (fun k => |x k - y k|) pl

variable {ρ}

theorem engLeavesH_of_W {cn : TabMode} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L} {Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ} {Wt ε us : ℝ}
    {φ : ρ.κ → Fin ρ.L → ℝ} (h : QFEcPassW.EngLeavesW ρ cn Pr S fr Wa Wz Wt ε us φ) :
    EngLeavesH ρ cn Pr S fr Wa Wz Wt ε us φ := by
  intro x y hxy
  obtain ⟨hWa, hWz, pl, hpl⟩ := h x y hxy
  exact ⟨hWa, hWz, pl, engInCH_of_CW hpl⟩

theorem engLeavesH_of_M {cn : TabMode} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L} {Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ} {Wt ε us : ℝ}
    {φ : ρ.κ → Fin ρ.L → ℝ} (h : EngLeavesM ρ cn Pr S fr Wa Wz Wt ε us φ) :
    EngLeavesH ρ cn Pr S fr Wa Wz Wt ε us φ := by
  intro x y hxy
  obtain ⟨hWa, hWz, pl, hpl⟩ := h x y hxy
  exact ⟨hWa, hWz, pl, engInCH_of_M hpl⟩

/-- **The frozen statement of record `QFEcFrz.Eng` at `Wt` from the leaves with the pass leaf with history.**
No hypothesis on the constants beyond those inside the leaves (`ledMonoN`). -/
theorem eng_of_leavesH {cn : TabMode} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L} {Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ} {Wt ε us : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) {φ : ρ.κ → Fin ρ.L → ℝ}
    (h : EngLeavesH ρ cn Pr S fr Wa Wz Wt ε us φ) : QFEcFrz.Eng ρ cn Pr S fr Wt ε us φ := by
  intro x y hxy
  obtain ⟨hWa, hWz, pl, hpl⟩ := h x y hxy
  obtain ⟨h1, h2⟩ := engineCH (QFEcFrz.two ρ cn (fr x) x y) ρ.clock (Wa x y) (Wz x y) hε hε1 hus S φ
    (fun k => |x k - y k|) pl hWa hWz hpl
  refine ⟨pl, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨e, he⟩ := h1 j hj
    exact ⟨e, QFEcPassW.inv_mono hε le_rfl
      (fun c _ i _ => ledMonoN _ (Wz x y) Wt ε us φ hε j
        (fun i' hi' => hWz i' (lt_of_lt_of_le hi' hj)) c i) he⟩
  · obtain ⟨e, he⟩ := h2 j hj
    refine ⟨e, QFEcPassW.inv_mono hε le_rfl (fun c _ i _ => ?_) he⟩
    rcases i with i | i
    · exact ledMonoN _ (Wz x y) Wt ε us φ hε j (fun i' hi' => hWz i' (hi'.trans hj)) c i
    · exact le_rfl

/-- **`QFEcLedMono.eng_of_leavesW'` without its hypothesis `hW`.** -/
theorem eng_of_leavesW0 {cn : TabMode} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L} {Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ} {Wt ε us : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) {φ : ρ.κ → Fin ρ.L → ℝ}
    (h : QFEcPassW.EngLeavesW ρ cn Pr S fr Wa Wz Wt ε us φ) : QFEcFrz.Eng ρ cn Pr S fr Wt ε us φ :=
  eng_of_leavesH hε hε1 hus (engLeavesH_of_W h)

/-- **The frozen statement of record from the leaves of record of round four.** -/
theorem eng_of_leavesM {cn : TabMode} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    {fr : (ρ.κ → ℝ) → Bix → Frm ρ.L} {Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ} {Wt ε us : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us) {φ : ρ.κ → Fin ρ.L → ℝ}
    (h : EngLeavesM ρ cn Pr S fr Wa Wz Wt ε us φ) : QFEcFrz.Eng ρ cn Pr S fr Wt ε us φ :=
  eng_of_leavesH hε hε1 hus (engLeavesH_of_M h)

/-! ### The base step facts hold at every row -/

/-- **`QFEcFrz.StepBase` holds at every clock of the all-frozen pair of every formal row** (any frames, any
table modes, any samples): equal rotations (`QFEcFrz.two_rot`), Hermitian slices of the canonical tables at
both samples (the start of a formal row is Hermitian, `QPS3.herm_start`; Hermiticity along a provider copy,
`QRRA.hermSt_wRunR_any`). The argument is `QFEtEng.stepBase_frzTwo` (lead `engtyi`, Type I rows), stated at
a generic row. -/
theorem stepBase_two (ρ : QPFRow.FormalRow) (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) (j : ℕ) :
    QFEcFrz.StepBase (QFEcFrz.two ρ cn p x y) j := by
  refine ⟨QFEcFrz.two_rot ρ cn p x y j, ?_, ?_⟩
  · intro τ _ c
    exact QRRA.atab_slice_herm _ _ _ _ _ (QRRA.hermSt_wRunR_any (QPS3.herm_start ρ x) j).2 τ c
  · intro τ _ c
    exact QRRA.atab_slice_herm _ _ _ _ _ (QRRA.hermSt_wRunR_any (QPS3.herm_start ρ y) j).2 τ c

/-! ### The split modulus at a row -/

/-- **The split modulus at the all-frozen pair of a row** whose filter parameters have a positive-definite
`ψ` and a gate function with values in `[0, 1]` (`QFEcSplit.twoRun_split`: the hypotheses are about `ρ.par'`
only). -/
theorem split_two (ρ : QPFRow.FormalRow) (hψ : QFEcSplit.PsiPD ρ.par'.ψ)
    (hϑ : ∀ s, 0 ≤ ρ.par'.ϑ s ∧ ρ.par'.ϑ s ≤ 1) (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ)
    (j : ℕ)
    (e : LocIso (UL ρ.L) ((QFEcFrz.two ρ cn p x y).rA j).Y ((QFEcFrz.two ρ cn p x y).rB j).Y)
    (i : ((QFEcFrz.two ρ cn p x y).rA j).Y.st.ord.idx) :
    ‖((QFEcFrz.two ρ cn p x y).πB j).gd (eoU e i) - ((QFEcFrz.two ρ cn p x y).πA j).gd i‖ ≤
      ‖(((QFEcFrz.two ρ cn p x y).rB j).Y.st.ord.entry (eoU e i)).op -
          (((QFEcFrz.two ρ cn p x y).rA j).Y.st.ord.entry i).op‖ +
        QFEcSplit.splitPar ρ.par' ρ.par' ((QFEcFrz.two ρ cn p x y).rA j).Y.st
          ((QFEcFrz.two ρ cn p x y).rB j).Y.st ((QFEcFrz.two ρ cn p x y).rA j).F
          ((QFEcFrz.two ρ cn p x y).rB j).F ((QFEcFrz.two ρ cn p x y).rA j).gt
          ((QFEcFrz.two ρ cn p x y).rB j).gt (((QFEcFrz.two ρ cn p x y).rA j).Y.st.ord.entry i).op :=
  QFEcSplit.twoRun_split (QFEcFrz.two ρ cn p x y) hψ hϑ j e i

end Row

/-! ## 5. Consumer checks at the two ends, and the row of record -/

section TyI
open QRD8 ImbrieModel.SLPolar QFEcFrzChk

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **Type I's consumer check from the leaves with clock-indexed constants, without `hWz`.** -/
theorem sampHP_of_leavesW0 (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ)
    {W ε us Ct : ℝ} {φ : coords e → Fin L → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (Wa Wz : (coords e → ℝ) → (coords e → ℝ) → ℕ → ℝ)
    (heng : QFEcPassW.EngLeavesW (QPFRow.rowI F par' γ L e n r) cn
      (fun x y => x ∈ D ∧ ∃ u : ℝ, 0 < u ∧ y = dil S u x ∧ y ∈ D) S
      (fun x => piM F par' γ L e r.1 T Rx cn x x) Wa Wz W ε us φ)
    (hsec : HPSecEnv F par' γ L e r.1 T D S Rx cn m W ε us Ct φ βF) :
    SampHP F par' γ L e r.1 T D S Rx cn m βF :=
  sampHP_of_eng n r T D S Rx cn m βF hW hε (eng_of_leavesW0 hε hε1 hus heng) hsec

/-- **Type I's consumer check from the leaves of record of round four** (modulus form): `SampHP` from
`EngLeavesM` at the Type I row, on the radial pairs of `D`, at the frames `π x x`, and W3's interface
`HPSecEnv`. -/
theorem sampHP_of_leavesM (n : ℕ) (r : RowKey'') (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) (βF : coords e → ℝ)
    {W ε us Ct : ℝ} {φ : coords e → Fin L → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (Wa Wz : (coords e → ℝ) → (coords e → ℝ) → ℕ → ℝ)
    (heng : EngLeavesM (QPFRow.rowI F par' γ L e n r) cn
      (fun x y => x ∈ D ∧ ∃ u : ℝ, 0 < u ∧ y = dil S u x ∧ y ∈ D) S
      (fun x => piM F par' γ L e r.1 T Rx cn x x) Wa Wz W ε us φ)
    (hsec : HPSecEnv F par' γ L e r.1 T D S Rx cn m W ε us Ct φ βF) :
    SampHP F par' γ L e r.1 T D S Rx cn m βF :=
  sampHP_of_eng n r T D S Rx cn m βF hW hε (eng_of_leavesM hε hε1 hus heng) hsec

/-- **The budget leaf at a Type I row** (legal run): `AsgFin` at every clock of the all-frozen pair of
`QPFRow.rowI`, from `QFEcFrzAsg.asgFin_frzTwo` (Astra's `fibre_finite`, `pendGF_frozen`). -/
theorem asgFin_two_rowI (n : ℕ) (r : RowKey'') {C θ β : ℝ} {K : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) (cn : TabMode)
    (p : Bix → unitaryGroup (Config L) ℂ) (x y : coords e → ℝ) (j : ℕ) :
    QFEcFrz.AsgFin (QFEcFrz.two (QPFRow.rowI F par' γ L e n r) cn p x y).W.P
      ((QFEcFrz.two (QPFRow.rowI F par' γ L e n r) cn p x y).zA j)
      ((QFEcFrz.two (QPFRow.rowI F par' γ L e n r) cn p x y).reg j)
      ((QFEcFrz.two (QPFRow.rowI F par' γ L e n r) cn p x y).bs j)
      ((QFEcFrz.two (QPFRow.rowI F par' γ L e n r) cn p x y).tA j) :=
  QFEcFrzAsg.asgFin_frzTwo (par' := par') (r := r.1) hL cn p x y j

/-- **The split modulus at a Type I row with the filter parameters of the top theorem** (`QPConstEx.fpT`
`= QUConst.qStar.par1`): both hypotheses of `QFEcSplit.twoRun_split` hold. -/
theorem split_two_fpT (n : ℕ) (r : RowKey'') (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ)
    (x y : coords e → ℝ) (j : ℕ)
    (E : LocIso (UL L) ((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rA j).Y
      ((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rB j).Y)
    (i : ((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rA j).Y.st.ord.idx) :
    ‖((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).πB j).gd (eoU E i) -
        ((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).πA j).gd i‖ ≤
      ‖(((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rB j).Y.st.ord.entry
            (eoU E i)).op -
          (((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rA j).Y.st.ord.entry i).op‖ +
        QFEcSplit.splitPar QPConstEx.fpT QPConstEx.fpT
          ((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rA j).Y.st
          ((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rB j).Y.st
          ((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rA j).F
          ((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rB j).F
          ((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rA j).gt
          ((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rB j).gt
          (((QFEcFrz.two (QPFRow.rowI F QPConstEx.fpT γ L e n r) cn p x y).rA j).Y.st.ord.entry i).op :=
  split_two (QPFRow.rowI F QPConstEx.fpT γ L e n r) QFEcSplit.psiPD_fpT QFEcSplit.fpT_gate cn p x y j E i

/-- The filter parameters of the parameter record of the top theorem are `fpT`. -/
theorem qStar_par1 : QUConst.qStar.par1 = QPConstEx.fpT := rfl

end TyI

section Geo
open QPFRow QPFRowRad QFEgNeed QFEcFrzChk

variable {ρ : FormalRow}

/-- **Geo's consumer check (W6) from the leaves with clock-indexed constants, without `hWz`.** -/
theorem frozenGR_of_leavesW0 {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {βL βS : ρ.κ → ℝ} (hsep : SepAll rt Pr) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ)
    (heng : QFEcPassW.EngLeavesW ρ rt.cn Pr S (baseFr rt) Wa Wz Wc ε us φ)
    (hread : LeadSecL rt Pr lead S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) Wc ε us φ) βL βS) :
    FrozenGR rt Pr lead S (fun k => βL k + βS k) :=
  frozenGR_of_eng hsep (eng_of_leavesW0 hε hε1 hus heng) hread

/-- **Geo's consumer check (W6) from the leaves of record of round four** (modulus form): `FrozenGR` at the
share `βL + βS` from (SEP-all), `EngLeavesM` and the read interface at the canonical ledger. -/
theorem frozenGR_of_leavesM {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {Wc ε us : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {βL βS : ρ.κ → ℝ} (hsep : SepAll rt Pr) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hus : 0 ≤ us)
    (Wa Wz : (ρ.κ → ℝ) → (ρ.κ → ℝ) → ℕ → ℝ)
    (heng : EngLeavesM ρ rt.cn Pr S (baseFr rt) Wa Wz Wc ε us φ)
    (hread : LeadSecL rt Pr lead S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ rt.cn (baseFr rt x) x y) Wc ε us φ) βL βS) :
    FrozenGR rt Pr lead S (fun k => βL k + βS k) :=
  frozenGR_of_eng hsep (eng_of_leavesM hε hε1 hus heng) hread

end Geo

end QFEcAuditR4
