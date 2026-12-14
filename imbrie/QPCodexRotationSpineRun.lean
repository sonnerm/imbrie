import imbrie.QPCodexRotationSpine
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsCRun
import imbrie.QPCodexCellRuleRun
import imbrie.QPCodexCellRuleClock
import imbrie.QPCodexRotationMask

/-! # The last word-formation clock of the physical ledger

A fresh word records its weak-pass clock. A carried record keeps its previous
clock, including when a pending record becomes ordinary. A new opaque residual
and the starting ledger have cutoff zero. These rules read only the record
indices. They agree with reading the conjugations of the transported expression.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cover QPBXT
open QPBXTC QPCodex.CellRule QPCodex.RotationMask

namespace QPCodex.RotationSpine

variable {L : ℕ}

/-- The formation clock of each ordinary and pending record. -/
structure RecordClocks (Y : GState L) where
  ord : Y.st.ord.idx → ℕ
  pend : Y.st.pend.idx → ℕ

/-- Only a newly formed word starts its clock at this pass. A residual
becomes opaque, so its exposed history starts at zero. -/
def RecordClocks.pass {Y : GState L} (c : RecordClocks Y) (P : Params) (j : ℕ) :
    RecordClocks (gpassZ P Y) where
  ord
    | .inl i => c.ord i.1
    | .inr _ => j
  pend
    | .inl (.inl q) => c.pend q
    | .inl (.inr (.inl _)) => 0
    | .inl (.inr (.inr _)) | .inr _ => j

/-- Rotation and release preserve a record's word-formation clock. -/
def RecordClocks.step {Y : GState L} (c : RecordClocks Y) (g : GData Y) :
    RecordClocks g.out where
  ord
    | .inl i => c.ord i
    | .inr q => c.pend q.1
  pend q := c.pend q.1

/-- Formation clocks read from the actual weak-pass and strong-step indices. -/
def historyClocks (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    (j : ℕ) → RecordClocks (F.runAt γ ω L j).1
  | 0 => ⟨fun _ => 0, fun _ => 0⟩
  | j + 1 => ((historyClocks F γ ω L j).pass (F.Pr γ ω) j).step
      (safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
        (F.runAt γ ω L j).1 (F.runAt γ ω L j).2)

private def readClocks {Y : GState L} (b : ℕ) (e : CExP Y) : RecordClocks Y :=
  ⟨fun i => formationClock b (e.ord i), fun q => formationClock b (e.pend q)⟩

private theorem read_pass {Y : GState L} (P : Params) (j : ℕ) (e : CExP Y) :
    readClocks j (e.pass P j) = (readClocks j e).pass P j := by
  apply congrArg₂ RecordClocks.mk
  · funext i
    rcases i with i | w <;> rfl
  · funext q
    rcases q with ((q | i | w | w) | z) <;> rfl

private theorem read_step {Y : GState L} (j : ℕ) (e : CExP Y) (g : GData Y) :
    readClocks (j+1) (e.step g) = (readClocks j e).step g := by
  apply congrArg₂ RecordClocks.mk
  · funext i
    rcases i with i | q <;> rfl
  · rfl

private theorem read_history (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) (j : ℕ) :
    readClocks j (texCAt F γ ω L j) = historyClocks F γ ω L j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let g := safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (F.runAt γ ω L j).1 (F.runAt γ ω L j).2
    exact (read_step j ((texCAt F γ ω L j).pass (F.Pr γ ω) j) g).trans
      (congrArg (fun c => RecordClocks.step c g)
        ((read_pass (F.Pr γ ω) j (texCAt F γ ω L j)).trans
          (congrArg (fun c => RecordClocks.pass c (F.Pr γ ω) j) ih)))

/-- For both ledgers the index history agrees with the clock obtained by
following unary operations down to the first branching expression. -/
theorem formationClock_eq_history (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    (∀ i, formationClock j ((texCAt F γ ω L j).ord i) = (historyClocks F γ ω L j).ord i) ∧
    (∀ q, formationClock j ((texCAt F γ ω L j).pend q) = (historyClocks F γ ω L j).pend q) :=
  ⟨fun i => congrArg (fun c => c.ord i) (read_history F γ ω L j),
   fun q => congrArg (fun c => c.pend q) (read_history F γ ω L j)⟩

/-- At stage zero the cutoff is zero. At each later stage the enclosing
rotation is at or after the last word formation. -/
theorem historyClocks_le_pred (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    (∀ i, (historyClocks F γ ω L j).ord i ≤ j - 1) ∧
    (∀ q, (historyClocks F γ ω L j).pend q ≤ j - 1) := by
  cases j with
  | zero => exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  | succ j =>
    have h := formationClock_eq_history F γ ω L (j+1)
    constructor
    · intro i
      rw [← h.1 i]
      rcases i with i | q <;> exact formationClock_le j _
    · intro q
      rw [← h.2 q]
      exact formationClock_le j _

/-- The suffix estimate for an ordinary record and for a pending record,
before forming the outer shell. It holds for every cut of their traces. -/
theorem records_singlePosition (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j s : ℕ)
    (cut : Note L → Bool) :
    let e := texCAt F γ ω L j
    let T := runRotation F γ ω L
    (∀ i (tr : RotationTrace T j (e.ord i)), (historyClocks F γ ω L j).ord i ≤ s →
      SinglePosition (clockAt cut (e.ord i) tr) s) ∧
    (∀ q (tr : RotationTrace T j (e.pend q)), (historyClocks F γ ω L j).pend q ≤ s →
      SinglePosition (clockAt cut (e.pend q) tr) s) := by
  have h := formationClock_eq_history F γ ω L j
  exact ⟨fun i tr hs => singlePosition_of_formation cut j le_rfl s _ tr ((h.1 i).le.trans hs),
    fun q tr hs => singlePosition_of_formation cut j le_rfl s _ tr ((h.2 q).le.trans hs)⟩

section Physical
variable (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (cut : Note L → Bool)
local notation "clk" => physicalClock F γ L ω j i t cut
local notation "cells" => physicalCells F γ L ω j i t cut
local notation "birth" => RecordClocks.ord (historyClocks F γ ω L j) i

/-- At every suffix clock the entire actual shell has at most one rotation
address. The shadow's outer connector branches are opaque. -/
theorem physical_singlePosition {s : ℕ} (hs : birth ≤ s) : SinglePosition clk s := by
  let tr := rotationTrace_texShellAtC F γ ω L j i t
  obtain ⟨q, hq⟩ := (records_singlePosition F γ ω L j s cut).1 i tr.2.1 hs
  refine ⟨0 :: 0 :: 0 :: q, ?_⟩
  intro p hp
  rcases p with _ | ⟨_ | k, p⟩
  · cases hp
  · rcases p with _ | ⟨_ | k, p⟩
    · cases hp
    · rcases p with _ | ⟨_ | k, p⟩
      · cases hp
      · exact congrArg (fun r => 0 :: 0 :: 0 :: r) (hq p hp)
      · cases hp
    · cases hp
  · change (if _ : k < t.conns.length then none else none) = some s at hp
    split at hp <;> cases hp

/-- At and after formation, a site is charged by at most one full physical
rotation mask. The bound holds even for an arbitrary labelled shadow. -/
theorem physical_maskCount_suffix (a : LEx L) (U : Finset ℤ) (x : Fin L)
    {s : ℕ} (hs : birth ≤ s) : maskCount clk cells U s x a [] ≤ 1 :=
  maskCount_le_one_of_singlePosition clk cells U s x (physical_singlePosition F γ ω L j i t cut hs) a

end Physical
end QPCodex.RotationSpine
