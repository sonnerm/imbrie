import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncFRun
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsTag
import imbrie.QPCodexLiveMassF3
import imbrie.QPLiveMBorn
import imbrie.QPLiveMSum
import imbrie.QPRun
import imbrie.QPT2Cover

/-! # The M3 terminal-shell charge on the physical run

Michael's option A charges every non-fresh shell for its whole life.
A tagged list keeps terminal and nonterminal occurrences separate and
retains multiplicity. The nonterminal contribution is exactly the
previous live mass. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel QPRun QPT2Cover QPBXT QPBXTC QPBXM
open QPBXEncF QPBXEncFChk QPLiveM

namespace QPCodex

variable {L : ℕ}

/-- The flag is true for a terminal principal. Fresh shells contribute no
entry. The clock interval is half open and is inherited from the enclosing shell. -/
def shellLives (cut : Note L → Bool) : Bool → ℕ → CEx L → List (Bool × Ent L)
  | _, _, .tex _ | _, _, .leaf .. | _, _, .res .. => []
  | fr, b, .pinch e | fr, b, .offd e | fr, b, .conj _ e => shellLives cut fr b e
  | fr, b, .note m e => if cut m then [] else shellLives cut fr b e
  | fr, b, .word _ s m sh =>
      shellLives cut fr b s ++ (List.ofFn fun k : Fin m => shellLives cut fr b (sh k)).flatten
  | fr, b, .shell σ _ _ p n _ cs =>
      ((if fr then [] else [(decide (QPBXTCSel.nSh cut p = 0), σ.S, σ.clock, b)]) ++
        shellLives cut false σ.clock p) ++
        (List.ofFn fun k : Fin n => shellLives cut true σ.clock (cs k)).flatten

/-- Select the entries of the requested kind without changing their order. -/
def entriesOf (terminal : Bool) (xs : List (Bool × Ent L)) : List (Ent L) :=
  xs.filterMap fun x => if x.1 = terminal then some x.2 else none

/-- Selecting nonterminal occurrences recovers the original live list, including repeats. -/
theorem nonterminalEntries_eq_liveList (cut : Note L → Bool) :
    ∀ fr b (e : CEx L), entriesOf false (shellLives cut fr b e) = liveList cut fr b e
  | _, _, .tex _ | _, _, .leaf .. | _, _, .res .. => rfl
  | fr, b, .pinch e | fr, b, .offd e | fr, b, .conj _ e => nonterminalEntries_eq_liveList cut fr b e
  | fr, b, .note m e => by
      by_cases h : cut m
      · simp [shellLives, liveList, entriesOf, h]
      · simpa [shellLives, liveList, h] using nonterminalEntries_eq_liveList cut fr b e
  | fr, b, .word _ s m sh => by
      have hs := nonterminalEntries_eq_liveList cut fr b s
      have hk := fun k : Fin m => nonterminalEntries_eq_liveList cut fr b (sh k)
      simp only [entriesOf] at hs hk ⊢
      simp only [shellLives, liveList, List.filterMap_append, List.filterMap_flatten,
        List.map_ofFn, Function.comp_def, hs, hk]
  | fr, b, .shell σ _ _ p n _ cs => by
      have hp := nonterminalEntries_eq_liveList cut false σ.clock p
      have hk := fun k : Fin n => nonterminalEntries_eq_liveList cut true σ.clock (cs k)
      simp only [entriesOf] at hp hk ⊢
      cases fr <;> by_cases ht : QPBXTCSel.nSh cut p = 0 <;>
        simp [shellLives, liveList, List.filterMap_flatten, List.map_ofFn, hp, hk, ht, Function.comp_def]

/-- Whole-run live mass with the terminal exemption removed. -/
def allLiveMass (cut : Note L → Bool) (N : ℕ → Finset (Fin L)) (fr : Bool) (b : ℕ) (e : CEx L) : ℕ :=
  ((shellLives cut fr b e).map fun x => pay N x.2).sum

/-- The extra contribution required by option A. -/
def terminalLiveMass (cut : Note L → Bool) (N : ℕ → Finset (Fin L)) (fr : Bool) (b : ℕ)
    (e : CEx L) : ℕ :=
  ((entriesOf true (shellLives cut fr b e)).map (pay N)).sum

private theorem sum_parts (N : ℕ → Finset (Fin L)) (xs : List (Bool × Ent L)) :
    (xs.map fun x => pay N x.2).sum =
      ((entriesOf false xs).map (pay N)).sum + ((entriesOf true xs).map (pay N)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, e⟩ := x
    cases f <;> simp [entriesOf] at ih ⊢ <;> omega

/-- The revised mass is the old mass plus the full lives of the omitted terminal occurrences. -/
theorem allLiveMass_eq (cut : Note L → Bool) (N : ℕ → Finset (Fin L)) (fr : Bool) (b : ℕ)
    (e : CEx L) :
    allLiveMass cut N fr b e = liveMassR cut N fr b e + terminalLiveMass cut N fr b e := by
  rw [allLiveMass, sum_parts, nonterminalEntries_eq_liveList, liveMassR_eq_sum]
  rfl

variable {F : RuleFam} {γ : ℝ}

/-- The quantitative obligation for a chosen mass on all capped shells of the run. -/
def ShellLiveBound (mass : ∀ {L : ℕ}, (Note L → Bool) → (ℕ → Finset (Fin L)) →
    Bool → ℕ → CEx L → ℕ) (Y : YRuleC F γ) (K : ℝ) : Prop :=
  ∀ L ω j i t, CapFail F γ L ω j i t →
    (mass (Y.cut L ω j i t) (newCells F γ ω L) true (j + 1) (texShellAtC F γ ω L j i t) : ℝ)
      ≤ K * grade F γ ω L j i

/-- Assemble the revised bound without asking terminal windows to satisfy a pointwise overlap bound. -/
theorem allLiveBound_of_parts {Y : YRuleC F γ} {Kn Kt : ℝ}
    (hn : LiveMassRStmt Y Kn) (ht : ShellLiveBound (@terminalLiveMass) Y Kt) :
    ShellLiveBound (@allLiveMass) Y (Kn + Kt) := by
  intro L ω j i t hf
  rw [allLiveMass_eq, Nat.cast_add, add_mul]
  exact add_le_add (hn L ω j i t hf) (ht L ω j i t hf)

/-- On F3, the nonterminal part has already been paid. Only the aggregate
terminal bound is needed to apply this estimate on the revised mass. -/
theorem allLiveBound_F3_of_terminal {P : DisorderLaw} {q : QXFinal3.Par} {γ Kt : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ)
    (ht : ShellLiveBound (@terminalLiveMass) (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) Kt) :
    ShellLiveBound (@allLiveMass) (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) (618 + Kt) :=
  allLiveBound_of_parts (nonterminalLiveMass_F3 hγ) ht

/-- The physical birth-mass theorem bounds the full life of a single terminal
occurrence by its end scale and the length of its window hull. -/
theorem pay_le_birthBudget_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω)
    (hh : (QXFinal3.F3 P q).HardIn L ω) (e : Ent L) :
    (pay (newCells (QXFinal3.F3 P q) γ ω L) e : ℝ) ≤
      525 * ((QXFinal3.F3 P q).par.a e.2.2 : ℝ) + 1 / 10^12 * (ivOf e.1).len := by
  let N := newCells (QXFinal3.F3 P q) γ ω L
  have hsub : Ico e.2.1 e.2.2 ⊆ range e.2.2 := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have h : pay N e ≤ ∑ t ∈ range e.2.2, (runsMeet (N t) e.1).card :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  exact (Nat.cast_le.mpr h).trans (bornRunR_F3 hγ L ω hω hh e.2.2 e.1)

end QPCodex
