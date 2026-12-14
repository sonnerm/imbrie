import imbrie.QUCoreTab
import imbrie.QUGCbBase
import imbrie.QUP5Step
import imbrie.I1OpStep
import imbrie.QUO2aRun

/-! # QUCoreStep · one strong step of the run copy, read at two labels: the core's table plus a remainder

Round of 2026-12-07 night, worker `QUCore` (`UP_BRIEF2.md`). Log: `QU_CORE_log.md`.

The output of a strong step of DR-O2's run copy (`QUO2aRun.outStR g cn`) has the atoms: the unassigned atoms
of the input (untouched: `PX.StrongData.out` only rebooks them) and one new table per birth of the clock.
Read at two labels `u, v` (`dd A u v = Re A u u − Re A v v`, so `E(u) − E(v) = Σ_atoms dd`):

* **`erefDiff_outStR`**: `E(u) − E(v)` of the output is the sum of `dd` over the unassigned atoms and the new
  tables. No hypothesis.
* **`erefDiff_core`** (the identity at the own frame, one step): if the table of the birth `τ₀` is the
  canonical table of its assigned sum (written canonically, or (S3) for a diagonalising rotation), `E(u) − E(v) = tabΛ (core τ₀) (A_τ₀) u v + stepRest`, where `stepRest` is the sum of `dd` over
  the unassigned atoms and the OTHER new tables. No hypothesis on supports, frames or gaps.
* **`stepRest_eq_zero`**: if every unassigned atom and every other new table is blind to the pair
  (`dd = 0`), the row value after the step IS the table term of `τ₀` (`erefDiff_core_exact`).
* **`stepRest_frames`**: at a fixed intermediate state, `stepRest` of the copy's step datum
  (`QUO2aRun.stepDataT`) does not depend on the rotations of the clock when the other tables of the clock are
  canonical: the remainder does not read the frames of the births of the last clock.
* Blindness from supports: `dd_eq_zero_of_supp` (an operator supported where the labels agree);
  **`unassigned_blind`**: a bare or positive atom that is NOT assigned to the block `B` (no booked cell
  meets `clip L B`, `RS.AsgAtom`) and is supported on its booking is blind to every pair of labels that
  agree off `clip L B`. (An unassigned old TABLE is blind when its cell misses the changed sites; that is
  the candidate property (K4)/A2b of the register, left as a hypothesis where it is used.)
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset
open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep QUO2aRun

namespace QUCore

variable {L : ℕ}

/-! ## 1. Reading an operator at two labels -/

/-- **The read of an operator at two labels**: `Re A u u − Re A v v`. -/
def dd (A : Op L) (u v : Config L) : ℝ := (A u u).re - (A v v).re

theorem dd_canonTab (Q : Finset (Fin L)) (A : Op L) (u v : Config L) :
    dd (canonTab Q A) u v = tabΛ Q A u v := rfl

/-- An operator supported on a set where the labels agree is blind to the pair. -/
theorem dd_eq_zero_of_supp {A : Op L} {S : Finset (Fin L)} (hA : MFI.SupportedOn S A)
    {u v : Config L} (huv : ∀ y ∈ S, u y = v y) : dd A u v = 0 :=
  QUGCbBase.diag_sub_eq_zero hA huv

/-- The read is at most twice the operator norm. -/
theorem abs_dd_le (A : Op L) (u v : Config L) : |dd A u v| ≤ 2 * ‖A‖ := by
  have ha := abs_le.mp (QUP4Mat.re_diag_le A u)
  have hb := abs_le.mp (QUP4Mat.re_diag_le A v)
  unfold dd
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-! ## 2. One strong step of the run copy -/

section Step
variable {Z : GState L}

/-- **`E(u) − E(v)` after a strong step of the copy**: the unassigned atoms and the new tables. -/
theorem erefDiff_outStR (g : GData Z) (cn : g.tIdx → Bool) (u v : Config L) :
    Weak.eref (outStR g cn) u - Weak.eref (outStR g cn) v =
      ∑ j : {j // g.asgA j = none}, dd (Z.inter.st.atom j.1).op u v +
        ∑ τ, dd (outAtom g cn (.inr τ)).op u v := by
  rw [PN.eref_eq_sum, PN.eref_eq_sum, ← Finset.sum_sub_distrib]
  show ∑ a : {j // g.asgA j = none} ⊕ g.tIdx,
      (((outAtom g cn a).op u u).re - ((outAtom g cn a).op v v).re) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- **The remainder of a step at the birth `τ₀`**: the reads of the unassigned atoms and of the other new
tables. -/
def stepRest (g : GData Z) (cn : g.tIdx → Bool) (τ₀ : g.tIdx) (u v : Config L) : ℝ :=
  ∑ j : {j // g.asgA j = none}, dd (Z.inter.st.atom j.1).op u v +
    ∑ τ ∈ (univ : Finset g.tIdx).erase τ₀, dd (outAtom g cn (.inr τ)).op u v

/-- A new table written canonically has the canonical operator (any step datum). -/
theorem outAtom_canon_gen (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx) (h : cn τ = true) :
    (outAtom g cn (.inr τ)).op = canonTab (g.tCore τ) (g.Atab τ) := by
  show (cond (cn τ)
      (⟨canonTab (g.tCore τ) (g.Atab τ), .table (g.tCore τ) (g.rho τ), {g.tCell τ}⟩ :
        Atom L g.part.n)
      (g.toStrongData.out.atom (.inr τ))).op = _
  rw [h]
  rfl

/-- **The identity at the own frame, one step.** If the new table of `τ₀` is the canonical table of its
assigned sum (`htab`: by `outAtom_canon_gen` when it is written canonically; the identity (S3)
`T A T* = canonTab` when it is written by a diagonalising rotation), the row value after the step is its
table term plus the remainder of the step. -/
theorem erefDiff_core (g : GData Z) (cn : g.tIdx → Bool) (u v : Config L) (τ₀ : g.tIdx)
    (htab : (outAtom g cn (.inr τ₀)).op = canonTab (g.tCore τ₀) (g.Atab τ₀)) :
    Weak.eref (outStR g cn) u - Weak.eref (outStR g cn) v =
      tabΛ (g.tCore τ₀) (g.Atab τ₀) u v + stepRest g cn τ₀ u v := by
  have h : dd (outAtom g cn (.inr τ₀)).op u v = tabΛ (g.tCore τ₀) (g.Atab τ₀) u v := by
    rw [htab]
    rfl
  rw [erefDiff_outStR, ← Finset.add_sum_erase univ _ (mem_univ τ₀), h]
  unfold stepRest
  ring

/-- **Blind remainder.** If every unassigned atom and every other new table is blind to the pair, the
remainder of the step vanishes. -/
theorem stepRest_eq_zero (g : GData Z) (cn : g.tIdx → Bool) (u v : Config L) (τ₀ : g.tIdx)
    (hat : ∀ j, g.asgA j = none → dd (Z.inter.st.atom j).op u v = 0)
    (htab : ∀ τ, τ ≠ τ₀ → dd (outAtom g cn (.inr τ)).op u v = 0) :
    stepRest g cn τ₀ u v = 0 := by
  unfold stepRest
  rw [Finset.sum_eq_zero (fun j _ => hat j.1 j.2),
    Finset.sum_eq_zero (fun τ hτ => htab τ (Finset.ne_of_mem_erase hτ)), add_zero]

/-- **Exactness.** With a blind remainder the row value after the step IS the table term of `τ₀`. -/
theorem erefDiff_core_exact (g : GData Z) (cn : g.tIdx → Bool) (u v : Config L) (τ₀ : g.tIdx)
    (h₀ : (outAtom g cn (.inr τ₀)).op = canonTab (g.tCore τ₀) (g.Atab τ₀))
    (hat : ∀ j, g.asgA j = none → dd (Z.inter.st.atom j).op u v = 0)
    (htab : ∀ τ, τ ≠ τ₀ → dd (outAtom g cn (.inr τ)).op u v = 0) :
    Weak.eref (outStR g cn) u - Weak.eref (outStR g cn) v =
      tabΛ (g.tCore τ₀) (g.Atab τ₀) u v := by
  rw [erefDiff_core g cn u v τ₀ h₀, stepRest_eq_zero g cn u v τ₀ hat htab, add_zero]

/-- The remainder is at most twice the masses it reads: the unassigned atoms that are not blind and the
other new tables that are not blind. -/
theorem abs_stepRest_le (g : GData Z) (cn : g.tIdx → Bool) (u v : Config L) (τ₀ : g.tIdx) :
    |stepRest g cn τ₀ u v| ≤
      ∑ j : {j // g.asgA j = none}, |dd (Z.inter.st.atom j.1).op u v| +
        ∑ τ ∈ (univ : Finset g.tIdx).erase τ₀, |dd (outAtom g cn (.inr τ)).op u v| := by
  unfold stepRest
  exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (Finset.abs_sum_le_sum_abs _ _))

end Step

/-! ## 3. The copy's step datum: the remainder does not read the rotations of the clock -/

section StepT
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

/-- **At a fixed intermediate state the remainder of the copy's step does not read the rotations of the
clock**, when the other tables of the clock are canonical. -/
theorem stepRest_frames (t t' : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ)
    (cn : TIx L bs → Bool) (τ₀ : TIx L bs) (u v : Config L)
    (hcn : ∀ τ, τ ≠ τ₀ → cn τ = true) :
    stepRest (stepDataT P Z R' bs t) cn τ₀ u v = stepRest (stepDataT P Z R' bs t') cn τ₀ u v := by
  unfold stepRest
  refine congr (congrArg HAdd.hAdd ?_) ?_
  · rfl
  · refine Finset.sum_congr rfl fun τ hτ => ?_
    have hne : τ ≠ τ₀ :=
      ((@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _).1 hτ).1
    rw [QUP5.atom_inr_canon P Z R' bs t t' cn τ (hcn τ hne)]

/-- An atom is unassigned in the copy's step exactly when no birth of the clock claims it. -/
theorem asgA_none_iff (t : Fin bs.length → Matrix.unitaryGroup (Config L) ℂ) (j : Z.st.aIdx) :
    (stepDataT P Z R' bs t).asgA j = none ↔ ∀ τ : TIx L bs, ¬ AsgAtom Z (tB τ) j := by
  show (if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then some (Classical.choose h) else none) = none ↔ _
  constructor
  · intro h τ hτ
    have hex : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j := ⟨τ, hτ⟩
    rw [dite_eq_left hex] at h
    exact Option.some_ne_none _ h
  · intro h
    have hne : ¬ ∃ τ : TIx L bs, AsgAtom Z (tB τ) j := fun ⟨τ, hτ⟩ => h τ hτ
    rw [dite_eq_right hne]

end StepT

/-! ## 4. Blindness of the unassigned bare and positive atoms -/

section Blind
variable (Z : GState L)

/-- **A bare or positive atom that is not assigned to `B` is blind to labels that agree off `clip L B`**,
when it is supported on its booking (`QUT1Ref.AtomSupp`): no cell of its booking meets `clip L B`. -/
theorem unassigned_blind (hs : QUT1Ref.AtomSupp Z.st) (B : PP.Iv) (j : Z.st.aIdx)
    (hnt : ¬ (Z.st.atom j).IsTable) (hna : ¬ AsgAtom Z B j) {u v : Config L}
    (huv : ∀ i, i ∉ clip L B → u i = v i) :
    dd (Z.st.atom j).op u v = 0 := by
  refine dd_eq_zero_of_supp (hs j) fun y hy => huv y fun hyB => hna ?_
  have hc : Z.st.part.cellOf y ∈ (Z.st.atom j).book := (Partition.mem_phys _).1 hy
  have hmeet : (Z.st.part.cell (Z.st.part.cellOf y) ∩ clip L B).Nonempty :=
    ⟨y, Finset.mem_inter.2 ⟨Z.st.part.mem_cellOf y, hyB⟩⟩
  unfold AsgAtom
  cases hk : (Z.st.atom j).kind with
  | bare src => exact ⟨_, hc, hmeet⟩
  | pos p x α I0 => exact ⟨_, hc, hmeet⟩
  | table K ρ => exact absurd ⟨K, ρ, hk⟩ hnt

end Blind

end QUCore
