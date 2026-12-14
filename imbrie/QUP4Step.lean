import imbrie.QUP4Mat

/-! # QUP4Step · one strong step at frozen frames, on the actual step of the run copy

Round of 2026-12-07 21:00, row `QUP4` (`UP_BRIEF2.md`). Log: `QU_P4_log.md`.

The step of DR-O2's run copy (`QUO2aRun.opStepT`, output `QUO2aRun.outStR g cn` of the step datum `g`) keeps
the unassigned atoms, adds one table per birth (canonical where `cn`, else `T A_τ T*` with the product
frame `T = g.Tall`), and carries the records (`T g T*`; records do not enter the reference).

* **`D_outStR`**: the reference of the output IS `QUP4Mat.outRef` of the step's assignment, with the tables
  `QUP4Mat.frozenTab cn (g.tCore) (g.Tall)`, the input atoms, and the assigned pending sums `pendSum`
  (`atab_eq`: `A_τ = asum …`). No hypothesis.
* **`outRef_equiv`**: `outRef` is invariant under re-indexing atoms and tables (an equivalence that carries
  the assignment).
* **`step_excess_pair`** (the frozen step at two points of a line): two step data `g` (at `Z`) and `g'`
  (at `Z'`) with the same syntax — equivalences of atoms and tables carrying the assignment, the table modes
  and the cores — and the same product frame (`g'.Tall = g.Tall`: frozen rotations, same partition), that
  frame commuting with `Zop d`, `d` outside the cores of the canonical tables, Hermitian slices. Then the
  excess of the output reference is at most the sum of the excesses of the input atoms plus the changes of
  the assigned pending sums: **a frozen strong step does not amplify the excess**.

What is NOT here (the residual "syntax transport"): that the steps of the all-frozen run at two points of
one `h_d`-line have the same syntax in this sense. On paper this is QU_DR_log S1 (no discrete decision of
the run reads a value except the `R_g ≠ 0` re-indexing); in Lean the index types of the two states are
different types, and the equivalences must be built (upstream's `I1RLDefs.LocIso` does this for names
inside a box, `QLRun.LocEq` for equal values; a near-values version does not exist).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Matrix Finset

namespace QUP4Step

open MBL ImbrieModel PX PX.PW QUP4Mat

variable {L : ℕ}

/-! ## 1. The actual step's reference -/

/-- **The assigned pending sum of a table** (the second part of `PX.StrongData.Atab`). -/
def pendSum {Z : GState L} (g : GData Z) (τ : g.tIdx) : Op L :=
  ∑' q, if g.asgQ q = some τ then (Z.inter.st.pend.entry q).op else 0

theorem atab_eq {Z : GState L} (g : GData Z) (τ : g.tIdx) :
    g.Atab τ = asum g.asgA (fun j => (Z.inter.st.atom j).op) (pendSum g) τ :=
  rfl

/-- **The reference of the output of a step of the run copy** is `outRef` of the step: unassigned atoms,
plus the table of every birth (`canonTab` where `cn`, else `Tall · A_τ · Tall*`). -/
theorem D_outStR {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) :
    (QUO2aRun.outStR g cn).D =
      outRef g.asgA (frozenTab cn g.tCore ((g.Tall : unitaryGroup (Config L) ℂ) : Op L))
        (fun j => (Z.inter.st.atom j).op) (pendSum g) := by
  unfold PX.State.D outRef
  show ∑ a : {j // g.asgA j = none} ⊕ g.tIdx, (QUO2aRun.outAtom g cn a).op = _
  rw [Fintype.sum_sum_type]
  congr 1
  · exact (Finset.sum_subtype (p := fun j => g.asgA j = none) (univ.filter (fun j => g.asgA j = none))
      (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun j => (Z.inter.st.atom j).op)).symm
  · refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [QUO2aRun.outAtom, frozenTab]
    cases cn τ <;> rfl

/-! ## 2. Re-indexing -/

section Reindex
variable {ι ι' τι τι' : Type} [Fintype ι] [Fintype ι'] [Fintype τι] [Fintype τι'] [DecidableEq τι]
  [DecidableEq τι']

omit [Fintype τι] [Fintype τι'] in
theorem asum_equiv (eA : ι ≃ ι') (eT : τι ≃ τι') (asg : ι → Option τι) (asg' : ι' → Option τι')
    (hasg : ∀ i, asg' (eA i) = (asg i).map eT) (a' : ι' → Op L) (p' : τι' → Op L) (τ : τι) :
    asum asg' a' p' (eT τ) = asum asg (fun i => a' (eA i)) (fun t => p' (eT t)) τ := by
  unfold asum
  congr 1
  refine (Finset.sum_equiv eA (fun i => ?_) (fun i _ => rfl)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasg]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    cases hi : asg i with
    | none => rw [hi] at h; exact absurd h (by simp)
    | some t =>
      rw [hi] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [eT.injective h]

/-- **`outRef` is invariant under re-indexing** atoms and tables by equivalences that carry the
assignment and the table map. -/
theorem outRef_equiv (eA : ι ≃ ι') (eT : τι ≃ τι') (asg : ι → Option τι) (asg' : ι' → Option τι')
    (hasg : ∀ i, asg' (eA i) = (asg i).map eT) (tab : τι → Op L → Op L) (tab' : τι' → Op L → Op L)
    (htab : ∀ τ, tab' (eT τ) = tab τ) (a' : ι' → Op L) (p' : τι' → Op L) :
    outRef asg' tab' a' p' = outRef asg tab (fun i => a' (eA i)) (fun t => p' (eT t)) := by
  unfold outRef
  congr 1
  · refine (Finset.sum_equiv eA (fun i => ?_) (fun i _ => rfl)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasg, Option.map_eq_none_iff]
  · rw [← Equiv.sum_comp eT]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [htab, asum_equiv eA eT asg asg' hasg]

end Reindex

/-! ## 3. The frozen step at two points of a line -/

/-- **One strong step at frozen frames, between two points with the same syntax.** -/
theorem step_excess_pair {Z Z' : GState L} (g : GData Z) (g' : GData Z') (cn : g.tIdx → Bool)
    (cn' : g'.tIdx → Bool) (eA : Z.inter.st.aIdx ≃ Z'.inter.st.aIdx) (eT : g.tIdx ≃ g'.tIdx)
    (hasg : ∀ j, g'.asgA (eA j) = (g.asgA j).map eT) (hcn : ∀ τ, cn' (eT τ) = cn τ)
    (hcore : ∀ τ, g'.tCore (eT τ) = g.tCore τ)
    (hT : ((g'.Tall : unitaryGroup (Config L) ℂ) : Op L) = g.Tall)
    {d : Fin L} (hTZ : Commute ((g.Tall : unitaryGroup (Config L) ℂ) : Op L) (Zop d))
    (hQ : ∀ τ, cn τ = true → d ∉ g.tCore τ)
    (hH : ∀ τ, cn τ = true → ∀ e, (BHFibers.slice (g.tCore τ) (g.Atab τ) e).IsHermitian)
    (hH' : ∀ τ, cn τ = true → ∀ e, (BHFibers.slice (g.tCore τ) (g'.Atab (eT τ)) e).IsHermitian)
    (c : Z.inter.st.aIdx → ℝ) :
    ‖(QUO2aRun.outStR g' cn').D - (QUO2aRun.outStR g cn).D - ((∑ j, c j : ℝ) : ℂ) • Zop d‖ ≤
      ∑ j, ‖(Z'.inter.st.atom (eA j)).op - (Z.inter.st.atom j).op - (c j : ℂ) • Zop d‖ +
        ∑ τ, ‖pendSum g' (eT τ) - pendSum g τ‖ := by
  have htab : ∀ τ, frozenTab cn' g'.tCore ((g'.Tall : unitaryGroup (Config L) ℂ) : Op L) (eT τ) =
      frozenTab cn g.tCore ((g.Tall : unitaryGroup (Config L) ℂ) : Op L) τ := by
    intro τ
    funext A
    unfold frozenTab
    rw [hcn, hcore, hT]
  rw [D_outStR, D_outStR, outRef_equiv eA eT g.asgA g'.asgA hasg _ _ htab]
  refine step_excess g.asgA cn g.tCore (g.Tall).2 hTZ hQ (fun j => (Z.inter.st.atom j).op)
    (fun j => (Z'.inter.st.atom (eA j)).op) (pendSum g) (fun t => pendSum g' (eT t)) c ?_ ?_
  · intro τ hτ e
    have h := hH τ hτ e
    rwa [atab_eq] at h
  · intro τ hτ e
    have h := hH' τ hτ e
    rwa [atab_eq, asum_equiv eA eT g.asgA g'.asgA hasg] at h

end QUP4Step
