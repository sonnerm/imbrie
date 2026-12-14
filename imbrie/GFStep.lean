import imbrie.I1OpStep
import imbrie.GFS2
import imbrie.GFS1

/-!
# GFStep · the roster invariant through the strong step `opStep` (GF round)

Design: `GF_design.md` §3.3. Work order: `GF_workorder.md` items S1, S2.

`I1OpStep.opStep` is the output of `stepData` (a `PW.GData`): carried ordinary records, atoms and
staying pending records are rebooked on the coarser partition `sPart L R'` of the stored cells of the
register after the commits; released pending records (grade `≥ b`, origin retired: `I_o ⊆ C` for a
committed `C`) become ordinary records booked on their rebooked extent; assigned items go into tables.
Nothing reads a value. The models are the rule's step lemmas `PWStepB.gstrong_j3` (released records,
from (P3)), `gstrong_p2`, `gstrong_p3`, and the (J2) clauses of the rule's strong step; they take
`IsGated` and `InterWF` but use only the coarsening of the partition, the origins being carried, and
"a retired origin lies in one new cell" (here: `I_o ⊆ C ⊆ S` and `S ∩ Λ` a new cell).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open PX.PW PX.RS I1OpStep

variable {L : ℕ}

/-- **S1. The roster invariant through the strong step**, given that the new partition coarsens the
old one, that the guard of every birth meeting `Λ` is a cell of the new partition, and `C ⊆ S` in `Λ`
for those births. -/
theorem roster_opStep (P : Params) (hP : P.Valid) (D : Diag L) (c : PP.StepCfg) (Z : GState L)
    (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : Roster P Z)
    (hco : I1VCompose.Coarsen Z (cc (commitBs c F bs)))
    (hcell : ∀ τ : TIx L bs, (sPart L (cc (commitBs c F bs))).cell (sCell (cc (commitBs c F bs)) bs τ) =
      clip L (I1VCompose.tS τ))
    (hCS : ∀ τ : TIx L bs, clip L (tC τ) ⊆ clip L (I1VCompose.tS τ)) :
    Roster P (opStep P D c Z F bs).1 :=
  roster_opStep' P hP D c Z F bs h hco hcell hCS

/-- **S2. The partition after the step is coherent with the register after the step** (stored cells
are the clips of the register's cells, the other cells free singletons), given disjoint cells. -/
theorem pcoh_opStep (P : Params) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (hd : (commitBs c F bs).cells.Pairwise (fun c c' => ¬ c.Meets c')) :
    PCoh (opStep P D c Z F bs).1.st (opStep P D c Z F bs).2 :=
  gfS2_pcoh P D c Z F bs hd

end PX.GF
