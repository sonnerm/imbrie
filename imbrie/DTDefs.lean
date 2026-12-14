import imbrie.DTF2
import imbrie.I1WRun
import imbrie.I1WTRun
import imbrie.I1TCover
import imbrie.I1H5Frame

/-!
# DTDefs · DT1 and DT2 at one state of the completed run (DT round)

Design: `DT_design.md` §§1–3. Work order: `DT_workorder.md` items F1, F2.

Objects: a state `X : PX.State L` of `𝔚` with its formal register `F` and stored gates `gt` (the data of
`I1WRun.WSt`), its frame `X.S`, its interface cores `I1TCover.coreList X F gt` (register order, physical
tables `tabSum`, gates `gt`), the corrected split `I1WTRun.splitT`.

**Definitions** (root, frozen):

* `RegOrd F`: of two cores in register order, the older one's guard misses the younger one's quantum
  interval (integer intervals). This is the register fact behind "every control of a core precedes it"
  (`dt_diag.md` §3, "Order and boundary"); it holds along the formal register of an admissible history
  (item S1: `regOrd_commitBs`, `regOrd_fReg`).
* `wtab X K`: the **working** table with core `K` (the sum of the table atoms with core `K`; one under
  (X2)). Its physical value is `tabSum X K` (`tabSum_eq_phys_wtab`, proved).
* `eT X F k z`: the real part of the diagonal entry at `z` of the working table of the `k`-th core of
  `regIn F` (`0` past the end).
* `TabLoc X F`: every working table acts on the clip of its core's frozen guard ((X2) as in `OpH.suppT`,
  summed over the tables with that core).
* `GapInv X F gt`: the gap clause in the working frame: for every core meeting `Λ` with `χ ≠ 0`, `g ≠ 0`
  and the diagonal entries of its working table are `|g|`-separated between configurations that differ
  only on its core. It is set at the birth (from the gate and `Diag.spec`) and kept, because a surviving
  table is never rotated (item S2).
* `DiagAll par x`: DT2 without coefficients at a state of the run: the corrected split of **every**
  operator is diagonal.

**Statements** (frozen; all proved: F1 `DTF1`, F2 `DTF2`, L1/L2 in `DTListThm`):

* **F1 `frameRes_of`** (DT1 at a state): `FrameInv`, `RegDisj`, `RegOrd`, (F-b) at the free sites,
  (F-c), W12, `TabLoc`, `GapInv` give `FrameRes X.S (coreList X F gt) (eT X F)`.
* **F2 `diagAll_of`** (DT2 at a state): from F1 with L1.

Proved here (one line each): `tabSum_eq_phys_wtab`,
`gd_diag_of_diagAll` (the hypothesis `hd` of `I1WTSupp.primOK_T`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace PX.DT

open MBL PX PX.RS I1WRun I1TCover I1WTRun I1H5Frame

variable {L : ℕ}

/-! ## Definitions -/

/-- **The order of the register**: of two cores in register order, the older one's frozen guard misses
the younger one's quantum interval (a later birth meeting an older guard absorbs it, (G2)). -/
def RegOrd (F : PP.Reg) : Prop := F.cores.Pairwise fun P Q => ¬ P.guard.Meets Q.iv

/-- **The working table with core `K`**: the sum of the table atoms with core `K` (one under (X2)). -/
def wtab (X : State L) (K : Finset (Fin L)) : Op L :=
  ∑ j ∈ univ.filter (fun j => IsTabOf X j K), (X.atom j).op

/-- The diagonal entry at `z` of the working table of the `k`-th core of `regIn F` (real part). -/
def eT (X : State L) (F : PP.Reg) (k : ℕ) (z : Config L) : ℝ :=
  match (regIn (L := L) F)[k]? with
  | some Pc => (wtab X (clip L Pc.iv) z z).re
  | none => 0

/-- **(X2), tables**: every working table acts on the clip of its core's frozen guard. -/
def TabLoc (X : State L) (F : PP.Reg) : Prop :=
  ∀ Pc ∈ regIn (L := L) F, I1FTens.Loc (clip L Pc.guard) (wtab X (clip L Pc.iv))

/-- **The gap clause in the working frame**: a gated core meeting `Λ` has `g ≠ 0`, and the diagonal
entries of its working table at two configurations that differ only on its core are more than `|g|`
apart. -/
def GapInv (X : State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) : Prop :=
  ∀ Pc ∈ regIn (L := L) F, (gt Pc.iv).1 ≠ 0 → (gt Pc.iv).2 ≠ 0 ∧
    ∀ z z' : Config L, (∀ i, i ∉ clip L Pc.iv → z i = z' i) → z ≠ z' →
      |(gt Pc.iv).2| < |(wtab X (clip L Pc.iv) z z).re - (wtab X (clip L Pc.iv) z' z').re|

/-- **DT2 without coefficients** at a state of the run: the corrected split of every operator is
diagonal in the working frame. -/
def DiagAll (par : I1FRun.Params) (x : WSt L) : Prop :=
  ∀ M : Op L, (splitT par x.Y.st x.F x.gt M).IsDiag

/-! ## Proved bookkeeping -/

/-- The physical table is the physical value of the working table. -/
theorem tabSum_eq_phys_wtab (X : State L) (K : Finset (Fin L)) :
    tabSum X K = I1OpPhys.phys X (wtab X K) := by
  unfold tabSum wtab
  exact (I1VFrame.phys_sum _ X _).symm

/-- **The all-record diagonality** (the hypothesis `hd` of `I1WTSupp.primOK_T`) from DT2. -/
theorem gd_diag_of_diagAll {par : I1FRun.Params} {x : WSt L} (h : DiagAll par x) :
    ∀ i, (splitT par x.Y.st x.F x.gt (x.Y.st.ord.entry i).op).IsDiag :=
  fun _ => h _

/-! ## DT1 and DT2 at a state (frozen) -/

/-- **Item F1 (DT1 at a state).** The frame of a state is a resolution of its interface cores in the sense
of `FrameRes`: from the frame invariant (H-1), the order and disjointness of the register, (F-b) at the
free sites, (F-c), W12, the support of the tables and the gap clause. -/
theorem frameRes_of {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} (hfi : FrameInv X F)
    (hR : RegDisj F) (hO : RegOrd F) (hB : I1VFrame.FBf X F) (hC : I1VFrame.FC X)
    (hH : I1WHerm.HermSt X) (hTL : TabLoc X F) (hG : GapInv X F gt) :
    FrameRes (X.S : Op L) (coreList X F gt) (eT X F) := by
  exact F1.frameRes_of' hfi hR hO hB hC hH hTL hG

/-- **Item F2 (DT2 at a state, diagonal form).** -/
theorem diagAll_of (par : I1FRun.Params) {x : WSt L} (hfi : FrameInv x.Y.st x.F)
    (hR : RegDisj x.F) (hO : RegOrd x.F) (hB : I1VFrame.FBf x.Y.st x.F) (hC : I1VFrame.FC x.Y.st)
    (hH : I1WHerm.HermSt x.Y.st) (hTL : TabLoc x.Y.st x.F) (hG : GapInv x.Y.st x.F x.gt) :
    DiagAll par x := by
  exact fun M => F2.diag_of par hfi hR hO hB hC hH hTL hG M

end PX.DT
