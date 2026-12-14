import imbrie.I1TCover

/-!
# DTList · the list lemma (3) of `dt_diag.md` for a frame and a list of cores (DT round)

Design: `DT_design.md` §2. Work order: `DT_workorder.md` items L1, L2.

The interface's split over a list of cores `cl` (`I1TCover.TmapL par cl = T_{B_r} ∘ ⋯ ∘ T_{B_1} ∘ 𝒵`) is
studied against a unitary frame `V` (in the run, `V = X.S`, so that `star V * W * V` is the physical
value of a working operator `W`). Nothing here mentions a state of the rule; everything is on `Op L`.

**The representation of DT1 (`dt_diag.md` eq. (1)).** Instead of the conditional vectors
`v_p(a | η)` (which carry phases) we use the canonical **prefix projectors**

  `preProj V cl k s = V^* (|s⟩⟨s|_{A_k} ⊗ 1) V`,   `A_k = pre cl k` = the free sites of `cl` and the
  cores `B_1, …, B_k` of the first `k` entries of `cl`.

These are defined from `V` alone (no choice, no phase). Eq. (1) of the paper, read through the units of
`A_k`, says exactly that `preProj V cl k s` is a rank-one projector on the sites `A_k` (`Atomic`): the
units of `A_k` are closed under controls (every control of a core precedes it). The spectral content of
(1) is carried by the working frame: the table of the `k`-th core is `V^* d_k V` with `d_k` diagonal
(`FrameRes.K`, from (F-c)); its eigenvalue on `preProj V cl (k+1) s` is the diagonal entry `e k z`,
a function of `z` on `A_{k+1}` (`FrameRes.dep`, from the table's support and the order of the cores).
The gate condition is (`FrameRes.gap`): if `χ_k ≠ 0` then `g_k ≠ 0` and two configurations that differ
only on `B_k` have diagonal entries more than `|g_k|` apart.

**`FrameRes V cl e`** collects these (`dt_diag.md` DT1 with its gap clause), and `DTListThm.tmapL_diag`
(item L1) gives eq. (2) without the coefficients: `V · TmapL(V^* M V) · V^*` is diagonal for every `M`
(what `DiagT`, `gd_diag` and the shell identity read). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.DT

open Matrix MBL I1TCover

variable {L : ℕ}

/-- **The sites processed before the `k`-th core** by `TmapL`: the free sites of the list and the
cores `B` of its first `k` entries. -/
def pre (cl : List (I1FRun.Core L)) : ℕ → Finset (Fin L)
  | 0 => freeL cl
  | k + 1 => pre cl k ∪ ((cl[k]?).map I1FRun.Core.B).getD ∅

/-- **The prefix projector** `V^* (|s⟩⟨s|_{A_k} ⊗ 1) V` of the frame `V`. -/
def preProj (V : Op L) (cl : List (I1FRun.Core L)) (k : ℕ) (s : I1FEmb.Cfg (pre cl k)) : Op L :=
  star V * I1FEmbZ.zproj (pre cl k) s * V

/-- **DT1 for a frame and a list of cores** (`dt_diag.md` eq. (1), the spectral resolution and the gap
clause), in the prefix-projector form. `e k z` is the diagonal entry at `z` of the working table of the
`k`-th core. -/
structure FrameRes (V : Op L) (cl : List (I1FRun.Core L)) (e : ℕ → Config L → ℝ) : Prop where
  /-- the frame is unitary -/
  unit : V ∈ unitaryGroup (Config L) ℂ
  /-- the cores are disjoint -/
  disj : cl.Pairwise fun P Q => Disjoint P.B Q.B
  /-- the frame is diagonal on the free sites ((F-b) at the free sites) -/
  free : ∀ i ∈ freeL cl, Commute V (I1FTens.Zs i)
  /-- (1): every prefix projector is a rank-one projector on the processed sites -/
  atom : ∀ k ≤ cl.length, ∀ s : I1FEmb.Cfg (pre cl k), I1FEmb.Atomic (pre cl k) (preProj V cl k s)
  /-- the table of the `k`-th core is diagonal in the frame, with real entries `e k` -/
  K : ∀ (k : ℕ) (h : k < cl.length),
    (cl[k]'h).K = star V * diagonal (fun z => ((e k z : ℝ) : ℂ)) * V
  /-- the entries of the `k`-th table depend on the processed sites only (its guard is processed) -/
  dep : ∀ k < cl.length, ∀ z z' : Config L, (∀ i ∈ pre cl (k + 1), z i = z' i) → e k z = e k z'
  /-- the gap clause: a gated core has `g ≠ 0` and its entries are `|g|`-separated on `B` -/
  gap : ∀ (k : ℕ) (h : k < cl.length), (cl[k]'h).χ ≠ 0 → (cl[k]'h).g ≠ 0 ∧
    ∀ z z' : Config L, (∀ i, i ∉ (cl[k]'h).B → z i = z' i) → z ≠ z' →
      |(cl[k]'h).g| < |e k z - e k z'|

-- Item L1 `tmapL_diag` (L1) is stated and proved in `DTListThm.lean` (moved by the coordinator: its proof
-- needs `DTL1`, which imports this file).

end PX.DT
