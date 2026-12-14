import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPT2Cover

/-! # QPBXWO2 · frozen statements of the second BX design round (WEIGHT-A, WEIGHT-K)

Round QA (2026-12-08); work order `BX_workorder2.md`, log `QP_BXD_log.md`. Statements are `Prop`s;
the packages prove them. Nothing here is assumed or used as a hypothesis of a proved theorem.

* **WEIGHT-A** (`LocalWeightStmt`, with `kB`, `wB`, `KConst`) — the structural norm bound of a
  labeled term, given that every shell kernel is constant on its label block (`KConst`).
* **WEIGHT-K** (`ShellRowStmt`) — the scalar of a shell at a label block is bounded by the product
  of `rowF` over its transferred rows (`mtrans`): KER (`hGapRow`, `DivDiffFacts`) in the row
  language of REC. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX QPT2Cover QPBXT

namespace QPBXW2

/-! ## WEIGHT-A · the structural norm bound -/

section Weight
variable {L : ℕ}

/-- The norm factor of a unary node at the label pair `(z, z′)`. For a shell it is
`|c| · |κ(z, z′)|`: the kernel's value at the block (well defined under `KConst`). -/
def kB : UKind L → Config L → Config L → ℝ
  | .pinch, _, _ => 1
  | .offd, _, _ => 2
  | .conj T, _, _ => ‖T‖ * ‖star T‖
  | .note _, _, _ => 1
  | .shell _ c κ _ _, z, z' => |c| * |κ z z'|

/-- **The structural bound of a labeled term** (Theorem A (ii)): opaque factors by their norms,
unary nodes by `kB`, a word `c • ad_{A_m} ⋯ ad_{A_1} S` by `|c| 2^m ‖S‖ ∏ ‖A_k‖`. -/
def wB : LEx L → ℝ
  | .opq e => ‖TEx.teval e‖
  | .un k _ z z' a => kB k z z' * wB a
  | .word c _ _ _ a0 m _ _ _ as => |c| * 2 ^ m * wB a0 * ∏ k : Fin m, wB (as k)

/-- **Every shell kernel of the term is constant on its label block.** -/
def KConst : LEx L → Prop
  | .opq _ => True
  | .un k S z z' a =>
      (match k with
        | .shell _ _ κ _ _ => ∀ u v, QPBXW.Agree S z u → QPBXW.Agree S z' v → κ u v = κ z z'
        | _ => True) ∧ KConst a
  | .word _ _ _ _ a0 _ _ _ _ as => KConst a0 ∧ ∀ k, KConst (as k)

end Weight

/-- **WEIGHT-A** (mechanical; `BLK.norm_cmp_le`, `cmp_schurK_const`, `‖pinch X‖ ≤ ‖X‖`,
`‖antisym X‖ ≤ ‖X‖`, `‖[A, Y]‖ ≤ 2‖A‖‖Y‖`): for labels in `labs`, the norm of a labeled term is at
most its structural bound. (The labels of `lterms` lie in `labs` by construction.) -/
def LocalWeightStmt : Prop :=
  ∀ (L : ℕ) (τ : LEx L), KConst τ → ‖LEx.lEval τ‖ ≤ wB τ

/-! ## WEIGHT-K · the shell scalar in rows -/

/-- **WEIGHT-K** (mechanical + `DivDiffFacts`; `QLShell.ker`, `hGapRow`, `PV.eI_abs` & co.,
`dset`/`lab` = `splice` on the contiguous window): with every atom supported on its booking (J2) and a positive window (risk 7 gives
`win ≥ τ₀ ε^{κp}` at `CapFail`),
the kernel of the shell `(i, t)` of the actual state after `j` steps, at any configurations `u, v`,
is at most `K ∏_{conn} ‖atom‖ ∏_{h ∈ mtrans (krows …)} rowF δ (actRow h)` with
`δ = Weak.win` of the principal. `K` depends on the rule family and `γ` only (the cutoff `χ` is
`(F.P γ).χ`). This is the multiplicity rule of `BX_design2.md` §2 in REC's row language. -/
def ShellRowStmt : Prop :=
  ∀ (F : QPRun.RuleFam) (γ : ℝ), ∃ K : ℝ, 0 ≤ K ∧
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx) (u v : Config L),
      (∀ a, MFI.SupportedOn ((St F γ ω L j).part.phys ((St F γ ω L j).atom a).book)
        ((St F γ ω L j).atom a).op) →
      0 < Weak.win (F.Pr γ ω) (St F γ ω L j) i →
      |QPBXM.shKer (F.Pr γ ω) (St F γ ω L j) i t u v| ≤
        K * (t.conns.map fun a => ‖((St F γ ω L j).atom a).op‖).prod *
          ((mtrans (QPT2RL.actRow F γ L ω)
              (krows (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t) (plusRun F γ ω L) u v)).map
            fun h => QPBXW.rowF (Weak.win (F.Pr γ ω) (St F γ ω L j) i) (QPT2RL.actRow F γ L ω h)).prod

end QPBXW2
