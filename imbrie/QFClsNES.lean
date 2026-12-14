import imbrie.QFClsTrS
import imbrie.QPBXRec
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QRL6
import imbrie.QRM7W9G
import imbrie.QRM7W9S

/-! # QFClsNES · frozen run-side statements of round 2: nonempty activity, root activity inside `π I_root`,
and the origin of a tagged row in a frame path

QA workflow, lead `cls`, round 2 (2026-12-10). Log: `QF_CLS_log_r2.md`. New file; nothing existing edited.
**Statements only**; the proofs are the workers' (`QFClsNE`, `QFClsRA`, `QFClsKx`).

* **`ActNonemptyStmt F γ cut`** (B0′): in a surviving term, every tagged row has a nonempty active set. With it the
  degenerate disjunct `act h = ∅` of `ThinRow` never occurs in `TailOrGroup15`. Paper: under `WinsCover`
  (`QRM7.actInWinsR_F3g`) a row's active set is the whole label difference of its node; an empty label difference
  makes the node's block `cmp σ.S z z (offd X)` vanish, because `X` (a labeling of the principal record) is supported
  on its booking, which lies in `σ.S`; a zero node kills the term.
* **`RootActInStmt F γ cut`**: in a surviving term the projected root-active points lie in `π I_root`
  (needed for the gap ends of `TailOrGroup15`). Paper: the root block is nonzero, the root principal is supported on
  the root booking, so the labels agree off it; booking cells are root cells (`rootCells_eq_book`).
* **`RowOriginStmt`** (pure): every positioned row of a labeled monomial comes from a shell node (a `CLEx.shell`, or
  a unary shell node `CLEx.un (.shell …)`) reached by a frame path, and is one of that node's rows.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QFClsNES

open CLEx QPBXTCCert QPBXTCCertYC QRL6 QRM7 QFClsTrS

section Run
variable (F : RuleFam) (γ : ℝ)

/-- **B0′ (frozen)**: in a surviving term of a capped shell, every tagged row has a nonempty active set. -/
def ActNonemptyStmt (cut : CutFam F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ x ∈ tagF (F := F) (γ := γ) ω τ, (act x.2).Nonempty

/-- **Root activity inside `π I_root` (frozen)**: in a surviving term of a capped shell, every projected
root-active point is a projected root cell. -/
def RootActInStmt (cut : CutFam F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 → rootActP F γ L ω j i τ ⊆ projRoot F γ L ω j i

end Run

/-- **Row origin (frozen, pure)**: a positioned row `x` of `τ` (placed at `p`) is a row of a shell node reached
from `τ` by a frame path: either a `CLEx.shell` with tag `x.2.1` and principal labels `(z0, z0')`, or a unary shell
node `CLEx.un (.shell x.2.1 …) S0 z0 z0' a`; in both cases `x.2.2` is one of the node's rows
`mtrans val (krows x.2.1 plusAt z0 z0')`. -/
def RowOriginStmt : Prop :=
  ∀ (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ) (τ : CLEx L) (p : List ℕ)
    (x : List ℕ × SInfo L × KRow), x ∈ tagP plusAt val τ p →
      ∃ fs : List (Frame L),
        (∃ (c : ℝ) (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L)
            (n : ℕ) (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L)
            (as : Fin n → CLEx L),
          τ = plugAll fs (.shell x.2.1 c κ0 S0 z0 z0' a0 n nums S z z' as) ∧
            x.2.2 ∈ mtrans val (krows x.2.1 plusAt z0 z0')) ∨
        (∃ (c : ℝ) (κ : Config L → Config L → ℝ) (n : ℕ) (cs : Fin n → TEx L) (S0 : Finset (Fin L))
            (z0 z0' : Config L) (a : CLEx L),
          τ = plugAll fs (.un (.shell x.2.1 c κ n cs) S0 z0 z0' a) ∧
            x.2.2 ∈ mtrans val (krows x.2.1 plusAt z0 z0'))

end QFClsNES
