import imbrie.QPBXWO3
import imbrie.QUY1Sharp
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QUBxRowsRef

/-! # QPBXYRule · Y's cut and selection primitives

Defines Y's cut (`natSites`, `atKey`, `noteKey`, `rootT`, `StopAt`, `StopNote`, `cutY`) and
selection primitives (`pivOf`, `codeOf`, `ersOf`, `ersOf_true`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPT2Cover QPBXT

namespace QPBXY

/-! ## The cut -/

/-- Sites as natural numbers (the site sets of `QUBxTree`). -/
def natSites {L : ℕ} (S : Finset (Fin L)) : Finset ℕ := S.image fun x => (x : ℕ)

/-- The key of a record node of an actual tree: creation clock, mass, creation interval. -/
def atKey : QUBxTree.AT → Option (ℕ × ℕ × Finset ℕ)
  | .leaf _ m c iv => some (c, m, iv)
  | .word c _ iv _ s g => some (c, s.mass + g.mass, iv)
  | _ => none

/-- The key of a note: clock, grade, extent sites (`ext` = booking, `base` for pending records). -/
def noteKey {L : ℕ} (m : QPBXM.Note L) : ℕ × ℕ × Finset ℕ := (m.k, m.grade, natSites m.ext)

section Cut
variable (F : QPRun.RuleFam) (γ θ : ℝ)

/-- The actual tree of the root principal `i` after `j` steps. -/
def rootT (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) : QUBxTree.AT :=
  (QUBxTree.runTrees F γ ω L j).ord i

/-- A weak-stop position of the root's tree (CP2-B §3 at `θ ≤ 2/3`). -/
def StopAt (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (p : List ℕ) : Prop :=
  QUY1Sharp.StopClass23 (rootT F γ L ω j i) (QUY1Tree.rootCell (St F γ ω L j)) (F.P γ).s θ p

/-- **A stop note**: grade below the root's, and the note of a weak stop or of a crowded output
of the root's actual tree. -/
def StopNote (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (m : QPBXM.Note L) : Prop :=
  m.grade < grade F γ ω L j i ∧
    ((∃ p y, QUY1Tree.sub (rootT F γ L ω j i) p = some y ∧ atKey y = some (noteKey m) ∧
        StopAt F γ θ L ω j i p) ∨
      ∃ p mass, QUY1Tree.sub (rootT F γ L ω j i) p =
        some (.leaf .crowd mass m.k (natSites m.sites)))

/-- **Y's cut** at the shell `(i, t)`. -/
def cutY (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx) (m : QPBXM.Note L) : Bool :=
  decide (StopNote F γ θ L ω j i m)

end Cut

/-! ## Selection primitives -/

section Sel
variable (F : QPRun.RuleFam) (γ : ℝ)

/-- The pivot rule of a selection `pv`: `pv`, restricted to `BoxOK` births (as `QPBXW3.pivR`). -/
def pivOf (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) (b : PX.FH.BirthRec) : Bool :=
  pv b && decide (QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b)

/-- The code of a labeled term under a per-node selection `keep` and a pivot selection `pv`. -/
def codeOf (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : LEx L) : QPT2Code.Term :=
  QPBXW3.toTermC (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => keep σ)
    (CD.lo (key F γ ω L j i) + 1) (pivOf F γ L ω j i pv) τ

/-- The grades of the erased copies of a labeled term under `keep`. -/
def ersOf (L : ℕ) (ω : Disorder) (keep : SInfo L → Bool) (τ : LEx L) : List ℕ :=
  erasedOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun σ _ => keep σ) τ

/-- Keeping every row erases nothing. -/
theorem ersOf_true (L : ℕ) (ω : Disorder) (τ : LEx L) : ersOf F γ L ω (fun _ => true) τ = [] := by
  unfold ersOf erasedOf
  simp

end Sel

end QPBXY
