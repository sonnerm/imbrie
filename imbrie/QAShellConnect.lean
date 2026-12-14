import imbrie.QAShellCharges

/-! # A common bound for all six shell formulas -/
set_option autoImplicit false
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace QAShell

variable {L : ℕ} {X X' : PX.State L} {i : X.ord.idx} {i' : X'.ord.idx}
  {j : X.aIdx} {j' : X'.aIdx} {a : Charge}

structure Connector (X : PX.State L) (i : X.ord.idx) (j : X.aIdx)
    (X' : PX.State L) (i' : X'.ord.idx) (j' : X'.aIdx) (a : Charge) : Prop where
  left : ‖(X.atom j).op‖ ≤ a.size
  right : ‖(X'.atom j').op‖ ≤ a.size
  inc : 0 ≤ a.move
  move : ∀ l r u, |PZ.aVal X' i' j' l r u - PZ.aVal X i j l r u| ≤ a.move

private theorem abs_pair {p q r s b : ℝ} (h : |p-q| ≤ b) (h' : |r-s| ≤ b) :
    |(p-r)-(q-s)| ≤ 2*b := by
  rw [show (p-r)-(q-s) = (p-q)-(r-s) by ring]
  exact (abs_sub _ _).trans ((add_le_add h h').trans_eq (by ring))

variable (c : Connector X i j X' i' j' a)
include c

theorem Connector.b (l r : ℕ) : Diag a (PZ.dbVal X i j l r) (PZ.dbVal X' i' j' l r) := by
  have h0 := (norm_nonneg _).trans c.left
  refine ⟨h0,c.inc,fun u => (PZ.abs_dbVal_le X i j l r u).trans ?_,
    fun u => (PZ.abs_dbVal_le X' i' j' l r u).trans ?_, fun u => ?_⟩
  · linarith [c.left]
  · linarith [c.right]
  · exact (abs_pair (c.move l (r+1) u) (c.move l r u)).trans (by linarith [c.inc])

theorem Connector.e (l r : ℕ) : Diag a (PZ.deVal X i j l r) (PZ.deVal X' i' j' l r) := by
  have h0 := (norm_nonneg _).trans c.left
  refine ⟨h0,c.inc,fun u => (PZ.abs_deVal_le X i j l r u).trans ?_,
    fun u => (PZ.abs_deVal_le X' i' j' l r u).trans ?_, fun u => ?_⟩
  · linarith [c.left]
  · linarith [c.right]
  · exact (abs_pair (c.move (l+1) r u) (c.move l r u)).trans (by linarith [c.inc])

theorem Connector.d (l r : ℕ) : Diag a (PZ.ddVal X i j l r) (PZ.ddVal X' i' j' l r) := by
  have h0 := (norm_nonneg _).trans c.left
  refine ⟨h0,c.inc,fun u => (PZ.abs_ddVal_le X i j l r u).trans ?_,
    fun u => (PZ.abs_ddVal_le X' i' j' l r u).trans ?_, fun u => ?_⟩
  · linarith [c.left]
  · linarith [c.right]
  · have h := abs_pair (abs_pair (c.move (l+1) (r+1) u) (c.move (l+1) r u))
      (abs_pair (c.move l (r+1) u) (c.move l r u))
    unfold PZ.ddVal
    refine (le_of_eq ?_).trans (h.trans_eq (by ring))
    congr 1; ring

omit c
end QAShell
