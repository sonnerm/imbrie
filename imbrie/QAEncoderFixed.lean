import imbrie.QAEncoderFlow
import imbrie.QREBGuide

/-! # Exact decomposition of all fixed writes

Removing the two grouped charges at every rotation leaves only the
opaque leaf hulls and the two copies of each connector jump hull.
The price is independent of visit order, cursor and slot targets.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL QREBGuide

namespace QAEncoder.Trace
variable {L : ℕ}

def paidJump (cells : QPCodex.CellRule.Cells L) (U : Finset ℤ) (g : QPBXEncF.Gd) (pos : List ℕ)
    (S : Finset (Fin L)) (a : QPBXT.LEx L) : ℕ :=
  QPBXFlow.hullLen ((g.chI pos \ QPCodex.CellRule.dropped (cells pos) U a) ∩
    (QPBXT.img S ∪ QPBXEncF.usubF a))

def fixedWindow (cells : QPCodex.CellRule.Cells L) (U : Finset ℤ) (g : QPBXEncF.Gd) :
    QPBXT.LEx L → List ℕ → ℕ
  | .opq e, pos => QPBXFlow.hullLen (g.chI pos ∩ (U ∩ QPBXEncF.ndS (QPBXT.TEx.teval e)))
  | .un _ _ _ _ a, pos => fixedWindow cells U g a (pos ++ [0])
  | .word _ _ _ _ a _ S _ _ as, pos =>
    fixedWindow cells U g a (pos ++ [0]) + ∑ i,
      (fixedWindow cells U g (as i) (pos ++ [i.val+1]) +
        2 * paidJump cells U g (pos ++ [i.val+1]) (S i) (as i))

private theorem base_slot (o : Bool) (W T T' : Finset ℤ) (t : Tape) :
    base (slot o W T T' t) = base t := by simp [slot, base, base_append]

private theorem base_wordFactor (cells : QPCodex.CellRule.Cells L) (p : ℕ → Config L)
    (U : Finset ℤ) (g : QPBXEncF.Gd) (pos : List ℕ) (a : QPBXT.LEx L) (S : Finset (Fin L))
    (z z' : Config L) (c : ℤ) (t : ℤ → Tape) :
    base (wordFactor cells p U g pos a S z z' c t) =
      base (t (cursor c (QPBXT.img S))) + 2 * paidJump cells U g pos S a := by
  simp only [wordFactor, coll, plain, base, base_append, base_slot, paidJump]
  omega

private theorem base_visit {m : ℕ} (ts : Fin (m+1) → Tape)
    (e : Fin (m+1) → Fin (m+1) → Bool) (a : Fin (m+1) → ℤ) :
    base ((QPBXEncF.topoF e a).flatMap ts) = base (ts 0) + ∑ i : Fin m, base (ts i.succ) := by
  have h (ks : List (Fin (m+1))) : base (ks.flatMap ts) = (ks.map fun i => base (ts i)).sum := by
    induction ks with
    | nil => rfl
    | cons i ks ih => rw [List.flatMap_cons, base_append, ih, List.map_cons, List.sum_cons]
  rw [h, ((QPBXEncFOps.topoF_perm e a).map (fun i => base (ts i))).sum_eq,
    ← Fin.sum_univ_def, Fin.sum_univ_succ]

theorem fixed_cost (cells : QPCodex.CellRule.Cells L) (p : ℕ → Config L) (U : Finset ℤ)
    (g : QPBXEncF.Gd) :
    ∀ (a : QPBXT.LEx L) (pos : List ℕ) (c : ℤ),
      base (code cells p U g a pos c) =
        rotWin cells U g a pos + fixedWindow cells U g a pos
  | .opq _, _, _ => by
    simp [code, plain, base, rotWin, QPCodex.CellRule.rotationCharge, fixedWindow]
  | .un k S z z' a, pos, c => by
    have ih := fixed_cost cells p U g a (pos ++ [0]) (cursor c (QPBXT.img S))
    unfold rotWin at ih ⊢
    cases k with
    | conj T =>
      simp only [code, unary, port, base, base_append, base_slot, ih,
        QPCodex.CellRule.rotationCharge, fixedWindow, hullSum]
      omega
    | _ =>
      simp only [code, unary, base_slot, ih, QPCodex.CellRule.rotationCharge, Nat.zero_add,
        fixedWindow]
  | .word cc S₀ z₀ z₀' a m S z z' as, pos, c => by
    have h₀ := fixed_cost cells p U g a (pos ++ [0])
    have h₁ := fun i : Fin m => fixed_cost cells p U g (as i) (pos ++ [i.val+1])
    unfold rotWin at h₀ h₁ ⊢
    simp only [code, base_visit, Fin.cases_zero, Fin.cases_succ, base_slot, base_wordFactor,
      h₀, h₁, fixedWindow, QPCodex.CellRule.rotationCharge, sum_add_distrib]
    omega

end QAEncoder.Trace
