import imbrie.I1QNat
import imbrie.I1QOver

/-! # I1QPass · graded finiteness and renaming helpers for the weak pass (stage Q-2)

Round `i1c`, worker Z3. Log `I1Q_log.md` §Q-2.

Shared definitions kept for the `I1J` pass (`I1JIso`, `I1RPPend`, `I1QStep`):

* `PendGF`: per-grade finiteness of the pending records;
* `eNotSel`: renaming of the unselected ordinary records along `I1QOver.RIsoO`;
* `reassoc`: reassociation placing `R`-words next to (ZN) words. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1QPass

open PX I1QOver I1QNat

variable {L : ℕ}

/-- **The pending records are finitely many per grade.** -/
def PendGF (X : State L) : Prop := ∀ p, Set.Finite {q | (X.pend.entry q).grade = p}

/-! ## The renaming after the pass -/

section Cross
variable {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}

/-- The unselected records, renamed. -/
def eNotSel (e : RIsoO W W') (hm : SameMeta P P') :
    {i // i ∉ Weak.sel P W.gs.st} ≃ {i // i ∉ Weak.sel P' W'.gs.st} :=
  Equiv.subtypeEquiv e.eo fun i => not_congr (sel_iff e hm i).symm

/-- `R`-words next to (ZN) words. -/
def reassoc (S R Q Z : Type) : ((S ⊕ (R ⊕ Q)) ⊕ Z) ≃ ((S ⊕ Q) ⊕ (R ⊕ Z)) where
  toFun x := match x with
    | .inl (.inl s) => .inl (.inl s)
    | .inl (.inr (.inl r)) => .inr (.inl r)
    | .inl (.inr (.inr q)) => .inl (.inr q)
    | .inr z => .inr (.inr z)
  invFun x := match x with
    | .inl (.inl s) => .inl (.inl s)
    | .inl (.inr q) => .inl (.inr (.inr q))
    | .inr (.inl r) => .inl (.inr (.inl r))
    | .inr (.inr z) => .inr z
  left_inv x := by rcases x with (s | r | q) | z <;> rfl
  right_inv x := by rcases x with (s | q) | r | z <;> rfl

end Cross

end I1QPass
