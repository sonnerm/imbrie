import imbrie.QRM5Bounds

/-! A single cursor computation for the jump and opaque fields. It
uses the official factor anchors. The greedy order and threaded labels
are immaterial for these two fields. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL QRM5

namespace QAEncoder.Digits
variable {L : ℕ}

def load (x : Parts) : ℕ := x.jmp + 2 * x.leaf

theorem load_field : Field load :=
  ⟨fun _ _ => by simp only [load,Parts.add_jmp,Parts.add_leaf]; omega, fun _ => rfl⟩

variable (U : Finset ℤ) (g : QPBXEncF.Gd)

def hop (pos : List ℕ) (c : ℤ) (S : Finset (Fin L)) (a : QPBXT.LEx L) : ℕ :=
  QPBXFlowBits.bitsF (QPBXT.portOf c (g.chI pos ∩ (QPBXT.img S ∪ QPBXEncF.usubF a)))

def bill : QPBXT.LEx L → List ℕ → ℤ → ℕ
  | .opq e, pos, c => QPBXFlowBits.bitsF (QPBXT.portOf c (g.chI pos ∩ (U ∩ QPBXEncF.ndS (QPBXT.TEx.teval e))))
  | .un _ S _ _ a, pos, c => bill a (pos ++ [0]) (QPCodex.ShellAddress.entry (QPBXT.img S) c)
  | .word _ S₀ _ _ a _ S _ _ as, pos, c =>
    let anc := QPBXEncFInj.ancW c S₀ a S as
    bill a (pos ++ [0]) (QPCodex.ShellAddress.entry (QPBXT.img S₀) (anc 0)) + ∑ i,
      (hop g (pos ++ [i.val+1]) (anc i.succ) (S i) (as i) +
        bill (as i) (pos ++ [i.val+1]) (QPCodex.ShellAddress.entry (QPBXT.img (S i)) (anc i.succ)))

private theorem slot_load (o : Bool) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass) (pi : ℤ → (ℤ → Bool) → Parts)
    (rows : ℤ → List (ℕ × ℤ × ℕ)) {K : ℕ} (h : ∀ r', load (pi (QPCodex.ShellAddress.entry W c) r') ≤ K) :
    load (slotParts o c r W A B f pi rows) ≤ K := by
  simp only [slotParts,load_field.add]
  exact (Nat.add_zero _).le.trans (h _)

private theorem coll_load (o : Bool) (J : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → QPCodex.ShellAddress.Pass) (pi : ℤ → (ℤ → Bool) → Parts)
    {K : ℕ} (h : ∀ r', load (pi (QPCodex.ShellAddress.entry W c) r') ≤ 4 * K) :
    load (collParts o J c r W A B f pi) ≤ 4 * (QPBXFlowBits.bitsF (QPBXT.portOf c J) + K) := by
  rw [collParts,load_field.add,Nat.mul_add]
  exact Nat.add_le_add (Nat.le_refl _) (slot_load _ _ _ _ _ _ _ _ _ h)

theorem load_le (p : ℕ → Config L) (v : QPT2Cat.KRow → ℝ) (keep : QPBXT.SInfo L → QPT2Cat.KRow → Bool) :
    ∀ (a : QPBXT.LEx L) pos c r,
    load (partsPass p v keep U g a pos c r) ≤ 4 * bill U g a pos c
  | .opq e, _, _, _ => by
    simp only [load,partsPass,bill,Parts.zero_jmp]
    omega
  | .un k S z z' a, pos, c, r => by
    rw [partsPass,bill]
    split
    · exact load_le p v keep a _ _ _
    · refine un_field load_field _ _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => ?_)
      exact slot_load _ _ _ _ _ _ _ _ _ (fun _ => load_le p v keep a _ _ _)
  | .word cc S₀ z₀ z₀' a m S z z' as, pos, c, r => by
    rw [partsPass,bill]
    dsimp only
    rw [Nat.mul_add,mul_sum]
    refine (word_field load_field _ _ _ _ _ _ _ _ _ (fun i r' => ?_)).trans (Nat.zero_add _).le
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero]
      exact slot_load _ _ _ _ _ _ _ _ _ (fun _ => load_le p v keep a _ _ _)
    | succ i =>
      simp only [Fin.cases_succ]
      exact coll_load _ _ _ _ _ _ _ _ _ (fun _ => load_le p v keep (as i) _ _ _)

end QAEncoder.Digits
