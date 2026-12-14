import imbrie.QPCodexShellAddress
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXFlowBits
import imbrie.QPBXEncFInjDec

/-! # QRM5 · exact split of the residual shell bits (M5, milestone 1)

`QPCodex.CellAsm.shellResidualBits` is the two-pass numeric cost `cost` of
`QPCodex.ShellAddress.residualPass` (the compiled code with every principal
shell slot wrapper suppressed). This file splits that cost **exactly** into
seven components, computed along the same traversal, guide and running labels:

* `anc`  : word-anchor moves (the spine node displacements `a k - p`, both passes);
* `jmp`  : connector jumps (the reading-point port of a colleague, four writings);
* `hdr`  : word headers (the side markers `mkA`/`mkB`, both passes);
* `leaf` : opaque leaves (one charge port per leaf and pass);
* `rot`  : rotation ports (`portsG` of every `conj` node, both sides, both passes);
* `slot` : entry/exit ports and node displacements of the non-principal slots
           (word seeds, colleagues, non-shell unary nodes) and their rows;
* `mark` : orientation markers of the non-principal slots.

Headline: `QRM5.cost_residualPass` (identity) and `QRM5.shellResidualBits_split`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL QPT2Cat QPT2Code QPBXT
open QPBXEncF hiding bitsF
open QPBXFlowBits QPBXEncFInj QPCodex.ShellAddress

namespace QRM5
variable {L : ℕ}

/-- The seven components of the residual numeric cost. -/
@[ext] structure Parts where
  anc : ℕ
  jmp : ℕ
  hdr : ℕ
  leaf : ℕ
  rot : ℕ
  slot : ℕ
  mark : ℕ

namespace Parts

instance : Zero Parts := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

instance : Add Parts :=
  ⟨fun x y => ⟨x.anc + y.anc, x.jmp + y.jmp, x.hdr + y.hdr, x.leaf + y.leaf, x.rot + y.rot,
    x.slot + y.slot, x.mark + y.mark⟩⟩

/-- The sum of all components. -/
def total (x : Parts) : ℕ := x.anc + x.jmp + x.hdr + x.leaf + x.rot + x.slot + x.mark

@[simp] theorem zero_anc : (0 : Parts).anc = 0 := rfl
@[simp] theorem zero_jmp : (0 : Parts).jmp = 0 := rfl
@[simp] theorem zero_hdr : (0 : Parts).hdr = 0 := rfl
@[simp] theorem zero_leaf : (0 : Parts).leaf = 0 := rfl
@[simp] theorem zero_rot : (0 : Parts).rot = 0 := rfl
@[simp] theorem zero_slot : (0 : Parts).slot = 0 := rfl
@[simp] theorem zero_mark : (0 : Parts).mark = 0 := rfl
@[simp] theorem add_anc (x y : Parts) : (x + y).anc = x.anc + y.anc := rfl
@[simp] theorem add_jmp (x y : Parts) : (x + y).jmp = x.jmp + y.jmp := rfl
@[simp] theorem add_hdr (x y : Parts) : (x + y).hdr = x.hdr + y.hdr := rfl
@[simp] theorem add_leaf (x y : Parts) : (x + y).leaf = x.leaf + y.leaf := rfl
@[simp] theorem add_rot (x y : Parts) : (x + y).rot = x.rot + y.rot := rfl
@[simp] theorem add_slot (x y : Parts) : (x + y).slot = x.slot + y.slot := rfl
@[simp] theorem add_mark (x y : Parts) : (x + y).mark = x.mark + y.mark := rfl

theorem total_add (x y : Parts) : (x + y).total = x.total + y.total := by
  simp only [total, add_anc, add_jmp, add_hdr, add_leaf, add_rot, add_slot, add_mark]
  ring

end Parts

/-- Unfold `total` and the fields of `0`. -/
macro "parts_simp" : tactic => `(tactic| simp only [QRM5.Parts.total, QRM5.Parts.zero_anc,
  QRM5.Parts.zero_jmp, QRM5.Parts.zero_hdr, QRM5.Parts.zero_leaf, QRM5.Parts.zero_rot,
  QRM5.Parts.zero_slot, QRM5.Parts.zero_mark, Nat.add_zero, Nat.zero_add] at *)

/-! ## Local parts -/

/-- The parts of one retained (non-principal) slot, given the parts `pi` of its child. -/
def slotParts (o : Bool) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ) (f : ℤ → (ℤ → Bool) → Pass)
    (pi : ℤ → (ℤ → Bool) → Parts) (rows : ℤ → List (ℕ × ℤ × ℕ)) : Parts :=
  let c' := entry W c
  let ch1 := chargeOf r W (if o then B else A)
  let x := f c' (flipSet r ch1)
  let ch2 := chargeOf x.2.2 W (if o then A else B)
  pi c' (flipSet r ch1) +
    { (0 : Parts) with
      slot := 2 * (bitsF (portOf c ch1) + nbits (c' - c).natAbs + bitsF (portOf c' ch2)) +
        rbits (rows c')
      mark := 2 * bitsL (if o then [QPBXLab.mkO] else []) }

/-- The parts of a colleague: its jump (written twice in each pass) and its slot. -/
def collParts (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → Pass) (pi : ℤ → (ℤ → Bool) → Parts) : Parts :=
  { (0 : Parts) with jmp := 4 * bitsF (portOf c j) } +
    slotParts o c (flipSet r j) W A B f pi fun _ => []

/-- The parts of a non-shell unary node: the rotation ports of a `conj`, then its slot. -/
def unParts (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (sp : (ℤ → Bool) → Parts) : Parts :=
  match k with
  | .conj T =>
    { (0 : Parts) with
      rot := 2 * (bitsL (portsG c (ndS T) (chI ∩ (U ∩ ndS T))) +
        bitsL (portsG c (ndS T) (chO ∩ (U ∩ ndS T)))) } + sp (flipSet r (chI ∩ (U ∩ ndS T)))
  | _ => sp r

/-- The parts of a spine: each node displacement (twice) and the parts of the factor,
with the running label threaded by the factor flows `f`. -/
def spineParts {m : ℕ} (f : Fin m → ℤ → (ℤ → Bool) → Pass) (pf : Fin m → ℤ → (ℤ → Bool) → Parts)
    (a : Fin m → ℤ) : List (Fin m) → ℤ → (ℤ → Bool) → Parts
  | [], _, _ => 0
  | k :: ks, p, r =>
    ({ (0 : Parts) with anc := 2 * nbits (a k - p).natAbs } + pf k (a k) r) +
      spineParts f pf a ks (a k) (f k (a k) r).2.2

/-- **The parts of the residual pass**, on its own traversal (labels from `residualPass`). -/
noncomputable def partsPass (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    LEx L → List ℕ → ℤ → (ℤ → Bool) → Parts
  | .opq e, pos, c, _ =>
    { (0 : Parts) with leaf := 2 * bitsF (portOf c (g.chI pos ∩ (U ∩ ndS (TEx.teval e)))) }
  | .un k S z z' a, pos, c, r =>
    let f := fun c' r' => residualPass plusAt v keep U g a (pos ++ [0]) c' r'
    let pf := fun c' r' => partsPass plusAt v keep U g a (pos ++ [0]) c' r'
    let A := tgt S z (slotPlus plusAt k)
    let B := tgt S z' (slotPlus plusAt k)
    if isShell k then pf (entry (img S) c) (flipSet r (chargeOf r (img S) (if g.ori pos then B else A)))
    else unParts k U (g.chI pos) (g.chO pos) c r fun r0 =>
      slotParts (g.ori pos) c r0 (img S) A B f pf (nodeRows plusAt v keep k z z')
  | .word _ S0 z0 z0' a0 m S z z' as, pos, c, r =>
    let fac : Fin (m + 1) → ℤ → (ℤ → Bool) → Pass := Fin.cases
      (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0)
        (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c'' r'' => residualPass plusAt v keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
      (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
        (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
        (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => residualPass plusAt v keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
    let pfac : Fin (m + 1) → ℤ → (ℤ → Bool) → Parts := Fin.cases
      (fun c' r' => slotParts (g.ori (pos ++ [0])) c' r' (img S0)
        (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c'' r'' => residualPass plusAt v keep U g a0 (pos ++ [0]) c'' r'')
        (fun c'' r'' => partsPass plusAt v keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
      (fun k c' r' => collParts (g.ori (pos ++ [k.val + 1]))
        (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
        (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => residualPass plusAt v keep U g (as k) (pos ++ [k.val + 1]) c'' r'')
        (fun c'' r'' => partsPass plusAt v keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
    let anc := ancW c S0 a0 S as
    { (0 : Parts) with hdr := 2 * bitsL (hdrF g pos m) } +
      spineParts fac pfac anc (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as)) anc) c r

/-! ## Local cost identities -/

theorem slot_cost (o : Bool) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → Pass) (pi : ℤ → (ℤ → Bool) → Parts) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (h : ∀ c' r', cost (f c' r') = (pi c' r').total) :
    cost (slotF o c r W A B f rows) = (slotParts o c r W A B f pi rows).total ∧
      (slotF o c r W A B f rows).2.2 =
        flipSet (f (entry W c) (flipSet r (chargeOf r W (if o then B else A)))).2.2
          (chargeOf (f (entry W c) (flipSet r (chargeOf r W (if o then B else A)))).2.2 W
            (if o then A else B)) := by
  refine ⟨?_, by cases o <;> rfl⟩
  have hc := h (entry W c) (flipSet r (chargeOf r W (if o then B else A)))
  unfold slotParts
  rw [Parts.total_add]
  unfold entry at hc ⊢
  unfold cost at hc
  have hr : rbits [] = 0 := rfl
  cases o <;>
  · simp only [cost, slotF, Bool.false_eq_true, ite_false, ite_true, bitsL_cons, bitsL_nil,
      bitsF_node_word, bitsL_append, hr] at hc ⊢
    parts_simp
    omega

theorem coll_cost (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f : ℤ → (ℤ → Bool) → Pass) (pi : ℤ → (ℤ → Bool) → Parts)
    (h : ∀ c' r', cost (f c' r') = (pi c' r').total) :
    cost (collF o j c r W A B f) = (collParts o j c r W A B f pi).total := by
  have hs := (slot_cost o c (flipSet r j) W A B f pi (fun _ => []) h).1
  unfold collParts
  rw [Parts.total_add, ← hs]
  simp only [cost, collF, bitsL_append, bitsL_cons, bitsL_nil]
  parts_simp
  omega

theorem un_cost (k : UKind L) (U I O : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (s : (ℤ → Bool) → Pass) (sp : (ℤ → Bool) → Parts) (h : ∀ r', cost (s r') = (sp r').total) :
    cost (unF k U I O c r s) = (unParts k U I O c r sp).total := by
  cases k with
  | conj T =>
    have hs := h (flipSet r (I ∩ (U ∩ ndS T)))
    simp only [unF, unParts, conjF, Parts.total_add]
    rw [← hs]
    simp only [cost, bitsL_append]
    parts_simp
    omega
  | pinch => exact h r
  | offd => exact h r
  | note _ => exact h r
  | shell σ c0 κ n cs => exact h r

theorem spine_cost {m : ℕ} (f : Fin m → ℤ → (ℤ → Bool) → Pass)
    (pf : Fin m → ℤ → (ℤ → Bool) → Parts) (a : Fin m → ℤ)
    (h : ∀ k c r, cost (f k c r) = (pf k c r).total) :
    ∀ ks p r, cost (QPBXLab.spineO f a ks p r) = (spineParts f pf a ks p r).total
  | [], _, _ => by
    simp only [QPBXLab.spineO, spineParts, cost, bitsL_nil]
    parts_simp
  | k :: ks, p, r => by
    have h1 := h k (a k) r
    have h2 := spine_cost f pf a h ks (a k) (f k (a k) r).2.2
    have hr : rbits [] = 0 := rfl
    simp only [cost] at h1 h2
    simp only [QPBXLab.spineO, spineParts, Parts.total_add, cost, bitsL_cons, bitsL_nil,
      bitsF_node_word, bitsL_append, hr]
    rw [← h1, ← h2]
    parts_simp
    omega

/-! ## The exact split -/

/-- **Exact split** of the residual two-pass cost into its seven components. -/
theorem cost_residualPass (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ τ pos c r, cost (residualPass plusAt v keep U g τ pos c r) =
      (partsPass plusAt v keep U g τ pos c r).total
  | .opq e, pos, c, r => by
    simp only [residualPass, partsPass, flF, cost, bitsL_cons, bitsL_nil]
    parts_simp
    omega
  | .un k S z z' a, pos, c, r => by
    have ih := fun c' r' => cost_residualPass plusAt v keep U g a (pos ++ [0]) c' r'
    rw [residualPass, partsPass]
    by_cases hk : isShell k = true
    · simp only [hk, ite_true]
      simp only [withoutSlot, cost] at ih ⊢
      exact ih _ _
    · simp only [hk, Bool.false_eq_true, ite_false]
      exact un_cost k U _ _ c r _ _ fun r0 => (slot_cost _ c r0 _ _ _ _ _ _ ih).1
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
    have ih0 := fun c' r' => cost_residualPass plusAt v keep U g a0 (pos ++ [0]) c' r'
    have ihs := fun (k : Fin m) c' r' =>
      cost_residualPass plusAt v keep U g (as k) (pos ++ [k.val + 1]) c' r'
    rw [residualPass, partsPass]
    dsimp only
    rw [Parts.total_add]
    refine (show ∀ (hdr : List Flow) (x : Pass) (y : Parts), cost x = y.total →
        cost (hdr ++ x.1, hdr ++ x.2.1, x.2.2) =
          ({ (0 : Parts) with hdr := 2 * bitsL hdr } : Parts).total + y.total from ?_) _ _ _ ?_
    · intro hdr x y hxy
      simp only [cost, bitsL_append] at hxy ⊢
      parts_simp
      omega
    · apply spine_cost
      intro k c' r'
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [Fin.cases_zero]
        exact (slot_cost _ _ _ _ _ _ _ _ _ ih0).1
      · simp only [Fin.cases_succ]
        exact coll_cost _ _ _ _ _ _ _ _ _ (ihs i)

end QRM5
