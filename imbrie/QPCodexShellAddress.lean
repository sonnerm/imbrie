import imbrie.QPBXBitsGeo
import imbrie.QPBXEncFBits
import imbrie.QPBXEncFInjDec
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXFlowBits

/-! # Numeric fields of the principal shell slots

The residual pass follows the same guide, changes the running label in the
same way, and retains the actual word spine and connector jumps. At a unary
shell it passes through the child flows without the enclosing slot fields.
This pass serves only to count the remaining numeric bits. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT2Cat QPT2Code QPBXT
open QPBXEncF hiding bitsF
open QPBXFlowBits QPBXBitsGeo QPBXEncFInj

namespace QPCodex.ShellAddress
variable {L : ℕ}

abbrev Pass := List Flow × List Flow × (ℤ → Bool)

def cost (x : Pass) : ℕ := bitsL x.1 + bitsL x.2.1

def entry (W : Finset ℤ) (c : ℤ) : ℤ := if h : W.Nonempty then W.min' h else c

def isShell : UKind L → Bool
  | .shell .. => true
  | _ => false

/-- State changes at a suppressed shell slot, including the exit adjustment. -/
def withoutSlot (o : Bool) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → Pass) : Pass :=
  let x := inner (entry W c) (flipSet r (chargeOf r W (if o then B else A)))
  (x.1, x.2.1, flipSet x.2.2 (chargeOf x.2.2 W (if o then A else B)))

private def wordPass {m : ℕ} (f : Fin (m + 1) → ℤ → (ℤ → Bool) → Pass)
    (a : Fin (m + 1) → ℤ) (e : Fin (m + 1) → Fin (m + 1) → Bool)
    (hdr : List Flow) (c : ℤ) (r : ℤ → Bool) : Pass :=
  let x := QPBXLab.spineO f a (topoF e a) c r
  (hdr ++ x.1, hdr ++ x.2.1, x.2.2)

/-- The residual flows on the actual traversal. Only a shell's principal
slot wrapper is omitted. All word and colleague slot wrappers are retained. -/
noncomputable def residualPass (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    LEx L → List ℕ → ℤ → (ℤ → Bool) → Pass
  | .opq e, pos, c, r => flF plusAt v keep U g (.opq e) pos c r
  | .un k S z z' a, pos, c, r =>
    let f := fun c' r' => residualPass plusAt v keep U g a (pos ++ [0]) c' r'
    let A := tgt S z (slotPlus plusAt k)
    let B := tgt S z' (slotPlus plusAt k)
    if isShell k then withoutSlot (g.ori pos) c r (img S) A B f
    else unF k U (g.chI pos) (g.chO pos) c r fun r0 =>
      slotF (g.ori pos) c r0 (img S) A B f (nodeRows plusAt v keep k z z')
  | .word _ S0 z0 z0' a0 m S z z' as, pos, c, r =>
    let fac : Fin (m + 1) → ℤ → (ℤ → Bool) → Pass := Fin.cases
      (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0)
        (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c'' r'' => residualPass plusAt v keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
      (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
        (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
        (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => residualPass plusAt v keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
    wordPass fac (ancW c S0 a0 S as) (edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as))
      (hdrF g pos m) c r

/-- The cursor of every principal slot is its window minimum on this traversal.
A word calls each factor at its anchor, regardless of its predecessor. -/
noncomputable def Placed : LEx L → ℤ → Prop
  | .opq _, _ => True
  | .un k S _ _ a, c =>
    (isShell k = true → (img S).Nonempty ∧ c = smin S) ∧ Placed a (entry (img S) c)
  | .word _ S0 _ _ a0 _ S _ _ as, c =>
    let a := ancW c S0 a0 S as
    Placed a0 (entry (img S0) (a 0)) ∧ ∀ k, Placed (as k) (entry (img (S k)) (a k.succ))

/-- Four port displacements and the row allowance at each shell. -/
noncomputable def addressAllowance : LEx L → ℕ
  | .opq _ => 0
  | .un k S _ _ a =>
    (if isShell k then 4 * nbits (QPBXFlow.hullLen (img S)) +
      3 * QPBXFlow.rowBits k (smin S) else 0) + addressAllowance a
  | .word _ _ _ _ a _ _ _ _ as => addressAllowance a + ∑ i, addressAllowance (as i)

/-- The numeric bits actually written for orientations at principal slots.
Each marker occurs once on each pass through an adjoint shell. -/
noncomputable def orientationBits (g : Gd) : LEx L → List ℕ → ℕ
  | .opq _, _ => 0
  | .un k _ _ _ a, pos =>
    (if isShell k then 2 * bitsL (if g.ori pos then [QPBXLab.mkO] else []) else 0) +
      orientationBits g a (pos ++ [0])
  | .word _ _ _ _ a _ _ _ _ as, pos =>
    orientationBits g a (pos ++ [0]) + ∑ i, orientationBits g (as i) (pos ++ [i.val + 1])

private def Within (d b : ℕ) (x y : Pass) : Prop :=
  cost y + b ≤ cost x ∧ cost x ≤ cost y + b + d ∧ x.2.2 = y.2.2

private theorem slot_within (o : Bool) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f f' : ℤ → (ℤ → Bool) → Pass) (rows : ℤ → List (ℕ × ℤ × ℕ)) (d b : ℕ)
    (h : ∀ r', Within d b (f (entry W c) r') (f' (entry W c) r')) :
    Within d b (slotF o c r W A B f rows) (slotF o c r W A B f' rows) := by
  obtain ⟨hl, hu, he⟩ := h (flipSet r (chargeOf r W (if o then B else A)))
  unfold Within cost slotF entry at *
  dsimp only
  rw [he]
  simp only [bitsL_cons, bitsF_node_word, bitsL_append, bitsL_nil] at *
  exact ⟨by omega, by omega, by trivial⟩

private theorem coll_within (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f f' : ℤ → (ℤ → Bool) → Pass) (d b : ℕ)
    (h : ∀ r', Within d b (f (entry W c) r') (f' (entry W c) r')) :
    Within d b (collF o j c r W A B f) (collF o j c r W A B f') := by
  obtain ⟨hl, hu, he⟩ := slot_within o c (flipSet r j) W A B f f' (fun _ => []) d b h
  simp only [Within, cost, collF, bitsL_append, he] at *
  exact ⟨by omega, by omega, by trivial⟩

private theorem un_within (k : UKind L) (U I O : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (f f' : (ℤ → Bool) → Pass) (d b : ℕ) (h : ∀ r', Within d b (f r') (f' r')) :
    Within d b (unF k U I O c r f) (unF k U I O c r f') := by
  cases k with
  | conj T =>
    obtain ⟨hl, hu, he⟩ := h (flipSet r (I ∩ (U ∩ ndS T)))
    simp only [Within, cost, unF, conjF, bitsL_append, he] at *
    exact ⟨by omega, by omega, by trivial⟩
  | _ => exact h r

private theorem spine_within {m : ℕ} (f f' : Fin m → ℤ → (ℤ → Bool) → Pass)
    (a : Fin m → ℤ) (d b : Fin m → ℕ) (h : ∀ k r, Within (d k) (b k) (f k (a k) r) (f' k (a k) r)) :
    ∀ ks c r, Within ((ks.map d).sum) ((ks.map b).sum) (QPBXLab.spineO f a ks c r) (QPBXLab.spineO f' a ks c r)
  | [], _, _ => ⟨le_rfl, by simp [QPBXLab.spineO], rfl⟩
  | k :: ks, c, r => by
    obtain ⟨hl, hu, he⟩ := h k r
    obtain ⟨tl, tu, te⟩ := spine_within f f' a d b h ks (a k) (f' k (a k) r).2.2
    simp only [Within, cost, QPBXLab.spineO, bitsL_cons, bitsF_node_word, bitsL_append, he, te,
      List.map_cons, List.sum_cons] at *
    exact ⟨by omega, by omega, by trivial⟩

private theorem word_within {m : ℕ} (f f' : Fin (m + 1) → ℤ → (ℤ → Bool) → Pass)
    (a : Fin (m + 1) → ℤ) (e : Fin (m + 1) → Fin (m + 1) → Bool) (hdr : List Flow)
    (d0 b0 : ℕ) (ds bs : Fin m → ℕ) (c : ℤ) (r : ℤ → Bool)
    (h : ∀ k r', Within (Fin.cases d0 ds k) (Fin.cases b0 bs k) (f k (a k) r') (f' k (a k) r')) :
    Within (d0 + ∑ i, ds i) (b0 + ∑ i, bs i) (wordPass f a e hdr c r) (wordPass f' a e hdr c r) := by
  have visit (x : ℕ) (xs : Fin m → ℕ) :
      ((topoF e a).map (Fin.cases x xs)).sum = x + ∑ i, xs i := by
    rw [((QPBXEncFBits.topoF_perm e a).map (Fin.cases x xs)).sum_eq,
      ← Fin.sum_univ_def, Fin.sum_univ_succ]
    rfl
  obtain ⟨hl, hu, he⟩ := spine_within f f' a _ _ h (topoF e a) c r
  rw [visit] at hl
  rw [visit, visit] at hu
  simp only [Within, cost, wordPass, bitsL_append] at *
  exact ⟨by omega, by omega, he⟩

/-- The actual two-pass cost of a principal slot, after removing its child.
The slot starts at the window minimum, so its node displacement is zero. -/
theorem principalSlot_cost {W : Finset ℤ} (hW : W.Nonempty) (o : Bool) (r : ℤ → Bool)
    (A B : Finset ℤ) (f : ℤ → (ℤ → Bool) → Pass) (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    let c := W.min' hW
    let x := f c (flipSet r (chargeOf r W (if o then B else A)))
    cost (slotF o c r W A B f rows) = cost x + rbits (rows c) + 2 *
      (bitsL (if o then [QPBXLab.mkO] else []) +
       bitsF (portOf c (chargeOf r W (if o then B else A))) +
       bitsF (portOf c (chargeOf x.2.2 W (if o then A else B)))) := by
  have hr : rbits [] = 0 := rfl
  have hn : nbits 0 = 0 := by simp [nbits]
  dsimp only
  cases o <;> simp only [cost, slotF, hW, dite_true, Bool.false_eq_true, ite_false, ite_true,
    sub_self, Int.natAbs_zero, bitsL_cons, bitsL_nil, bitsF_node_word, bitsL_append, hn, hr]
    <;> ring

private theorem principal_within {W : Finset ℤ} (hW : W.Nonempty) (o : Bool) (r : ℤ → Bool)
    (A B : Finset ℤ) (f f' : ℤ → (ℤ → Bool) → Pass) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (d b R : ℕ) (hr : rbits (rows (W.min' hW)) ≤ R)
    (h : ∀ r', Within d b (f (W.min' hW) r') (f' (W.min' hW) r')) :
    Within (4 * nbits (QPBXFlow.hullLen W) + R + d) (2 * bitsL (if o then [QPBXLab.mkO] else []) + b)
      (slotF o (W.min' hW) r W A B f rows) (withoutSlot o (W.min' hW) r W A B f') := by
  let c := W.min' hW
  let r0 := flipSet r (chargeOf r W (if o then B else A))
  obtain ⟨hl, hu, he⟩ := h r0
  have hp (s : ℤ → Bool) (T : Finset ℤ) :
      bitsF (portOf c (chargeOf s W T)) ≤ nbits (QPBXFlow.hullLen W) := by
    simpa only [c, sub_self, Int.natAbs_zero, zero_add] using
      bitsF_portOf_le c (QPBXFlow.chargeOf_sub s W T) hW
  have h1 := hp r (if o then B else A)
  have h2 := hp (f c r0).2.2 (if o then A else B)
  have hc := principalSlot_cost hW o r A B f rows
  change cost _ = cost (f c r0) + _ + 2 * (_ + _ + _) at hc
  have hw : cost (withoutSlot o c r W A B f') = cost (f' c r0) := by
    simp only [cost, withoutSlot, entry, hW, dite_true, c, r0]
  unfold Within
  rw [hw]
  dsimp only [c, r0] at hl hu h1 h2 hc ⊢
  refine ⟨by omega, by omega, ?_⟩
  simp only [slotF, withoutSlot, entry, hW, dite_true]
  change flipSet (f c r0).2.2 _ = flipSet (f' c r0).2.2 _
  rw [he]

private theorem pass_within (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ τ pos c r, Placed τ c → Within (addressAllowance τ) (orientationBits g τ pos) (flF plusAt v keep U g τ pos c r)
      (residualPass plusAt v keep U g τ pos c r)
  | .opq _, _, _, _, _ => ⟨le_rfl, Nat.le_add_right .., rfl⟩
  | .un k S z z' a, pos, c, r, h => by
    obtain ⟨hpos, ha⟩ := h
    rw [flF, residualPass, addressAllowance, orientationBits]
    by_cases hk : isShell k = true
    · obtain ⟨hW, hc⟩ := hpos hk
      have hc' : c = (img S).min' hW := by simpa only [smin, hW, dite_true] using hc
      clear hc hpos
      subst c
      simp only [entry, hW, dite_true] at ha
      cases k <;> try contradiction
      rename_i σ cc κ n cs
      simp only [hk, ite_true, unF, smin, hW, dite_true]
      apply principal_within hW
      · exact rbits_nodeRows_le plusAt v keep (.shell σ cc κ n cs) z z' _
      · exact fun r' => pass_within plusAt v keep U g a _ _ r' ha
    · simp only [hk, Bool.false_eq_true, ite_false, zero_add]
      apply un_within
      intro r0
      apply slot_within
      exact fun r' => pass_within plusAt v keep U g a _ _ r' ha
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r, h => by
    rw [flF_word, residualPass, addressAllowance, orientationBits]
    change Within _ _ (wordPass (facW plusAt v keep U g pos S0 z0 z0' a0 S z z' as) _ _ _ _ _) _
    apply word_within
    intro k r'
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [facW, Fin.cases_zero]
      exact slot_within _ _ _ _ _ _ _ _ _ _ _ fun r'' =>
        pass_within plusAt v keep U g a0 _ _ r'' h.1
    · simp only [facW, Fin.cases_succ]
      exact coll_within _ _ _ _ _ _ _ _ _ _ _ fun r'' =>
        pass_within plusAt v keep U g (as i) _ _ r'' (h.2 i)

/-- Both passes together differ only by the suppressed shell fields. -/
theorem pass_estimate (plusAt : ℕ → Config L) (v : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) (h : Placed τ c) :
    let x := flF plusAt v keep U g τ pos c r
    let y := residualPass plusAt v keep U g τ pos c r
    let b := orientationBits g τ pos
    cost y + b ≤ cost x ∧ cost x ≤ cost y + b + addressAllowance τ ∧ x.2.2 = y.2.2 :=
  pass_within plusAt v keep U g τ pos c r h

end QPCodex.ShellAddress
