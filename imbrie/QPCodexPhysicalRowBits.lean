import imbrie.QPCodexGuideRows
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXFlowBits
import imbrie.QPBXBitsGeo
import imbrie.QPBXEncF
import imbrie.QPCodexCellRule
import imbrie.QPCodexCellRuleBits

/-! # The numeric cost of recording rows in the two-pass code

At a shell with a nonempty principal slot, the cursor for its rows is the
least site of that slot. Each shell contributes its rows in one pass. Thus
the cost of recording the rows is a sum over occurrences in the term. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT2Cat QPT2Code QPBXT
open QPBXFlowBits QPBXBitsGeo
open QPBXEncF hiding bitsF

namespace QPCodex.PhysicalRowBits

variable {L : ℕ}

/-- The principal slot at every visible shell is its nonempty physical window. -/
noncomputable def ShellSlots : LEx L → Prop
  | .opq _ => True
  | .un k S _ _ a => (match k with
      | .shell σ _ _ _ _ => S = σ.S ∧ S.Nonempty
      | _ => True) ∧ ShellSlots a
  | .word _ _ _ _ a _ _ _ _ as => ShellSlots a ∧ ∀ i, ShellSlots (as i)

/-- Numeric bits in the retained row fields, summed once per shell occurrence. -/
noncomputable def rowSum (plusAt : ℕ → Config L) (v : KRow → ℝ) (keep : SInfo L → KRow → Bool) : LEx L → ℕ
  | .opq _ => 0
  | .un k S z z' a =>
      rbits (nodeRows plusAt v keep k z z' (smin S)) + rowSum plusAt v keep a
  | .word _ _ _ _ a _ _ _ _ as =>
      rowSum plusAt v keep a + ∑ i, rowSum plusAt v keep (as i)

private abbrev Pass := List Flow × List Flow × (ℤ → Bool)

private def Adds (d : ℕ) (x y : Pass) : Prop :=
  (bitsL x.1 + bitsL x.2.1 = bitsL y.1 + bitsL y.2.1 + d) ∧ x.2.2 = y.2.2

private def entry (W : Finset ℤ) (c : ℤ) := if h : W.Nonempty then W.min' h else c

private theorem slot_adds (o : Bool) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f f' : ℤ → (ℤ → Bool) → Pass) (rows : ℤ → List (ℕ × ℤ × ℕ)) (d : ℕ)
    (hf : ∀ q r', Adds d (f q r') (f' q r')) :
    Adds (rbits (rows (entry W c)) + d) (slotF o c r W A B f rows)
      (slotF o c r W A B f' fun _ => []) := by
  obtain ⟨hb, he⟩ := hf (entry W c) (flipSet r (chargeOf r W (if o then B else A)))
  unfold Adds slotF entry at *
  dsimp only
  rw [he]
  cases o <;> simp only [Bool.false_eq_true, ite_false, ite_true, bitsL_cons,
    bitsF_node_word, bitsL_append, bitsL_nil] at * <;> exact ⟨by have : rbits [] = 0 := rfl; omega, by trivial⟩

private theorem coll_adds (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f f' : ℤ → (ℤ → Bool) → Pass) (d : ℕ) (hf : ∀ q r', Adds d (f q r') (f' q r')) :
    Adds d (collF o j c r W A B f) (collF o j c r W A B f') := by
  obtain ⟨hb, he⟩ := slot_adds o c (flipSet r j) W A B f f' (fun _ => []) d hf
  simp only [Adds, collF, bitsL_append, he]
  exact ⟨by have : rbits [] = 0 := rfl; omega, by trivial⟩

private theorem un_adds (k : UKind L) (U I O : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (f f' : (ℤ → Bool) → Pass) (d : ℕ) (hf : ∀ r', Adds d (f r') (f' r')) :
    Adds d (unF k U I O c r f) (unF k U I O c r f') := by
  cases k with
  | conj T =>
    obtain ⟨hb, he⟩ := hf (flipSet r (I ∩ (U ∩ ndS T)))
    simp only [Adds, unF, conjF, bitsL_append, he]
    exact ⟨by omega, by trivial⟩
  | _ => exact hf r

private theorem spine_adds {m : ℕ} (f f' : Fin m → ℤ → (ℤ → Bool) → Pass) (anc : Fin m → ℤ)
    (d : Fin m → ℕ) (hf : ∀ i c r, Adds (d i) (f i c r) (f' i c r)) :
    ∀ ks c r, Adds ((ks.map d).sum) (QPBXLab.spineO f anc ks c r) (QPBXLab.spineO f' anc ks c r)
  | [], _, _ => ⟨by simp [QPBXLab.spineO], rfl⟩
  | k :: ks, c, r => by
    obtain ⟨hb, he⟩ := hf k (anc k) r
    obtain ⟨ht, ht'⟩ := spine_adds f f' anc d hf ks (anc k) (f' k (anc k) r).2.2
    simp only [Adds, QPBXLab.spineO, bitsL_cons, bitsF_node_word, bitsL_append, he, ht',
      List.map_cons, List.sum_cons]
    exact ⟨by omega, by trivial⟩

private theorem word_adds {m : ℕ} (f f' : Fin (m + 1) → ℤ → (ℤ → Bool) → Pass)
    (anc : Fin (m + 1) → ℤ) (e : Fin (m + 1) → Fin (m + 1) → Bool) (hdr : List Flow)
    (d0 : ℕ) (ds : Fin m → ℕ) (c : ℤ) (r : ℤ → Bool)
    (hf : ∀ i c' r', Adds (Fin.cases d0 ds i) (f i c' r') (f' i c' r')) :
    let x := QPBXLab.spineO f anc (topoF e anc) c r
    let y := QPBXLab.spineO f' anc (topoF e anc) c r
    Adds (d0 + ∑ i, ds i) (hdr ++ x.1, hdr ++ x.2.1, x.2.2) (hdr ++ y.1, hdr ++ y.2.1, y.2.2) := by
  obtain ⟨hb, he⟩ := spine_adds f f' anc _ hf (topoF e anc) c r
  let d : Fin (m + 1) → ℕ := Fin.cases d0 ds
  change _ = _ + (((topoF e anc).map d).sum) at hb
  rw [((QPBXEncFBits.topoF_perm e anc).map d).sum_eq,
    ← Fin.sum_univ_def, Fin.sum_univ_succ] at hb
  simp only [d, Fin.cases_zero, Fin.cases_succ] at hb
  exact ⟨by simp only [bitsL_append]; omega, he⟩

private theorem nodeRows_false (plusAt : ℕ → Config L) (v : KRow → ℝ) (k : UKind L)
    (z z' : Config L) : nodeRows plusAt v (fun _ _ => false) k z z' = fun _ => [] := by
  funext c
  cases k <;> simp [nodeRows]

private theorem nodeRows_entry (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (k : UKind L) (S : Finset (Fin L)) (z z' : Config L) (c : ℤ)
    (h : match k with | .shell σ _ _ _ _ => S = σ.S ∧ S.Nonempty | _ => True) :
    nodeRows plusAt v keep k z z' (entry (img S) c) = nodeRows plusAt v keep k z z' (smin S) := by
  cases k with
  | shell σ _ _ _ _ => simp only [entry, smin, img_nonempty h.2, dite_true]
  | _ => rfl

private theorem pass_adds (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ τ, ShellSlots τ → ∀ pos c r, Adds (rowSum plusAt v keep τ)
      (flF plusAt v keep U g τ pos c r) (flF plusAt v (fun _ _ => false) U g τ pos c r)
  | .opq _, _, _, _, _ => ⟨by simp [rowSum, flF], rfl⟩
  | .un k S z z' a, h, pos, c, r => by
    rw [flF, flF, rowSum, nodeRows_false]
    apply un_adds
    intro r0
    rw [← nodeRows_entry plusAt v keep k S z z' c h.1]
    exact slot_adds _ _ _ _ _ _ _ _ _ _ fun c' r' => pass_adds plusAt v keep U g a h.2 _ c' r'
  | .word cc S0 z0 z0' a0 m S z z' as, h, pos, c, r => by
    rw [flF, flF, rowSum]
    dsimp only
    apply word_adds
    intro j c' r'
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cases_zero]
      rw [← Nat.zero_add (rowSum plusAt v keep a0)]
      exact slot_adds _ _ _ _ _ _ _ _ (fun _ => []) _ (fun c'' r'' =>
        pass_adds plusAt v keep U g a0 h.1 _ c'' r'')
    · simp only [Fin.cases_succ]
      exact coll_adds _ _ _ _ _ _ _ _ _ _ fun c'' r'' =>
        pass_adds plusAt v keep U g (as i) (h.2 i) _ c'' r''

open QPCodex.CellRule

/-- The canonical code with the given selection writes exactly the row-free
cost plus the sum of its retained row fields. -/
theorem writtenBits_eq_rowFree_add (cells : Cells L) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L) (h : ShellSlots τ) :
    ((compile (toTermF3 cells plusAt v keep q piv τ).flow).map fbits).sum =
      ((compile (toTermF3 cells plusAt v (fun _ _ => false) q piv τ).flow).map fbits).sum +
        rowSum plusAt v keep τ := by
  rw [writtenBits_eq_passes, writtenBits_eq_passes,
    gOpt3_rows_eq cells plusAt v v keep (fun _ _ => false) q τ]
  simp only [flF3_eq]
  exact (pass_adds plusAt v keep _ _ τ h [] q _).1

private theorem inner_le_slotB (W : Finset ℤ) (rows inner : ℤ → ℕ) (x : ℤ) :
    rows (entry W x) + inner (entry W x) ≤ QPBXFlow.slotB W rows inner x := by
  unfold entry QPBXFlow.slotB
  split <;> omega

private theorem inner_le_slotB_zero (W : Finset ℤ) (inner : ℤ → ℕ) (x : ℤ) :
    inner (entry W x) ≤ QPBXFlow.slotB W (fun _ => 0) inner x := by
  simpa only [zero_add] using inner_le_slotB W (fun _ => 0) inner x

/-- The single-pass accounting functional pays for every recorded row once.
Its slot displacements and inter-factor gaps are nonnegative. -/
theorem rowSum_le_bitsB (plusAt : ℕ → Config L) (v : KRow → ℝ) (keep : SInfo L → KRow → Bool) :
    ∀ τ, ShellSlots τ → ∀ c, rowSum plusAt v keep τ ≤ QPBXFlow.bitsB τ c
  | .opq _, _, _ => le_rfl
  | .un k S z z' a, h, c => by
    rw [rowSum, QPBXFlow.bitsB, ← nodeRows_entry plusAt v keep k S z z' c h.1]
    apply LE.le.trans _ (inner_le_slotB (img S) (fun x => 3 * QPBXFlow.rowBits k x) (QPBXFlow.bitsB a) c)
    exact Nat.add_le_add (rbits_nodeRows_le ..) (rowSum_le_bitsB _ _ _ a h.2 _)
  | .word cc S0 z0 z0' a0 m S z z' as, h, c => by
    rw [rowSum, QPBXFlow.bitsB]
    apply Nat.add_le_add
    · apply Nat.le_add_right_of_le
      apply LE.le.trans _ (inner_le_slotB_zero (img S0) (QPBXFlow.bitsB a0) c)
      exact rowSum_le_bitsB _ _ _ a0 h.1 _
    · apply Finset.sum_le_sum
      intro i _
      apply LE.le.trans _ (inner_le_slotB_zero (img (S i)) (QPBXFlow.bitsB (as i)) _)
      exact rowSum_le_bitsB _ _ _ (as i) (h.2 i) _

end QPCodex.PhysicalRowBits
