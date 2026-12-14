import imbrie.QPCodexGuideRows
import imbrie.QPCodexCellRuleBits
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXFlowBits
import imbrie.QPBXEncF

/-! # Numeric bits written with different row selections

For a fixed physical term and its canonical guide, keeping all rows gives
the largest numeric bit count. The comparison includes both encoder passes. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT2Cat QPT2Code QPBXT
open QPBXFlowBits
open QPBXEncF hiding bitsF

namespace QPCodex.CellRule
variable {L : ℕ}

private abbrev WriterPass := List Flow × List Flow × (ℤ → Bool)

private def BitsLE (x y : WriterPass) : Prop :=
  bitsL x.1 ≤ bitsL y.1 ∧ bitsL x.2.1 ≤ bitsL y.2.1 ∧ x.2.2 = y.2.2

private theorem nodeRows_le_all (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (k : UKind L) (z z' : Config L) (c : ℤ) :
    rbits (nodeRows plusAt val keep k z z' c) ≤
      rbits (nodeRows plusAt val (fun _ _ => true) k z z' c) := by
  cases k with
  | shell σ _ _ _ _ =>
    simpa [nodeRows, rbits, List.map_map, Function.comp_def] using
      filter_sum_le (keep σ)
        (fun h : KRow => nbits h.t + nbits (h.I.lo - c).natAbs + nbits (h.I.hi - h.I.lo).toNat)
        (mtrans val (krows σ plusAt z z'))
  | _ => exact le_rfl

private theorem slot_bits_mono (o : Bool) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f f' : ℤ → (ℤ → Bool) → WriterPass) (rows rows' : ℤ → List (ℕ × ℤ × ℕ))
    (hrows : ∀ q, rbits (rows q) ≤ rbits (rows' q))
    (h : ∀ q r', BitsLE (f q r') (f' q r')) :
    BitsLE (slotF o c r W A B f rows) (slotF o c r W A B f' rows') := by
  let q := if hW : W.Nonempty then W.min' hW else c
  obtain ⟨hl, hr, he⟩ := h q (flipSet r (chargeOf r W (if o then B else A)))
  have hb := hrows q
  dsimp only [q] at hl hr he hb
  unfold BitsLE slotF
  dsimp only
  rw [he]
  cases o <;> simp only [Bool.false_eq_true, ite_false, ite_true, bitsL_cons,
    bitsF_node_word, bitsL_append, bitsL_nil] at * <;> exact ⟨by omega, by omega, by trivial⟩

private theorem coll_bits_mono (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f f' : ℤ → (ℤ → Bool) → WriterPass) (h : ∀ q r', BitsLE (f q r') (f' q r')) :
    BitsLE (collF o j c r W A B f) (collF o j c r W A B f') := by
  obtain ⟨hl, hr, he⟩ := slot_bits_mono o c (flipSet r j) W A B f f'
    (fun _ => []) (fun _ => []) (fun _ => le_rfl) h
  simp only [BitsLE, collF, bitsL_append, he]
  exact ⟨by omega, by omega, by trivial⟩

private theorem unary_bits_mono (k : UKind L) (U I O : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (f f' : (ℤ → Bool) → WriterPass) (h : ∀ r', BitsLE (f r') (f' r')) :
    BitsLE (unF k U I O c r f) (unF k U I O c r f') := by
  cases k with
  | conj T =>
    obtain ⟨hl, hr, he⟩ := h (flipSet r (I ∩ (U ∩ ndS T)))
    simp only [BitsLE, unF, conjF, bitsL_append, he]
    exact ⟨by omega, by omega, by trivial⟩
  | _ => exact h r

private theorem spine_bits_mono {m : ℕ} (f f' : Fin m → ℤ → (ℤ → Bool) → WriterPass)
    (anc : Fin m → ℤ) (h : ∀ k c r, BitsLE (f k c r) (f' k c r)) :
    ∀ ks c r, BitsLE (QPBXLab.spineO f anc ks c r) (QPBXLab.spineO f' anc ks c r)
  | [], _, _ => ⟨le_rfl, le_rfl, rfl⟩
  | k :: ks, c, r => by
    obtain ⟨hl, hr, he⟩ := h k (anc k) r
    obtain ⟨htl, htr, hte⟩ := spine_bits_mono f f' anc h ks (anc k) (f' k (anc k) r).2.2
    simp only [BitsLE, QPBXLab.spineO, bitsL_cons, bitsF_node_word, bitsL_append, he, hte]
    exact ⟨by omega, by omega, by trivial⟩

private theorem pass_bits_le_all (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (k : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ τ pos c r, BitsLE (flF plusAt v k U g τ pos c r)
      (flF plusAt v (fun _ _ => true) U g τ pos c r)
  | .opq _, _, _, _ => ⟨le_rfl, le_rfl, rfl⟩
  | .un kind S z z' a, pos, c, r => by
    rw [flF, flF]
    exact unary_bits_mono _ _ _ _ _ _ _ _ fun r0 =>
      slot_bits_mono _ _ _ _ _ _ _ _ _ _ (nodeRows_le_all plusAt v k kind z z') fun c' r' =>
        pass_bits_le_all plusAt v k U g a _ c' r'
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
    rw [flF, flF]
    dsimp only
    apply (show ∀ {x y : WriterPass}, BitsLE x y →
        BitsLE (hdrF g pos m ++ x.1, hdrF g pos m ++ x.2.1, x.2.2)
          (hdrF g pos m ++ y.1, hdrF g pos m ++ y.2.1, y.2.2) from
      fun {x y} ⟨hl, hr, he⟩ => ⟨by simpa only [bitsL_append, Nat.add_le_add_iff_left] using hl,
        by simpa only [bitsL_append, Nat.add_le_add_iff_left] using hr, he⟩)
    apply spine_bits_mono
    intro j c' r'
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cases_zero]
      exact slot_bits_mono _ _ _ _ _ _ _ _ _ _ (fun _ => le_rfl) fun c'' r'' =>
        pass_bits_le_all plusAt v k U g a0 _ c'' r''
    · simp only [Fin.cases_succ]
      exact coll_bits_mono _ _ _ _ _ _ _ _ _ fun c'' r'' =>
        pass_bits_le_all plusAt v k U g (as i) _ c'' r''

variable (cells : Cells L) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : LEx L)

/-- With the canonical guide and the same row values, all rows maximize the
numeric bit count of the actual compiled code. The two codes can use different pivot flags. -/
theorem writtenBits_le_allRows (piv' : PX.FH.BirthRec → Bool) :
    ((compile (toTermF3 cells plusAt v keep q piv τ).flow).map fbits).sum ≤
      ((compile (toTermF3 cells plusAt v (fun _ _ => true) q piv' τ).flow).map fbits).sum := by
  rw [writtenBits_eq_passes, writtenBits_eq_passes,
    gOpt3_rows_eq cells plusAt v v keep (fun _ _ => true) q τ]
  simp only [flF3_eq]
  obtain ⟨hl, hr, _⟩ := pass_bits_le_all plusAt v keep (usubF τ)
    (restrictGuide cells (usubF τ) τ (gOpt3 cells plusAt v (fun _ _ => true) q τ))
    τ [] q (fun _ => false)
  exact Nat.add_le_add hl hr

end QPCodex.CellRule
