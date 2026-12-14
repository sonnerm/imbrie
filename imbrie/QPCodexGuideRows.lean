import imbrie.QPCodexCellRule
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXFlowWin
import imbrie.QPBXEncF

/-! # The row selection does not affect the minimizing guide

A shell writes its kept rows into a word node. Its window length and exit
label do not read these rows. The third encoder therefore chooses the same
guide for all row selections at fixed physical term, cells and plus frame. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPT2Cat QPT2Code QPBXT
open QPBXFlow QPBXEncF

namespace QPCodex.CellRule
variable {L : ℕ}

private abbrev Pass := List Flow × List Flow × (ℤ → Bool)

private def Agree (x y : Pass) : Prop := winL x.1 = winL y.1 ∧ x.2.2 = y.2.2

private theorem slot_agree (o : Bool) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f f' : ℤ → (ℤ → Bool) → Pass) (rows rows' : ℤ → List (ℕ × ℤ × ℕ))
    (h : ∀ c' r', Agree (f c' r') (f' c' r')) :
    Agree (slotF o c r W A B f rows) (slotF o c r W A B f' rows') := by
  let c' := if hW : W.Nonempty then W.min' hW else c
  let r' := flipSet r (chargeOf r W (if o then B else A))
  obtain ⟨hw, hr⟩ := h c' r'
  dsimp only [c', r'] at hr hw
  unfold Agree slotF
  dsimp only
  simp only [winL_cons, winF_node_word, winL_append, hr, hw, and_self]

private theorem coll_agree (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W A B : Finset ℤ)
    (f f' : ℤ → (ℤ → Bool) → Pass) (h : ∀ c' r', Agree (f c' r') (f' c' r')) :
    Agree (collF o j c r W A B f) (collF o j c r W A B f') := by
  obtain ⟨hw, hr⟩ := slot_agree o c (flipSet r j) W A B f f' (fun _ => []) (fun _ => []) h
  simp only [Agree, collF, winL_append, hw, hr, and_self]

private theorem unary_agree (k : UKind L) (U I O : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (f f' : (ℤ → Bool) → Pass) (h : ∀ r', Agree (f r') (f' r')) :
    Agree (unF k U I O c r f) (unF k U I O c r f') := by
  cases k with
  | conj T =>
    obtain ⟨hw, hr⟩ := h (flipSet r (I ∩ (U ∩ ndS T)))
    simp only [Agree, unF, conjF, winL_append, hw, hr, and_self]
  | _ => exact h r

private theorem spine_agree {m : ℕ} (f f' : Fin m → ℤ → (ℤ → Bool) → Pass)
    (anc : Fin m → ℤ) (h : ∀ k c r, Agree (f k c r) (f' k c r)) :
    ∀ ks c r, Agree (QPBXLab.spineO f anc ks c r) (QPBXLab.spineO f' anc ks c r)
  | [], _, _ => ⟨rfl, rfl⟩
  | k :: ks, c, r => by
    obtain ⟨hw, hr⟩ := h k (anc k) r
    obtain ⟨htw, htr⟩ := spine_agree f f' anc h ks (anc k) (f' k (anc k) r).2.2
    simp only [Agree, QPBXLab.spineO, winL_cons, winF_node_word, winL_append, hw, hr, htw, htr,
      and_self]

private theorem pass_agree (plusAt : ℕ → Config L) (v v' : KRow → ℝ)
    (k k' : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ τ pos c r, Agree (flF plusAt v k U g τ pos c r) (flF plusAt v' k' U g τ pos c r)
  | .opq _, _, _, _ => ⟨rfl, rfl⟩
  | .un kind S z z' a, pos, c, r => by
    rw [flF, flF]
    exact unary_agree _ _ _ _ _ _ _ _ fun r0 =>
      slot_agree _ _ _ _ _ _ _ _ _ _ fun c' r' => pass_agree plusAt v v' k k' U g a _ c' r'
  | .word cc S0 z0 z0' a0 m S z z' as, pos, c, r => by
    rw [flF, flF]
    dsimp only
    apply (show ∀ {x y : Pass}, Agree x y →
        Agree (hdrF g pos m ++ x.1, hdrF g pos m ++ x.2.1, x.2.2)
          (hdrF g pos m ++ y.1, hdrF g pos m ++ y.2.1, y.2.2) from
      fun {x y} ⟨hw, hr⟩ => ⟨by simp only [winL_append, hw], hr⟩)
    apply spine_agree
    intro j c' r'
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cases_zero]
      exact slot_agree _ _ _ _ _ _ _ _ _ _ fun c'' r'' =>
        pass_agree plusAt v v' k k' U g a0 _ c'' r''
    · simp only [Fin.cases_succ]
      exact coll_agree _ _ _ _ _ _ _ _ _ fun c'' r'' =>
        pass_agree plusAt v v' k k' U g (as i) _ c'' r''

variable (cells : Cells L) (plusAt : ℕ → Config L) (v v' : KRow → ℝ)
    (k k' : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L)

/-- Row data have zero window cost in the underlying unrestricted writer. -/
theorem costF_rows_eq (g : Gd) : costF plusAt v k q τ g = costF plusAt v' k' q τ g :=
  (pass_agree plusAt v v' k k' _ _ τ [] q (fun _ => false)).1

/-- For each guide the window cost is independent of the recorded row values and row selection. -/
theorem costF3_rows_eq (g : Gd) :
    costF3 cells plusAt v k q τ g = costF3 cells plusAt v' k' q τ g := by
  rw [costF3_eq, costF3_eq]
  apply costF_rows_eq

/-- All row selections have the same least window cost. -/
theorem labF3_rows_eq : labF3 cells plusAt v k q τ = labF3 cells plusAt v' k' q τ := by
  apply le_antisymm
  · rw [← costF3_gOpt3 cells plusAt v' k', ← costF3_rows_eq cells plusAt v v' k k']
    apply labF3_le_costF3
  · rw [← costF3_gOpt3 cells plusAt v k, ← costF3_rows_eq cells plusAt v' v k' k]
    apply labF3_le_costF3

/-- The canonical minimizer itself agrees, also when several guides attain the minimum. -/
theorem gOpt3_rows_eq : gOpt3 cells plusAt v k q τ = gOpt3 cells plusAt v' k' q τ := by
  have ep : (fun g => costF3 cells plusAt v k q τ g = labF3 cells plusAt v k q τ) =
      (fun g => costF3 cells plusAt v' k' q τ g = labF3 cells plusAt v' k' q τ) := by
    funext g
    rw [costF3_rows_eq cells plusAt v v' k k', labF3_rows_eq cells plusAt v v' k k']
  exact (show ∀ (p p' : Gd → Prop) (h : ∃ g, p g) (h' : ∃ g, p' g), p = p' →
    Classical.choose h = Classical.choose h' from fun _ _ _ _ he => by cases he; rfl) _ _ _ _ ep

end QPCodex.CellRule
