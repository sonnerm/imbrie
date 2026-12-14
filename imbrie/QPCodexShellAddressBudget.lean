import imbrie.QPCodexShellAddress
import imbrie.QPBXTCStruct
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXFlowBits
import imbrie.QPBXBitsGeo
import imbrie.QPBXEncFInjDec
import imbrie.QPBXTermsC
import imbrie.QPCodexPhysicalRowBits

/-! # The single budget for shell addresses and rows

At each nonempty shell the old slot allowance contains three displacement
lengths and the row allowance. Multiplication by four thirds pays the four
actual port displacements and the same row allowance. The orientation marks
are counted separately using the carrier word and unary slot of each shell. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPBXT
open QPBXEncF hiding bitsF
open QPBXFlowBits QPBXBitsGeo QPBXEncFInj QPBXTC QPBXTC.CLEx QPBXTCStruct
open QPCodex.PhysicalRowBits

namespace QPCodex.ShellAddress
variable {L : ℕ}

/-- The seed of a shell carrier has the physical minimum as its anchor,
even when some connector precedes the seed in the product order. -/
theorem carrier_seed_entry {S0 : Finset (Fin L)} (hn : S0.Nonempty) (c : ℤ)
    (k : UKind L) (z z' : Config L) (a : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L))
    (as : Fin m → LEx L) :
    entry (img (∅ : Finset (Fin L))) (ancW c ∅ (.un k S0 z z' a) S as 0) = smin S0 := by
  simp [entry, ancW, img_empty, QPBXW3.anch, img_nonempty hn, smin]

/-- Every visible shell in a tagged physical labelling has the required
cursor. The outer cursor can be arbitrary. -/
theorem placed_toL {Sh : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop} :
    ∀ τ : CLEx L, CLT Sh τ → ShellSlots (toL τ) → ∀ c, Placed (toL τ) c
  | .opq _, _, _, _ => trivial
  | .un k S z z' a, ht, hs, _ => by
    refine ⟨?_, placed_toL a ht.2 hs.2 _⟩
    intro hk
    cases k <;> try contradiction
    exact False.elim (ht.1 _ _ _ _ _ rfl)
  | .word _ _ _ _ a _ _ _ _ as, ht, hs, _ =>
    ⟨placed_toL a ht.1 hs.1 _, fun i => placed_toL (as i) (ht.2 i) (hs.2 i) _⟩
  | .shell σ cc κ S0 z0 z0' a0 n nums S z z' as, ht, hs, c => by
    have hn : S0.Nonempty := hs.1.1.2
    exact ⟨⟨fun _ => ⟨img_nonempty hn, carrier_seed_entry hn c _ _ _ _ _ _⟩,
      placed_toL a0 ht.2.1 hs.1.2 _⟩,
      fun i => placed_toL (as i) (ht.2.2 i) (hs.2 i) _⟩

private theorem slot_child_le (W : Finset ℤ) (f : ℤ → ℕ) (c : ℤ) :
    f (entry W c) ≤ QPBXFlow.slotB W (fun _ => 0) f c := by
  unfold entry QPBXFlow.slotB
  split <;> omega

/-- All four port fields and all shell rows use the same old bit budget,
with the factor four thirds. The cursor in that old budget is arbitrary. -/
theorem addresses_rows_le_bitsB :
    ∀ τ : LEx L, ShellSlots τ → ∀ c, 3 * addressAllowance τ ≤ 4 * QPBXFlow.bitsB τ c
  | .opq _, _, _ => by simp [addressAllowance, QPBXFlow.bitsB]
  | .un k S z z' a, hs, c => by
    have ih := addresses_rows_le_bitsB a hs.2 (entry (img S) c)
    rw [addressAllowance, QPBXFlow.bitsB]
    by_cases hw : (img S).Nonempty
    · simp only [entry, hw, dite_true] at ih
      simp only [QPBXFlow.slotB, smin, hw, dite_true]
      have h := QPBXFlowBits.nbits_mono (Nat.le_add_left (QPBXFlow.hullLen (img S))
        (((img S).min' hw - c).natAbs))
      split <;> omega
    · have hns : isShell k = false := by
        cases k <;> try rfl
        exact False.elim (hw (img_nonempty hs.1.2))
      simp only [entry, hw, dite_false] at ih
      simp only [hns, Bool.false_eq_true, ite_false, zero_add, QPBXFlow.slotB, hw, dite_false]
      omega
  | .word cc S0 z0 z0' a0 m S z z' as, hs, c => by
    rw [addressAllowance, QPBXFlow.bitsB]
    have bound (a : LEx L) (W : Finset ℤ) (q : ℤ)
        (ih : 3 * addressAllowance a ≤ 4 * QPBXFlow.bitsB a (entry W q)) :
        3 * addressAllowance a ≤ 4 * QPBXFlow.slotB W (fun _ => 0) (fun x => QPBXFlow.bitsB a x) q :=
      ih.trans (Nat.mul_le_mul_left 4 (slot_child_le ..))
    have h0 := bound a0 (img S0) c (addresses_rows_le_bitsB a0 hs.1 _)
    let ac (i : Fin m) := if h : (img (S i)).Nonempty then (img (S i)).min' h
      else (QPBXW3.anch (as i)).getD c
    have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound (as i) (img (S i)) (ac i)
      (addresses_rows_le_bitsB (as i) (hs.2 i) _)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hc
    dsimp only [ac] at hc
    omega

/-- Count visible principal slots. Opaque subtrees are leaves of the code. -/
noncomputable def shellCount : LEx L → ℕ
  | .opq _ => 0
  | .un k _ _ _ a => (if isShell k then 1 else 0) + shellCount a
  | .word _ _ _ _ a _ _ _ _ as => shellCount a + ∑ i, shellCount (as i)

theorem orientationBits_le (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ), orientationBits g τ pos ≤ 2 * shellCount τ
  | .opq _, _ => by simp [orientationBits, shellCount]
  | .un k _ _ _ a, pos => by
    have ih := orientationBits_le g a (pos ++ [0])
    have hm := QPBXLabCO.bitsL_mk (g.ori pos)
    simp only [orientationBits, shellCount]
    split <;> omega
  | .word _ _ _ _ a _ _ _ _ as, pos => by
    have h0 := orientationBits_le g a (pos ++ [0])
    have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      orientationBits_le g (as i) (pos ++ [i.val + 1])
    rw [← Finset.mul_sum] at hc
    simp only [orientationBits, shellCount]
    omega

/-- A physical shell contributes twelve operations from its unary slot
and twelve from its carrier word to the old operation count. -/
theorem shellCount_le_opsB {Sh : SInfo L → (Config L → Config L → ℝ) → (n : ℕ) → (Fin n → NumD L) → Prop} :
    ∀ τ : CLEx L, CLT Sh τ → 24 * shellCount (toL τ) ≤ QPBXFlow.opsB (toL τ)
  | .opq _, _ => by simp [toL, shellCount, QPBXFlow.opsB]
  | .un k S z z' a, ht => by
    have hk : isShell k = false := by
      cases k <;> try rfl
      exact False.elim (ht.1 _ _ _ _ _ rfl)
    have ih := shellCount_le_opsB a ht.2
    simp only [toL, shellCount, QPBXFlow.opsB, hk, Bool.false_eq_true, ite_false, zero_add]
    omega
  | .word _ _ _ _ a _ _ _ _ as, ht => by
    have h0 := shellCount_le_opsB a ht.1
    have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (shellCount_le_opsB (as i) (ht.2 i)).trans (Nat.le_add_left _ 16)
    rw [← Finset.mul_sum] at hc
    simp only [toL, shellCount, QPBXFlow.opsB, Nat.mul_add]
    omega
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as, ht => by
    have h0 := shellCount_le_opsB a ht.2.1
    have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (shellCount_le_opsB (as i) (ht.2.2 i)).trans (Nat.le_add_left _ 16)
    rw [← Finset.mul_sum] at hc
    simp only [toL, shellCount, isShell, ite_true, QPBXFlow.opsB, Nat.mul_add, Nat.mul_one]
    omega

end QPCodex.ShellAddress
