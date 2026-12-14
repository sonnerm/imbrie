import imbrie.QAEncoderFlat
import imbrie.QPCodexPhysicalRowBits
import imbrie.QRM5Bounds

/-! Packing preserves the principal slot placements and decreases
the canonical numeric bit count. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Flat
variable {L m : ℕ}

private theorem slot_mono {f g : ℤ → ℕ} (h : ∀ c, f c ≤ g c)
    (S : Finset ℤ) (r : ℤ → ℕ) (c : ℤ) : QPBXFlow.slotB S r f c ≤ QPBXFlow.slotB S r g c := by
  unfold QPBXFlow.slotB
  split <;> exact Nat.add_le_add_left (h _) _

private theorem quiet_anchor : ∀ {a : QPBXTC.CLEx L}, Quiet a → QPBXW3.anch a.toL = none
  | .opq _, _ => rfl
  | .un .., h => by simp [QPBXTC.CLEx.toL,QPBXW3.anch,h.2.1,QPBXBitsGeo.img_empty,quiet_anchor h.2.2]
  | .word .., h => by simp [QPBXTC.CLEx.toL,QPBXW3.anch,h.1,QPBXBitsGeo.img_empty,quiet_anchor h.2.1]
  | .shell .., h => False.elim h

structure Guard (a b : QPBXT.LEx L) : Prop where
  anchor : QPBXW3.anch b = QPBXW3.anch a
  bits : ∀ c, QPBXFlow.bitsB b c ≤ QPBXFlow.bitsB a c
  placed : ∀ c, QPCodex.ShellAddress.Placed a c → QPCodex.ShellAddress.Placed b c
  np : QRM5.NPSlots a → QRM5.NPSlots b
  shells : QPCodex.PhysicalRowBits.ShellSlots a → QPCodex.PhysicalRowBits.ShellSlots b

variable {a b : QPBXT.LEx L}

theorem Guard.un (h : Guard a b) (k : QPBXT.UKind L) (S z z') :
    Guard (.un k S z z' a) (.un k S z z' b) where
  anchor := by simp only [QPBXW3.anch,h.anchor]
  bits c := slot_mono h.bits _ _ _
  placed _ hp := ⟨hp.1,h.placed _ hp.2⟩
  np hp := ⟨hp.1,h.np hp.2⟩
  shells hp := ⟨hp.1,h.shells hp.2⟩

theorem Guard.word {as bs : Fin m → QPBXT.LEx L} (h : Guard a b) (hs : ∀ i, Guard (as i) (bs i))
    (d : ℝ) (S₀ z₀ z₀' S z z') :
    Guard (.word d S₀ z₀ z₀' a m S z z' as) (.word d S₀ z₀ z₀' b m S z z' bs) where
  anchor := by simp only [QPBXW3.anch,h.anchor]
  bits c := by
    simp only [QPBXFlow.bitsB,fun i => (hs i).anchor]
    exact Nat.add_le_add (Nat.add_le_add (slot_mono h.bits _ _ _) le_rfl)
      (sum_le_sum fun i _ => slot_mono (hs i).bits _ _ _)
  placed c hp := by
    simp only [QPCodex.ShellAddress.Placed,QPBXEncFInj.ancW,h.anchor,fun i => (hs i).anchor] at hp ⊢
    exact ⟨h.placed _ hp.1,fun i => (hs i).placed _ (hp.2 i)⟩
  np hp := ⟨hp.1,h.np hp.2.1,fun i => (hs i).np (hp.2.2 i)⟩
  shells hp := ⟨h.shells hp.1,fun i => (hs i).shells (hp.2 i)⟩

theorem guard : ∀ a : QPBXTC.CLEx L, Guard a.toL (slim a).toL
  | .opq _ => ⟨rfl,fun _ => le_rfl,fun _ h => h,fun h => h,fun h => h⟩
  | .un k S z z' a => by
    rcases cases_node k S z z' a with he | ⟨_,hz,hq,he⟩
    · rw [he]; exact (guard a).un _ _ _ _
    · rw [he]
      refine ⟨?_,fun _ => Nat.zero_le _,fun _ _ => trivial,fun _ => trivial,fun _ => trivial⟩
      simp [QPBXTC.CLEx.toL,pack,QPBXW3.anch,hz,QPBXBitsGeo.img_empty,quiet_anchor hq]
  | .word d S₀ z₀ z₀' a _ S z z' as =>
    (guard a).word (fun i => guard (as i)) d S₀ z₀ z₀' S z z'
  | .shell σ d κ S₀ z₀ z₀' a _ _ S z z' as =>
    ((guard a).un (.shell σ d κ 0 (fun i => i.elim0)) S₀ z₀ z₀').word
      (fun i => guard (as i)) 1 ∅ 0 0 S z z'

end QAEncoder.Flat
