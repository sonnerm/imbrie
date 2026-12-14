import imbrie.QAEncoderFeeShell
import imbrie.QAEncoderIntervals
import imbrie.QAEncoderLocate
import imbrie.QAEncoderProjection
import imbrie.QPBXEncF

/-! # Inactive factors and support payments

If the record has a tracked site then every motion is visible. Otherwise
its entire support, padded at the current scale, is charged once and all
payments strictly inside the factor are discarded.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel QPBXEncF

namespace QAEncoder.Fees
open Launch
variable {L k m : ℕ} {p : Path} {f : Frame L} {a : QPBXTC.CLEx L}

def spread (k : ℕ) (D : Finset ℤ) :=
  if h : D.Nonempty then Icc (D.min' h - Radius.limit k) (D.max' h + Radius.limit k) else ∅

theorem spread_mem {D : Finset ℤ} {x : Fin L} {z : ℤ} (hx : (x.val : ℤ) ∈ D)
    (hz : near k x z) : z ∈ spread k D := by
  unfold spread
  rw [dite_eq_left (show D.Nonempty from ⟨_,hx⟩),mem_Icc]
  have := min'_le _ _ hx
  have := le_max' _ _ hx
  unfold near at hz
  omega

theorem spread_card (k : ℕ) (D : Finset ℤ) :
    (spread k D).card ≤ (QREBGuide.hullI D).card + 2 * Radius.limit k := by
  unfold spread QREBGuide.hullI
  by_cases hd : D.Nonempty
  · rw [dite_eq_left hd,dite_eq_left hd,Int.card_Icc,Int.card_Icc]
    omega
  · simp [hd]

theorem location {B : Finset (Fin L)} (hs : MFI.SupportedOn B a.lEvalC)
    {x : Fin L} (hm : Sides.Moving x a) : x ∈ B := by
  obtain ⟨y,hy,he⟩ := QPBXBitsGeo.mem_img'.mp hm
  obtain ⟨u,v,huv,hn⟩ := (mem_filter.mp hy).2
  have h : y ∈ B := by
    by_contra hout
    exact huv (LLAStep.supported_entry_zero hs hout hn)
  exact (show y = x from Fin.ext (by exact_mod_cast he)) ▸ h

theorem inactive (hc : Certificate f k p a m) (ht : atC f.τ p = some a)
    (he : usubF a.toL = ∅) : Proof f ∅ k p a := by
  obtain ⟨D,h,_⟩ := hc
  refine ⟨h.1,?_⟩
  intro r b hr q hq x z hi _
  have hp : p <+: q := (List.prefix_append _ _).trans (Sides.parent hq)
  have hx := Sides.jump_at hp ht hi.1
  rw [he] at hx
  cases hx

theorem untracked (hc : Certificate f k p a m) (ht : atC f.τ p = some a)
    (he : usubF a.toL = ∅)
    (h : 2 * ((QREBGuide.hullI (ndS a.lEvalC)).card + 2 * Radius.limit k) ≤ m) :
    Principal f k p a m := by
  refine ⟨∅,spread k (ndS a.lEvalC),inactive hc ht he,?_,?_⟩
  · exact fun _ hm => Or.inr (Or.inr fun _ hz => spread_mem hm hz)
  · rw [show price ∅ = 0 by simp [price],zero_add]
    exact (Nat.mul_le_mul_left 2 (spread_card _ _)).trans h

theorem active {B : Finset (Fin L)} (hc : Certificate f k p a m)
    (ht : atC f.τ p = some a) (hn : usubF a.toL ≠ ∅)
    (hs : MFI.SupportedOn B a.lEvalC) (hv : Projection.Within f.X B a.toL) :
    Principal f k p a m := by
  obtain ⟨D,h,hd⟩ := hc
  refine ⟨D,∅,h,?_,by simpa using hd⟩
  exact fun _ hm => Or.inl (Projection.visible (location hs hm) hv hn (shadow _ _ ht))

theorem Principal.factor (h : Principal f k p a m) : Factor f k p a m := by
  obtain ⟨D,B,hp,hs,hc⟩ := h
  exact ⟨D,B,hp,hs,by omega⟩

theorem covered {B : Finset (Fin L)} (hc : Certificate f k p a m)
    (hs : MFI.SupportedOn B a.lEvalC) (hb : ∀ x ∈ B, Born f p k x) :
    Principal f k p a m := by
  obtain ⟨D,h,hd⟩ := hc
  refine ⟨D,∅,h,?_,by simpa using hd⟩
  exact fun _ hm => Or.inr (Or.inl (hb _ (location hs hm)))

end QAEncoder.Fees
