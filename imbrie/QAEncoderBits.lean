import imbrie.QAEncoderGuide
import imbrie.QAEncoderTrace

/-! # The ideal running label and its transport

The label stores the difference from the fixed plus configuration. On
an ideal pass every physical change transports this label by addition
in the spin group. Sites outside a term's own slot union may have any
incoming label.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel

namespace QAEncoder.Trace
variable {L : ℕ} {U W V : Finset ℤ} {p u v w d : Config L} {r : Label}

theorem plus_constant (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) :
    QPBXT.plusRun F γ ω L j = F.plus L := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (PX.RP.safeDataZ (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (F.runAt γ ω L j).1 (F.runAt γ ω L j).2).out.st.plus = _
    unfold PX.RP.safeDataZ
    split <;> exact ih

def bits (U : Finset ℤ) (d : Config L) : Finset ℤ :=
  QPBXT.img (univ.filter fun s => d s ≠ 0) ∩ U

theorem mem_bits (U : Finset ℤ) (d : Config L) (x : Fin L) :
    (x.val : ℤ) ∈ bits U d ↔ d x ≠ 0 ∧ (x.val : ℤ) ∈ U := by
  simp only [bits, mem_inter, QPBXBitsGeo.mem_img', mem_filter, mem_univ, true_and]
  apply and_congr_left'
  constructor
  · rintro ⟨y, hy, he⟩
    have : y = x := Fin.ext (by exact_mod_cast he)
    exact this ▸ hy
  · exact fun h => ⟨x, h, rfl⟩

theorem bits_diff (U : Finset ℤ) (u v : Config L) :
    bits U (v - u) = Thread.changeSet u v ∩ U := by
  simp only [bits, Thread.changeSet, Pi.sub_apply, sub_ne_zero]
  congr 2
  ext x
  simp [ne_comm]

theorem bits_zero (U : Finset ℤ) : bits U (0 : Config L) = ∅ := by
  simp [bits, QPBXT.img]

private theorem xor_ne (x y : Fin 2) :
    xor (decide (x ≠ 0)) (decide (y ≠ 0)) = decide (x + y ≠ 0) := by
  fin_cases x <;> fin_cases y <;> decide

theorem transport_add (U : Finset ℤ) (r : Label) (a b : Config L) :
    QPBXT.flipSet (QPBXT.flipSet r (bits U a)) (bits U b) = QPBXT.flipSet r (bits U (a+b)) := by
  funext z
  by_cases hz : z ∈ QPBXT.img (univ : Finset (Fin L))
  · obtain ⟨x, _, rfl⟩ := QPBXBitsGeo.mem_img'.mp hz
    by_cases hx : (x.val : ℤ) ∈ U
    · simp only [QPBXT.flipSet, mem_bits, hx, and_true, Pi.add_apply, Bool.xor_assoc, xor_ne]
    · simp [QPBXT.flipSet, mem_bits, hx]
  · have hh (c : Config L) : z ∉ bits U c := by
      intro h
      obtain ⟨x, _, rfl⟩ := QPBXBitsGeo.mem_img'.mp (mem_inter.mp h).1
      exact hz (QPBXBitsGeo.mem_img'.mpr ⟨x, mem_univ x, rfl⟩)
    simp [QPBXT.flipSet, hh]

def Fits (W : Finset ℤ) (p u : Config L) (r : Label) : Prop :=
  ∀ x : Fin L, (x.val : ℤ) ∈ W → r x.val = decide (u x ≠ p x)

theorem Fits.mono (h : Fits W p u r) (hV : V ⊆ W) : Fits V p u r :=
  fun x hx => h x (hV hx)

private theorem xor_diff (p x d : Fin 2) :
    xor (decide (x ≠ p)) (decide (d ≠ 0)) = decide (x + d ≠ p) := by
  fin_cases p <;> fin_cases x <;> fin_cases d <;> decide

theorem Fits.shift (h : Fits W p u r) (hu : W ⊆ U) (d : Config L) :
    Fits W p (u+d) (QPBXT.flipSet r (bits U d)) := by
  intro x hx
  simp only [QPBXT.flipSet, h x hx, mem_bits, hu hx, and_true, Pi.add_apply, xor_diff]

theorem Fits.transport (h : Fits W p u r) (hu : W ⊆ U) (v : Config L) :
    Fits W p v (QPBXT.flipSet r (bits U (v-u))) := by
  simpa only [add_sub_cancel] using h.shift hu (v-u)

theorem Fits.charge {S : Finset (Fin L)} {z : Config L} (h : Fits (QPBXT.img S) p u r)
    (hz : QPBXW.Agree S z u) : QPBXT.chargeOf r (QPBXT.img S) (QPBXT.tgt S z p) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro b hb
  obtain ⟨hb, hn⟩ := mem_filter.mp hb
  obtain ⟨x,hx,rfl⟩ := QPBXBitsGeo.mem_img'.mp hb
  have ht : (x.val : ℤ) ∈ QPBXT.tgt S z p ↔ u x ≠ p x := by
    rw [hz x hx, QPBXT.tgt, QPBXBitsGeo.mem_img']
    constructor
    · rintro ⟨y,hy,he⟩
      have : y = x := Fin.ext (by exact_mod_cast he)
      exact this ▸ (mem_filter.mp hy).2
    · exact fun hh => ⟨x,mem_filter.mpr ⟨hx,hh⟩,rfl⟩
  exact hn (by rw [h x hb]; simp only [ht])

def Realizes (U W : Finset ℤ) (p u v : Config L) (t : Tape) : Prop :=
  ∀ r, Fits W p u r → Clean t r (QPBXT.flipSet r (bits U (v-u)))

theorem Realizes.seq {s t : Tape} (hs : Realizes U W p u v s)
    (ht : Realizes U W p v w t) (hu : W ⊆ U) : Realizes U W p u w (s ++ t) := by
  intro r hr
  have hx := (hs r hr).append (ht _ (hr.transport hu v))
  rw [transport_add, show v - u + (w - v) = w - u by abel] at hx
  exact hx

end QAEncoder.Trace
