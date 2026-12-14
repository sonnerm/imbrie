import imbrie.QATailTimes
import imbrie.QFClsTrS
import imbrie.QPBXTermsC

/-! # Actual path rotations inherit the run's block diagonality -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL QPBXTC

namespace QATail

open CLEx QFClsTrS
variable {L : ℕ} {j c : ℕ} {N : CLEx L} {fs : List (Frame L)} {d : ℕ → Op L}

def clock : CEx L → ℕ
  | .shell σ .. => σ.clock
  | _ => 0

theorem lower {a : CEx L} (h : Timed d j a) : clock a ≤ j := by
  cases a <;> first | exact Nat.zero_le _ | exact h.1

def Rot (d : ℕ → Op L) (c j : ℕ) : Frame L → Prop
  | .un (.conj T) _ _ _ => ∃ k, c ≤ k ∧ k < j ∧ T = d k
  | _ => True

theorem along (ht : Timed d j (lforgetC (plugAll fs N))) :
    clock (lforgetC N) ≤ j ∧ ∀ f ∈ fs, Rot d (clock (lforgetC N)) j f := by
  induction fs generalizing j with
  | nil => exact ⟨lower ht, fun _ hf => False.elim (List.not_mem_nil hf)⟩
  | cons f fs ih =>
    obtain ⟨n, hn, hi, hf⟩ : ∃ n ≤ j, Timed d n (lforgetC (plugAll fs N)) ∧
        ∀ c ≤ n, Rot d c j f := by
      rw [plugAll] at ht
      cases f with
      | un u s z w =>
        cases u with
        | conj T =>
          obtain ⟨k, hk, heq, ht'⟩ := ht
          exact ⟨k, hk.le, ht', fun _ hc => ⟨k, hc, hk, heq⟩⟩
        | shell => exact ⟨j, le_rfl, ht.2.1, fun _ _ => True.intro⟩
        | _ => exact ⟨j, le_rfl, ht, fun _ _ => True.intro⟩
      | wseed => exact ⟨j, le_rfl, ht.1, fun _ _ => True.intro⟩
      | wgen _ _ _ _ _ _ _ _ _ _ k =>
        refine ⟨j, le_rfl, ?_, fun _ _ => True.intro⟩
        simp only [Frame.plug, lforgetC, Timed] at ht
        simpa only [Function.update_self] using ht.2 k
      | sprin => exact ⟨j, le_rfl, ht.2.1, fun _ _ => True.intro⟩
      | sconn _ _ _ _ _ _ _ _ _ _ _ _ _ k =>
        refine ⟨j, le_rfl, ?_, fun _ _ => True.intro⟩
        simp only [Frame.plug, lforgetC, Timed] at ht
        simpa only [Function.update_self] using ht.2.2 k
    obtain ⟨hc, hs⟩ := ih hi
    refine ⟨le_trans hc hn, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | hm
    · exact hf _ hc
    have r := hs a hm
    cases a with
    | un u =>
      cases u with
      | conj T =>
        obtain ⟨k, hm, hk, he⟩ := r
        exact ⟨k, hm, lt_of_lt_of_le hk hn, he⟩
      | _ => trivial
    | _ => trivial

theorem unary {K : Finset (Fin L)} (ht : Timed d j (lforgetC (plugAll fs N)))
    (hc : clock (lforgetC N) = c) (hb : ∀ n, c ≤ n → n < j → QFClsPin.BlkD K (d n))
    {u : QPBXT.UKind L} {s : Finset (Fin L)} {z w : Config L} (hf : Frame.un u s z w ∈ fs) :
    UkOK K u := by
  have hr := (along ht).2 _ hf
  rw [hc] at hr
  cases u with
  | conj T =>
    obtain ⟨k, hck, hkj, rfl⟩ := hr
    exact hb k hck hkj
  | _ => trivial

end QATail
