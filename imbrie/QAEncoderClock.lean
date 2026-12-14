import imbrie.QR3PPly
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPT2Cover
import imbrie.QPCodexConjClock
import imbrie.QPCodexCellRuleClock

/-! Rotation positions with the same physical clock are incomparable.
The two-step path to a shell principal and the early termination at cut
notes are included in the clock assignment. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX QPRun QPBXM QPBXT QPBXTC QPT2Cover
open QPCodex QPCodex.CellRule QR3P

namespace QAEncoder

variable {L : ℕ} {T : ℕ → Op L}

/-- Following a nonempty path from one exposed rotation to another strictly
decreases the physical clock. -/
theorem clock_descends (cut : Note L → Bool) {b : ℕ} :
    ∀ (e : CEx L) (tr : RotationTrace T b e) (p r : List ℕ) (s t : ℕ),
    r ≠ [] → clockAt cut e tr p = some s → clockAt cut e tr (p ++ r) = some t → t < s
  | .tex _, _, _, _, _, _, _, h, _
  | .leaf .., _, _, _, _, _, _, h, _
  | .res .., _, _, _, _, _, _, h, _ => by cases h
  | .pinch e, x, 0 :: p, r, s, t, hr, h, k
  | .offd e, x, 0 :: p, r, s, t, hr, h, k =>
    clock_descends cut e x p r s t hr h k
  | .pinch _, _, [], _, _, _, _, h, _
  | .offd _, _, [], _, _, _, _, h, _
  | .pinch _, _, (_+1) :: _, _, _, _, _, h, _
  | .offd _, _, (_+1) :: _, _, _, _, _, h, _ => by cases h
  | .conj _ e, ⟨u, _, x⟩, [], r, s, t, hr, h, k => by
    change some u = some s at h
    cases h
    rcases r with _ | ⟨a, r⟩
    · exact (hr rfl).elim
    cases a with
    | zero => exact clockAt_lt cut e x r t k
    | succ _ => cases k
  | .conj _ e, ⟨_, _, x⟩, 0 :: p, r, s, t, hr, h, k =>
    clock_descends cut e x p r s t hr h k
  | .conj .., _, (_+1) :: _, _, _, _, _, h, _ => by cases h
  | .note m e, x, p, r, s, t, hr, h, k => by
    by_cases hc : cut m
    · simp only [clockAt, hc, ↓reduceIte] at h; cases h
    simp only [clockAt, hc, Bool.false_eq_true, ↓reduceIte] at h k
    rcases p with _ | ⟨a, p⟩
    · cases h
    cases a with
    | zero => exact clock_descends cut e x p r s t hr h k
    | succ _ => cases h
  | .word .., _, [], _, _, _, _, h, _
  | .shell .., _, [], _, _, _, _, h, _ => by cases h
  | .word _ e _ _, ⟨x, _⟩, 0 :: p, r, s, t, hr, h, k =>
    clock_descends cut e x p r s t hr h k
  | .word _ _ m sh, ⟨_, xs⟩, (i+1) :: p, r, s, t, hr, h, k => by
    change (if hi : i < m then clockAt cut (sh ⟨i,hi⟩) (xs ⟨i,hi⟩) p else none) = some s at h
    change (if hi : i < m then clockAt cut (sh ⟨i,hi⟩) (xs ⟨i,hi⟩) (p ++ r) else none) = some t at k
    split at h
    · rename_i hi
      rw [dite_eq_left hi] at k
      exact clock_descends cut (sh _) (xs _) p r s t hr h k
    · cases h
  | .shell .., _, [0], _, _, _, _, h, _
  | .shell .., _, 0 :: (_+1) :: _, _, _, _, _, h, _ => by cases h
  | .shell _ _ _ e _ _ _, ⟨_, x, _⟩, 0 :: 0 :: p, r, s, t, hr, h, k =>
    clock_descends cut e x p r s t hr h k
  | .shell _ _ _ _ m _ cs, ⟨_, _, xs⟩, (i+1) :: p, r, s, t, hr, h, k => by
    change (if hi : i < m then clockAt cut (cs ⟨i,hi⟩) (xs ⟨i,hi⟩) p else none) = some s at h
    change (if hi : i < m then clockAt cut (cs ⟨i,hi⟩) (xs ⟨i,hi⟩) (p ++ r) else none) = some t at k
    split at h
    · rename_i hi
      rw [dite_eq_left hi] at k
      exact clock_descends cut (cs _) (xs _) p r s t hr h k
    · cases h

/-- Incomparability for the physical positions counted in a ply, for an
arbitrary cell rule. The statement compares paths in the encoder. -/
theorem ply_prefix_eq {F : RuleFam} {γ : ℝ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    {cut : Note L → Bool} {cl : Cells L} {s : ℕ} {x : Fin L} {a : LEx L} {p r : List ℕ}
    (hp : p ∈ ply_set (physicalClock F γ L ω j i t cut) cl s x a)
    (hr : r ∈ ply_set (physicalClock F γ L ω j i t cut) cl s x a) (hpr : p <+: r) :
    p = r := by
  obtain ⟨z, rfl⟩ := hpr
  by_cases he : z = []
  · simp only [he, List.append_nil]
  exact (lt_irrefl s (clock_descends cut _ (rotationTrace_texShellAtC F γ ω L j i t)
    p z s s he (mem_filter.mp hp).2.1 (mem_filter.mp hr).2.1)).elim

end QAEncoder
