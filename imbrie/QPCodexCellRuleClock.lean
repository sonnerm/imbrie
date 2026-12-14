import imbrie.QPCodexConjClock
import imbrie.QPBXLabInjLab
import imbrie.QPBXEncG
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC

/-! # Physical rotation clocks at positions of a labelled shadow
The schedule is read from the trace produced by the actual run. A shadow
shell contains a carrier word and a unary shell, so its principal has path
`[0, 0]`. Connector `k` has path `[k + 1]`. A cut note becomes an opaque leaf. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPBXM QPBXT QPBXTC CLEx QPBXEncG

namespace QPCodex.CellRule
variable {L : ℕ} {T : ℕ → Op L}

/-- A physical step exists exactly at exposed rotation positions. -/
abbrev Clocks := List ℕ → Option ℕ

private def unaryClock (top : Option ℕ) (child : Clocks) : Clocks
  | [] => top
  | 0 :: p => child p
  | (_ + 1) :: _ => none

private def wordClock {m : ℕ} (seed : Clocks) (sh : Fin m → Clocks) : Clocks
  | [] => none
  | 0 :: p => seed p
  | (k + 1) :: p => if h : k < m then sh ⟨k, h⟩ p else none

/-- Convert the trace to the encoder's position convention before consulting any matrix. -/
def clockAt (cut : Note L → Bool) {b : ℕ} : (e : CEx L) → RotationTrace T b e → Clocks
  | .tex _, _ | .res .., _ | .leaf .., _ => fun _ => none
  | .pinch e, x | .offd e, x => unaryClock none (clockAt cut e x)
  | .note m e, x => if cut m then fun _ => none else unaryClock none (clockAt cut e x)
  | .conj _ e, ⟨s, _, x⟩ => unaryClock (some s) (clockAt cut e x)
  | .word _ e _ sh, ⟨x, xs⟩ => wordClock (clockAt cut e x) (fun k => clockAt cut (sh k) (xs k))
  | .shell _ _ _ e _ _ cs, ⟨_, x, xs⟩ =>
      wordClock (unaryClock none (clockAt cut e x)) (fun k => clockAt cut (cs k) (xs k))

/-- The clock at each exposed rotation gives its physical matrix. -/
def Matches (T : ℕ → Op L) (clk : Clocks) : LEx L → Prop
  | .opq _ => clk [] = none
  | .un k _ _ _ a =>
      (match k with
        | .conj V => ∃ s, clk [] = some s ∧ V = T s
        | _ => clk [] = none) ∧ Matches T (fun p => clk (0 :: p)) a
  | .word _ _ _ _ a m _ _ _ sh =>
      clk [] = none ∧ Matches T (fun p => clk (0 :: p)) a ∧
        ∀ k : Fin m, Matches T (fun p => clk ((k.val + 1) :: p)) (sh k)

private theorem matches_word {m : ℕ} {seed : Clocks} {cs : Fin m → Clocks} {a : LEx L}
    {as : Fin m → LEx L} (c : ℝ) (S : Finset (Fin L)) (z z' : Config L)
    (Ss : Fin m → Finset (Fin L)) (zs zs' : Fin m → Config L)
    (h : Matches T seed a) (hs : ∀ k, Matches T (cs k) (as k)) :
    Matches T (wordClock seed cs) (.word c S z z' a m Ss zs zs' as) := by
  refine ⟨rfl, h, fun k => ?_⟩
  simpa [wordClock, k.isLt] using hs k

/-- For every labelling, including zero and cut terms, the schedule matches its shadow. -/
theorem matches_clockAt (pl : PlanC L) {b : ℕ} : ∀ (e : CEx L) (tr : RotationTrace T b e)
    (τ : CLEx L), τ ∈ labelingsC pl e → Matches T (clockAt pl.cut e tr) (toL τ)
  | .tex _, _, _, h | .leaf .., _, _, h | .res .., _, _, h => by
      simp only [labelingsC, List.mem_singleton] at h
      subst_vars
      rfl
  | .pinch e, x, _, h | .offd e, x, _, h => by
      obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems h
      exact ⟨rfl, matches_clockAt pl e x a ha⟩
  | .conj V e, ⟨s, hs, x⟩, _, h => by
      obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems h
      exact ⟨⟨s, rfl, hs.down.2⟩, matches_clockAt pl e x a ha⟩
  | .note m e, x, _, h => by
      by_cases hc : pl.cut m
      · simp only [labelingsC, hc, ↓reduceIte, List.mem_singleton] at h
        subst_vars
        simp [clockAt, hc, toL, Matches]
      · simp only [labelingsC, hc, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems h
        simp only [clockAt, hc, Bool.false_eq_true, ↓reduceIte, toL, Matches]
        exact ⟨rfl, matches_clockAt pl e x a ha⟩
  | .word _ e _ sh, ⟨x, xs⟩, _, h => by
      obtain ⟨_, a, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word h
      exact matches_word _ _ _ _ _ _ _ (matches_clockAt pl e x a ha)
        (fun k => matches_clockAt pl (sh k) (xs k) (as k) (has k))
  | .shell _ _ _ e _ _ cs, ⟨_, x, xs⟩, _, h => by
      obtain ⟨_, a, _, _, as, _, ha, _, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell h
      apply matches_word
      · exact ⟨rfl, matches_clockAt pl e x a ha⟩
      · exact fun k => matches_clockAt pl (cs k) (xs k) (as k) (has k)

/-- All step numbers in the schedule precede the upper clock of the trace. -/
theorem clockAt_lt (cut : Note L → Bool) {b : ℕ} : ∀ (e : CEx L) (tr : RotationTrace T b e)
    (p : List ℕ) (s : ℕ), clockAt cut e tr p = some s → s < b
  | .tex _, _, _, _, h | .leaf .., _, _, _, h | .res .., _, _, _, h => by cases h
  | .pinch e, x, 0 :: p, s, h | .offd e, x, 0 :: p, s, h => clockAt_lt cut e x p s h
  | .pinch _, _, [], _, h | .offd _, _, [], _, h
  | .pinch _, _, (_ + 1) :: _, _, h | .offd _, _, (_ + 1) :: _, _, h => by cases h
  | .conj _ _, ⟨_, hs, _⟩, [], _, h => by cases h; exact hs.down.1
  | .conj _ e, ⟨_, hs, x⟩, 0 :: p, s, h => lt_trans (clockAt_lt cut e x p s h) hs.down.1
  | .conj .., _, (_ + 1) :: _, _, h => by cases h
  | .note m e, x, p, s, h => by
      by_cases hc : cut m
      · simp [clockAt, hc] at h
      · simp only [clockAt, hc, Bool.false_eq_true, ↓reduceIte] at h
        cases p with
        | nil => cases h
        | cons i p => cases i with
          | zero => exact clockAt_lt cut e x p s h
          | succ i => cases h
  | .word .., _, [], _, h | .shell .., _, [], _, h => by cases h
  | .word _ e _ _, ⟨x, _⟩, 0 :: p, s, h => clockAt_lt cut e x p s h
  | .word _ _ m sh, ⟨_, xs⟩, (k + 1) :: p, s, h => by
      simp only [clockAt, wordClock] at h
      split at h
      · exact clockAt_lt cut (sh _) (xs _) p s h
      · cases h
  | .shell .., _, [0], _, h | .shell .., _, 0 :: (_ + 1) :: _, _, h => by cases h
  | .shell _ _ _ e _ _ _, ⟨hb, x, _⟩, 0 :: 0 :: p, s, h =>
      lt_of_lt_of_le (clockAt_lt cut e x p s h) hb.down
  | .shell _ _ _ _ _ _ cs, ⟨hb, _, xs⟩, (k + 1) :: p, s, h => by
      simp only [clockAt, wordClock] at h
      split at h
      · exact lt_of_lt_of_le (clockAt_lt cut (cs _) (xs _) p s h) hb.down
      · cases h

theorem Matches.at_rotation (clk : Clocks) : ∀ (τ : LEx L) (p : List ℕ) (V : Op L)
    (S : Finset (Fin L)) (z z' : Config L) (a : LEx L), Matches T clk τ →
    atP τ p = some (.un (.conj V) S z z' a) → ∃ s, clk p = some s ∧ V = T s
  | .opq _, [], _, _, _, _, _, _, h | .opq _, _ :: _, _, _, _, _, _, _, h => by cases h
  | .un _ _ _ _ _, [], _, _, _, _, _, hm, h => by cases h; exact hm.1
  | .un _ _ _ _ e, 0 :: p, V, S, z, z', a, hm, h =>
      Matches.at_rotation _ e p V S z z' a hm.2 h
  | .un .., (_ + 1) :: _, _, _, _, _, _, _, h => by cases h
  | .word .., [], _, _, _, _, _, _, h => by cases h
  | .word _ _ _ _ e _ _ _ _ _, 0 :: p, V, S, z, z', a, hm, h =>
      Matches.at_rotation _ e p V S z z' a hm.2.1 h
  | .word _ _ _ _ _ m _ _ _ sh, (k + 1) :: p, V, S, z, z', a, hm, h => by
      simp only [atP] at h
      split at h
      · exact Matches.at_rotation _ (sh _) p V S z z' a (hm.2.2 _) h
      · cases h

end QPCodex.CellRule
