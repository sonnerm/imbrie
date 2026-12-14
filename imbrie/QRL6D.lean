import imbrie.QRL6
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsC

/-! # QRL6D · L6d (`ChainClockR`) proved

`theorem l6d : QRL6.L6dStmt Crec P γ` (unconditional), from the generic `chainClockR` (any cut family).

Route. `Ok b e` on `CEx`: every shell node of `e` (opaque `tex`/`leaf`/`res` ignored, as `labelingsC` does) has
clock `< b`, at most 3 windows, and everything inside it (principal and connectors) is `Ok` at the node's own
clock. `inv_texCW`: along the run `texCW`, at the state `j` every `ord`/`pend`/`atom` is `Ok j` (a pass at `j` forms
shells tagged `sinfo P j`, whose principal `.offd (e.ord i)` and connectors `e.atom a` predate it; a step adds
`conj` and table leaves). `ok_rootC`: the root is `Ok (j+1)`. `lok_labelings`: labelings preserve it
(`LOk` on `CLEx`). `tagP_A`/`tagP_B`: the clock/window bounds and the `NodeIn` chronology of the positioned rows
(sibling blocks of connectors are position-separated). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS QPRun QPT2Cat QPBXT
open QPBXTC

namespace QRL6D

open QPBXTC QPBXTC.CEx QPBXTC.CLEx QRL6

variable {L : ℕ}

/-! ## 1. Position lemmas -/

theorem pD_nodeIn_head {u s s' : List ℕ} {a a' : ℕ} (h : NodeIn (u ++ a :: s) (u ++ a' :: s')) :
    a = a' := by
  obtain ⟨b, r, -, hr⟩ := h
  have h2 : u ++ a' :: s' = u ++ (a :: (s ++ b :: r)) := by simpa using hr
  have := List.append_cancel_left h2
  simp at this
  exact this.1.symm

theorem pD_nodeIn_le {u s : List ℕ} {a : ℕ} (h : NodeIn u (u ++ a :: s)) : a ≤ 1 := by
  obtain ⟨b, r, hb, hr⟩ := h
  have h2 : u ++ a :: s = u ++ (b :: r) := hr
  have := List.append_cancel_left h2
  simp at this
  omega

theorem pD_nodeIn_short {u s : List ℕ} {a : ℕ} (h : NodeIn (u ++ a :: s) u) : False := by
  obtain ⟨b, r, -, hr⟩ := h
  have := congrArg List.length hr
  simp at this

theorem pD_nodeIn_irrefl {u : List ℕ} (h : NodeIn u u) : False := by
  obtain ⟨b, r, -, hr⟩ := h
  have := congrArg List.length hr
  simp at this

/-- Separation of a block at `u` (head `≤ 1` or empty) from a sibling block entered with a head `c > 1`. -/
theorem pD_sep {u s t : List ℕ} {c : ℕ} (hc : 1 < c)
    (hs : s = [] ∨ ∃ a s0, a ≤ 1 ∧ s = a :: s0) :
    ¬ NodeIn (u ++ s) (u ++ c :: t) ∧ ¬ NodeIn (u ++ c :: t) (u ++ s) := by
  rcases hs with rfl | ⟨a, s0, ha, rfl⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have := pD_nodeIn_le (u := u) (by simpa using h)
      omega
    · exact pD_nodeIn_short (by simpa using h)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have := pD_nodeIn_head h
      omega
    · have := pD_nodeIn_head h
      omega

/-- Positions of the rows of a positioned term placed at `p`. -/
theorem tagP_pos (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ (τ : CLEx L) (p : List ℕ) (x : List ℕ × SInfo L × KRow), x ∈ tagP plusAt val τ p →
      ∃ s, x.1 = p ++ s ∧ (s = [] ∨ ∃ a s0, a ≤ 1 ∧ s = a :: s0) := by
  intro τ
  induction τ with
  | opq e => intro p x hx; simp [tagP] at hx
  | un k S z z' a ih =>
      intro p x hx
      cases k with
      | pinch =>
          simp only [tagP, ukOff, List.append_nil] at hx
          obtain ⟨s, hs, -⟩ := ih _ x hx
          exact ⟨0 :: s, by simp [hs], Or.inr ⟨0, s, by omega, rfl⟩⟩
      | offd =>
          simp only [tagP, ukOff, List.append_nil] at hx
          obtain ⟨s, hs, -⟩ := ih _ x hx
          exact ⟨0 :: s, by simp [hs], Or.inr ⟨0, s, by omega, rfl⟩⟩
      | conj T =>
          simp only [tagP, ukOff, List.append_nil] at hx
          obtain ⟨s, hs, hs'⟩ := ih _ x hx
          exact ⟨s, by simpa using hs, hs'⟩
      | note m =>
          simp only [tagP, ukOff, List.append_nil] at hx
          obtain ⟨s, hs, hs'⟩ := ih _ x hx
          exact ⟨s, by simpa using hs, hs'⟩
      | shell σ c κ n conns =>
          simp only [tagP, ukOff, List.mem_append, List.mem_map] at hx
          rcases hx with hx | ⟨h, -, rfl⟩
          · obtain ⟨s, hs, -⟩ := ih _ x hx
            exact ⟨0 :: s, by simp [hs], Or.inr ⟨0, s, by omega, rfl⟩⟩
          · exact ⟨[], by simp, Or.inl rfl⟩
  | word c S0 z0 z0' a0 m S z z' as ih0 ihs =>
      intro p x hx
      simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
      rcases hx with hx | ⟨l, ⟨k, rfl⟩, hx⟩
      · obtain ⟨s, hs, -⟩ := ih0 _ x hx
        exact ⟨0 :: s, by simp [hs], Or.inr ⟨0, s, by omega, rfl⟩⟩
      · obtain ⟨s, hs, hs'⟩ := ihs k _ x hx
        refine ⟨1 :: (List.replicate k.val 2 ++ s), by simp [hs], Or.inr ⟨1, _, le_rfl, rfl⟩⟩
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ihs =>
      intro p x hx
      simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_map] at hx
      rcases hx with (hx | ⟨h, -, rfl⟩) | ⟨l, ⟨k, rfl⟩, hx⟩
      · obtain ⟨s, hs, -⟩ := ih0 _ x hx
        exact ⟨0 :: s, by simp [hs], Or.inr ⟨0, s, by omega, rfl⟩⟩
      · exact ⟨[], by simp, Or.inl rfl⟩
      · obtain ⟨s, hs, hs'⟩ := ihs k _ x hx
        refine ⟨1 :: (List.replicate k.val 1 ++ [0] ++ s), by simp [hs], Or.inr ⟨1, _, le_rfl, rfl⟩⟩

/-! ## 2. The invariant on expressions -/

/-- Every shell of `e` has clock `< b`, at most three windows, and its inside is `Ok` at its own clock. -/
def Ok : ℕ → CEx L → Prop
  | _, .tex _ => True
  | _, .leaf _ _ => True
  | b, .pinch e => Ok b e
  | b, .offd e => Ok b e
  | _, .res _ _ _ _ _ => True
  | b, .conj _ e => Ok b e
  | b, .word _ s m sh => Ok b s ∧ ∀ k : Fin m, Ok b (sh k)
  | b, .shell σ _ _ p n _ cs =>
      σ.clock < b ∧ σ.wins.length ≤ 3 ∧ Ok σ.clock p ∧ ∀ k : Fin n, Ok σ.clock (cs k)
  | b, .note _ e => Ok b e

theorem Ok.mono (e : CEx L) : ∀ {b b' : ℕ}, b ≤ b' → Ok b e → Ok b' e := by
  induction e with
  | tex _ => intros; trivial
  | leaf _ _ => intros; trivial
  | pinch e ih => intro b b' h; simpa only [Ok] using ih h
  | offd e ih => intro b b' h; simpa only [Ok] using ih h
  | res _ _ _ _ _ => intros; trivial
  | conj _ e ih => intro b b' h; simpa only [Ok] using ih h
  | word c s m sh ihs ihsh =>
      intro b b' h hk
      simp only [Ok] at hk ⊢
      exact ⟨ihs h hk.1, fun k => ihsh k h (hk.2 k)⟩
  | shell σ c κ p n nums cs ihp ihcs =>
      intro b b' h hk
      simp only [Ok] at hk ⊢
      exact ⟨by omega, hk.2.1, hk.2.2.1, hk.2.2.2⟩
  | note _ e ih => intro b b' h; simpa only [Ok] using ih h

/-- The same on labeled terms (`un (shell …)` never occurs in labelings). -/
def LOk : ℕ → CLEx L → Prop
  | _, .opq _ => True
  | b, .un .pinch _ _ _ a => LOk b a
  | b, .un .offd _ _ _ a => LOk b a
  | b, .un (.conj _) _ _ _ a => LOk b a
  | b, .un (.note _) _ _ _ a => LOk b a
  | _, .un (.shell _ _ _ _ _) _ _ _ _ => False
  | b, .word _ _ _ _ a0 m _ _ _ as => LOk b a0 ∧ ∀ k : Fin m, LOk b (as k)
  | b, .shell σ _ _ _ _ _ a0 n _ _ _ _ as =>
      σ.clock < b ∧ σ.wins.length ≤ 3 ∧ LOk σ.clock a0 ∧ ∀ k : Fin n, LOk σ.clock (as k)

/-! ## 3. Clock/window bounds and chronology of positioned rows -/

section Tag
variable (plusAt : ℕ → Config L) (val : KRow → ℝ)

theorem tagP_A : ∀ (τ : CLEx L) (b : ℕ), LOk b τ → ∀ (p : List ℕ) (x : List ℕ × SInfo L × KRow),
    x ∈ tagP plusAt val τ p → x.2.1.clock < b ∧ x.2.1.wins.length ≤ 3 := by
  intro τ
  induction τ with
  | opq e => intro b _ p x hx; simp [tagP] at hx
  | un k S z z' a ih =>
      intro b hb p x hx
      cases k with
      | pinch =>
          simp only [tagP, ukOff, List.mem_append, List.not_mem_nil, or_false] at hx
          exact ih b hb _ x hx
      | offd =>
          simp only [tagP, ukOff, List.mem_append, List.not_mem_nil, or_false] at hx
          exact ih b hb _ x hx
      | conj T =>
          simp only [tagP, ukOff, List.mem_append, List.not_mem_nil, or_false] at hx
          exact ih b hb _ x hx
      | note m =>
          simp only [tagP, ukOff, List.mem_append, List.not_mem_nil, or_false] at hx
          exact ih b hb _ x hx
      | shell σ c κ n conns => exact absurd hb (by simp [LOk])
  | word c S0 z0 z0' a0 m S z z' as ih0 ihs =>
      intro b hb p x hx
      simp only [LOk] at hb
      simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx
      rcases hx with hx | ⟨l, ⟨k, rfl⟩, hx⟩
      · exact ih0 b hb.1 _ x hx
      · exact ihs k b (hb.2 k) _ x hx
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ihs =>
      intro b hb p x hx
      simp only [LOk] at hb
      simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_map] at hx
      rcases hx with (hx | ⟨h, -, rfl⟩) | ⟨l, ⟨k, rfl⟩, hx⟩
      · have := ih0 _ hb.2.2.1 _ x hx
        exact ⟨by omega, this.2⟩
      · exact ⟨hb.1, hb.2.1⟩
      · have := ihs k _ (hb.2.2.2 k) _ x hx
        exact ⟨by omega, this.2⟩

theorem tagP_B : ∀ (τ : CLEx L) (b : ℕ), LOk b τ → ∀ (p : List ℕ) (x y : List ℕ × SInfo L × KRow),
    x ∈ tagP plusAt val τ p → y ∈ tagP plusAt val τ p → NodeIn x.1 y.1 →
      y.2.1.clock < x.2.1.clock := by
  intro τ
  induction τ with
  | opq e => intro b _ p x y hx; simp [tagP] at hx
  | un k S z z' a ih =>
      intro b hb p x y hx hy hn
      cases k with
      | pinch =>
          simp only [tagP, ukOff, List.mem_append, List.not_mem_nil, or_false] at hx hy
          exact ih b hb _ x y hx hy hn
      | offd =>
          simp only [tagP, ukOff, List.mem_append, List.not_mem_nil, or_false] at hx hy
          exact ih b hb _ x y hx hy hn
      | conj T =>
          simp only [tagP, ukOff, List.mem_append, List.not_mem_nil, or_false] at hx hy
          exact ih b hb _ x y hx hy hn
      | note m =>
          simp only [tagP, ukOff, List.mem_append, List.not_mem_nil, or_false] at hx hy
          exact ih b hb _ x y hx hy hn
      | shell σ c κ n conns => exact absurd hb (by simp [LOk])
  | word c S0 z0 z0' a0 m S z z' as ih0 ihs =>
      intro b hb p x y hx hy hn
      simp only [LOk] at hb
      have hxp := tagP_pos plusAt val (.word c S0 z0 z0' a0 m S z z' as) p x hx
      have hyp := tagP_pos plusAt val (.word c S0 z0 z0' a0 m S z z' as) p y hy
      simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn] at hx hy
      rcases hx with hx | ⟨l, ⟨k, rfl⟩, hx⟩ <;> rcases hy with hy | ⟨l', ⟨k', rfl⟩, hy⟩
      · exact ih0 b hb.1 _ x y hx hy hn
      · obtain ⟨s, hs, -⟩ := tagP_pos plusAt val _ _ x hx
        obtain ⟨s', hs', -⟩ := tagP_pos plusAt val _ _ y hy
        rw [hs, hs'] at hn
        have := pD_nodeIn_head (u := p) (s := s) (s' := (List.replicate k' 2 ++ s')) (a := 0)
          (a' := 1) (by simpa using hn)
        omega
      · obtain ⟨s, hs, -⟩ := tagP_pos plusAt val _ _ x hx
        obtain ⟨s', hs', -⟩ := tagP_pos plusAt val _ _ y hy
        rw [hs, hs'] at hn
        have := pD_nodeIn_head (u := p) (s := (List.replicate k 2 ++ s)) (s' := s') (a := 1)
          (a' := 0) (by simpa using hn)
        omega
      · obtain ⟨s, hs, hsh⟩ := tagP_pos plusAt val _ _ x hx
        obtain ⟨s', hs', hsh'⟩ := tagP_pos plusAt val _ _ y hy
        rw [hs, hs'] at hn
        by_cases hkk : k = k'
        · subst hkk
          have hn' : NodeIn x.1 y.1 := by rw [hs, hs']; exact hn
          exact ihs k b (hb.2 k) _ x y hx hy hn'
        · exfalso
          rcases lt_or_gt_of_ne (fun h => hkk (Fin.ext h) : k.val ≠ k'.val) with hlt | hgt
          · obtain ⟨d, hd⟩ : ∃ d, k'.val = k.val + (d + 1) := ⟨k'.val - k.val - 1, by omega⟩
            have e1 : (p ++ 1 :: List.replicate k'.val 2) ++ s' =
                (p ++ 1 :: List.replicate k.val 2) ++ 2 :: (List.replicate d 2 ++ s') := by
              rw [hd, List.replicate_add, List.replicate_succ]; simp
            rw [e1] at hn
            exact (pD_sep (u := p ++ 1 :: List.replicate k.val 2) (by omega) hsh).1 hn
          · obtain ⟨d, hd⟩ : ∃ d, k.val = k'.val + (d + 1) := ⟨k.val - k'.val - 1, by omega⟩
            have e1 : (p ++ 1 :: List.replicate k.val 2) ++ s =
                (p ++ 1 :: List.replicate k'.val 2) ++ 2 :: (List.replicate d 2 ++ s) := by
              rw [hd, List.replicate_add, List.replicate_succ]; simp
            rw [e1] at hn
            exact (pD_sep (u := p ++ 1 :: List.replicate k'.val 2) (by omega) hsh').2 hn
  | shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ih0 ihs =>
      intro b hb p x y hx hy hn
      simp only [LOk] at hb
      have hA0 := tagP_A plusAt val a0 σ.clock hb.2.2.1 (p ++ [0])
      have hAs := fun k => tagP_A plusAt val (as k) σ.clock (hb.2.2.2 k)
      simp only [tagP, List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_map] at hx hy
      rcases hx with (hx | ⟨h, -, rfl⟩) | ⟨l, ⟨k, rfl⟩, hx⟩ <;>
        rcases hy with (hy | ⟨h', -, rfl⟩) | ⟨l', ⟨k', rfl⟩, hy⟩
      · exact ih0 _ hb.2.2.1 _ x y hx hy hn
      · obtain ⟨s, hs, -⟩ := tagP_pos plusAt val _ _ x hx
        rw [hs] at hn
        exact (pD_nodeIn_short (u := p) (s := s) (a := 0) (by simpa using hn)).elim
      · obtain ⟨s, hs, -⟩ := tagP_pos plusAt val _ _ x hx
        obtain ⟨s', hs', -⟩ := tagP_pos plusAt val _ _ y hy
        rw [hs, hs'] at hn
        have := pD_nodeIn_head (u := p) (s := s) (s' := (List.replicate k' 1 ++ [0] ++ s'))
          (a := 0) (a' := 1) (by simpa using hn)
        omega
      · exact (hA0 y hy).1
      · exact (pD_nodeIn_irrefl hn).elim
      · exact (hAs k' _ y hy).1
      · obtain ⟨s, hs, -⟩ := tagP_pos plusAt val _ _ x hx
        obtain ⟨s', hs', -⟩ := tagP_pos plusAt val _ _ y hy
        rw [hs, hs'] at hn
        have := pD_nodeIn_head (u := p) (s := (List.replicate k 1 ++ [0] ++ s)) (s' := s')
          (a := 1) (a' := 0) (by simpa using hn)
        omega
      · obtain ⟨s, hs, -⟩ := tagP_pos plusAt val _ _ x hx
        rw [hs] at hn
        exact (pD_nodeIn_short (u := p) (s := List.replicate k 1 ++ [0] ++ s) (a := 1)
          (by simpa using hn)).elim
      · obtain ⟨s, hs, hsh⟩ := tagP_pos plusAt val _ _ x hx
        obtain ⟨s', hs', hsh'⟩ := tagP_pos plusAt val _ _ y hy
        by_cases hkk : k = k'
        · subst hkk
          exact ihs k σ.clock (hb.2.2.2 k) _ x y hx hy hn
        · exfalso
          rw [hs, hs'] at hn
          rcases lt_or_gt_of_ne (fun h => hkk (Fin.ext h) : k.val ≠ k'.val) with hlt | hgt
          · obtain ⟨d, hd⟩ : ∃ d, k'.val = k.val + (d + 1) := ⟨k'.val - k.val - 1, by omega⟩
            have e1 : (p ++ 1 :: (List.replicate k.val 1 ++ [0])) ++ s =
                (p ++ 1 :: List.replicate k.val 1) ++ 0 :: s := by simp
            have e2 : (p ++ 1 :: (List.replicate k'.val 1 ++ [0])) ++ s' =
                (p ++ 1 :: List.replicate k.val 1) ++ 1 :: (List.replicate d 1 ++ [0] ++ s') := by
              rw [hd, List.replicate_add, List.replicate_succ]; simp
            rw [e1, e2] at hn
            have := pD_nodeIn_head hn
            omega
          · obtain ⟨d, hd⟩ : ∃ d, k.val = k'.val + (d + 1) := ⟨k.val - k'.val - 1, by omega⟩
            have e1 : (p ++ 1 :: (List.replicate k'.val 1 ++ [0])) ++ s' =
                (p ++ 1 :: List.replicate k'.val 1) ++ 0 :: s' := by simp
            have e2 : (p ++ 1 :: (List.replicate k.val 1 ++ [0])) ++ s =
                (p ++ 1 :: List.replicate k'.val 1) ++ 1 :: (List.replicate d 1 ++ [0] ++ s) := by
              rw [hd, List.replicate_add, List.replicate_succ]; simp
            rw [e1, e2] at hn
            have := pD_nodeIn_head hn
            omega

end Tag

/-! ## 4. Labelings preserve `Ok` -/

theorem lok_labelings (pl : PlanC L) :
    ∀ (e : CEx L) (b : ℕ), Ok b e → ∀ τ ∈ labelingsC pl e, LOk b τ := by
  intro e
  induction e with
  | tex e => intro b _ τ hτ; simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; trivial
  | leaf k X => intro b _ τ hτ; simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; trivial
  | res lg e n sh D =>
      intro b _ τ hτ; simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; trivial
  | pinch e ih =>
      intro b hb τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, a, ha, rfl⟩ := hτ
      exact ih b hb a ha
  | offd e ih =>
      intro b hb τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, a, ha, rfl⟩ := hτ
      exact ih b hb a ha
  | conj T e ih =>
      intro b hb τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, a, ha, rfl⟩ := hτ
      exact ih b hb a ha
  | note m e ih =>
      intro b hb τ hτ
      by_cases hc : pl.cut m = true
      · simp only [labelingsC, hc, ↓reduceIte, List.mem_singleton] at hτ; subst hτ; trivial
      · simp only [labelingsC, hc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_map] at hτ
        obtain ⟨w, -, a, ha, rfl⟩ := hτ
        exact ih b hb a ha
  | word c s m sh ihs ihsh =>
      intro b hb τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := hτ
      simp only [Ok] at hb
      refine ⟨ihs b hb.1 a0 ha0, fun k => ?_⟩
      have := mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at this
      obtain ⟨w, -, a, ha, hfk⟩ := this
      have h2 : (f k).2 = a := by rw [← hfk]
      show LOk b (f k).2
      rw [h2]
      exact ihsh k b (hb.2 k) a ha
  | shell σ c κ0 p n nums cs ihp ihcs =>
      intro b hb τ hτ
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := hτ
      simp only [Ok] at hb
      refine ⟨hb.1, hb.2.1, ihp σ.clock hb.2.2.1 a0 ha0, fun k => ?_⟩
      have := mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at this
      obtain ⟨w, -, a, ha, hfk⟩ := this
      have h2 : (f k).2 = a := by rw [← hfk]
      show LOk σ.clock (f k).2
      rw [h2]
      exact ihcs k σ.clock (hb.2.2.2 k) a ha

/-! ## 5. The run preserves `Ok` -/

theorem pD_depths_len {ι : Type} (t : ShellIx ι) : (depths t).length ≤ 3 := by
  cases t <;> simp [depths]

/-- The invariant at the state index `j`. -/
structure Inv (j : ℕ) {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, Ok j (e.ord i)
  pend : ∀ q, Ok j (e.pend q)
  atom : ∀ a, Ok j (e.atom a)

section Pass
variable (P : Params) {j : ℕ} {Y : GState L} {e : CExP Y}

theorem ok_cshExC (h : Inv j e) (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    Ok (j + 1) (cshExC P j e c i t) := by
  refine ⟨Nat.lt_succ_self j, ?_, h.ord i, fun k => h.atom _⟩
  show (List.map _ (depths t)).length ≤ 3
  rw [List.length_map]
  exact pD_depths_len t

theorem ok_cshEx (h : Inv j e) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    Ok (j + 1) (cshEx P j e i t) := ok_cshExC P h _ i t

theorem ok_cresEx (i : Y.st.ord.idx) (b : ℕ) : Ok b (cresEx P j e i) := by
  unfold cresEx; trivial

theorem ok_cseedEx (h : Inv j e) (s : Weak.Seed P Y.st) : Ok (j + 1) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hi : Ok (j + 1) (e.ord i) := Ok.mono _ (Nat.le_succ j) (h.ord i)
  cases κ
  · exact hi
  · exact hi
  · exact hi
  · exact ok_cresEx P i _
  · exact hi

theorem ok_cwordEx (h : Inv j e) (w : Weak.Word P Y.st) : Ok (j + 1) (cwordEx P j e w) :=
  ⟨ok_cseedEx P h _, fun _ => ok_cshEx P h _ _⟩

theorem inv_pass (h : Inv j e) : Inv (j + 1) (e.pass P j) where
  ord := fun x => by
    show Ok (j + 1) (cexPassOrd P j e x)
    rcases x with i | w
    · exact Ok.mono _ (Nat.le_succ j) (h.ord i.1)
    · exact ok_cwordEx P h _
  pend := fun x => by
    show Ok (j + 1) (cexPassPend P j e x)
    rcases x with ((q | i | w | w) | z)
    · exact Ok.mono _ (Nat.le_succ j) (h.pend q)
    · exact ok_cresEx P i.1 _
    · exact ok_cwordEx P h _
    · exact ⟨Ok.mono _ (Nat.le_succ j) (h.pend _), fun _ => ok_cshEx P h _ _⟩
    · exact ⟨ok_cresEx P _ _, fun _ => ok_cshEx P h _ _⟩
  atom := fun x => by
    show Ok (j + 1) (cexPassAtom P e x)
    rcases x with a | i
    · exact Ok.mono _ (Nat.le_succ j) (h.atom a)
    · exact Ok.mono _ (Nat.le_succ j) (h.ord i.1)

end Pass

theorem inv_step {b : ℕ} {Z : GState L} {e : CExP Z} (g : GData Z) (h : Inv b e) :
    Inv b (e.step g) where
  ord := fun x => by
    show Ok b (cexStepOrd e g x)
    rcases x with i | q
    · exact h.ord i
    · exact h.pend q.1
  pend := fun q => h.pend q.1
  atom := fun x => by
    show Ok b (cexStepAtom e g x)
    rcases x with a | τ
    · exact h.atom a.1
    · trivial

theorem inv_start (Y : GState L) (b : ℕ) : Inv b (CExP.start Y) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

theorem inv_texCW (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg) : ∀ j : ℕ, Inv j (texCW P par D gate Y0 R0 j)
  | 0 => inv_start Y0 0
  | j + 1 => inv_step _ (inv_pass P (inv_texCW P par D gate Y0 R0 j))

theorem ok_rootC (P : Params) {j : ℕ} {Y : GState L} {e : CExP Y} (eT : TExP Y) (h : Inv j e) (c : ℝ)
    (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : Ok (j + 1) (rootC P j e eT c i t) := by
  refine ⟨Nat.lt_succ_self j, ?_, h.ord i, fun _ => trivial⟩
  show (List.map _ (depths t)).length ≤ 3
  rw [List.length_map]
  exact pD_depths_len t

/-! ## 6. L6d -/

/-- **`ChainClockR` for every cut family.** -/
theorem chainClockR (F : RuleFam) (γ : ℝ) (cut : QPBXTCStop.CutFam F γ) : ChainClockR F γ cut := by
  intro L ω j i t _ τ hτ _
  have hinv : Inv j (texCAt F γ ω L j) := inv_texCW _ _ _ _ _ _ j
  have hok : Ok (j + 1) (texShellAtC F γ ω L j i t) := ok_rootC _ _ hinv 1 i t
  have hl := lok_labelings (stdPlanC (cut L ω j i t)) _ _ hok τ hτ
  exact ⟨fun e he => (tagP_A _ _ τ _ hl [] e he).2,
    fun e₁ h₁ e₂ h₂ hn => tagP_B _ _ τ _ hl [] e₁ e₂ h₁ h₂ hn⟩

/-- **L6d (frozen statement)**. -/
theorem l6d {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (γ : ℝ) :
    QRL6.L6dStmt Crec P γ :=
  fun _ => chainClockR _ γ _

end QRL6D
