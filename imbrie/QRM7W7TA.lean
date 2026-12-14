import imbrie.QRL6V2C2
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QRL6

/-! # QRM7W7TA · W7OwnStop piece 1: equal-clock occurrences are never nested

Clock bound `Ok b e → ShO e p q σ → σ.clock < b`, then an occurrence inside the node of another has a strictly
smaller clock (recursion on the outer occurrence, inverting the inner one; different branches clash on prefixes).
At the root expression (`Ok j`) two occurrences with the same tag are never nested. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPRun QPT2Cover QPBXT QPBXTC

namespace QRM7
open QRL6

variable {L : ℕ}


theorem w7t_clock {e : CEx L} {b : ℕ} {p q : List ℕ} {σ : SInfo L} (h : ShO e p q σ) :
    QRL6D.Ok b e → σ.clock < b :=
  @ShO.rec L (fun e _ _ σ _ => ∀ b, QRL6D.Ok b e → σ.clock < b)
    (fun l _ _ σ _ => ∀ b, (∀ s ∈ l, QRL6D.Ok b s) → σ.clock < b)
    (fun l _ _ σ _ => ∀ b, (∀ s ∈ l, QRL6D.Ok b s) → σ.clock < b)
    (fun _ ih b hk => ih b (by simpa [QRL6D.Ok] using hk))
    (fun _ ih b hk => ih b (by simpa [QRL6D.Ok] using hk))
    (fun _ ih b hk => ih b (by simpa [QRL6D.Ok] using hk))
    (fun _ ih b hk => ih b (by simpa [QRL6D.Ok] using hk))
    (fun _ ih b hk => ih b (by simpa [QRL6D.Ok] using hk.1))
    (fun _ ih b hk => ih b (by intro s hs; obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs; exact hk.2 k))
    (fun b hk => by
      have := hk _ (List.mem_cons_self ..)
      simp only [QRL6D.Ok] at this
      exact this.1)
    (fun _ ih b hk => by
      have := hk _ (List.mem_cons_self ..)
      simp only [QRL6D.Ok] at this
      exact lt_trans (ih _ this.2.2.1) this.1)
    (fun _ ih b hk => by
      have := hk _ (List.mem_cons_self ..)
      simp only [QRL6D.Ok] at this
      refine lt_trans (ih _ ?_) this.1
      intro s hs; obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs; exact this.2.2.2 k)
    (fun _ ih b hk => ih b (fun s hs => hk s (List.mem_cons_of_mem _ hs)))
    (fun _ ih b hk => ih b (hk _ (List.mem_cons_self ..)))
    (fun _ ih b hk => ih b (fun s hs => hk s (List.mem_cons_of_mem _ hs)))
    _ _ _ _ h b

theorem w7t_clockC {l : List (CEx L)} {b : ℕ} {p q : List ℕ} {σ : SInfo L} (h : ShOC l p q σ) :
    (∀ s ∈ l, QRL6D.Ok b s) → σ.clock < b :=
  @ShOC.rec L (fun e _ _ σ _ => ∀ b, QRL6D.Ok b e → σ.clock < b)
    (fun l _ _ σ _ => ∀ b, (∀ s ∈ l, QRL6D.Ok b s) → σ.clock < b)
    (fun l _ _ σ _ => ∀ b, (∀ s ∈ l, QRL6D.Ok b s) → σ.clock < b)
    (fun _ ih b hk => ih b (by simpa [QRL6D.Ok] using hk))
    (fun _ ih b hk => ih b (by simpa [QRL6D.Ok] using hk))
    (fun _ ih b hk => ih b (by simpa [QRL6D.Ok] using hk))
    (fun _ ih b hk => ih b (by simpa [QRL6D.Ok] using hk))
    (fun _ ih b hk => ih b (by simpa [QRL6D.Ok] using hk.1))
    (fun _ ih b hk => ih b (by intro s hs; obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs; exact hk.2 k))
    (fun b hk => by
      have := hk _ (List.mem_cons_self ..)
      simp only [QRL6D.Ok] at this
      exact this.1)
    (fun _ ih b hk => by
      have := hk _ (List.mem_cons_self ..)
      simp only [QRL6D.Ok] at this
      exact lt_trans (ih _ this.2.2.1) this.1)
    (fun _ ih b hk => by
      have := hk _ (List.mem_cons_self ..)
      simp only [QRL6D.Ok] at this
      refine lt_trans (ih _ ?_) this.1
      intro s hs; obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs; exact this.2.2.2 k)
    (fun _ ih b hk => ih b (fun s hs => hk s (List.mem_cons_of_mem _ hs)))
    (fun _ ih b hk => ih b (hk _ (List.mem_cons_self ..)))
    (fun _ ih b hk => ih b (fun s hs => hk s (List.mem_cons_of_mem _ hs)))
    _ _ _ _ h b


theorem w7t_prefC {l : List (CEx L)} {p q : List ℕ} {σ : SInfo L} (h : ShOC l p q σ) : p <+: q :=
  @ShOC.rec L (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q)
    (fun _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (List.prefix_refl _) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ h

theorem w7t_two {p q' : List ℕ} {a : ℕ} (h : p ++ [a] <+: q') (hn : NodeIn p q') (ha : 1 < a) : False := by
  obtain ⟨b, r, hb, rfl⟩ := hn
  simp [List.prefix_append_right_inj] at h
  omega

theorem w7t_clash {p q q' : List ℕ} {a a' : ℕ} (h : p ++ [a] <+: q) (h' : p ++ [a'] <+: q')
    (hn : NodeIn q q') (hne : a ≠ a') : False := by
  obtain ⟨b, r, -, rfl⟩ := hn
  have h1 : p ++ [a] <+: q ++ b :: r := h.trans (List.prefix_append _ _)
  have h2 := List.prefix_of_prefix_length_le h1 h' (by simp)
  simp [List.prefix_append_right_inj] at h2
  exact hne h2

theorem w7t_here {p q : List ℕ} {a : ℕ} (h : p ++ [a] <+: q) (hn : NodeIn q p) : False := by
  obtain ⟨b, r, -, hr⟩ := hn
  have := h.length_le
  have h2 := congrArg List.length hr
  simp at this h2
  omega

/-- Piece 1 (generic): an occurrence strictly inside the node of another occurrence of an `Ok` expression has
a strictly smaller clock. -/
theorem w7t_nest_clock {e : CEx L} {b : ℕ} (hok : QRL6D.Ok b e) {p q q' : List ℕ} {σ σ' : SInfo L}
    (h : ShO e p q σ) (h' : ShO e p q' σ') (hn : NodeIn q q') : σ'.clock < σ.clock := by
  refine (@ShO.rec L
    (fun e p q σ _ => ∀ {b : ℕ} {q' : List ℕ} {σ' : SInfo L}, QRL6D.Ok b e → ShO e p q' σ' →
      NodeIn q q' → σ'.clock < σ.clock)
    (fun l p q σ _ => ∀ {b : ℕ} {q' : List ℕ} {σ' : SInfo L}, (∀ s ∈ l, QRL6D.Ok b s) → ShOG l p q' σ' →
      NodeIn q q' → σ'.clock < σ.clock)
    (fun l p q σ _ => ∀ {b : ℕ} {q' : List ℕ} {σ' : SInfo L}, (∀ s ∈ l, QRL6D.Ok b s) → ShOC l p q' σ' →
      NodeIn q q' → σ'.clock < σ.clock)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ h) hok h' hn
  · intro m e p q σ hh ih b q' σ' hk h' hn
    cases h' with
    | note h2 => exact ih (by simpa [QRL6D.Ok] using hk) h2 hn
  · intro T e p q σ hh ih b q' σ' hk h' hn
    cases h' with
    | conj h2 => exact ih (by simpa [QRL6D.Ok] using hk) h2 hn
  · intro e p q σ hh ih b q' σ' hk h' hn
    cases h' with
    | pinch h2 => exact ih (by simpa [QRL6D.Ok] using hk) h2 hn
  · intro e p q σ hh ih b q' σ' hk h' hn
    cases h' with
    | offd h2 => exact ih (by simpa [QRL6D.Ok] using hk) h2 hn
  · intro c s n sh p q σ hh ih b q' σ' hk h' hn
    cases h' with
    | seed h2 => exact ih (by simpa [QRL6D.Ok] using hk.1) h2 hn
    | gens h2 =>
      exact (w7t_clash (a := 0) (a' := 1) (QRL6V2CLink.shO_prefix hh) (QRL6V2C.shOG_prefix h2) hn
        (by omega)).elim
  · intro c s n sh p q σ hh ih b q' σ' hk h' hn
    cases h' with
    | seed h2 =>
      exact (w7t_clash (a := 1) (a' := 0) (QRL6V2C.shOG_prefix hh) (QRL6V2CLink.shO_prefix h2) hn
        (by omega)).elim
    | gens h2 =>
      exact ih (fun s hs => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs
        simpa [QRL6D.Ok] using hk.2 k) h2 hn
  · intro σs c κ0 prin n nums cs rest p b q' σ' hk h' hn
    have hk1 := hk _ (List.mem_cons_self ..)
    simp only [QRL6D.Ok] at hk1
    cases h' with
    | here =>
      obtain ⟨b, r, -, hr⟩ := hn
      have := congrArg List.length hr
      simp at this
    | prin h2 => exact w7t_clock h2 hk1.2.2.1
    | conns h2 =>
      exact w7t_clockC h2 (fun s hs => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs
        exact hk1.2.2.2 k)
    | rest h2 => exact (w7t_two (a := 2) (QRL6V2C.shOG_prefix h2) hn (by omega)).elim
  · intro σs c κ0 prin n nums cs rest p q σ0 hh ih b q' σ' hk h' hn
    have hk1 := hk _ (List.mem_cons_self ..)
    simp only [QRL6D.Ok] at hk1
    cases h' with
    | here => exact (w7t_here (a := 0) (QRL6V2CLink.shO_prefix hh) hn).elim
    | prin h2 => exact ih hk1.2.2.1 h2 hn
    | conns h2 =>
      exact (w7t_clash (a := 0) (a' := 1) (QRL6V2CLink.shO_prefix hh) (w7t_prefC h2) hn (by omega)).elim
    | rest h2 =>
      exact (w7t_clash (a := 0) (a' := 2) (QRL6V2CLink.shO_prefix hh) (QRL6V2C.shOG_prefix h2) hn
        (by omega)).elim
  · intro σs c κ0 prin n nums cs rest p q σ0 hh ih b q' σ' hk h' hn
    have hk1 := hk _ (List.mem_cons_self ..)
    simp only [QRL6D.Ok] at hk1
    cases h' with
    | here => exact (w7t_here (a := 1) (w7t_prefC hh) hn).elim
    | prin h2 =>
      exact (w7t_clash (a := 1) (a' := 0) (w7t_prefC hh) (QRL6V2CLink.shO_prefix h2) hn (by omega)).elim
    | conns h2 =>
      exact ih (fun s hs => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs
        exact hk1.2.2.2 k) h2 hn
    | rest h2 =>
      exact (w7t_clash (a := 1) (a' := 2) (w7t_prefC hh) (QRL6V2C.shOG_prefix h2) hn
        (by omega)).elim
  · intro e rest p q σ0 hh ih b q' σ' hk h' hn
    cases h' with
    | here => exact (w7t_here (a := 2) (QRL6V2C.shOG_prefix hh) hn).elim
    | prin h2 =>
      exact (w7t_clash (a := 2) (a' := 0) (QRL6V2C.shOG_prefix hh) (QRL6V2CLink.shO_prefix h2) hn
        (by omega)).elim
    | conns h2 =>
      exact (w7t_clash (a := 2) (a' := 1) (QRL6V2C.shOG_prefix hh) (w7t_prefC h2) hn (by omega)).elim
    | rest h2 => exact ih (fun s hs => hk s (List.mem_cons_of_mem _ hs)) h2 hn
  · intro e rest p q σ0 hh ih b q' σ' hk h' hn
    cases h' with
    | head h2 => exact ih (hk _ (List.mem_cons_self ..)) h2 hn
    | rest h2 =>
      exact (w7t_clash (a := 0) (a' := 1) (QRL6V2CLink.shO_prefix hh) (w7t_prefC h2) hn (by omega)).elim
  · intro e rest p q σ0 hh ih b q' σ' hk h' hn
    cases h' with
    | head h2 =>
      exact (w7t_clash (a := 1) (a' := 0) (w7t_prefC hh) (QRL6V2CLink.shO_prefix h2) hn (by omega)).elim
    | rest h2 => exact ih (fun s hs => hk s (List.mem_cons_of_mem _ hs)) h2 hn

/-- Piece 1 at the root expression: two occurrences of the same tag are never nested. -/
theorem w7t_twin_not_nested (F : RuleFam) (γ : ℝ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {q q' : List ℕ} {σ : SInfo L}
    (h : ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ) (h' : ShO (QPBXTCLink.rootE F γ L ω j i) [] q' σ) :
    ¬ NodeIn q q' := by
  intro hn
  have hinv : QRL6D.Inv j (QPBXTC.texCAt F γ ω L j) := QRL6D.inv_texCW _ _ _ _ _ _ j
  have := w7t_nest_clock (hinv.ord i) h h' hn
  exact lt_irrefl _ this

end QRM7
