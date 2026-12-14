import imbrie.QATestsLiveStart

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open MBL PX.PW

variable {L : ℕ}


theorem active_carry {A V : Op L} (h : V * A * star V ≠ 0) : A ≠ 0 :=
  fun h₀ => h (by rw [h₀,mul_zero,zero_mul])

theorem live_copies_out {Z W : GState L} {S : Finset (Fin L)}
    (g : GData Z) (g' : GData W) (hr : g.part.Refines g'.part) (hs : W.st.part.Refines g'.part)
    (h : LiveCopies Z.st W.st S)
    (ha : ∀ a, (W.st.atom a).IsPos → g'.asgA a ≠ none →
      (W.st.part.rebook g'.part (W.st.atom a).book).card ≤ 1) :
    LiveCopies g.out.st g'.out.st S := by
  rintro (a | τ) hp hn hb
  · have hsub := Finset.Subset.trans (Z.st.part.phys_subset_rebook g.part (Z.st.atom a.1).book) hb
    change (g.part.rebook g'.part (Z.st.part.rebook g.part (Z.st.atom a.1).book)).card ≤ 1 ∨
      ∃ b : g'.out.st.aIdx, (g'.out.st.atom b).IsPos ∧ (g'.out.st.atom b).book =
        g.part.rebook g'.part (Z.st.part.rebook g.part (Z.st.atom a.1).book) ∧
        (g'.out.st.atom b).grade ≤ (Z.st.atom a.1).grade
    rw [rebook_trans _ hr, ← rebook_trans _ hs]
    rcases h a.1 hp hn hsub with h1 | ⟨b,hp',he,hg⟩
    · exact Or.inl ((W.st.part.card_rebook_le hs _).trans h1)
    rw [← he]
    by_cases hf : g'.asgA b = none
    · exact Or.inr ⟨Sum.inl ⟨b,hf⟩,hp',rfl,hg⟩
    · exact Or.inl (ha b hp' hf)
  · obtain ⟨p,x,α,I0,hk⟩ := hp
    cases hk

theorem live_pads_step {Z W : GState L} {p : ℕ} {S : Finset (Fin L)}
    (g : GData Z) (g' : GData W) (hr : g.part.Refines g'.part) (hs : W.st.part.Refines g'.part)
    (hp : LivePads Z.st W.st p S) : LivePads g.out.st g'.out.st p S := by
  rintro (a | τ) ⟨q,x,α,I0,hk⟩ hn hb
  · exact lifted_rebook g' (hp a.1 ⟨q,x,α,I0,hk⟩ hn
      (Finset.Subset.trans (Z.st.part.phys_subset_rebook g.part _) hb)) hr hs
  cases hk

theorem live_piece_step {Z W : GState L} {S : Finset (Fin L)} {b : ℕ}
    (g : GData Z) (g' : GData W) (hr : g.part.Refines g'.part) (hs : W.st.part.Refines g'.part)
    (hp : LivePieces b Z.st W.st S)
    (hrel : ∀ q, g.rel q = true → (Z.st.pend.entry q).op ≠ 0 → Z.st.part.phys (Z.st.pend.entry q).base ⊆ S →
      Pieces g.part g'.out.st b (Z.st.pend.entry q).grade (Z.st.part.rebook g.part (Z.st.pend.entry q).base)) :
    LivePieces b g.out.st g'.out.st S := by
  rintro (i | q) hn hb
  · have h := hp i (active_carry (V := (g.Tall : Op L)) hn) (Finset.Subset.trans (Z.st.part.phys_subset_rebook g.part _) hb)
    exact pieces_rebook g' h hr hs
  · exact hrel q.1 q.2.2 (active_carry (V := (g.Tall : Op L)) hn) (Finset.Subset.trans (Z.st.part.phys_subset_rebook g.part _) hb)

end QATests
