import imbrie.PXShellB

/-! # Shell multiplicity using only the connector bookings

The counting argument of PX.T2e' needs no global state hypothesis
when the lengths are retained. Charge each length to the weight of
its own connector before summing.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset PX

namespace QAGauge

variable {L : ℕ}

def lengths (X : State L) (j : X.aIdx) := ((X.atom j).book.card + 1)^2

private theorem card_le_of_cover3 {α β γ : Type*} [DecidableEq γ]
    {s : Finset γ} {A : Finset α} {B : Finset β}
    (f1 : α → γ) (f2 : β → γ) (f3 : α → β → γ)
    (h : ∀ x ∈ s, (∃ a ∈ A, x = f1 a) ∨ (∃ b ∈ B, x = f2 b) ∨ (∃ a ∈ A, ∃ b ∈ B, x = f3 a b)) :
    s.card ≤ A.card + B.card + A.card * B.card := by
  have hsub : s ⊆ (A.image f1 ∪ B.image f2) ∪ (A ×ˢ B).image (fun p => f3 p.1 p.2) := by
    intro x hx
    rcases h x hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem f1 ha))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem f2 hb))
    · exact mem_union_right _ (mem_image.mpr ⟨(a, b), mk_mem_product ha hb, rfl⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  exact add_le_add ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
    (card_image_le.trans (by rw [card_product]))

private theorem card_le_of_cover2 {α β γ : Type*} [DecidableEq γ]
    {s : Finset γ} {A : Finset α} {B : Finset β}
    (f1 f2 : α → β → γ)
    (h : ∀ x ∈ s, (∃ a ∈ A, ∃ b ∈ B, x = f1 a b) ∨ (∃ a ∈ A, ∃ b ∈ B, x = f2 a b)) :
    s.card ≤ A.card * B.card + A.card * B.card := by
  have hsub : s ⊆ (A ×ˢ B).image (fun p => f1 p.1 p.2) ∪ (A ×ˢ B).image (fun p => f2 p.1 p.2) := by
    intro x hx
    rcases h x hx with ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · exact mem_union_left _ (mem_image.mpr ⟨(a, b), mk_mem_product ha hb, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(a, b), mk_mem_product ha hb, rfl⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  exact add_le_add (card_image_le.trans (by rw [card_product]))
    (card_image_le.trans (by rw [card_product]))

theorem shell_count (X : State L) (i : X.ord.idx) (cs : List X.aIdx) :
    ((Weak.shells X i).filter fun t => t.conns = cs).card ≤ 2 * (cs.map (lengths X)).prod := by
  rcases cs with _ | ⟨j, _ | ⟨k, _ | ⟨m, cs⟩⟩⟩
  · have hsub : (Weak.shells X i).filter (fun t => t.conns = []) ⊆ {ShellIx.base} := by
      intro t ht
      have h := (mem_filter.mp ht).2
      cases t with
      | base => exact mem_singleton_self _
      | oneL _ _ | oneR _ _ | mixD _ _ _ | mixBC _ _ _ _ | mixBE _ _ _ _ => cases h
    exact (card_le_card hsub).trans (by rw [card_singleton, List.map_nil, List.prod_nil]; decide)
  · have hc2 : ((Weak.shells X i).filter (fun t => t.conns = [j])).card ≤
        (Lset X i j).card + (Rset X i j).card + (Lset X i j).card * (Rset X i j).card := by
      refine card_le_of_cover3 (fun l => ShellIx.oneL l j) (fun r => ShellIx.oneR r j)
        (fun l r => ShellIx.mixD l r j) fun t ht => ?_
      obtain ⟨h1, h2⟩ := mem_filter.mp ht
      have h3 := shellOK_of_mem h1
      cases t with
      | oneL l j' => cases h2; exact Or.inl ⟨l, h3, rfl⟩
      | oneR r j' => cases h2; exact Or.inr (Or.inl ⟨r, h3, rfl⟩)
      | mixD l r j' => cases h2; exact Or.inr (Or.inr ⟨l, h3.1, r, h3.2, rfl⟩)
      | base | mixBC _ _ _ _ | mixBE _ _ _ _ => cases h2
    have ha := card_Lset_le X i j
    have hb := card_Rset_le X i j
    refine hc2.trans ((add_le_add (add_le_add ha hb) (Nat.mul_le_mul ha hb)).trans ?_)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, lengths]
    set b := (X.atom j).book.card
    calc b + b + b * b ≤ (b + 1) * (b + 1) := by rw [Nat.mul_add, Nat.add_mul]; omega
      _ = (b + 1) ^ 2 := (sq _).symm
      _ ≤ 2 * (b + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
  · have hc2 : ((Weak.shells X i).filter (fun t => t.conns = [j, k])).card ≤
        (Lset X i k).card * (Rset X i j).card + (Lset X i k).card * (Rset X i j).card := by
      refine card_le_of_cover2 (fun l r => ShellIx.mixBC l r j k)
        (fun l r => ShellIx.mixBE l r j k) fun t ht => ?_
      obtain ⟨h1, h2⟩ := mem_filter.mp ht
      have h3 := shellOK_of_mem h1
      cases t with
      | mixBC l r j' k' => cases h2; exact Or.inl ⟨l, h3.2, r, h3.1, rfl⟩
      | mixBE l r j' k' => cases h2; exact Or.inr ⟨l, h3.2, r, h3.1, rfl⟩
      | base | oneL _ _ | oneR _ _ | mixD _ _ _ => cases h2
    have ha := card_Lset_le X i k
    have hb := card_Rset_le X i j
    have h (z : X.aIdx) : (X.atom z).book.card ≤ lengths X z := by
      unfold lengths; rw [sq]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, two_mul]
    have hh := Nat.mul_le_mul (ha.trans (h k)) (hb.trans (h j))
    rw [mul_comm (lengths X j)]
    exact hc2.trans (add_le_add hh hh)
  · have he : (Weak.shells X i).filter (fun t => t.conns = j::k::m::cs) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      have he := (mem_filter.mp ht).2
      cases t <;> cases he
    rw [he, card_empty]
    exact Nat.zero_le _

end QAGauge
