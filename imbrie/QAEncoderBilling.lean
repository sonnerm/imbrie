import imbrie.QAEncoderAge
import imbrie.QAEncoderRadius
import imbrie.QAEncoderVision
import imbrie.QAEncoderPassage
import imbrie.QAEncoderResets
import imbrie.QPBXTermsC

/-! # Local and shared payments for a changed site

The same birth interval pays every occurrence of a given clock. A
terminal record pays one enlarged interval at its parent. The extra
copy in a shell pays for the principal's two possible roles, as the
principal of this carrier and as an off-path factor of the parent word.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset PX QPBXTC

namespace QAEncoder.Fees
open Launch Age Sides Vision Radius
variable {L : ℕ}

abbrev Ticket := Path × Finset ℤ
abbrev Bill := Finset Ticket

def price (D : Bill) := ∑ d ∈ D, d.2.card

theorem add_price (D E : Bill) : price (D ∪ E) ≤ price D + price E := by
  have h := sum_union_inter (s₁ := D) (s₂ := E) (f := fun d => d.2.card)
  exact (Nat.le_add_right _ _).trans h.le

theorem collect_price {n : ℕ} (D : Fin n → Bill) :
    price (univ.biUnion D) ≤ ∑ i, price (D i) := by
  suffices ∀ s : Finset (Fin n), price (s.biUnion D) ≤ ∑ i ∈ s, price (D i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [price]
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (add_price _ _).trans (Nat.add_le_add le_rfl ih)

structure Frame (L : ℕ) where
  τ : CLEx L
  X : State L
  N : ℕ → Finset (Fin L)
  j : ℕ
  cells : QPCodex.CellRule.Cells L
  g : QPBXEncF.Gd

variable {p q : Path} {s k : ℕ} {f : Frame L} {a : CLEx L} {D E : Bill}
variable {x : Fin L} {z : ℤ}

def near (k : ℕ) (x : Fin L) (z : ℤ) :=
  (x.val : ℤ) - limit k ≤ z ∧ z ≤ (x.val : ℤ) + limit k

def Target (f : Frame L) (k : ℕ) (q : Path) : Prop :=
  Before f.τ q k ∧ (jumpHull f.τ.toL f.cells f.g q).card ≤ limit k

theorem Target.mono (h : Target f k q) (hs : k ≤ s) : Target f s q :=
  ⟨h.1.mono hs,h.2.trans (Radius.monotone hs)⟩

def Input (f : Frame L) (q : Path) (x : Fin L) (z : ℤ) : Prop :=
  (x.val : ℤ) ∈ jumpSites f.τ.toL f.cells f.g q ∧ z ∈ jumpHull f.τ.toL f.cells f.g q

theorem Target.near (h : Target f k q) (hi : Input f q x z) : Fees.near k x z := by
  obtain ⟨_,hc⟩ := h
  obtain ⟨hx,hz⟩ := hi
  rw [jump_hull] at hc hz
  exact Radius.distance hx hz hc

def Born (f : Frame L) (p : Path) (k : ℕ) (x : Fin L) : Prop :=
  ∃ s, k ≤ s ∧ s < f.j ∧ High f.τ p (s+1) ∧ x ∈ f.N s

def Paid (f : Frame L) (D : Bill) (p q : Path) (x : Fin L) (z : ℤ) : Prop :=
  (∃ B, (p,B) ∈ D ∧ z ∈ B) ∨
    ∃ s, s < f.j ∧ High f.τ p (s+1) ∧ x ∈ f.N s ∧ Before f.τ q s ∧ near s x z

theorem Born.paid (h : Born f p k x) (ht : Target f k q) (hi : Input f q x z) :
    Paid f D p q x z := by
  obtain ⟨s,hks,hs,hh,hx⟩ := h
  have ht' := ht.mono hks
  exact Or.inr ⟨s,hs,hh,hx,ht'.1,ht'.near hi⟩

theorem Born.up (h : Born f q k x) (hp : p <+: q) : Born f p k x := by
  obtain ⟨s,hks,hs,hh,hx⟩ := h
  exact ⟨s,hks,hs,fun _ _ _ h => hh _ _ _ (h.trans hp),hx⟩

theorem Paid.mono (h : Paid f D p q x z) (hd : D ⊆ E) : Paid f E p q x z := by
  rcases h with ⟨B,hB,hz⟩ | h
  · exact Or.inl ⟨B,hd hB,hz⟩
  · exact Or.inr h

def Node (f : Frame L) (D : Bill) (p : Path) (a : CLEx L) : Prop :=
  ∀ q ∈ addresses a p, ∀ x z, Input f q x z →
    ¬ Clear x (sights f.X f.τ.toL x) q p a → Paid f D p q x z

def Proof (f : Frame L) (D : Bill) (k : ℕ) (p : Path) (a : CLEx L) : Prop :=
  (∀ q ∈ addresses a p, Target f k q) ∧
    ∀ r b, atC a r = some b → Node f D (p ++ r) b

theorem Proof.mono (h : Proof f D k p a) (hd : D ⊆ E) (hs : k ≤ s) : Proof f E s p a :=
  ⟨fun q hq => (h.1 q hq).mono hs,fun r b hb q hq x z hi hc =>
    (h.2 r b hb q hq x z hi hc).mono hd⟩

def Certificate (f : Frame L) (k : ℕ) (p : Path) (a : CLEx L) (m : ℕ) : Prop :=
  ∃ D, Proof f D k p a ∧ price D ≤ m

def Sight (f : Frame L) (k : ℕ) (p : Path) (a : CLEx L) (B : Finset ℤ) : Prop :=
  ∀ x, Moving x a → Visible (sights f.X f.τ.toL x) p ∨ Born f p k x ∨ ∀ z, near k x z → z ∈ B

def Factor (f : Frame L) (k : ℕ) (p : Path) (a : CLEx L) (m : ℕ) : Prop :=
  ∃ D B, Proof f D k p a ∧ Sight f k p a B ∧ price D + B.card ≤ m

theorem Sight.paid {r : Path} {B : Finset ℤ} (h : Sight f k r a B) (hp : p <+: r)
    (ht : Target f k q) (hi : Input f q x z) (hm : Moving x a)
    (hn : ¬ Visible (sights f.X f.τ.toL x) r) (hd : (p,B) ∈ D) : Paid f D p q x z := by
  rcases h x hm with hv | hb | hw
  · exact (hn hv).elim
  · exact (hb.up hp).paid ht hi
  · exact Or.inl ⟨B,hd,hw z (ht.near hi)⟩

end QAEncoder.Fees
