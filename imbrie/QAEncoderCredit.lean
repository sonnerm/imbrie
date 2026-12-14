import imbrie.QAEncoderNoCross
import imbrie.QAEncoderSides

/-! # A two-sided label deficit and one spare branch

Fix a target connector address and a set of sighting positions of
width two. Whenever a sibling that moves the physical site contains
a sighting, entering the target branch cannot increase the two-sided
label deficit plus the number of remaining spare branches.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL
open QAEncoder.Launch

namespace QAEncoder.Sides
variable {L n : ℕ}
variable {A : Finset Path} {p q : Path}

def Visible (A : Finset Path) (p : Path) := ∃ r ∈ A, p <+: r

def Spare (A : Finset Path) (q p : Path) := ∃ r ∈ A, p <+: r ∧ Apart r q

def credit (A : Finset Path) (q p : Path) : ℕ := if Spare A q p then 1 else 0

theorem credit_le (A : Finset Path) (q p : Path) : credit A q p ≤ 1 := by
  unfold credit
  split <;> omega

theorem credit_mono {s : Path} (h : p <+: s) : credit A q s ≤ credit A q p := by
  unfold credit
  split
  · rename_i he
    obtain ⟨r,hr,hs,hh⟩ := he
    rw [ite_eq_left (show Spare A q p from ⟨r,hr,h.trans hs,hh⟩)]
  · exact Nat.zero_le _

private theorem fan {x y z : Path} (hn : Forks.Narrow A) (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ A) (hxy : Apart x y) (hxz : Apart x z) (hyz : Apart y z) : False := by
  let B : Finset Path := {x,y,z}
  have hb : B ⊆ A := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have ht := hn B hb (by
    intro r hr s hs he
    simp only [B,mem_insert,mem_singleton] at hr hs
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
      first | rfl | exact (hxy.1 he).elim | exact (hxy.2 he).elim |
        exact (hxz.1 he).elim | exact (hxz.2 he).elim | exact (hyz.1 he).elim |
        exact (hyz.2 he).elim)
  have h₁ : x ≠ y := fun e => hxy.1 (e ▸ List.prefix_refl _)
  have h₂ : x ≠ z := fun e => hxz.1 (e ▸ List.prefix_refl _)
  have h₃ : y ≠ z := fun e => hyz.1 (e ▸ List.prefix_refl _)
  simp [B,h₁,h₂,h₃] at ht

private theorem apart_sides (p : Path) {i j : ℕ} (hne : i ≠ j) :
    Apart (p ++ [i]) (p ++ [j]) := by
  constructor
  · exact fun h => hne (by simpa using h.eq_of_length (by simp))
  · exact fun h => hne.symm (by simpa using h.eq_of_length (by simp))

private theorem only_one (hn : Forks.Narrow A) (ht : Visible A q) {i j k : ℕ}
    (he : p ++ [i] <+: q) (hj : j ≠ i) (hv : Visible A (p ++ [j]))
    (hk : k ≠ i) (hw : Visible A (p ++ [k])) : j = k := by
  obtain ⟨u,hu,hu'⟩ := hv
  obtain ⟨v,hv,hv'⟩ := hw
  obtain ⟨r,hr,hr'⟩ := ht
  by_contra hne
  exact fan hn hu hv hr ((apart_sides _ hne).extend hu' hv')
    ((apart_sides _ hj).extend hu' (he.trans hr'))
    ((apart_sides _ hk).extend hv' (he.trans hr'))

private theorem used (hn : Forks.Narrow A) (ht : Visible A q) {i j : ℕ}
    (he : p ++ [i] <+: q) (hj : j ≠ i) (hv : Visible A (p ++ [j])) :
    credit A q p = 1 ∧ credit A q (p ++ [i]) = 0 := by
  obtain ⟨u,hu,hu'⟩ := hv
  have hq := (apart_sides _ hj).extend hu' he
  constructor
  · exact ite_eq_left (show Spare A q p from ⟨u,hu,(List.prefix_append _ _).trans hu',hq⟩)
  · apply ite_eq_right
    rintro ⟨v,hv,hv',hs⟩
    obtain ⟨r,hr,hr'⟩ := ht
    exact fan hn hu hv hr ((apart_sides _ hj).extend hu' hv')
      (hq.extend (List.prefix_refl _) hr') (hs.extend (List.prefix_refl _) hr')

variable (pl : Config L) (x : Fin L) {u v y : Config L}

def load (A : Finset Path) (q p : Path) (u v : Config L) : ℕ :=
  weight pl x u v + credit A q p

theorem carrier (hn : Forks.Narrow A) (ht : Visible A q) (k : ℕ)
    (he : p ++ [k+1] <+: q) (h : u x ≠ v x → Visible A (p ++ [0,0])) (s : Bool)
    (hy : y x = pl x ∨ y x = (if s then u else v) x) :
    load pl x A q (p ++ [k+1]) y y ≤ load pl x A q p u v := by
  unfold load
  have hh := inherit_side pl x s hy
  by_cases hx : u x = v x
  · rw [ite_eq_left hx,add_zero] at hh
    exact Nat.add_le_add hh (credit_mono (List.prefix_append _ _))
  · obtain ⟨r,hr,hr'⟩ := h hx
    have hv : Visible A (p ++ [0]) :=
      ⟨r,hr,(show p ++ [0] <+: p ++ [0,0] from ⟨[0],by simp [List.append_assoc]⟩).trans hr'⟩
    obtain ⟨h₁,h₂⟩ := used hn ht he (show 0 ≠ k+1 by omega) hv
    rw [ite_eq_right hx] at hh
    omega

theorem target (k : ℕ) (he : p ++ [k+1] = q)
    (h : u x ≠ v x → Visible A (p ++ [0,0])) (s : Bool)
    (hy : (if s then u else v) x ≠ pl x) : 2 ≤ load pl x A q p u v := by
  have hh := both_needed pl x s hy
  unfold load
  by_cases hx : u x = v x
  · rw [ite_eq_left hx,add_zero] at hh
    exact hh.trans (Nat.le_add_right _ _)
  · obtain ⟨r,hr,hr'⟩ := h hx
    have ha : Apart r q := (apart p k).extend hr' (he ▸ List.prefix_refl _)
    have hs : Spare A q p := ⟨r,hr,(List.prefix_append _ _).trans hr',ha⟩
    rw [ite_eq_right hx] at hh
    rwa [credit,ite_eq_left hs]

theorem word (hn : Forks.Narrow A) (ht : Visible A q)
    {R : Fin n → Thread.Route L} {sd : ℕ → Bool} {a b : Fin n → Config L}
    (h : Thread.History R univ u v sd a b) (i : Fin n) (he : p ++ [i.val] <+: q)
    (hm : ∀ j, j ≠ i → a j x ≠ b j x → Visible A (p ++ [j.val])) :
    load pl x A q (p ++ [i.val]) (a i) (b i) ≤ load pl x A q p u v := by
  unfold load
  by_cases h₀ : ∀ j, j ≠ i → a j x = b j x
  · rw [unchanged pl x h i h₀]
    exact Nat.add_le_add le_rfl (credit_mono (List.prefix_append _ _))
  · have hh := one_move pl x h i (fun j hj hj' k hk hk' => Fin.ext
      (only_one hn ht he (Fin.val_ne_of_ne hj) (hm j hj hj') (Fin.val_ne_of_ne hk) (hm k hk hk')))
    push Not at h₀
    obtain ⟨j,hj,hj'⟩ := h₀
    obtain ⟨h₁,h₂⟩ := used hn ht he (Fin.val_ne_of_ne hj) (hm j hj hj')
    omega

end QAEncoder.Sides
