import imbrie.QAEncoderOrder

/-! # A physical site along the two sides of a word

A nonreference label costs one on each side. If all the other factors
are diagonal at the site, entering a factor preserves this cost. If at
most one other factor changes the site, at least one of the two
external labels is preserved.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Sides
open Thread
variable {L n : ℕ}
variable (pl : Config L) (x : Fin L)

def side (u : Config L) := if u x = pl x then 0 else 1

def weight (u v : Config L) := side pl x u + side pl x v

theorem weight_same {u v a b : Config L} (h : u x = a x) (h' : v x = b x) :
    weight pl x u v = weight pl x a b := by simp [weight,side,h,h']

theorem weight_one {u v a b : Config L} (h : u x = a x ∨ v x = b x) :
    weight pl x u v ≤ weight pl x a b + 1 := by
  rcases h with h | h <;> simp only [weight,side,h] <;> split_ifs <;> omega

theorem inherit_side {u v y : Config L} (s : Bool)
    (h : y x = pl x ∨ y x = (if s then u else v) x) :
    weight pl x y y ≤ weight pl x u v + if u x = v x then 0 else 1 := by
  rcases h with h | h
  · simp [weight,side,h]
  · cases s <;> simp only [weight,side,h,Bool.false_eq_true,↓reduceIte] <;>
      split_ifs <;> omega

theorem both_needed {u v : Config L} (s : Bool) (h : (if s then u else v) x ≠ pl x) :
    2 ≤ weight pl x u v + if u x = v x then 0 else 1 := by
  cases s <;> simp only [weight,side,Bool.false_eq_true,↓reduceIte] at h ⊢ <;> split_ifs <;>
    omega

variable {R : Fin n → Route L} {u v : Config L} {sd : ℕ → Bool} {a b : Fin n → Config L}

private theorem earlier (h : History R univ u v sd a b) (i : Fin n)
    (he : ∀ j, Prior sd j i → a j x = b j x) : a i x = u x := by
  have hh := congrFun (h.before i (mem_univ _)) x
  simp only [Pi.add_apply,Finset.sum_apply] at hh
  have hz : ∀ j : Fin n, (if Prior sd j i then b j - a j else 0) x = 0 := by
    intro j
    split
    · rename_i hp
      simp only [Pi.sub_apply,he j hp,sub_self]
    · rfl
  simp only [hz,sum_const_zero,add_zero] at hh
  exact hh.symm

private theorem later (h : History R univ u v sd a b) (i : Fin n)
    (he : ∀ j, j ≠ i → ¬Prior sd j i → a j x = b j x) : b i x = v x := by
  have h₀ := congrFun (h.before i (mem_univ _)) x
  have h₁ := congrFun h.after x
  simp only [Pi.add_apply,Finset.sum_apply] at h₀ h₁
  have hsum : (∑ j, (b j - a j) x) =
      (∑ j, (if Prior sd j i then b j - a j else 0) x) + (b i - a i) x := by
    rw [← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add _ (fun j => (if Prior sd j i then b j - a j else 0) x) (mem_univ i)]
    simp only [show ¬Prior sd i i from fun he => he.1 rfl,↓reduceIte,Pi.zero_apply,add_zero]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    split
    · rfl
    · rename_i hp
      simp only [Pi.sub_apply,he j (mem_erase.mp hj).1 hp,sub_self,Pi.zero_apply]
  rw [hsum,← add_assoc,h₀,Pi.sub_apply,add_comm,sub_add_cancel] at h₁
  exact h₁

theorem unchanged (h : History R univ u v sd a b) (i : Fin n)
    (he : ∀ j, j ≠ i → a j x = b j x) :
    weight pl x (a i) (b i) = weight pl x u v :=
  weight_same _ _ (earlier x h i (fun j hj => he j hj.1)) (later x h i (fun j hj _ => he j hj))

theorem one_move (h : History R univ u v sd a b) (i : Fin n)
    (he : ∀ j, j ≠ i → a j x ≠ b j x → ∀ k, k ≠ i → a k x ≠ b k x → j = k) :
    weight pl x (a i) (b i) ≤ weight pl x u v + 1 := by
  apply weight_one
  by_cases hh : ∀ j, Prior sd j i → a j x = b j x
  · exact Or.inl (earlier x h i hh)
  · push Not at hh
    obtain ⟨j,hj,hn⟩ := hh
    refine Or.inr (later x h i ?_)
    intro k hk hp
    by_contra hne
    exact hp ((he j hj.1 hn k hk hne) ▸ hj)

end QAEncoder.Sides
