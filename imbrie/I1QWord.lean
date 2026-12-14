import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Lattice

/-! # I1QWord · words of the weak pass, generically (stage Q-2, tool)

Round `i1c`, worker Z3. Log `I1Q_log.md` §Q-2.

Every word family of the (ZN) pass (`Weak.Word` and its parts `PW.OWord`, `PW.RWord`, `PW.QWord`,
`RP.ZWord`) is a type of the form

    WordT S A K tb = Σ m, {(s, w) : S × (Fin m → A) // 1 ≤ m ∧ RetG tb (K s) w}

(a seed `s`, `m ≥ 1` shells `w`, the bracket rule of W10 `RetG` against the base `K s` with shell
bookings `tb`). This file proves, once, what the pass needs of such types:

* `congr`: an equivalence of seeds and of shells compatible with `K` and `tb` gives one of words; it
  carries grade `sg + Σ tg`, weight `2^m/m! · sw · Π tw` and booking `K ∪ ⋃ tb` (`grade_congr`,
  `weight_congr`, `book_congr`);
* `subSeed`: words whose seed has a property are words over the subtype of such seeds;
* `sumSeed`: words over a sum of seed types are the sum of the word types;
* `finite_grade`: finitely many words of each grade if seeds of bounded grade are finitely many,
  shells are finitely many and every shell has grade `≥ 1`.

Nothing here reads an operator. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1QWord

open Finset

variable {n : ℕ}

/-- **The bracket rule of W10** with shell bookings `tb`, against the base `K`: every shell shares a
cell with `K` or with an earlier shell. (`Weak.Retained` is `RetG` with `K = sBook s`;
`WeakB.RetK K` is `RetG` with the shell bookings `tBook`.) -/
def RetG {A : Type} (tb : A → Finset (Fin n)) (K : Finset (Fin n)) {m : ℕ} (w : Fin m → A) : Prop :=
  ∀ i : Fin m, (tb (w i) ∩ (K ∪ (univ.filter fun j : Fin m => j < i).biUnion fun j => tb (w j))).Nonempty

/-- **Generic words**: a seed, `m ≥ 1` shells, retained against the base of the seed. -/
abbrev WordT (S A : Type) (K : S → Finset (Fin n)) (tb : A → Finset (Fin n)) : Type :=
  Σ m : ℕ, {w : S × (Fin m → A) // 1 ≤ m ∧ RetG tb (K w.1) w.2}

namespace WordT

section Meta
variable {S A : Type} {K : S → Finset (Fin n)} {tb : A → Finset (Fin n)}

/-- The grade of a word: the seed's grade plus the shells' grades. -/
def grade (sg : S → ℕ) (tg : A → ℕ) (w : WordT S A K tb) : ℕ := sg w.2.1.1 + ∑ i, tg (w.2.1.2 i)

/-- The weight of a word: `2^m/m!` times the seed's weight times the shells' weights. -/
def weight (sw : S → ℝ) (tw : A → ℝ) (w : WordT S A K tb) : ℝ :=
  (2 ^ w.1 / w.1.factorial : ℝ) * sw w.2.1.1 * ∏ i, tw (w.2.1.2 i)

/-- The booking (extent) of a word: the seed's base and the shells' bookings. -/
def book (w : WordT S A K tb) : Finset (Fin n) := K w.2.1.1 ∪ univ.biUnion fun i => tb (w.2.1.2 i)

end Meta

section Congr
variable {S S' A A' : Type} {K : S → Finset (Fin n)} {K' : S' → Finset (Fin n)}
  {tb : A → Finset (Fin n)} {tb' : A' → Finset (Fin n)}

theorem retG_map (f : A → A') (htb : ∀ a, tb' (f a) = tb a) (K0 : Finset (Fin n)) {m : ℕ}
    (w : Fin m → A) : RetG tb' K0 (fun i => f (w i)) ↔ RetG tb K0 w := by
  unfold RetG
  simp only [htb]

/-- **Congruence of word types** along equivalences of seeds and shells. -/
def congr (eS : S ≃ S') (eA : A ≃ A') (hK : ∀ s, K' (eS s) = K s) (htb : ∀ a, tb' (eA a) = tb a) :
    WordT S A K tb ≃ WordT S' A' K' tb' where
  toFun w := ⟨w.1, ⟨(eS w.2.1.1, fun i => eA (w.2.1.2 i)), w.2.2.1, by
    show RetG tb' (K' (eS w.2.1.1)) (fun i => eA (w.2.1.2 i))
    rw [hK, retG_map eA htb]
    exact w.2.2.2⟩⟩
  invFun w := ⟨w.1, ⟨(eS.symm w.2.1.1, fun i => eA.symm (w.2.1.2 i)), w.2.2.1, by
    show RetG tb (K (eS.symm w.2.1.1)) (fun i => eA.symm (w.2.1.2 i))
    rw [← retG_map eA htb, ← hK, eS.apply_symm_apply]
    simpa using w.2.2.2⟩⟩
  left_inv w := Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (eS.symm_apply_apply _)
    (funext fun _ => eA.symm_apply_apply _))))
  right_inv w := Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (eS.apply_symm_apply _)
    (funext fun _ => eA.apply_symm_apply _))))

variable (eS : S ≃ S') (eA : A ≃ A') (hK : ∀ s, K' (eS s) = K s) (htb : ∀ a, tb' (eA a) = tb a)

theorem grade_congr {sg : S → ℕ} {sg' : S' → ℕ} {tg : A → ℕ} {tg' : A' → ℕ}
    (hsg : ∀ s, sg' (eS s) = sg s) (htg : ∀ a, tg' (eA a) = tg a) (w : WordT S A K tb) :
    grade sg' tg' (congr eS eA hK htb w) = grade sg tg w := by
  simp only [grade, congr, Equiv.coe_fn_mk, hsg, htg]
  rfl

theorem weight_congr {sw : S → ℝ} {sw' : S' → ℝ} {tw : A → ℝ} {tw' : A' → ℝ}
    (hsw : ∀ s, sw' (eS s) = sw s) (htw : ∀ a, tw' (eA a) = tw a) (w : WordT S A K tb) :
    weight sw' tw' (congr eS eA hK htb w) = weight sw tw w := by
  simp only [weight, congr, Equiv.coe_fn_mk, hsw, htw]
  rfl

theorem book_congr (w : WordT S A K tb) : book (congr eS eA hK htb w) = book w := by
  simp only [book, congr, Equiv.coe_fn_mk, hK, htb]
  rfl

end Congr

section Sub
variable {S A : Type} {K : S → Finset (Fin n)} {tb : A → Finset (Fin n)}

/-- **Words whose seed has a property** are words over the subtype of such seeds. -/
def subSeed (p : S → Prop) :
    {w : WordT S A K tb // p w.2.1.1} ≃ WordT {s // p s} A (fun s => K s.1) tb where
  toFun w := ⟨w.1.1, ⟨(⟨w.1.2.1.1, w.2⟩, w.1.2.1.2), w.1.2.2⟩⟩
  invFun w := ⟨⟨w.1, ⟨(w.2.1.1.1, w.2.1.2), w.2.2⟩⟩, w.2.1.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Words over a sum of seed types** are the sum of the word types. -/
def sumSeed {S₁ S₂ : Type} {K : S₁ ⊕ S₂ → Finset (Fin n)} :
    WordT (S₁ ⊕ S₂) A K tb ≃
      WordT S₁ A (fun s => K (.inl s)) tb ⊕ WordT S₂ A (fun s => K (.inr s)) tb where
  toFun w := match w with
    | ⟨m, ⟨(.inl s, f), h⟩⟩ => .inl ⟨m, ⟨(s, f), h⟩⟩
    | ⟨m, ⟨(.inr s, f), h⟩⟩ => .inr ⟨m, ⟨(s, f), h⟩⟩
  invFun x := match x with
    | .inl w => ⟨w.1, ⟨(.inl w.2.1.1, w.2.1.2), w.2.2⟩⟩
    | .inr w => ⟨w.1, ⟨(.inr w.2.1.1, w.2.1.2), w.2.2⟩⟩
  left_inv w := by rcases w with ⟨m, ⟨⟨s | s, f⟩, h⟩⟩ <;> rfl
  right_inv x := by rcases x with ⟨m, ⟨⟨s, f⟩, h⟩⟩ | ⟨m, ⟨⟨s, f⟩, h⟩⟩ <;> rfl

/-- **Finitely many words of each grade**: seeds of grade `≤ p` finitely many, shells finitely many,
every shell of grade `≥ 1`. -/
theorem finite_grade [Finite A] (sg : S → ℕ) (tg : A → ℕ) (htg : ∀ a, 1 ≤ tg a)
    (hS : ∀ p, Set.Finite {s | sg s ≤ p}) (p : ℕ) :
    Set.Finite {w : WordT S A K tb | grade sg tg w = p} := by
  have hm : ∀ m : ℕ, Set.Finite {x : {w : S × (Fin m → A) // 1 ≤ m ∧ RetG tb (K w.1) w.2} |
      sg x.1.1 ≤ p} := by
    intro m
    have hf := (hS p).prod (Set.toFinite (Set.univ : Set (Fin m → A)))
    refine (hf.preimage (f := fun x : {w : S × (Fin m → A) // 1 ≤ m ∧ RetG tb (K w.1) w.2} => x.1)
      Subtype.val_injective.injOn).subset ?_
    intro x hx
    exact ⟨hx, Set.mem_univ _⟩
  have hsub : {w : WordT S A K tb | grade sg tg w = p} ⊆ ⋃ m ∈ (Finset.range (p + 1) : Set ℕ),
      (Sigma.mk m) '' {x : {w : S × (Fin m → A) // 1 ≤ m ∧ RetG tb (K w.1) w.2} |
        sg x.1.1 ≤ p} := by
    rintro ⟨m, x⟩ hw
    have hw' : sg x.1.1 + ∑ i : Fin m, tg (x.1.2 i) = p := hw
    have hge : m ≤ ∑ i : Fin m, tg (x.1.2 i) :=
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => htg _
    simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    exact ⟨m, by omega, x, by show sg x.1.1 ≤ p; omega, rfl⟩
  exact (Set.Finite.biUnion (Finset.range (p + 1)).finite_toSet fun m _ => (hm m).image _).subset hsub

end Sub

end WordT

end I1QWord
