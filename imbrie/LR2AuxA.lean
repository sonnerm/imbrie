import Mathlib.Algebra.BigOperators.Fin

/-! # LR2AuxA · fiber equivalence of term families (item LR2, generic part)

Round LR, item LR2 (log `LR_LR2_log.md`). Two indexed families `τ : α → β`, `τ' : α' → β` are
**`V`-equivalent** (`FEq V τ τ'`) when every value `t` with `V t` has equivalent fibers. Then the indices
whose value satisfies any `Φ ⊆ V` correspond, by a bijection that preserves the value (`transport`).
Closure of `FEq` under lists (with equal `V`-filters), sums, sigma families over `ℕ` and "bind" families
whose inner family depends only on the outer value.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.LR.LR2

/-! ## The relation -/

/-- **`V`-equivalent families**: equivalent fibers over every value in `V`. -/
def FEq {β α α' : Type} (V : β → Prop) (τ : α → β) (τ' : α' → β) : Prop :=
  ∀ t, V t → Nonempty ({a // τ a = t} ≃ {a' // τ' a' = t})

namespace FEq
variable {β α α' α'' : Type} {V : β → Prop} {τ : α → β} {τ' : α' → β} {τ'' : α'' → β}

theorem rfl' : FEq V τ τ := fun _ _ => ⟨Equiv.refl _⟩

theorem symm (h : FEq V τ τ') : FEq V τ' τ := fun t ht => (h t ht).map Equiv.symm

theorem trans (h : FEq V τ τ') (h' : FEq V τ' τ'') : FEq V τ τ'' :=
  fun t ht => ⟨(Classical.choice (h t ht)).trans (Classical.choice (h' t ht))⟩

end FEq

/-! ## Transport -/

/-- The indices with value in `Φ`, sorted by value. -/
def fibSub {α β : Type} (τ : α → β) (Φ : β → Prop) :
    {a // Φ (τ a)} ≃ Σ t : {t // Φ t}, {a // τ a = t} where
  toFun a := ⟨⟨τ a.1, a.2⟩, ⟨a.1, rfl⟩⟩
  invFun x := ⟨x.2.1, by rw [x.2.2]; exact x.1.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨t, ht⟩, ⟨a, h⟩⟩
    change τ a = t at h
    subst h
    rfl

/-- **The value-preserving bijection** between the indices with value in `Φ ⊆ V`. -/
def transport {α α' β : Type} {V Φ : β → Prop} {τ : α → β} {τ' : α' → β} (h : FEq V τ τ')
    (hΦ : ∀ t, Φ t → V t) : {a // Φ (τ a)} ≃ {a' // Φ (τ' a')} :=
  (fibSub τ Φ).trans ((Equiv.sigmaCongrRight fun t : {t // Φ t} => Classical.choice (h t.1 (hΦ t.1 t.2))).trans
    (fibSub τ' Φ).symm)

theorem transport_val {α α' β : Type} {V Φ : β → Prop} {τ : α → β} {τ' : α' → β} (h : FEq V τ τ')
    (hΦ : ∀ t, Φ t → V t) (a : {a // Φ (τ a)}) : τ' (transport h hΦ a).1 = τ a.1 :=
  (Classical.choice (h (τ a.1) (hΦ _ a.2)) ⟨a.1, rfl⟩).2


/-- `transport` for predicates on the indices that are functions of the value. -/
def transportP {α α' β : Type} {V Φ : β → Prop} {τ : α → β} {τ' : α' → β} (h : FEq V τ τ')
    (hΦ : ∀ t, Φ t → V t) (p : α → Prop) (p' : α' → Prop) (hp : ∀ a, p a ↔ Φ (τ a))
    (hp' : ∀ a, p' a ↔ Φ (τ' a)) : {a // p a} ≃ {a' // p' a'} :=
  (Equiv.subtypeEquivRight hp).trans ((transport h hΦ).trans (Equiv.subtypeEquivRight hp').symm)

theorem transportP_val {α α' β : Type} {V Φ : β → Prop} {τ : α → β} {τ' : α' → β} (h : FEq V τ τ')
    (hΦ : ∀ t, Φ t → V t) (p : α → Prop) (p' : α' → Prop) (hp : ∀ a, p a ↔ Φ (τ a))
    (hp' : ∀ a, p' a ↔ Φ (τ' a)) (a : {a // p a}) :
    τ' (transportP h hΦ p p' hp hp' a).1 = τ a.1 :=
  transport_val h hΦ ⟨a.1, (hp a.1).1 a.2⟩

/-! ## Subfamilies cut by a predicate on the value -/

def fibSubtype {α β : Type} (τ : α → β) (q : β → Prop) (t : β) :
    {x : {a // q (τ a)} // τ x.1 = t} ≃ {_a : {a // τ a = t} // q t} where
  toFun x := ⟨⟨x.1.1, x.2⟩, by rw [← x.2]; exact x.1.2⟩
  invFun y := ⟨⟨y.1.1, by rw [y.1.2]; exact y.2⟩, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem FEq.subtype {β α α' : Type} {V : β → Prop} {τ : α → β} {τ' : α' → β} (h : FEq V τ τ')
    (q : β → Prop) :
    FEq V (fun a : {a // q (τ a)} => τ a.1) (fun a : {a // q (τ' a)} => τ' a.1) := fun t ht =>
  ⟨(fibSubtype τ q t).trans ((Equiv.subtypeEquiv (Classical.choice (h t ht)) fun _ => Iff.rfl).trans
    (fibSubtype τ' q t).symm)⟩

/-! ## Lists -/

theorem card_fib_list {γ : Type*} {β : Type} (f : γ → β) (t : β) :
    ∀ l : List γ, Fintype.card {i : Fin l.length // f (l.get i) = t} = (l.map f).count t
  | [] => by simp
  | a :: l => by
    have ih := card_fib_list f t l
    rw [Fintype.card_subtype, Finset.card_filter] at ih ⊢
    show (∑ i : Fin (l.length + 1), _) = _
    rw [Fin.sum_univ_succ, List.map_cons, List.count_cons]
    simp only [List.length_cons, List.get_eq_getElem] at ih ⊢
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih, beq_iff_eq]
    rw [add_comm]; congr 1

/-- **Lists with equal `V`-filters** (after a map `f`) are `V`-equivalent. -/
theorem feq_list {γ γ' : Type*} {β : Type} {v : β → Bool} (f : γ → β) (f' : γ' → β) (l : List γ) (l' : List γ')
    (h : (l.map f).filter v = (l'.map f').filter v) :
    FEq (fun t => v t = true) (fun i : Fin l.length => f (l.get i))
      (fun i : Fin l'.length => f' (l'.get i)) := fun t ht => by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [card_fib_list, card_fib_list, ← List.count_filter ht, h, List.count_filter ht]

/-! ## Sums -/

def fibSum {α γ β : Type} (τ : α → β) (σ : γ → β) (t : β) :
    {x : α ⊕ γ // Sum.elim τ σ x = t} ≃ {a // τ a = t} ⊕ {c // σ c = t} where
  toFun
    | ⟨.inl a, h⟩ => .inl ⟨a, h⟩
    | ⟨.inr c, h⟩ => .inr ⟨c, h⟩
  invFun
    | .inl a => ⟨.inl a.1, a.2⟩
    | .inr c => ⟨.inr c.1, c.2⟩
  left_inv := by rintro ⟨a | c, h⟩ <;> rfl
  right_inv := by rintro (a | c) <;> rfl

theorem FEq.sum {β α α' γ γ' : Type} {V : β → Prop} {τ : α → β} {τ' : α' → β} {σ : γ → β}
    {σ' : γ' → β} (h : FEq V τ τ') (h' : FEq V σ σ') : FEq V (Sum.elim τ σ) (Sum.elim τ' σ') :=
  fun t ht => ⟨(fibSum τ σ t).trans ((Equiv.sumCongr (Classical.choice (h t ht))
    (Classical.choice (h' t ht))).trans (fibSum τ' σ' t).symm)⟩

/-! ## Sigma families -/

def fibSigma {ι : Type} {B : ι → Type} (P : ∀ i, B i → Prop) :
    {x : Σ i, B i // P x.1 x.2} ≃ Σ i, {b : B i // P i b} where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem FEq.sigma {β ι : Type} {V : β → Prop} {B B' : ι → Type} {g : ∀ i, B i → β}
    {g' : ∀ i, B' i → β} (h : ∀ i, FEq V (g i) (g' i)) :
    FEq V (fun x : Σ i, B i => g x.1 x.2) (fun x : Σ i, B' i => g' x.1 x.2) := fun t ht =>
  ⟨(fibSigma (fun i b => g i b = t)).trans ((Equiv.sigmaCongrRight fun i =>
    Classical.choice (h i t ht)).trans (fibSigma (fun i b => g' i b = t)).symm)⟩

/-- The sum over indices regrouped by value. -/
def sigmaByVal {α β : Type} (τ : α → β) (C : β → Type) :
    (Σ i : α, C (τ i)) ≃ Σ y : β, {i // τ i = y} × C y where
  toFun x := ⟨τ x.1, ⟨x.1, rfl⟩, x.2⟩
  invFun y := ⟨y.2.1.1, cast (congrArg C y.2.1.2.symm) y.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨y, ⟨i, h⟩, c⟩
    subst h
    rfl

/-- **Bind families**: the inner family depends only on the outer value, and an inner value in `V`
has its outer value in `V`. -/
theorem FEq.bind {β α α' : Type} {V : β → Prop} {τ : α → β} {τ' : α' → β} (h : FEq V τ τ')
    {B B' : β → Type} {g : ∀ y, B y → β} {g' : ∀ y, B' y → β} (hi : ∀ y, FEq V (g y) (g' y))
    (hd : ∀ y b, V (g y b) → V y) (hd' : ∀ y b, V (g' y b) → V y) :
    FEq V (fun x : Σ i : α, B (τ i) => g (τ x.1) x.2)
      (fun x : Σ i : α', B' (τ' i) => g' (τ' x.1) x.2) := fun t ht => by
  refine ⟨(fibSigma (fun i b => g (τ i) b = t)).trans ((sigmaByVal τ fun y =>
    {b : B y // g y b = t}).trans ((Equiv.sigmaCongrRight fun y => ?_).trans
      ((sigmaByVal τ' fun y => {b : B' y // g' y b = t}).symm.trans
        (fibSigma (fun i b => g' (τ' i) b = t)).symm)))⟩
  by_cases hy : V y
  · exact Equiv.prodCongr (Classical.choice (h y hy)) (Classical.choice (hi y t ht))
  · have e1 : IsEmpty {b : B y // g y b = t} := ⟨fun b => hy (hd y b.1 (by rw [b.2]; exact ht))⟩
    have e2 : IsEmpty {b : B' y // g' y b = t} := ⟨fun b => hy (hd' y b.1 (by rw [b.2]; exact ht))⟩
    exact Equiv.equivOfIsEmpty _ _

end PX.LR.LR2
