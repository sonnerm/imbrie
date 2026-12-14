import imbrie.PPDefs

/-!
# PPA1Order: specification of `Reg.sortObjs`

Provides `PP.A1Order.sortObjs_spec`: `Reg.sortObjs l` is a permutation of `l` sorted pairwise by
`Iv.lexLE`.
-/

namespace PP.A1Order

theorem sortObjs_spec (l : List Obj) :
    (Reg.sortObjs l).Perm l ∧ (Reg.sortObjs l).Pairwise (fun x y => x.iv.lexLE y.iv = true) := by
  have hins : ∀ (x : Obj) (l : List Obj), Reg.insertObj x l =
      l.orderedInsert (fun a b : Obj => a.iv.lexLE b.iv = true) x := by
    intro x l
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [Reg.insertObj, List.orderedInsert]
      rw [ih]
  have hsort : Reg.sortObjs l = l.insertionSort (fun a b : Obj => a.iv.lexLE b.iv = true) := by
    have hfun : Reg.insertObj = List.orderedInsert (fun a b : Obj => a.iv.lexLE b.iv = true) :=
      funext fun x => funext fun l => hins x l
    unfold Reg.sortObjs
    rw [hfun]
    rfl
  have : Std.Total (fun a b : Obj => a.iv.lexLE b.iv = true) := ⟨by
    intro a b
    simp only [Iv.lexLE, decide_eq_true_eq]
    omega⟩
  have : IsTrans Obj (fun a b : Obj => a.iv.lexLE b.iv = true) := ⟨by
    intro a b c
    simp only [Iv.lexLE, decide_eq_true_eq]
    omega⟩
  rw [hsort]
  exact ⟨List.perm_insertionSort _ l, List.pairwise_insertionSort _ l⟩

end PP.A1Order
