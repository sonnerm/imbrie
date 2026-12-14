import imbrie.QUNvNF

/-! # Reserve consumed at promotions and table assignments

The ledger charges a record when it leaves the active lists. Reserves
can move between the pending and ordinary lists without any loss, even
if the lists have infinitely many records. Only finite subsums are used.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW

namespace QAProtected

def Under {α : Type} (a : α → ℝ) (c : ℝ) := ∀ s : Finset α, ∑ i ∈ s, a i ≤ c

theorem Under.nonneg {α : Type} {a : α → ℝ} {c : ℝ} (h : Under a c) : 0 ≤ c := by
  simpa using h ∅

def reuse {α β : Type} (origin : β → Option α) (a : α → ℝ) (b : β) : ℝ :=
  (origin b).elim 0 a

theorem reuse_sum {α β : Type} {f : β → Option α}
    (hf : ∀ b b' i, f b = some i → f b' = some i → b = b')
    (a : α → ℝ) (s : Finset β) : ∃ t : Finset α,
      (∀ i ∈ t, ∃ b ∈ s, f b = some i) ∧ ∑ b ∈ s, reuse f a b = ∑ i ∈ t, a i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert b s hb ih =>
    obtain ⟨t,ht,h⟩ := ih
    have ht' : ∀ i ∈ t, ∃ u ∈ insert b s, f u = some i := by
      intro i hi
      obtain ⟨u,hu,hf⟩ := ht i hi
      exact ⟨u, Finset.mem_insert_of_mem hu, hf⟩
    rw [Finset.sum_insert hb, h]
    cases he : f b with
    | none => exact ⟨t,ht',by simp [reuse,he]⟩
    | some i =>
      have hi : i ∉ t := by
        intro hit
        obtain ⟨u,hu,heu⟩ := ht i hit
        exact hb ((hf u b i heu he) ▸ hu)
      refine ⟨insert i t,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact ⟨b, Finset.mem_insert_self b s, he⟩
        · exact ht' j hj
      · rw [Finset.sum_insert hi]
        simp [reuse,he]

theorem Under.move {α β : Type} {f : β → Option α} {a : α → ℝ} {d b : β → ℝ}
    {c r m : ℝ} (h : Under a c) (hd : Under d r)
    (hf : ∀ u v i, f u = some i → f v = some i → u = v)
    (hb : ∀ u, b u ≤ reuse f a u + d u)
    (spent : Finset α) (hex : ∀ u i, f u = some i → i ∉ spent)
    (hm : m ≤ ∑ i ∈ spent, a i) : Under b (c + r - m) := by
  intro s
  obtain ⟨t,ht,he⟩ := reuse_sum hf a s
  have hs := Finset.sum_le_sum (s := s) (fun i _ => hb i)
  rw [Finset.sum_add_distrib, he] at hs
  have hdis : Disjoint t spent := by
    refine Finset.disjoint_left.mpr fun i hi => ?_
    obtain ⟨u,_,hu⟩ := ht i hi
    exact hex u i hu
  have hh := h (t ∪ spent)
  rw [Finset.sum_union hdis] at hh
  linarith only [hh, hs, hd s, hm]

abbrev Record {L : ℕ} (Y : GState L) := Y.st.ord.idx ⊕ Y.st.pend.idx

section Pass
variable {L : ℕ} (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st)
local notation "Z" => FC.cpassC P Y π (QUNv.lF P Y)
abbrev Normal := QULocNF.OIdxN P Y.st (QUNv.lF P Y) ⊕ QULocNF.PIdxN P Y.st (QUNv.lF P Y)

def previous : Normal P Y → Option (Record Y)
  | .inl (.inl i) => some (.inl i.1)
  | .inl (.inr _) => none
  | .inr (.inl (.inl q)) => some (.inr q)
  | .inr (.inl (.inr _)) => none
  | .inr (.inr _) => none

theorem previous_inj (u v : Normal P Y) (i : Record Y)
    (hu : previous P Y u = some i) (hv : previous P Y v = some i) : u = v := by
  rcases u with ((u|u)|((u|u)|u)) <;> simp only [previous] at hu <;> try contradiction
  all_goals
    rcases v with ((v|v)|((v|v)|v)) <;> simp only [previous] at hv <;> try contradiction
    all_goals
      have he := Option.some.inj (hu.trans hv.symm)
      simp_all only [Sum.inl.injEq,Sum.inr.injEq,Subtype.ext_iff,reduceCtorEq]

def prePass : Record Z → Option (Record Y) :=
  previous P Y ∘ Equiv.sumCongr (QULocNF.ordE P Y (QUNv.lF P Y) π) (QULocNF.pendE P Y (QUNv.lF P Y) π)

def promotedRecords : Finset (Record Y) :=
  (QULocNF.shortN P Y.st (QUNv.lF P Y)).image Sum.inl

theorem prePass_inj (u v : Record Z) (i : Record Y)
    (hu : prePass P Y π u = some i) (hv : prePass P Y π v = some i) : u = v :=
  (Equiv.sumCongr (QULocNF.ordE P Y (QUNv.lF P Y) π) (QULocNF.pendE P Y (QUNv.lF P Y) π)).injective
    (previous_inj P Y _ _ i hu hv)

theorem prePass_fresh (u : Record Z) (i : Record Y)
    (hu : prePass P Y π u = some i) : i ∉ promotedRecords P Y := by
  unfold prePass Function.comp at hu
  generalize Equiv.sumCongr _ _ u = v at hu
  rcases v with ((v|v)|((v|v)|v)) <;> simp only [previous] at hu <;> try contradiction
  · obtain rfl := Option.some.inj hu
    simp [promotedRecords, QULocNF.shortN, v.2]
  · obtain rfl := Option.some.inj hu
    simp [promotedRecords]

end Pass
end QAProtected
