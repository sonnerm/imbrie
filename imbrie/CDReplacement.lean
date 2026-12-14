import imbrie.CDTree
import imbrie.CDOwners

/-! Cut actions on exposed inputs after looking for marked owner keys. -/
noncomputable section
namespace ImbrieModel.CD

/-- The action on an exposed input after looking for marked owner keys. -/
inductive Action where
  | keep
  | core (key : Key)
  | fresh (key : Key)
  deriving DecidableEq

/-- For an old input, cut a processed subtree as a whole when any of its
owners meets the new union. A marked exposed wait maps to its new hull. -/
def cutAction {α : Type*} [DecidableEq α] (owner : α → Key) (packet : Finset Key)
    (t : Tree α) : Action :=
  if h : ∃ e ∈ packet, ∃ i ∈ t.ids, ¬ Disjoint (box (owner i)) (box e) then
    if t.obj.wait then .fresh h.choose else .core h.choose
  else .keep

theorem cutAction_keep {α : Type*} [DecidableEq α] {owner : α → Key} {packet : Finset Key}
    {t : Tree α} (h : cutAction owner packet t = .keep) :
    ∀ i ∈ t.ids, ∀ e ∈ packet, Disjoint (box (owner i)) (box e) := by
  classical
  unfold cutAction at h
  split at h
  · split at h <;> contradiction
  · rename_i hn
    exact fun i hi e he => by by_contra n; exact hn ⟨e, he, i, hi, n⟩

theorem cutAction_source {α : Type*} [DecidableEq α] {owner : α → Key} {packet : Finset Key}
    {t : Tree α} {e : Key} (h : cutAction owner packet t = .fresh e ∨
      cutAction owner packet t = .core e) :
    e ∈ packet ∧ ∃ i ∈ t.ids, ¬ Disjoint (box (owner i)) (box e) := by
  classical
  unfold cutAction at h
  split at h
  next hit =>
    split at h <;> simp_all only [Action.fresh.injEq, Action.core.injEq,
      reduceCtorEq, false_or, or_false] <;> subst e <;> exact hit.choose_spec
  · simp at h

end ImbrieModel.CD
