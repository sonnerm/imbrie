import imbrie.CDTree

/-! Record replay after a noninjective replacement of the input pieces.
Every pointer to a consumed representative is updated, including pointers
outside the subtree currently being visited. -/
namespace ImbrieModel.CD

inductive Plan (ι : Type*) where
  | atom (i : ι)
  | join (left right : Plan ι)
  deriving DecidableEq

namespace Plan
variable {ι κ : Type*}

def first : Plan ι → ι
  | .atom i => i
  | .join l _ => l.first

def eval (old : ι → Object) : Plan ι → Object
  | .atom i => old i
  | .join l r => (l.eval old).join (r.eval old)

def Legal (g : Geometry) (old : ι → Object) : Plan ι → Prop
  | .atom _ => True
  | .join l r => l.Legal g old ∧ r.Legal g old ∧ Object.Legal g (l.eval old) (r.eval old)

def combine [DecidableEq κ] (a b t : Tree κ) : Tree κ :=
  if a = b then t else if t = a ∨ t = b then .join a b else t

theorem combine_grows [DecidableEq κ] (a b t : Tree κ) :
    (combine a b t).obj.Represents t.obj := by
  unfold combine
  split
  · exact .refl _
  · split
    next h =>
      rcases h with rfl | rfl
      · exact Object.join_left ..
      · exact Object.join_right ..
    · exact .refl _

def replay [DecidableEq κ] (p : Plan ι) (s : ι → Tree κ) : ι → Tree κ :=
  match p with
  | .atom _ => s
  | .join l r =>
    let mid := r.replay (l.replay s)
    fun i => combine (mid l.first) (mid r.first) (mid i)

end Plan

namespace Tree
variable {ι : Type*}

/-- Expose only the maximal waiting part of the tree. A birth, regardless
of its interior, is one frozen replay input. A cut can replace that input. -/
def frontierPlan : Tree ι → Plan (Tree ι)
  | .join a b => .join a.frontierPlan b.frontierPlan
  | t => .atom t

@[simp] theorem frontier_eval (t : Tree ι) : t.frontierPlan.eval Tree.obj = t.obj := by
  induction t with
  | tip => rfl
  | join _ _ ih jh => simp [frontierPlan, Plan.eval, obj, ih, jh]
  | birth => rfl

theorem Valid.frontier_legal [DecidableEq ι] {g : Geometry} {t : Tree ι} (h : t.Valid g) :
    t.frontierPlan.Legal g Tree.obj := by
  induction h with
  | tip => trivial
  | join _ _ _ edge ih jh => simpa [frontierPlan, Plan.Legal] using And.intro ih (And.intro jh edge)
  | birth => trivial

end Tree
end ImbrieModel.CD
