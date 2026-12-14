import imbrie.AJBlockTail
import imbrie.ext.common.SiteOps

/-! Components, their product gate, support predicate, and incident-component radius. -/
noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.BHComponents
variable {L : ℕ}

abbrev Component (L : ℕ) := Finset (Fin L) × unitaryGroup (Config L) ℂ

def gates (xs : List (Component L)) : unitaryGroup (Config L) ℂ := (xs.map Prod.snd).prod

def Supported (xs : List (Component L)) : Prop :=
  ∀ x ∈ xs, MFI.SupportedOn x.1 x.2.val

/-- Maximum radius of components incident to the site, zero if none is incident. -/
def radius (xs : List (Component L)) (i : Fin L) : ℕ :=
  (xs.map fun x => if i ∈ x.1 then AJBlockTail.blockRadius x.1 i else 0).foldr max 0

theorem radius_ge (xs : List (Component L)) (i : Fin L) (x : Component L)
    (hx : x ∈ xs) (hi : i ∈ x.1) : AJBlockTail.blockRadius x.1 i ≤ radius xs i := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [radius, List.map_cons, List.foldr_cons]
    rcases hx with rfl | hx
    · simp [hi]
    · exact (ih hx).trans (le_max_right _ _)

end ImbrieModel.BHComponents
