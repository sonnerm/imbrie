import imbrie.Prefix

/-! Local inventory of the prefix lists: the row amplitude of a sector, and the sum of the
amplitudes of the sectors of a list that have a given degree and visit a given site. The site
is an integer in box-relative coordinates, so that no statement refers to the volume. -/
noncomputable section
open MBL Matrix BoundedMBL.Interaction
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Prefix.Inventory
open Birth.Geometry (Ival)

variable {L : ℕ}

/-- The largest absolute value of a row entry. -/
def amp {b : Bool} (x : Term L b) : ℝ := ⨆ s, |x.row s|

/-- Sum of the amplitudes of the sectors of degree `d` whose visited interval contains `i`. -/
def inv {b : Bool} (xs : List (Term L b)) (d : ℕ) (i : ℤ) : ℝ :=
  ((xs.filter fun x => decide (x.degree = d ∧ x.visit.Mem i)).map amp).sum

/-- The visited interval has at most as many sites as the degree. -/
def Short {b : Bool} (x : Term L b) : Prop := x.visit.len ≤ x.degree

/-- The visited interval contains a site that the mask marks hard. -/
def Anchored {b : Bool} (mask : ℤ → Bool) (o : ℤ) (x : Term L b) : Prop :=
  ∃ z, x.visit.Mem z ∧ mask (o + z) = true

/-- `δ_* = τ₀ ε^{κ_pre}` (manuscript line 2909). -/
def δstar (n : Birth.Stage.Numerics) : ℝ := n.τ0 * n.ε ^ n.κpre

theorem abs_row_le_amp {b : Bool} (x : Term L b) (s : Config L) : |x.row s| ≤ amp x :=
  le_ciSup (f := fun s => |x.row s|) (Set.finite_range _).bddAbove s

theorem amp_le {b : Bool} (x : Term L b) {a : ℝ} (h : ∀ s, |x.row s| ≤ a) : amp x ≤ a :=
  ciSup_le h

theorem amp_nonneg {b : Bool} (x : Term L b) : 0 ≤ amp x :=
  (abs_nonneg _).trans (abs_row_le_amp x (fun _ => 0))

theorem inv_nonneg {b : Bool} (xs : List (Term L b)) (d : ℕ) (i : ℤ) : 0 ≤ inv xs d i :=
  List.sum_nonneg fun a ha => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact amp_nonneg y

theorem inv_append {b : Bool} (xs ys : List (Term L b)) (d : ℕ) (i : ℤ) :
    inv (xs ++ ys) d i = inv xs d i + inv ys d i := by
  simp [inv]

end ImbrieModel.Prefix.Inventory
