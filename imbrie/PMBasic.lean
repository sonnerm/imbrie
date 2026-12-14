import imbrie.BHComponents

/-! # PM: elementary radius facts used by the limit lemma

* `radius_le_of`: upper bound on `radius xs i` from block radii.
* `radius_eq_of_fst`: radius depends only on the list of supports.
* `radius_mono_of_refines`: a coarser partition has larger radii. -/

noncomputable section
open scoped Classical
namespace ImbrieModel.PMBasic
open BHComponents

variable {L : ℕ}

/-- `radius xs i ≤ b` as soon as every part through `i` has block radius at most `b`. -/
theorem radius_le_of (xs : List (Component L)) (i : Fin L) (b : ℕ)
    (h : ∀ x ∈ xs, i ∈ x.1 → AJBlockTail.blockRadius x.1 i ≤ b) : radius xs i ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    simp only [radius, List.map_cons, List.foldr_cons]
    refine max_le ?_ (ih fun x hx => h x (by simp [hx]))
    split_ifs with hi
    · exact h y (by simp) hi
    · exact Nat.zero_le _

/-- The radius only depends on the list of supports. -/
theorem radius_eq_of_fst {xs ys : List (Component L)} (h : xs.map Prod.fst = ys.map Prod.fst)
    (i : Fin L) : radius xs i = radius ys i := by
  have e : ∀ zs : List (Component L),
      zs.map (fun x => if i ∈ x.1 then AJBlockTail.blockRadius x.1 i else 0) =
        (zs.map Prod.fst).map (fun S => if i ∈ S then AJBlockTail.blockRadius S i else 0) := by
    intro zs; simp [List.map_map, Function.comp_def]
  unfold radius
  rw [e xs, e ys, h]

/-- A partition `ys` coarser than `xs` (every part of `xs` inside a part of `ys`) has radii at
least those of `xs`. -/
theorem radius_mono_of_refines {xs ys : List (Component L)}
    (h : ∀ x ∈ xs, ∃ y ∈ ys, x.1 ⊆ y.1) (i : Fin L) : radius xs i ≤ radius ys i := by
  refine radius_le_of xs i _ fun x hx hi => ?_
  obtain ⟨y, hy, sub⟩ := h x hx
  refine le_trans ?_ (radius_ge ys i y hy (sub hi))
  unfold AJBlockTail.blockRadius
  exact Finset.sup_mono sub

end ImbrieModel.PMBasic
