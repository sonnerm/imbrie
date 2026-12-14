import Mathlib

/-! Exact decomposition of the finite product measure into the anchor
and three ordered strings of independent potentials. -/
open MeasureTheory Set
open scoped ENNReal
namespace AndersonTransfer.Sites

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Blocks {L : ℕ} (x y : Fin L) :=
  Unit ⊕ (Fin x.val ⊕ (Fin y.rev.val ⊕ Fin (y.val-x.val)))

/-- Site order. The left segment runs from the left end. The right exterior
and the gap both run from right to left. -/
def siteIndex {L : ℕ} (x y : Fin L) : Blocks x y → Fin L
  | .inl _ => x
  | .inr (.inl i) => ⟨i.val, by omega⟩
  | .inr (.inr (.inl i)) => (⟨i.val, by omega⟩ : Fin L).rev
  | .inr (.inr (.inr i)) =>
    (⟨y.rev.val+i.val, by have hr := y.isLt; simp only [Fin.val_rev] at *; omega⟩ : Fin L).rev

theorem siteIndex_bijective {L : ℕ} (x y : Fin L) (hxy : x ≤ y) :
    Function.Bijective (siteIndex x y) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro j
    by_cases hj : j = x
    · exact ⟨.inl (), hj.symm⟩
    by_cases hl : j.val < x.val
    · exact ⟨.inr (.inl ⟨j.val, hl⟩), rfl⟩
    have hne : j.val ≠ x.val := fun h => hj (Fin.ext h)
    have hxr := x.isLt
    have hyr := y.isLt
    have hjr := j.isLt
    by_cases hr : y.val < j.val
    · refine ⟨.inr (.inr (.inl ⟨j.rev.val, ?_⟩)), ?_⟩
      · simp only [Fin.val_rev]; omega
      · change j.rev.rev = j
        exact Fin.rev_rev j
    · refine ⟨.inr (.inr (.inr ⟨j.rev.val-y.rev.val, ?_⟩)), ?_⟩
      · simp only [Fin.val_rev]; omega
      · apply Fin.ext
        change L - (y.rev.val + (j.rev.val-y.rev.val) + 1) = j.val
        simp only [Fin.val_rev]
        omega
  · simp only [Blocks, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fin.val_rev]
    change x.val ≤ y.val at hxy
    omega

noncomputable def equiv {L : ℕ} (x y : Fin L) (hxy : x ≤ y) : Blocks x y ≃ Fin L :=
  Equiv.ofBijective (siteIndex x y) (siteIndex_bijective x y hxy)

noncomputable abbrev law (ν : Measure ℝ) (n : ℕ) [IsProbabilityMeasure ν] :=
  Measure.pi (fun _ : Fin n => ν)

/-- Split the three strings and retain the single observation-site potential. -/
def split {L : ℕ} (x y : Fin L) (w : Vec L) :
    ℝ × (Vec x.val × (Vec y.rev.val × Vec (y.val-x.val))) :=
  (w x, fun i => w (siteIndex x y (.inr (.inl i))),
    fun i => w (siteIndex x y (.inr (.inr (.inl i)))),
    fun i => w (siteIndex x y (.inr (.inr (.inr i)))))

theorem split_preserves (ν : Measure ℝ) [IsProbabilityMeasure ν] {L : ℕ}
    (x y : Fin L) (hxy : x ≤ y) :
    MeasurePreserving (split x y) (law ν L)
      (ν.prod ((law ν x.val).prod ((law ν y.rev.val).prod (law ν (y.val-x.val))))) := by
  let e := equiv x y hxy
  have h₀ := (measurePreserving_piCongrLeft (fun _ : Fin L => ν) e).symm
  have h₁ := measurePreserving_sumPiEquivProdPi (fun _ : Blocks x y => ν)
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin x.val ⊕ (Fin y.rev.val ⊕ Fin (y.val-x.val)) => ν)
  have h₃ := measurePreserving_sumPiEquivProdPi (fun _ : Fin y.rev.val ⊕ Fin (y.val-x.val) => ν)
  have hu := measurePreserving_piUnique (fun _ : Unit => ν)
  have hx := MeasurePreserving.id (law ν x.val)
  exact (hu.prod ((hx.prod h₃).comp h₂)).comp (h₁.comp h₀)

end AndersonTransfer.Sites
