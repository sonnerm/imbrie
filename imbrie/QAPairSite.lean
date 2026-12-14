import imbrie.QAPairAway

/-! # Telescope all channels at a common site -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel
open ImbrieModel.Birth.Geometry (Ival)

namespace QAPair
variable {e : CD.Key} {x y : QPT1Price.coords e → ℝ}


variable {S : Finset (QPT1Price.coords e)} {u : ℤ}

def AtSite (S : Finset (QPT1Price.coords e)) (u : ℤ) (x y : QPT1Price.coords e → ℝ) : Prop :=
  (∀ j ∈ S, j.1.1 = u) ∧ ∀ j, j ∉ S → x j = y j

theorem AtSite.fold (h : AtSite S u x y) {R : (QPT1Price.coords e → ℝ) → (QPT1Price.coords e → ℝ) → ℝ → Prop}
    (base : ∀ x, R x x 0)
    (step : ∀ k : QPT1Price.coords e, k.1.1 = u → ∀ x z, Only x z k → ∀ y d, R z y d →
      R x y (|x k - z k| + d)) : R x y (∑ j ∈ S, |x j-y j|) := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have he : x = y := funext fun j => h.2 j (by simp)
    rw [he, Finset.sum_empty]
    exact base _
  | @insert k S hk ih =>
    let z := Function.update x k (y k)
    have hz : z k = y k := Function.update_self _ _ _
    have he : Only x z k := fun _ hj => (Function.update_of_ne hj _ _).symm
    have hs : AtSite S u z y := by
      refine ⟨fun j hj => h.1 j (Finset.mem_insert_of_mem hj), fun j hj => ?_⟩
      by_cases hjk : j = k
      · exact hjk.symm ▸ hz
      exact (he j hjk).symm.trans (h.2 j (by simp [hj, hjk]))
    have ht := step k (h.1 _ (Finset.mem_insert_self ..)) x z he _ _ (ih hs)
    rw [Finset.sum_insert hk, ← hz]
    have he' : ∑ j ∈ S, |x j-y j| = ∑ j ∈ S, |z j-y j| :=
      Finset.sum_congr rfl fun j hj => by rw [he j (by rintro rfl; contradiction)]
    rwa [he']

theorem AtSite.price (h : AtSite S u x y) (f : (QPT1Price.coords e → ℝ) → ℝ)
    (hp : ∀ k x y, Only x y k → |f y - f x| ≤ |x k-y k|) :
    |f y - f x| ≤ ∑ j ∈ S, |x j-y j| := by
  apply h.fold (R := fun x y d => |f y - f x| ≤ d) (by simp)
  intro k _ x z he y d hd
  rw [add_comm]
  exact (abs_sub_le _ (f z) _).trans (add_le_add hd (hp _ _ _ he))

theorem AtSite.away (h : AtSite S u x y) (I : Ival) (ha : ¬ (I.Mem u ∨ I.Mem (u+1))) :
    Birth.Records.AgreeOn (Prefix.Inventory.box 0 I) (QPRLT1.ofBox e x) (QPRLT1.ofBox e y) := by
  apply h.fold (R := fun x y _ =>
    Birth.Records.AgreeOn (Prefix.Inventory.box 0 I) (QPRLT1.ofBox e x) (QPRLT1.ofBox e y))
  · exact fun _ => ⟨fun _ _ => ⟨rfl,rfl⟩, fun _ _ _ => rfl⟩
  intro k hk x z he y d hd
  have ha' := he.away I (hk.symm ▸ ha)
  exact ⟨fun j hj => ⟨(ha'.1 j hj).1.trans (hd.1 j hj).1, (ha'.1 j hj).2.trans (hd.1 j hj).2⟩,
    fun i hl hr => (ha'.2 i hl hr).trans (hd.2 i hl hr)⟩

end QAPair
