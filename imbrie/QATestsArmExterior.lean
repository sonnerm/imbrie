import imbrie.QATestsArmProjection
import imbrie.QATestsArmZones

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ}

variable {X Y : Partition L} {I T G : Finset (Fin Y.n)}
    {U : Finset (Fin X.n)}

theorem empty_earlier {E : Finset (Fin Y.n)} (h : X.Refines Y) :
    U ∩ earlierZone X Y E = ∅ ↔ X.rebook Y U ∩ E = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty,← Finset.not_nonempty_iff_eq_empty,earlier_meets h]

theorem far_low (h : X.Refines Y) (hi : I.Nonempty)
    (hy : ∀ y ∈ X.rebook Y U, ∀ z ∈ I, y < z) :
    U ∩ earlierZone X Y (highZone I G) = ∅ ∧
      markedCells (highMark I T) (X.rebook Y U) = 0 ∧
      (¬ (U ∩ earlierZone X Y G).Nonempty → U ⊆ earlierZone X Y (lowZone I G)) := by
  obtain ⟨z,hz⟩ := hi
  refine ⟨(empty_earlier h).mpr ?_,?_,?_⟩
  · rw [← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨y,hy'⟩
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hy'
    exact lt_asymm (hy y h1 z hz) ((Finset.mem_filter.mp h2).2.2 z hz)
  · rw [markedCells,Finset.card_eq_zero,← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨y,hy'⟩
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hy'
    exact lt_asymm (hy y h1 z hz) ((Finset.mem_filter.mp h2).2 z hz)
  intro hn
  apply (earlier_image h).mpr
  intro y hy'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun hg => hn ((earlier_meets h).mpr ⟨y,Finset.mem_inter.mpr ⟨hy',hg⟩⟩),hy y hy'⟩

theorem far_high (h : X.Refines Y) (hi : I.Nonempty)
    (hy : ∀ y ∈ X.rebook Y U, ∀ z ∈ I, z < y) :
    U ∩ earlierZone X Y (lowZone I G) = ∅ ∧
      markedCells (lowMark I T) (X.rebook Y U) = 0 ∧
      (¬ (U ∩ earlierZone X Y G).Nonempty → U ⊆ earlierZone X Y (highZone I G)) := by
  obtain ⟨z,hz⟩ := hi
  refine ⟨(empty_earlier h).mpr ?_,?_,?_⟩
  · rw [← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨y,hy'⟩
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hy'
    exact lt_asymm (hy y h1 z hz) ((Finset.mem_filter.mp h2).2.2 z hz)
  · rw [markedCells,Finset.card_eq_zero,← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨y,hy'⟩
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hy'
    exact lt_asymm (hy y h1 z hz) ((Finset.mem_filter.mp h2).2 z hz)
  intro hn
  apply (earlier_image h).mpr
  intro y hy'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun hg => hn ((earlier_meets h).mpr ⟨y,Finset.mem_inter.mpr ⟨hy',hg⟩⟩),hy y hy'⟩

end QATests
