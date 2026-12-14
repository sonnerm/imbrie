import imbrie.PNH4

/-! # QURLNear · near atoms through physical bookings

Round QA, worker QURL (goal 8, `QPRLK.PrinLocT1''.val`, on upstream `b1d5d4d`). Log: `QU_RL_log.md`.

* **`mem_near_iff`**: being near is a statement about intersecting physical bookings. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open PX

namespace QURLNear

variable {L : ℕ}

/-! ## Near atoms through physical bookings -/

theorem mem_near_iff {X : State L} {i : X.ord.idx} {j : X.aIdx} :
    j ∈ PN.near X i ↔
      (X.part.phys (X.atom j).book ∩ X.part.phys (X.ord.entry i).book).Nonempty := by
  unfold PN.near
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, c, hc⟩
    obtain ⟨y, hy⟩ := X.part.cell_nonempty c
    have hcy : X.part.cellOf y = c := X.part.cellOf_eq hy
    rw [Finset.mem_inter] at hc
    refine ⟨y, Finset.mem_inter.2 ⟨(Partition.mem_phys _).2 ?_, (Partition.mem_phys _).2 ?_⟩⟩
    · rw [hcy]; exact hc.1
    · rw [hcy]; exact hc.2
  · rintro ⟨y, hy⟩
    rw [Finset.mem_inter] at hy
    exact ⟨Finset.mem_univ _, X.part.cellOf y,
      Finset.mem_inter.2 ⟨(Partition.mem_phys _).1 hy.1, (Partition.mem_phys _).1 hy.2⟩⟩

end QURLNear
