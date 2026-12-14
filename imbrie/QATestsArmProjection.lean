import imbrie.PXCells
import imbrie.QATestsArmBounds

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ}


/-- Pull a collar zone on the partition of the eventual release back
to the finer partition where its pending word was generated. -/
def targetCell (X Y : Partition L) (i : Fin X.n) : Fin Y.n :=
  Y.cellOf (X.cell_nonempty i).choose

def earlierZone (X Y : Partition L) (E : Finset (Fin Y.n)) : Finset (Fin X.n) :=
  Finset.univ.filter fun i => targetCell X Y i ∈ E

variable {X Y Z : Partition L} {U : Finset (Fin X.n)} {E G : Finset (Fin Y.n)}

theorem target_unique {i : Fin X.n} {k : Fin Y.n} (h : X.cell i ⊆ Y.cell k) :
    targetCell X Y i = k :=
  Y.cellOf_eq (h (X.cell_nonempty i).choose_spec)

theorem target_sub (h : X.Refines Y) (i : Fin X.n) :
    X.cell i ⊆ Y.cell (targetCell X Y i) := by
  obtain ⟨k,hk⟩ := h i
  rw [target_unique hk]
  exact hk

theorem target_mono (X Y : Partition L) : Monotone (targetCell X Y) := by
  intro i j hij
  rcases hij.eq_or_lt with he | hl
  · rw [he]
  by_contra! hn
  have h1 := X.cell_lt hl (X.cell_nonempty i).choose_spec (X.cell_nonempty j).choose_spec
  have h2 := Y.cell_lt hn (Y.mem_cellOf (X.cell_nonempty j).choose) (Y.mem_cellOf (X.cell_nonempty i).choose)
  exact lt_asymm h1 h2

theorem target_rebook (h : X.Refines Y) (U : Finset (Fin X.n)) :
    X.rebook Y U = U.image (targetCell X Y) := by
  ext k
  rw [X.mem_rebook_iff h,Finset.mem_image]
  constructor
  · rintro ⟨i,hi,hsub⟩
    exact ⟨i,hi,target_unique hsub⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨i,hi,target_sub h i⟩

theorem mem_earlierZone {i : Fin X.n} :
    i ∈ earlierZone X Y E ↔ targetCell X Y i ∈ E :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem earlier_image (h : X.Refines Y) :
    U ⊆ earlierZone X Y E ↔ X.rebook Y U ⊆ E := by
  rw [target_rebook h]
  constructor
  · intro hs z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact mem_earlierZone.mp (hs hi)
  exact fun hs i hi => mem_earlierZone.mpr (hs (Finset.mem_image.mpr ⟨i,hi,rfl⟩))

theorem earlier_meets (h : X.Refines Y) :
    (U ∩ earlierZone X Y E).Nonempty ↔ (X.rebook Y U ∩ E).Nonempty := by
  rw [target_rebook h]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨hu,he⟩ := Finset.mem_inter.mp hi
    exact ⟨targetCell X Y i,Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨i,hu,rfl⟩,mem_earlierZone.mp he⟩⟩
  rintro ⟨k,hk⟩
  obtain ⟨hk,he⟩ := Finset.mem_inter.mp hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  exact ⟨i,Finset.mem_inter.mpr ⟨hi,mem_earlierZone.mpr he⟩⟩

theorem earlier_separated (h : BeyondGuard E G) :
    BeyondGuard (earlierZone X Y E) (earlierZone X Y G) := by
  rcases h with h | h
  · left
    intro i hi j hj
    exact lt_of_not_ge fun hji =>
      (h _ (mem_earlierZone.mp hi) _ (mem_earlierZone.mp hj)).not_ge (target_mono X Y hji)
  right
  intro i hi j hj
  exact lt_of_not_ge fun hij =>
    (h _ (mem_earlierZone.mp hi) _ (mem_earlierZone.mp hj)).not_ge (target_mono X Y hij)

theorem target_composes (h : X.Refines Z) (h' : Z.Refines Y) (i : Fin X.n) :
    targetCell X Y i = targetCell Z Y (targetCell X Z i) :=
  target_unique ((target_sub h i).trans (target_sub h' _))

theorem earlier_inter (h : X.Refines Z) (h' : Z.Refines Y) :
    X.rebook Z (U ∩ earlierZone X Y E) = X.rebook Z U ∩ earlierZone Z Y E := by
  rw [target_rebook h,target_rebook h]
  ext k
  constructor
  · intro hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hu,he⟩ := Finset.mem_inter.mp hi
    refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i,hu,rfl⟩,mem_earlierZone.mpr ?_⟩
    rw [← target_composes h h']
    exact mem_earlierZone.mp he
  intro hk
  obtain ⟨hk,he⟩ := Finset.mem_inter.mp hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  refine Finset.mem_image.mpr ⟨i,Finset.mem_inter.mpr ⟨hi,mem_earlierZone.mpr ?_⟩,rfl⟩
  rw [target_composes h h']
  exact mem_earlierZone.mp he

end QATests
