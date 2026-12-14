import imbrie.QATestsArmZones
import imbrie.QATestsExits

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

variable {L : ℕ} {I G T A : Finset (Fin L)} {a : ℕ}

theorem low_span (hi : I.Nonempty) (hia : I ⊆ A) (ha : PV.IsIval A)
    (ht : T ⊆ G) (hm : Margin I T (8*a-1)) (hp : 1 ≤ a)
    (hx : (A ∩ lowZone I G).Nonempty) :
    8*a-2 ≤ markedCells (lowMark I T) A := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨hxa,hxe⟩ := Finset.mem_inter.mp hx
  obtain ⟨-,hxg,hxl⟩ := Finset.mem_filter.mp hxe
  let z := I.min' hi
  have hz : z ∈ I := Finset.min'_mem _ _
  have hxr := (hm x (fun h => hxg (ht h))).resolve_right
    (fun h => by have := h z hz; have := hxl z hz; omega)
  have hxd := hxr z hz
  let y : Fin L := ⟨z.val-(8*a-2),by omega⟩
  have hy : y.val = z.val-(8*a-2) := rfl
  have hs : Finset.Ico y z ⊆ A ∩ lowMark I T := by
    intro u hu
    obtain ⟨hu,hz'⟩ := Finset.mem_Ico.mp hu
    refine Finset.mem_inter.mpr ⟨ha _ _ u hxa (hia hz) (by omega) hz'.le,
      Finset.mem_filter.mpr ⟨?_,fun k hk => lt_of_lt_of_le hz' (Finset.min'_le _ _ hk)⟩⟩
    by_contra hn
    rcases hm u hn with h | h <;> have := h z hz <;> omega
  refine le_trans ?_ (Finset.card_le_card hs)
  rw [Fin.card_Ico]
  omega

theorem high_span (hi : I.Nonempty) (hia : I ⊆ A) (ha : PV.IsIval A)
    (ht : T ⊆ G) (hm : Margin I T (8*a-1)) (hp : 1 ≤ a)
    (hx : (A ∩ highZone I G).Nonempty) :
    8*a-2 ≤ markedCells (highMark I T) A := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨hxa,hxe⟩ := Finset.mem_inter.mp hx
  obtain ⟨-,hxg,hxl⟩ := Finset.mem_filter.mp hxe
  let z := I.max' hi
  have hz : z ∈ I := Finset.max'_mem _ _
  have hxr := (hm x (fun h => hxg (ht h))).resolve_left
    (fun h => by have := h z hz; have := hxl z hz; omega)
  have hxd := hxr z hz
  let y : Fin L := ⟨z.val+(8*a-2),by omega⟩
  have hy : y.val = z.val+(8*a-2) := rfl
  have hs : Finset.Ioc z y ⊆ A ∩ highMark I T := by
    intro u hu
    obtain ⟨hz',hu⟩ := Finset.mem_Ioc.mp hu
    refine Finset.mem_inter.mpr ⟨ha _ _ u (hia hz) hxa hz'.le (by omega),
      Finset.mem_filter.mpr ⟨?_,fun k hk => lt_of_le_of_lt (Finset.le_max' _ _ hk) hz'⟩⟩
    by_contra hn
    rcases hm u hn with h | h <;> have := h z hz <;> omega
  refine le_trans ?_ (Finset.card_le_card hs)
  rw [Fin.card_Ioc]
  omega

end QATests
