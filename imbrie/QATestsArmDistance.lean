import imbrie.QATestsArmZones
import imbrie.QATestsExits

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

variable {L : ℕ}


def ShellDistance (U K : Finset (Fin L)) (n : ℕ) : Prop :=
  ∀ x ∈ U, ∃ y ∈ K, y.val ≤ x.val + n ∧ x.val ≤ y.val + n

variable {I G T U K : Finset (Fin L)} {a : ℕ}

theorem detached_low (hi : I.Nonempty) (hit : I ⊆ T)
    (ht : PV.IsIval T) (htg : T ⊆ G)
    (hk : PV.IsIval K) (hkt : ¬ (K ∩ T).Nonempty) (hku : ShellDistance U K (3*a))
    (hm : Margin I T (8*a-1)) (hp : 1 ≤ a)
    (hx : (U ∩ lowZone I G).Nonempty) :
    (∀ y ∈ U, ∀ z ∈ I, y < z) ∧ markedCells (lowMark I T) U ≤ 3*a := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨hxu,hxe⟩ := Finset.mem_inter.mp hx
  obtain ⟨-,hxg,hxl⟩ := Finset.mem_filter.mp hxe
  obtain ⟨k,hk',hkx,-⟩ := hku x hxu
  have hleft (z : Fin L) (hz : z ∈ I) : k < z := by
    have h := hxl z hz
    rcases hm x (fun hh => hxg (htg hh)) with h' | h' <;> have := h' z hz <;> omega
  have hkL (y : Fin L) (hy : y ∈ K) (z : Fin L) (hz : z ∈ I) : y < z :=
    lt_of_not_ge (fun h => hkt ⟨z,Finset.mem_inter.mpr
      ⟨hk k y z hk' hy (hleft z hz).le h,hit hz⟩⟩)
  constructor
  · intro y hy z hz
    obtain ⟨v,hv,-,hvy⟩ := hku y hy
    have h := hkL v hv z hz
    have hv' : v ∉ T := fun h => hkt ⟨v,Finset.mem_inter.mpr ⟨hv,h⟩⟩
    rcases hm v hv' with h' | h' <;> have := h' z hz <;> omega
  let S := U ∩ lowMark I T
  change S.card ≤ 3*a
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h,Finset.card_empty]
    exact Nat.zero_le _
  let w := K.max' ⟨k,hk'⟩
  have hw : w ∈ K := Finset.max'_mem _ _
  let v := S.max' h
  have hv : v ∈ S := Finset.max'_mem _ _
  have hsub : S ⊆ Finset.Ioc w v := by
    intro y hy
    obtain ⟨z,hz⟩ := hi
    have hyt := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).1
    exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge fun h' => hkt ⟨w,
      Finset.mem_inter.mpr ⟨hw,ht y z w hyt (hit hz) h' (hkL w hw z hz).le⟩⟩,Finset.le_max' _ _ hy⟩
  obtain ⟨r,hr,-,hrv⟩ := hku v (Finset.mem_inter.mp hv).1
  have hle : r ≤ w := Finset.le_max' _ _ hr
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fin.card_Ioc]
  omega

theorem detached_high (hi : I.Nonempty) (hit : I ⊆ T)
    (ht : PV.IsIval T) (htg : T ⊆ G)
    (hk : PV.IsIval K) (hkt : ¬ (K ∩ T).Nonempty) (hku : ShellDistance U K (3*a))
    (hm : Margin I T (8*a-1)) (hp : 1 ≤ a)
    (hx : (U ∩ highZone I G).Nonempty) :
    (∀ y ∈ U, ∀ z ∈ I, z < y) ∧ markedCells (highMark I T) U ≤ 3*a := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨hxu,hxe⟩ := Finset.mem_inter.mp hx
  obtain ⟨-,hxg,hxl⟩ := Finset.mem_filter.mp hxe
  obtain ⟨k,hk',-,hkx⟩ := hku x hxu
  have hright (z : Fin L) (hz : z ∈ I) : z < k := by
    have h := hxl z hz
    rcases hm x (fun hh => hxg (htg hh)) with h' | h' <;> have := h' z hz <;> omega
  have hkR (y : Fin L) (hy : y ∈ K) (z : Fin L) (hz : z ∈ I) : z < y :=
    lt_of_not_ge (fun h => hkt ⟨z,Finset.mem_inter.mpr
      ⟨hk y k z hy hk' h (hright z hz).le,hit hz⟩⟩)
  constructor
  · intro y hy z hz
    obtain ⟨v,hv,hvy,-⟩ := hku y hy
    have h := hkR v hv z hz
    have hv' : v ∉ T := fun h => hkt ⟨v,Finset.mem_inter.mpr ⟨hv,h⟩⟩
    rcases hm v hv' with h' | h' <;> have := h' z hz <;> omega
  let S := U ∩ highMark I T
  change S.card ≤ 3*a
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h,Finset.card_empty]
    exact Nat.zero_le _
  let w := K.min' ⟨k,hk'⟩
  have hw : w ∈ K := Finset.min'_mem _ _
  let v := S.min' h
  have hv : v ∈ S := Finset.min'_mem _ _
  have hsub : S ⊆ Finset.Ico v w := by
    intro y hy
    obtain ⟨z,hz⟩ := hi
    have hyt := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).1
    exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hy,lt_of_not_ge fun h' => hkt ⟨w,
      Finset.mem_inter.mpr ⟨hw,ht z y w (hit hz) hyt (hkR w hw z hz).le h'⟩⟩⟩
  obtain ⟨r,hr,hrv,-⟩ := hku v (Finset.mem_inter.mp hv).1
  have hle : w ≤ r := Finset.min'_le _ _ hr
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fin.card_Ico]
  omega

end QATests
