import imbrie.QATestsArmDistance
import imbrie.QATestsArmEvent
import imbrie.QATestsArmExterior

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ}

variable {X Y : Partition L} {I T G : Finset (Fin Y.n)} {R : Finset (Fin X.n) → ℕ → Prop}
    {K U : Finset (Fin X.n)} {a b c : ℕ}

theorem expose_low
    (h : X.Refines Y) (hi : I.Nonempty) (hit : I ⊆ T)
    (ht : PV.IsIval T) (htg : T ⊆ G) (hg : PV.IsIval G)
    (hk : PV.IsIval (X.rebook Y K))
    (hku : ShellDistance (X.rebook Y U) (X.rebook Y K) (3*a))
    (hm : Margin I T (8*a-1)) (hp : 1 ≤ a)
    (hcore : (X.rebook Y K ∩ T).Nonempty → K ⊆ earlierZone X Y G)
    (htrim : ∀ E, BeyondGuard E (earlierZone X Y G) → (U ∩ E).Nonempty →
      K ⊆ earlierZone X Y G → ∃ V ⊆ U, PV.IsIval V ∧ (V ∩ earlierZone X Y G).Nonempty ∧
      U ∩ E ⊆ V ∧ R V b)
    (hpaid : R U (max b (c+a)))
    (hx : (U ∩ earlierZone X Y (lowZone I G)).Nonempty) :
    Exposure R (earlierZone X Y (lowZone I G)) (earlierZone X Y (highZone I G))
      (earlierZone X Y G) (markedCells (lowMark I T) ∘ X.rebook Y)
      (markedCells (highMark I T) ∘ X.rebook Y) a b U c := by
  by_cases hkt : (X.rebook Y K ∩ T).Nonempty
  · exact Or.inr (Or.inl (htrim _ (earlier_separated (low_separated hi (hit.trans htg) hg))
      hx (hcore hkt)))
  obtain ⟨hside,hw⟩ := detached_low hi hit ht htg hk hkt hku hm hp ((earlier_meets h).mp hx)
  obtain ⟨hd,hf,hout⟩ := far_low (T := T) (G := G) h hi hside
  by_cases hh : (U ∩ earlierZone X Y G).Nonempty
  · exact Or.inr (Or.inr ⟨hd,hf,hh,hpaid,hw⟩)
  exact Or.inl ⟨hout hh,hd,hf⟩

theorem expose_high
    (h : X.Refines Y) (hi : I.Nonempty) (hit : I ⊆ T)
    (ht : PV.IsIval T) (htg : T ⊆ G) (hg : PV.IsIval G)
    (hk : PV.IsIval (X.rebook Y K))
    (hku : ShellDistance (X.rebook Y U) (X.rebook Y K) (3*a))
    (hm : Margin I T (8*a-1)) (hp : 1 ≤ a)
    (hcore : (X.rebook Y K ∩ T).Nonempty → K ⊆ earlierZone X Y G)
    (htrim : ∀ E, BeyondGuard E (earlierZone X Y G) → (U ∩ E).Nonempty →
      K ⊆ earlierZone X Y G → ∃ V ⊆ U, PV.IsIval V ∧ (V ∩ earlierZone X Y G).Nonempty ∧
      U ∩ E ⊆ V ∧ R V b)
    (hpaid : R U (max b (c+a)))
    (hx : (U ∩ earlierZone X Y (highZone I G)).Nonempty) :
    Exposure R (earlierZone X Y (highZone I G)) (earlierZone X Y (lowZone I G))
      (earlierZone X Y G) (markedCells (highMark I T) ∘ X.rebook Y)
      (markedCells (lowMark I T) ∘ X.rebook Y) a b U c := by
  by_cases hkt : (X.rebook Y K ∩ T).Nonempty
  · exact Or.inr (Or.inl (htrim _ (earlier_separated (high_separated hi (hit.trans htg) hg))
      hx (hcore hkt)))
  obtain ⟨hside,hw⟩ := detached_high hi hit ht htg hk hkt hku hm hp ((earlier_meets h).mp hx)
  obtain ⟨hd,hf,hout⟩ := far_high (T := T) (G := G) h hi hside
  by_cases hh : (U ∩ earlierZone X Y G).Nonempty
  · exact Or.inr (Or.inr ⟨hd,hf,hh,hpaid,hw⟩)
  exact Or.inl ⟨hout hh,hd,hf⟩

end QATests
