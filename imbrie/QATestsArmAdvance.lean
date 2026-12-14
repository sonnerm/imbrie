import imbrie.QATestsArmExpose
import imbrie.QATestsArmRebook
import imbrie.QATestsArmSpan
import imbrie.QATestsEnds

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX

variable {L : ℕ}

variable {X Y : Partition L} {I T G : Finset (Fin Y.n)} {R : Finset (Fin X.n) → ℕ → Prop}
    {A K U : Finset (Fin X.n)} {a b c d : ℕ}

def MarginsValid (I T G : Finset (Fin L)) (a b : ℕ) : Prop :=
  I.Nonempty ∧ I ⊆ T ∧ PV.IsIval T ∧ T ⊆ G ∧ PV.IsIval G ∧ Margin I T (8*a-1) ∧
    1 ≤ a ∧ 5*b ≤ 9*a ∧ a ≤ b

def GuardBalance (X Y : Partition L) (R : Finset (Fin X.n) → ℕ → Prop)
    (I T G : Finset (Fin Y.n)) (b : ℕ) (A : Finset (Fin X.n)) (d : ℕ) : Prop :=
  AtRelease X Y R (lowZone I G) (highZone I G) G
    (markedCells (lowMark I T)) (markedCells (highMark I T)) b A d

theorem arm_advance (h : X.Refines Y) (hv : MarginsValid I T G a b)
    (hia : I ⊆ X.rebook Y A) (ha : PV.IsIval A)
    (hu : PV.IsIval U) (ho : (U ∩ A).Nonempty)
    (hc : U.card ≤ 3*c) (hk : PV.IsIval (X.rebook Y K))
    (hku : ShellDistance (X.rebook Y U) (X.rebook Y K) (3*a))
    (hcore : (X.rebook Y K ∩ T).Nonempty → K ⊆ earlierZone X Y G)
    (htrim : ∀ E, BeyondGuard E (earlierZone X Y G) → (U ∩ E).Nonempty →
      K ⊆ earlierZone X Y G → ∃ V ⊆ U, PV.IsIval V ∧ (V ∩ earlierZone X Y G).Nonempty ∧
      U ∩ E ⊆ V ∧ R V b)
    (hpaid : R U (max b (c+a)))
    (hR : ∀ K ⊆ A, ∀ k, R K k → (U ∩ K).Nonempty → R (U ∪ K) (c+k))
    (hs : GuardBalance X Y R I T G b A d) :
    GuardBalance X Y R I T G b (U ∪ A) (c+d) := by
  obtain ⟨hi,hit,ht,htg,hg,hm,hp,hb,hba⟩ := hv
  have hga : (A ∩ earlierZone X Y G).Nonempty := by
    obtain ⟨x,hx⟩ := hi
    exact (earlier_meets h).mpr ⟨x,Finset.mem_inter.mpr ⟨hia hx,htg (hit hx)⟩⟩
  have ha' : X.IsBooking (U ∪ A) :=
    ⟨(ho.mono Finset.inter_subset_left).mono Finset.subset_union_left,ival_union hu ha ho⟩
  have hiv : PV.IsIval (X.rebook Y (U ∪ A)) := (X.rebook_isBooking ha').2
  have hi' : I ⊆ X.rebook Y (U ∪ A) :=
    hia.trans (X.rebook_mono Y Finset.subset_union_right)
  let f := markedCells (lowMark I T) ∘ X.rebook Y
  let g := markedCells (highMark I T) ∘ X.rebook Y
  have hsum : f U + g U ≤ 3*c :=
    (marks_cost hi T (X.rebook Y U)).trans
      ((Finset.card_le_card Finset.sdiff_subset).trans ((X.card_rebook_le h U).trans hc))
  have hf : f (U ∪ A) ≤ f U + f A := by
    unfold f
    simp only [Function.comp_apply,union_rebook]
    exact marked_union _ _ _
  have hg' : g (U ∪ A) ≤ g U + g A := by
    unfold g
    simp only [Function.comp_apply,union_rebook]
    exact marked_union _ _ _
  have hl (E : Finset (Fin Y.n)) (hx : (U ∩ earlierZone X Y E).Nonempty) :
      (X.rebook Y (U ∪ A) ∩ E).Nonempty :=
    (earlier_meets h).mp (hx.mono (Finset.inter_subset_inter
      Finset.subset_union_left (Finset.Subset.refl _)))
  refine balance_advance hs hg' hsum ?_ ?_
  · exact side_step (earlier_separated (low_separated hi (hit.trans htg) hg)) ha hga hu ho
      hf ((Nat.le_add_right _ _).trans hsum) (fun hx => low_span hi hi' hiv htg hm hp (hl _ hx)) hb hba hp hR
      (expose_low h hi hit ht htg hg hk hku hm hp hcore htrim hpaid)
  exact side_step (earlier_separated (high_separated hi (hit.trans htg) hg)) ha hga hu ho
    hg' ((Nat.le_add_left _ _).trans hsum) (fun hx => high_span hi hi' hiv htg hm hp (hl _ hx)) hb hba hp hR
    (expose_high h hi hit ht htg hg hk hku hm hp hcore htrim hpaid)

end QATests
