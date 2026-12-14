import imbrie.QATestsArmBalance
import imbrie.QATestsBranch
import imbrie.QATestsCombineArms
import imbrie.QATestsSplitSeed

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QATests

open PX PX.PW

variable {L : ℕ}


theorem side_extract {R : Finset (Fin L) → ℕ → Prop} {E G A : Finset (Fin L)}
    {f : Finset (Fin L) → ℕ} {b p : ℕ} (h : SideBudget R E G f b A p) :
    ∃ U ⊆ A, A ∩ E ⊆ U ∧ ∃ q, 3*q ≤ p ∧
      (U.Nonempty → (U ∩ G).Nonempty ∧ b ≤ q ∧ R U q) := by
  rcases h with ⟨he,-⟩ | ⟨K,hk,hm,he,q,hb,hq,hr⟩
  · exact ⟨∅,Finset.empty_subset _,he.subset,0,Nat.zero_le _,fun h => absurd h Finset.not_nonempty_empty⟩
  exact ⟨K,hk,he,q,hq,fun _ => ⟨hm,hb,hr⟩⟩

variable {X X' : Partition L} {A E D G U : Finset (Fin X.n)} {Y : GState L}
    {b d : ℕ} {f g : Finset (Fin X.n) → ℕ}

theorem phys_meets (h : (U ∩ G).Nonempty) : (X.phys U ∩ X.phys G).Nonempty := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨hu,hg⟩ := Finset.mem_inter.mp hc
  obtain ⟨x,hx⟩ := X.cell_nonempty c
  exact ⟨x,Finset.mem_inter.mpr ⟨X.cell_subset_phys hu hx,X.cell_subset_phys hg hx⟩⟩

theorem balance_close (h : ArmBalance (fun K q => Lifted X Y.st q K) E D G f g b A d)
    (hsub : A ⊆ E ∪ D ∪ G) (hexit : ¬ A ⊆ G)
    (step : GData Y) (hr : X'.Refines step.part) (hs : Y.st.part.Refines step.part)
    (hc : ∀ x ∈ X.phys G, X.phys G ⊆ X'.cell (X'.cellOf x)) :
    Pieces X' step.out.st b d (X.rebook X' A) := by
  obtain ⟨p,q,hpq,hp,hq⟩ := h
  obtain ⟨V,hv,he,k,hk,hk'⟩ := side_extract hp
  obtain ⟨W,hw,hd,l,hl,hl'⟩ := side_extract hq
  have hu : V ∪ W ⊆ A := Finset.union_subset hv hw
  have hcov : A ⊆ V ∪ W ∪ G := by
    intro x hx
    rcases Finset.mem_union.mp (hsub hx) with he' | hg
    · refine Finset.mem_union_left _ ?_
      rcases Finset.mem_union.mp he' with h | h
      · exact Finset.mem_union_left _ (he (Finset.mem_inter.mpr ⟨hx,h⟩))
      exact Finset.mem_union_right _ (hd (Finset.mem_inter.mpr ⟨hx,h⟩))
    exact Finset.mem_union_right _ hg
  have hn : (V ∪ W).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hexit
    exact ⟨x,(Finset.mem_union.mp (hcov hx)).resolve_right hx'⟩
  have hm : (X.phys (V ∪ W) ∩ X.phys G).Nonempty := by
    apply phys_meets
    rcases Finset.union_nonempty.mp hn with h | h
    · obtain ⟨x,hx⟩ := (hk' h).1
      obtain ⟨hx,hg⟩ := Finset.mem_inter.mp hx
      exact ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx,hg⟩⟩
    obtain ⟨x,hx⟩ := (hl' h).1
    obtain ⟨hx,hg⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx,hg⟩⟩
  have hcov' := X.phys_mono hcov
  rw [Partition.phys_union] at hcov'
  have heq : X.rebook X' (V ∪ W) = X.rebook X' A :=
    branch_meeting X' (X.phys_mono hu) hcov' hm hc
  rw [← heq]
  by_cases h : V.Nonempty
  · obtain ⟨hv',hbk,hk''⟩ := hk' h
    have h1 := lifted_rebook step hk'' hr hs
    by_cases h' : W.Nonempty
    · obtain ⟨hw',hbl,hl''⟩ := hl' h'
      have ho := meet_collapsed hc (phys_meets hv') (phys_meets hw')
      exact Or.inr ⟨k,l,hbk,hbl,by omega,_,_,ho,union_rebook X X' V W,h1,
        lifted_rebook step hl'' hr hs⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp h',Finset.union_empty]
    exact Or.inl (fun k hk => h1 k (by omega))
  have h' := (Finset.union_nonempty.mp hn).resolve_left h
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.empty_union]
  have h2 := lifted_rebook step (hl' h').2.2 hr hs
  exact Or.inl (fun k hk => h2 k (by omega))

end QATests
