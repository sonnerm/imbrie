import imbrie.QAEncoderFlatGood

/-! Assembly of words and shells. Their seed and factors are treated
independently, including when the seed has already been packed. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset PX

namespace QAEncoder.Flat
variable {L n : ℕ} {B : Finset (Fin L)} {X : State L} {a τ : QPBXTC.CLEx L} {p : Launch.Path}

private theorem empty_sub {A D : Finset ℤ} (h : A ⊆ D) (he : D = ∅) : A = ∅ :=
  Finset.subset_empty.mp (he ▸ h)

theorem word {c : ℝ} {e : QPBXTC.CEx L} {sh : Fin n → QPBXTC.CEx L}
    (hno : ∀ V, e ≠ .leaf .ref V) (he : Safe X B e) (hc : ∀ i, Safe X B (sh i)) :
    Safe X B (.word c e n sh) := by
  have hk (cut) (k : ℕ) : (QPBXTC.stdPlanC cut).kidSites (.word c e n sh) k = ∅ := by
    cases e with
    | leaf l V => cases l <;> first | rfl | exact (hno _ rfl).elim
    | _ => rfl
  refine ⟨Monomial.word hno he.supported (fun i => (hc i).supported),?_,?_⟩
  · intro cut τ hτ ht
    obtain ⟨_,b,_,_,bs,_,hb,_,hs,rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
    simp only [QPBXTC.CLEx.toL,QPBXEncF.usubF,hk,QPBXBitsGeo.img_empty,empty_union] at ht
    refine ⟨hk _ _,he.quiet cut b hb (empty_sub subset_union_left ht),fun i => ⟨hk _ _,?_⟩⟩
    exact (hc i).quiet cut _ (hs i)
      (empty_sub ((subset_biUnion_of_mem (fun j => QPBXEncF.usubF (bs j).toL) (mem_univ i)).trans subset_union_right) ht)
  · intro cut τ hτ r p hp
    obtain ⟨_,b,_,_,bs,_,hb,_,hs,rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
    have h₀ := he.good cut b hb r (p ++ [0]) (by rw [Launch.atC_append p _ _ hp,Launch.atC,Launch.atC_nil])
    have hi (i) := (hc i).good cut _ (hs i) r (p ++ [i.val+1])
      (by simp only [Launch.atC_append p _ _ hp,Launch.atC,i.isLt,↓reduceDIte,Launch.atC_nil])
    refine ⟨⟨h₀.clear,fun i => (hi i).clear⟩,?_,?_⟩
    · intro q hq
      rw [slim,QPBXTC.CLEx.toL,QR3P.ply_conjPos,mem_union,mem_biUnion] at hq
      rcases hq with hq | ⟨i,_,hq⟩
      · exact h₀.cover _ hq
      · exact (hi i).cover _ hq
    · intro U
      simp only [slim,QPBXTC.CLEx.toL,QREBAnc.reachC,hk,QPBXBitsGeo.img_empty,empty_union]
      exact union_subset (h₀.reach _) (biUnion_subset.mpr fun i _ => (hi i).reach _)

theorem joined {σ : QPBXT.SInfo L} {c κ z₀ z₀' nums z z'} {as : Fin n → QPBXTC.CLEx L}
    (hs : σ.S ⊆ B)
    (h₀ : Good X B τ a (p ++ [0,0]))
    (hi : ∀ i, Good X B τ (as i) (p ++ [i.val+1])) :
    Good X B τ (.shell σ c κ σ.S z₀ z₀' a n nums (fun _ => ∅) z z' as) p := by
  refine ⟨⟨h₀.clear,fun i => (hi i).clear⟩,?_,?_⟩
  · intro q hq
    simp only [QPBXTC.CLEx.toL,QR3P.ply_conjPos,empty_union,mem_union,mem_biUnion,List.append_assoc] at hq
    rcases hq with hq | ⟨i,_,hq⟩
    · exact h₀.cover _ hq
    · exact (hi i).cover _ hq
  · intro U
    simp only [QPBXTC.CLEx.toL,QREBAnc.reachC,QPBXBitsGeo.img_empty,empty_union,union_empty,List.append_assoc]
    exact union_subset (union_subset (image_mono hs) (h₀.reach _))
      (biUnion_subset.mpr fun i _ => (hi i).reach _)

theorem window {σ : QPBXT.SInfo L} {c κ} {e : QPBXTC.CEx L} {nums : Fin n → QPBXTC.NumD L}
    {cs : Fin n → QPBXTC.CEx L} (hs : σ.S ⊆ B) (hn : (QPBXT.img σ.S).Nonempty)
    (hm : Monomial.Safe B (.shell σ c κ e n nums cs))
    (he : Safe X B e) (hc : ∀ i, Safe X B (cs i)) :
    Safe X B (.shell σ c κ e n nums cs) := by
  refine ⟨hm,?_,?_⟩
  · intro cut τ hτ ht
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
    exact (hn.ne_empty (empty_sub (subset_union_left.trans
      (subset_union_right.trans subset_union_left)) ht)).elim
  · intro cut τ hτ r p hp
    obtain ⟨_,b,_,_,bs,_,hb,_,hbs,rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
    have h₀ := he.good cut b hb r (p ++ [0,0]) (by rw [Launch.atC_append p _ _ hp,Launch.atC,Launch.atC_nil])
    have hi (i) := (hc i).good cut _ (hbs i) r (p ++ [i.val+1])
      (by simp only [Launch.atC_append p _ _ hp,Launch.atC,i.isLt,↓reduceDIte,Launch.atC_nil])
    exact joined hs h₀ hi

end QAEncoder.Flat
