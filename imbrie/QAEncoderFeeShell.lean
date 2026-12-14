import imbrie.QAEncoderFeeWords

/-! # A shell can change only a site changed by its principal -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Fees
variable {L n m k : ℕ} {p : Launch.Path} {f : Frame L} {a : QPBXTC.CLEx L}
variable {σ : QPBXT.SInfo L} {c : ℝ} {κ : Config L → Config L → ℝ}
variable {S₀ : Finset (Fin L)} {z₀ z₀' : Config L} {nums : Fin n → QPBXTC.NumD L}
variable {S : Fin n → Finset (Fin L)} {z z' : Fin n → Config L} {as : Fin n → QPBXTC.CLEx L}

theorem motion {x : Fin L} (h : Sides.Moving x (.shell σ c κ S₀ z₀ z₀' a n nums S z z' as)) :
    Sides.Moving x a := by
  obtain ⟨y,hy,he⟩ := QPBXBitsGeo.mem_img'.mp h
  obtain ⟨u,v,huv,hn⟩ := (mem_filter.mp hy).2
  by_contra hh
  have eq (s t : Config L) (hst : s y ≠ t y) : a.lEvalC s t = 0 := by
    by_contra ht
    exact hh (QPBXBitsGeo.mem_img'.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,s,t,ht,hst⟩,he⟩)
  apply huv
  simp [QPBXTC.CLEx.lEvalC,QPBXMono.shellHom,PX.antisym,
    QPBXBlk.cmp_apply,eq u v hn,eq v u hn.symm]

def Principal (f : Frame L) (k : ℕ) (p : Launch.Path) (a : QPBXTC.CLEx L) (m : ℕ) : Prop :=
  ∃ D B, Proof f D k p a ∧ Sight f k p a B ∧ price D + 2 * B.card ≤ m

def Connector (f : Frame L) (k : ℕ) (p : Launch.Path) (a : QPBXTC.CLEx L) (m : ℕ) : Prop :=
  Target f k p ∧ Certificate f k p a m

theorem shell_factor {M : Fin n → ℕ}
    (h : Principal f k (p ++ [0,0]) a m)
    (hs : ∀ i : Fin n, Connector f k (p ++ [i.val+1]) (as i) (M i)) :
    Factor f k p (.shell σ c κ S₀ z₀ z₀' a n nums S z z' as) (m + ∑ i, M i) := by
  obtain ⟨D,B,hd,hb,hm⟩ := h
  choose E he hx using fun i => (hs i).2
  let T := D ∪ {(p,B)} ∪ univ.biUnion E
  have hd' : D ⊆ T := subset_union_left.trans subset_union_left
  have he' (i : Fin n) : E i ⊆ T := (subset_biUnion_of_mem E (mem_univ i)).trans subset_union_right
  let b := QPBXTC.CLEx.shell σ c κ S₀ z₀ z₀' a n nums S z z' as
  have ht : ∀ q ∈ Launch.addresses b p, Target f k q := by
    intro q hq
    simp only [b,Launch.addresses] at hq
    rcases mem_union.mp hq with hq | hq
    · exact hd.1 q hq
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      rcases mem_insert.mp hi with rfl | hi
      · exact (hs i).1
      · exact (he i).1 q hi
  refine ⟨T,B,⟨ht,?_⟩,?_,?_⟩
  · rintro (_ | ⟨_ | i,r⟩) b' hh
    · rw [Launch.atC_nil] at hh
      cases hh
      rw [List.append_nil]
      intro q hq x z hi hc
      by_contra hn
      apply hc
      intro _ hm
      by_contra hv
      exact hn (hb.paid (List.prefix_append _ _) (ht q hq) hi hm hv
        (mem_union_left _ (mem_union_right _ (mem_singleton_self _))))
    · rcases r with _ | ⟨_ | _,r⟩
      · cases hh
      · simpa only [List.append_assoc,List.cons_append,List.nil_append] using
          (hd.mono hd' le_rfl).2 r b' hh
      · cases hh
    · rw [Launch.atC] at hh
      split at hh
      · rename_i hi
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using
          ((he ⟨i,hi⟩).mono (he' _) le_rfl).2 r b' hh
      · cases hh
  · intro x h
    rcases hb x (motion h) with ⟨q,hq,hp⟩ | hh | hh
    · exact Or.inl ⟨q,hq,(List.prefix_append _ _).trans hp⟩
    · exact Or.inr (Or.inl (hh.up (List.prefix_append _ _)))
    · exact Or.inr (Or.inr hh)
  · have he := (collect_price E).trans (sum_le_sum fun i _ => hx i)
    have hh : price T ≤ price D + B.card + ∑ i, M i :=
      (add_price _ _).trans (Nat.add_le_add (combined D B) he)
    omega

end QAEncoder.Fees
