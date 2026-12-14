import imbrie.QAEncoderBilling

/-! # The charge is additive through a word -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Fees
variable {L n m k : ℕ} {p : Launch.Path} {f : Frame L} {a : QPBXTC.CLEx L}

theorem Certificate.weaken {s M : ℕ} (h : Certificate f k p a m) (hs : k ≤ s)
    (hm : m ≤ M) : Certificate f s p a M := by
  obtain ⟨D,ht,hc⟩ := h
  exact ⟨D,ht.mono Subset.rfl hs,hc.trans hm⟩

theorem opaque_cert (f : Frame L) (k : ℕ) (p : Launch.Path) (e : QPBXTC.CEx L) (m : ℕ) :
    Certificate f k p (.opq e) m := by
  refine ⟨∅,⟨(fun _ h => by cases h),?_⟩,by simp [price]⟩
  rintro (_ | ⟨_,_⟩) b h
  · rw [Launch.atC_nil] at h
    cases h
    exact fun _ h => by cases h
  · simp [Launch.atC] at h

theorem unary_cert {u : QPBXT.UKind L} {S z z'}
    (h : Certificate f k (p ++ [0]) a m) (hu : ∀ x, ¬ Sides.inert x u → Born f p k x) :
    Certificate f k p (.un u S z z' a) m := by
  obtain ⟨D,ht,hc⟩ := h
  refine ⟨D,⟨ht.1,?_⟩,hc⟩
  rintro (_ | ⟨_ | i,r⟩) b hb
  · rw [Launch.atC_nil] at hb
    cases hb
    rw [List.append_nil]
    exact fun q hq x z hi hn => (hu x hn).paid (ht.1 q hq) hi
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using ht.2 r b hb
  · cases hb

theorem combined (D : Bill) (B : Finset ℤ) :
    price (D ∪ {(p,B)}) ≤ price D + B.card := by
  simpa only [price,sum_singleton] using add_price D {(p,B)}

theorem Factor.use (h : Factor f k p a m) (r : Launch.Path) :
    ∃ D, Proof f D k p a ∧ price D ≤ m ∧
      ∀ q x z, r <+: p → Target f k q → Input f q x z → Sides.Moving x a →
      ¬ Sides.Visible (Vision.sights f.X f.τ.toL x) p → Paid f D r q x z := by
  obtain ⟨D,B,hp,hs,hb⟩ := h
  exact ⟨_,hp.mono (subset_union_left (s₂ := {(r,B)})) le_rfl,(combined D B).trans hb,
    fun _ _ _ hr ht hi hm hn => hs.paid hr ht hi hm hn
      (mem_union_right _ (mem_singleton_self _))⟩

theorem word_cert {c S₀ z₀ z₀' S z z'} {as : Fin n → QPBXTC.CLEx L} {M : Fin n → ℕ}
    (h : Factor f k (p ++ [0]) a m)
    (hs : ∀ i : Fin n, Factor f k (p ++ [i.val+1]) (as i) (M i)) :
    Certificate f k p (.word c S₀ z₀ z₀' a n S z z' as) (m + ∑ i, M i) := by
  obtain ⟨D,hd,hm,hp⟩ := h.use p
  choose E he hx hw using fun i => (hs i).use p
  let T := D ∪ univ.biUnion E
  have hd' : D ⊆ T := subset_union_left
  have he' (i : Fin n) : E i ⊆ T := (subset_biUnion_of_mem E (mem_univ i)).trans subset_union_right
  let b := QPBXTC.CLEx.word c S₀ z₀ z₀' a n S z z' as
  have ht : ∀ q ∈ Launch.addresses b p, Target f k q := by
    intro q hq
    simp only [b,Launch.addresses] at hq
    rcases mem_union.mp hq with hq | hq
    · exact hd.1 q hq
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      exact (he i).1 q hi
  refine ⟨T,⟨ht,?_⟩,(add_price _ _).trans (Nat.add_le_add hm
    ((collect_price E).trans (sum_le_sum fun i _ => hx i)))⟩
  rintro (_ | ⟨_ | i,r⟩) b' hb
  · rw [Launch.atC_nil] at hb
    cases hb
    rw [List.append_nil]
    intro q hq x z hi hc
    by_contra hn
    apply hc
    intro i _
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hm
      by_contra hv
      exact hn ((hp q x z (List.prefix_append _ _) (ht q hq) hi hm hv).mono hd')
    · intro hm
      by_contra hv
      exact hn ((hw j q x z (List.prefix_append _ _) (ht q hq) hi hm hv).mono (he' j))
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      (hd.mono hd' le_rfl).2 r b' hb
  · rw [Launch.atC] at hb
    split at hb
    · rename_i hi
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        ((he ⟨i,hi⟩).mono (he' _) le_rfl).2 r b' hb
    · cases hb

end QAEncoder.Fees
