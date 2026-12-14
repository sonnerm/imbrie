import imbrie.QAEncoderBits

/-! # Composition of event sequences in actual visit order

Each factor only requires agreement on the sites of its own labels. The
edge order includes contacts of the larger reaches. Thus every visit
starts with the configuration selected by the physical product history.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL

namespace QAEncoder.Trace
variable {L m : ℕ} {U W : Finset ℤ} {p u v : Config L} {r : Label}

private theorem concatenate {ks : List (Fin m)} (hp : ks.Perm (List.finRange m))
    {f : Fin m → Tape} (d : Fin m → Config L)
    (h : ∀ i, let t := QPBXT.flipSet r (bits U (∑ j, if ks.idxOf j < ks.idxOf i then d j else 0))
      Clean (f i) t (QPBXT.flipSet t (bits U (d i)))) :
    Clean (ks.flatMap f) r (QPBXT.flipSet r (bits U (∑ j, d j))) := by
  have hd := hp.nodup_iff.mpr (List.nodup_finRange m)
  have hall : ks.toFinset = univ := by
    ext j
    simp [hp.mem_iff]
  suffices ∀ left right : List (Fin m), ks = left ++ right →
      Clean (right.flatMap f) (QPBXT.flipSet r (bits U (∑ j ∈ left.toFinset, d j)))
        (QPBXT.flipSet r (bits U (∑ j, d j))) by
    simpa [bits_zero, QPBXEncFChk.flipSet_empty] using this [] ks rfl
  intro left right
  induction right generalizing left with
  | nil =>
    intro he
    rw [List.append_nil] at he
    subst left
    rw [hall]
    exact Eq.refl _
  | cons i tail ih =>
    intro he
    have hn : i ∉ left := by
      rw [he] at hd
      exact fun h' => (List.nodup_append.mp hd).2.2 i h' i List.mem_cons_self rfl
    have hi : ks.idxOf i = left.length := by
      rw [he, List.idxOf_append_of_notMem hn]
      simp
    have hpref : left <+: ks := ⟨_, he.symm⟩
    have hs : (∑ j, if ks.idxOf j < ks.idxOf i then d j else 0) = ∑ j ∈ left.toFinset, d j := by
      rw [← sum_filter, show univ.filter (fun j => ks.idxOf j < ks.idxOf i) = left.toFinset by
        ext j; simp [hi, hpref.mem_iff_idxOf_lt_length]]
    have hi' := h i
    rw [hs] at hi'
    have ht := ih (left ++ [i]) (by simpa [List.append_assoc] using he)
    have hk : (left ++ [i]).toFinset = insert i left.toFinset := by ext; simp
    rw [hk, sum_insert (by simpa using hn), add_comm (d i), ← transport_add] at ht
    rw [List.flatMap_cons]
    exact hi'.append ht

theorem realizes_schedule {R : Fin (m+1) → Thread.Route L} {sd : ℕ → Bool}
    {a b : Fin (m+1) → Config L} (hh : Thread.History R univ u v sd a b)
    (V : Fin (m+1) → Finset ℤ) (anc : Fin (m+1) → ℤ)
    {f : Fin (m+1) → Tape} (D : Fin (m+1) → Finset ℤ)
    (hD : ∀ i, D i ⊆ W) (hv : ∀ i, D i ⊆ V i) (hu : W ⊆ U)
    (hstay : ∀ j (x : Fin L), (x.val : ℤ) ∈ U → (x.val : ℤ) ∉ V j → b j x = a j x)
    (hf : ∀ i, Realizes U (D i) p (a i) (b i) (f i)) :
    Realizes U W p u v ((QPBXEncF.topoF (QPBXEncFInj.edgeW sd V) anc).flatMap f) := by
  intro r hr
  have ha : v - u = ∑ i, (b i - a i) := by rw [← hh.after]; abel
  rw [ha]
  refine concatenate (U := U) (r := r) (f := f)
    (QPBXEncFOps.topoF_perm (QPBXEncFInj.edgeW sd V) anc)
    (fun i => b i - a i) ?_
  intro i t
  apply hf i
  intro x hx
  have hw := hD i hx
  have he := hh.visit V anc i x (hv i hx) (fun j => hstay j x (hu hw))
  rw [← he]
  exact hr.shift hu _ x hw

theorem slots_reach (U : Finset ℤ) : ∀ a : QPBXT.LEx L, QPBXEncF.usubF a ⊆ QPBXEncF.reachF U a
  | .opq _ => empty_subset _
  | .un _ _ _ _ a => fun _ hz => mem_union_left _ ((mem_union.mp hz).elim
      (fun h => mem_union_left _ h) (fun h => mem_union_right _ (slots_reach U a h)))
  | .word _ _ _ _ a _ _ _ _ as => by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact mem_union_left _ ((mem_union.mp hz).elim (fun h => mem_union_left _ h)
        (fun h => mem_union_right _ (slots_reach U a h)))
    · obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,(mem_union.mp hz).elim
        (fun h => mem_union_left _ h) (fun h => mem_union_right _ (slots_reach U (as i) h))⟩)

end QAEncoder.Trace
