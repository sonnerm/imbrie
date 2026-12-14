import imbrie.PXStrong

/-! # PX · graded finiteness of the weak and strong outputs (work order, items GF) -/

noncomputable section
open scoped Classical

namespace PX

variable {L : ℕ} (P : Params)

instance : Finite Weak.SeedKind :=
  Finite.of_injective (fun k : Weak.SeedKind => match k with
    | .unsel => (0 : Fin 5) | .diag => 1 | .off => 2 | .res => 3 | .long => 4)
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- Records of grade at most `p` are finitely many. -/
theorem State.finite_grade_le (X : State L) (hX : X.GradedFinite) (p : ℕ) :
    Set.Finite {i | (X.ord.entry i).grade ≤ p} := by
  have : {i | (X.ord.entry i).grade ≤ p} ⊆ ⋃ q ∈ (Finset.range (p + 1) : Set ℕ),
      {i | (X.ord.entry i).grade = q} := by
    intro i hi
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    exact ⟨_, by simpa [Nat.lt_succ_iff] using hi, rfl⟩
  exact (Set.Finite.biUnion (Finset.range (p + 1)).finite_toSet fun q _ => hX q).subset this

theorem Weak.gradedFinite_inter (X : State L) (hX : X.GradedFinite) :
    (Weak.interState P X).GradedFinite := by
  intro p
  -- seeds of grade at most `p`
  have hseed : Set.Finite {s : Weak.Seed P X | (X.ord.entry s.1.1).grade ≤ p} := by
    have hf : Set.Finite ({i | (X.ord.entry i).grade ≤ p} ×ˢ (Set.univ : Set Weak.SeedKind)) :=
      (State.finite_grade_le X hX p).prod (Set.toFinite _)
    refine (hf.preimage (f := fun s : Weak.Seed P X => s.1) Subtype.val_injective.injOn).subset ?_
    intro s hs
    exact ⟨hs, Set.mem_univ _⟩
  have hword : Set.Finite {w : Weak.Word P X | Weak.wGrade P X w = p} := by
    -- words of length `m` with seed grade at most `p`
    have hm : ∀ m : ℕ, Set.Finite {x : {w : Weak.Seed P X × (Fin m → Weak.AccIx P X) //
        1 ≤ m ∧ Weak.Retained P X w.1 w.2} | (X.ord.entry x.1.1.1.1).grade ≤ p} := by
      intro m
      have hf : Set.Finite ({s : Weak.Seed P X | (X.ord.entry s.1.1).grade ≤ p} ×ˢ
          (Set.univ : Set (Fin m → Weak.AccIx P X))) := hseed.prod (Set.toFinite _)
      refine (hf.preimage (f := fun x : {w : Weak.Seed P X × (Fin m → Weak.AccIx P X) //
        1 ≤ m ∧ Weak.Retained P X w.1 w.2} => x.1) Subtype.val_injective.injOn).subset ?_
      intro x hx
      exact ⟨hx, Set.mem_univ _⟩
    have hsub : {w : Weak.Word P X | Weak.wGrade P X w = p} ⊆
        ⋃ m ∈ (Finset.range (p + 1) : Set ℕ),
          (Sigma.mk m) '' {x : {w : Weak.Seed P X × (Fin m → Weak.AccIx P X) //
            1 ≤ m ∧ Weak.Retained P X w.1 w.2} | (X.ord.entry x.1.1.1.1).grade ≤ p} := by
      rintro ⟨m, x⟩ hw
      simp only [Set.mem_ofPred_eq] at hw
      have hge : m ≤ Weak.wGrade P X ⟨m, x⟩ := by
        unfold Weak.wGrade
        have h1 : ∀ i : Fin m, 1 ≤ Weak.tGrade P X (x.1.2 i).1.1 (x.1.2 i).1.2 := by
          intro i
          obtain ⟨hret⟩ : Nonempty (Weak.Retained P X x.1.1 x.1.2) := ⟨x.2.2⟩
          have hne : (Weak.tBook X (x.1.2 i).1.1 (x.1.2 i).1.2).Nonempty := by
            obtain ⟨c, hc⟩ := x.2.2 i
            exact ⟨c, (Finset.mem_inter.1 hc).1⟩
          have hmem := (x.1.2 i).2
          simp only [Weak.accSet, Finset.mem_biUnion, Finset.mem_image] at hmem
          obtain ⟨i0, _, t0, ht0, heq⟩ := hmem
          have hacc : Weak.Accepted P X i0 t0 := (Finset.mem_filter.1 ht0).2
          have hx1 : (x.1.2 i).1 = (i0, t0) := heq.symm
          have hcard : (1 : ℝ) ≤ ((X.part.phys (Weak.tBook X i0 t0)).card : ℝ) := by
            have hb : (Weak.tBook X (x.1.2 i).1.1 (x.1.2 i).1.2) = Weak.tBook X i0 t0 := by
              rw [hx1]
            rw [← hb] at *
            exact_mod_cast (X.part.phys_nonempty hne).card_pos
          by_contra hlt
          have h0 : Weak.tGrade P X (x.1.2 i).1.1 (x.1.2 i).1.2 = 0 := by omega
          have h0' : Weak.tGrade P X i0 t0 = 0 := by rw [← h0, hx1]
          have := hacc
          unfold Weak.Accepted at this
          rw [h0'] at this
          simp at this
          have : (1 : ℝ) ≤ 0 := le_trans hcard (by simpa using this)
          norm_num at this
        calc m = ∑ _i : Fin m, 1 := by simp
          _ ≤ ∑ i : Fin m, Weak.tGrade P X (x.1.2 i).1.1 (x.1.2 i).1.2 :=
              Finset.sum_le_sum fun i _ => h1 i
          _ ≤ _ := by simp
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
      refine ⟨m, by omega, x, ?_, rfl⟩
      have hw' : (X.ord.entry x.1.1.1.1).grade +
          ∑ i : Fin m, Weak.tGrade P X (x.1.2 i).1.1 (x.1.2 i).1.2 = p := hw
      show (X.ord.entry x.1.1.1.1).grade ≤ p
      omega
    exact (Set.Finite.biUnion (Finset.range (p + 1)).finite_toSet
      fun m _ => (hm m).image _).subset hsub
  have hleft : Set.Finite {i : {i // i ∉ Weak.sel P X} | (X.ord.entry i.1).grade = p} :=
    ((hX p).preimage (f := fun i : {i // i ∉ Weak.sel P X} => i.1)
      Subtype.val_injective.injOn)
  have := (hleft.image Sum.inl).union (hword.image Sum.inr)
  refine this.subset ?_
  rintro (i | w) hi
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨w, hi, rfl⟩

theorem StrongData.gradedFinite_out {I : Inter L} (s : StrongData I) (hI : I.st.GradedFinite) :
    s.out.GradedFinite := fun p => hI p

theorem Weak.sel_eq (X : State L) (hX : X.GradedFinite) (i : X.ord.idx) :
    i ∈ Weak.sel P X ↔ i ∈ Weak.selSet P X := by
  have hfin : (Weak.selSet P X).Finite := by
    refine (State.finite_grade_le X hX (P.b X.k)).subset ?_
    intro i hi
    exact (le_of_lt hi.2)
  unfold Weak.sel
  simp [hfin]

end PX
