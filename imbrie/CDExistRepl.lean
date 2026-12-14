import imbrie.CDExist

/-! Replacement lemmas for the forest induction. -/

noncomputable section
namespace ImbrieModel.CD

section Step
variable {M : Params} {occ : Key → Prop} {n : ℕ} {st : St} {cert : Object → Tree ID}
variable (I : Inv M occ n st cert) (D : StageData M occ n st)
include I D

/-! ### Replacements -/

omit I D in
theorem cutAction_core_wait {α : Type*} [DecidableEq α] {owner : α → Key} {packet : Finset Key}
    {t : Tree α} {e : Key} (h : cutAction owner packet t = .core e) : t.obj.wait = false := by
  unfold cutAction at h
  split at h
  · split at h <;> simp_all
  · simp at h

omit I in
theorem input_cases {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) :
    (∃ r ∈ st.roots, t ∈ (cert r).frontier) ∨ ∃ s ∈ D.seeds, t = seedTree s := by
  unfold inputs at ht
  rcases Finset.mem_union.mp ht with h | h
  · left
    unfold oldAtoms at h
    obtain ⟨r, hr, hf⟩ := Finset.mem_biUnion.mp h
    exact ⟨r, hr, hf⟩
  · right
    obtain ⟨s, hs, e⟩ := Finset.mem_image.mp h
    exact ⟨s, hs, e.symm⟩

theorem old_of_action {t : Tree ID} (ht : t ∈ inputs st cert D.seeds)
    (h : ∀ e, action D.retained t ≠ .fresh e) : ∃ r ∈ st.roots, t ∈ (cert r).frontier := by
  rcases input_cases D ht with h' | ⟨s, hs, rfl⟩
  · exact h'
  · exact absurd (action_seed I D hs) (h _)

theorem old_action_eq {r : Object} (hr : r ∈ st.roots) {t : Tree ID} (ht : t ∈ (cert r).frontier) :
    action D.retained t = cutAction Prod.fst D.retained t := by
  simp [action, seedKey_old I D hr ht]

omit I in
theorem piece_spec {e : Key} {x : Object} (hx : x ∈ pieces st cert D.retained D.seeds e) :
    ∃ t' ∈ inputs st cert D.seeds, action D.retained t' = .fresh e ∧ t'.obj = x := by
  unfold pieces at hx
  obtain ⟨t', h, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
  exact ⟨t', h1, h2, rfl⟩

omit I in
theorem mem_pieces {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) {e : Key}
    (he : action D.retained t = .fresh e) : t.obj ∈ pieces st cert D.retained D.seeds e := by
  unfold pieces
  exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, he⟩, rfl⟩

omit I in
theorem scale_eq {e : Key} (he : e ∈ D.retained) : scale e = M.a n := (D.key_ok e he).1.scale

omit I in
theorem one_le_scale {e : Key} (he : e ∈ D.retained) : 1 ≤ scale e := by
  rw [scale_eq D he]; exact M.a0.trans (M.mono.monotone (Nat.zero_le n))

theorem pieces_halo {e : Key} :
    ∀ x ∈ pieces st cert D.retained D.seeds e, InHalo x e (M.H * M.a n) := by
  intro x hx
  obtain ⟨t', ht', ha', rfl⟩ := piece_spec D hx
  exact (fresh_piece I D ht' ha').2.2.1

theorem R_shape {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) :
    (action D.retained t = .keep ∧ D.R cert t = t ∧ ∃ r ∈ st.roots, t ∈ (cert r).frontier) ∨
    (∃ e, e ∈ D.retained ∧ action D.retained t = .fresh e ∧
      D.R cert t = freshTip M n (pieces st cert D.retained D.seeds) e) ∨
    (∃ e, e ∈ D.retained ∧ action D.retained t = .core e ∧
      D.R cert t = .tip ⟨(e, some (t.obj.lo, t.obj.hi)), t.obj, t.obj.mass⟩ ∧
      t.obj.wait = false ∧ ∃ r ∈ st.roots, t ∈ (cert r).frontier) := by
  cases h : action D.retained t with
  | keep =>
    left
    exact ⟨rfl, by simp [StageData.R, repl, h], old_of_action I D ht (by simp [h])⟩
  | fresh e =>
    right; left
    exact ⟨e, (fresh_piece I D ht h).1, rfl, by simp [StageData.R, repl, h]⟩
  | core e =>
    right; right
    obtain ⟨r, hr, hf⟩ := old_of_action I D ht (by simp [h])
    have hc := old_action_eq I D hr hf
    rw [h] at hc
    exact ⟨e, (cutAction_source (Or.inr hc.symm)).1, rfl, by simp [StageData.R, repl, h],
      cutAction_core_wait hc.symm, r, hr, hf⟩

theorem old_key_ne {r : Object} (hr : r ∈ st.roots) {t : Tree ID} (ht : t ∈ (cert r).frontier)
    {e : Key} (he : e ∈ D.retained) {i : ID} (hi : i ∈ t.ids) : i.1 ≠ e := by
  intro h
  obtain ⟨j, hj, kj, _⟩ := old_owner I D hr ht hi
  have k1 := kj.scale
  have k2 := (D.key_ok e he).1.scale
  rw [h] at k1
  have : M.a j = M.a n := k1.symm.trans k2
  exact absurd (M.mono.injective this) (by omega)

theorem sep_cases {t t' : Tree ID} (ht : t ∈ inputs st cert D.seeds)
    (ht' : t' ∈ inputs st cert D.seeds) :
    (∃ e, action D.retained t = .fresh e ∧ action D.retained t' = .fresh e) ∨ t = t' ∨
      Disjoint (D.R cert t).ids (D.R cert t').ids := by
  have keepdisj : ∀ {r : Object}, r ∈ st.roots → ∀ {u : Tree ID}, u ∈ (cert r).frontier →
      ∀ {e : Key}, e ∈ D.retained → ∀ {i : ID}, i.1 = e → Disjoint u.ids {i} := by
    intro r hr u hu e he i hi
    refine Finset.disjoint_singleton_right.mpr (fun h => ?_)
    exact old_key_ne I D hr hu he h hi
  rcases R_shape I D ht with ⟨hk, hR, r, hr, hf⟩ | ⟨e, he, ha, hR⟩ | ⟨e, he, ha, hR, hw, r, hr, hf⟩ <;>
  rcases R_shape I D ht' with ⟨hk', hR', r', hr', hf'⟩ | ⟨e', he', ha', hR'⟩ |
    ⟨e', he', ha', hR', hw', r', hr', hf'⟩
  · -- keep keep
    by_cases heq : t = t'
    · exact Or.inr (Or.inl heq)
    · right; right
      rw [hR, hR']
      by_cases hrr : r = r'
      · subst hrr
        exact (I.valid r hr).frontier_disjoint t hf t' hf' heq
      · exact ((I.disj r hr r' hr' hrr)).mono (Tree.frontier_ids _ t hf) (Tree.frontier_ids _ t' hf')
  · right; right
    rw [hR, hR']
    exact keepdisj hr hf he' (i := (e', none)) rfl
  · right; right
    rw [hR, hR']
    exact keepdisj hr hf he' (i := (e', some (t'.obj.lo, t'.obj.hi))) rfl
  · right; right
    rw [hR, hR']
    exact (keepdisj hr' hf' he (i := (e, none)) rfl).symm
  · by_cases hee : e = e'
    · subst hee; exact Or.inl ⟨e, ha, ha'⟩
    · right; right
      rw [hR, hR']
      simp [freshTip, Tree.ids, hee]
  · right; right
    rw [hR, hR']
    simp [freshTip, Tree.ids]
  · right; right
    rw [hR, hR']
    exact (keepdisj hr' hf' he (i := (e, some (t.obj.lo, t.obj.hi))) rfl).symm
  · right; right
    rw [hR, hR']
    simp [freshTip, Tree.ids]
  · by_cases heq : t = t'
    · exact Or.inr (Or.inl heq)
    · right; right
      rw [hR, hR']
      have ap := I.apart r hr r' hr' t hf t' hf' hw hw' heq
      simp only [Tree.ids, Finset.disjoint_singleton]
      intro h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨_, h1, h2⟩ := h
      unfold Apart at ap
      have := t.obj.ordered
      have := t'.obj.ordered
      omega

theorem repl_valid {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) :
    (D.R cert t).Valid M.toGeometry := by
  rcases R_shape I D ht with ⟨hk, hR, r, hr, hf⟩ | ⟨e, he, ha, hR⟩ | ⟨e, he, ha, hR, hw, r, hr, hf⟩
  · rw [hR]; exact (I.valid r hr).frontier_valid t hf
  · rw [hR]
    have fp := fresh_piece I D ht ha
    have hne : (pieces st cert D.retained D.seeds e).Nonempty := ⟨_, mem_pieces D ht ha⟩
    have hpc := pieces_halo I D (e := e)
    have hsz := M.fresh_size (D.key_ok e he).1
      (hullOf_halo hne (b := M.a (n + 1)) hpc) (hullOf_req _ _)
    refine Tree.Valid.tip _ (one_le_scale D he) ?_
    simp only [hullOf_wait, ite_true]
    rw [scale_eq D he]
    exact hsz
  · rw [hR]
    refine Tree.Valid.tip _ t.obj.mass_pos ?_
    simp [hw]

theorem repl_initial {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) :
    (D.R cert t).obj.Represents t.obj := by
  rcases R_shape I D ht with ⟨hk, hR, r, hr, hf⟩ | ⟨e, he, ha, hR⟩ | ⟨e, he, ha, hR, hw, r, hr, hf⟩
  · rw [hR]; exact Object.Represents.refl _
  · rw [hR]
    exact hullOf_covers (mem_pieces D ht ha) (fresh_piece I D ht ha).2.2.2
  · rw [hR]; exact Object.Represents.refl _

theorem repl_confined {P : Plan Unit'} (hP : P ∈ D.plans) {t : Tree ID}
    (ht : t ∈ (ghost cert P).atoms) :
    ((ghost cert P).eval Tree.obj).Represents (D.R cert t).obj := by
  have ti := ghost_atoms I D hP ht
  have base := (ghost cert P).eval_represents Tree.obj t ht
  rcases R_shape I D ti with ⟨hk, hR, r, hr, hf⟩ | ⟨e, he, ha, hR⟩ | ⟨e, he, ha, hR, hw, r, hr, hf⟩
  · rw [hR]; exact base
  · rw [hR]
    have s1 := ghost_same I D hP
    have fd := fresh_dest I D hP ht ha
    have hne : (pieces st cert D.retained D.seeds e).Nonempty := ⟨_, mem_pieces D ti ha⟩
    have inside : ∀ x ∈ pieces st cert D.retained D.seeds e,
        ((ghost cert P).eval Tree.obj).Represents x := by
      intro x hx
      obtain ⟨t', ht', ha', rfl⟩ := piece_spec D hx
      obtain ⟨P'', hP'', hm⟩ := input_in_plan I D ht'
      have := same_dest I D hP'' hP hm ht ha' ha
      subst this
      exact (ghost cert P'').eval_represents Tree.obj t' hm
    obtain ⟨s0, hs0, hs0e⟩ := D.seeded e he
    have i0 : seedTree s0 ∈ inputs st cert D.seeds :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s0, hs0, rfl⟩)
    obtain ⟨P0, hP0, hm0⟩ := input_in_plan I D i0
    have a0 := action_seed I D hs0
    rw [hs0e] at a0
    have := same_dest I D hP0 hP hm0 ht a0 ha
    subst this
    have r0 := (ghost cert P0).eval_represents Tree.obj _ hm0
    have hreq := (D.seed_ok s0 hs0).req
    have hm : M.a (n + 1) ≤ ((ghost cert P0).eval Tree.obj).mass := by
      have h1 := r0.mass
      have h2 : s0.2.req ≤ s0.2.mass := le_max_right _ _
      simp only [seedTree, Tree.obj] at h1
      omega
    exact covers_hullOf hne (by rw [s1.wait]; exact fd.1) hm inside
  · rw [hR]; exact base

theorem repl_separated {t t' : Tree ID} (ht : t ∈ inputs st cert D.seeds)
    (ht' : t' ∈ inputs st cert D.seeds) :
    D.R cert t = D.R cert t' ∨ Disjoint (D.R cert t).ids (D.R cert t').ids := by
  rcases sep_cases I D ht ht' with ⟨e, ha, ha'⟩ | rfl | h
  · left
    have h1 : D.R cert t = freshTip M n (pieces st cert D.retained D.seeds) e := by
      simp [StageData.R, repl, ha]
    have h2 : D.R cert t' = freshTip M n (pieces st cert D.retained D.seeds) e := by
      simp [StageData.R, repl, ha']
    rw [h1, h2]
  · left; rfl
  · right; exact h

theorem cross_disjoint {P P' : Plan Unit'} (hP : P ∈ D.plans) (hP' : P' ∈ D.plans) (ne : P ≠ P')
    {t t' : Tree ID} (ht : t ∈ (ghost cert P).atoms) (ht' : t' ∈ (ghost cert P').atoms) :
    Disjoint (D.R cert t).ids (D.R cert t').ids := by
  have ti := ghost_atoms I D hP ht
  have ti' := ghost_atoms I D hP' ht'
  rcases sep_cases I D ti ti' with ⟨e, ha, ha'⟩ | rfl | h
  · exact absurd (same_dest I D hP hP' ht ht' ha ha') ne
  · exact absurd (input_unique I D hP hP' ht ht') ne
  · exact h

theorem repl_owner {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) {i : ID}
    (hi : i ∈ (D.R cert t).ids) : ∃ j < n + 1, KeyOK M j i.1 ∧ occ i.1 := by
  rcases R_shape I D ht with ⟨hk, hR, r, hr, hf⟩ | ⟨e, he, ha, hR⟩ | ⟨e, he, ha, hR, hw, r, hr, hf⟩
  · rw [hR] at hi
    obtain ⟨j, hj, h⟩ := old_owner I D hr hf hi
    exact ⟨j, by omega, h⟩
  · rw [hR] at hi
    simp only [freshTip, Tree.ids, Finset.mem_singleton] at hi
    rw [hi]
    exact ⟨n, Nat.lt_succ_self n, (D.key_ok e he).1, (D.key_ok e he).2⟩
  · rw [hR] at hi
    simp only [Tree.ids, Finset.mem_singleton] at hi
    rw [hi]
    exact ⟨n, Nat.lt_succ_self n, (D.key_ok e he).1, (D.key_ok e he).2⟩

theorem repl_tips {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) :
    Tree.AllTips (TipOK M (n + 1)) (D.R cert t) := by
  rcases R_shape I D ht with ⟨hk, hR, r, hr, hf⟩ | ⟨e, he, ha, hR⟩ | ⟨e, he, ha, hR, hw, r, hr, hf⟩
  · rw [hR]
    refine Tree.allTips_mono (fun tp h => ?_) (Tree.frontier_allTips (I.tips r hr) t hf)
    exact ⟨fun w => let ⟨a, b, c⟩ := h.1 w; ⟨a, b, c.trans (M.mono.monotone (Nat.le_succ n))⟩,
      h.2⟩
  · rw [hR]
    have hne : (pieces st cert D.retained D.seeds e).Nonempty := ⟨_, mem_pieces D ht ha⟩
    refine ⟨fun _ => ⟨rfl, ?_, by simp⟩, fun h => by simp at h⟩
    show InHalo _ e (M.H * ((scale e : ℕ) : ℝ))
    rw [scale_eq D he]
    exact hullOf_halo hne (pieces_halo I D)
  · rw [hR]
    exact ⟨fun h => by simp [hw] at h, fun _ => rfl⟩

theorem repl_frontier {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) :
    ∀ f ∈ (D.R cert t).frontier, f.obj.wait = false →
      f = D.R cert t ∧ f.obj = t.obj ∧ t ∈ oldAtoms st cert := by
  intro f hf0 hw'
  rcases R_shape I D ht with ⟨hk, hR, r, hr, hf⟩ | ⟨e, he, ha, hR⟩ | ⟨e, he, ha, hR, hw, r, hr, hf⟩
  · rw [hR] at hf0 ⊢
    have mem : t ∈ oldAtoms st cert := Finset.mem_biUnion.mpr ⟨r, hr, hf⟩
    rcases Tree.frontier_shape (cert r) t hf with ⟨tp, rfl⟩ | ⟨o, u, rfl⟩
    · rw [Tree.frontier_tip, Finset.mem_singleton] at hf0
      subst hf0; exact ⟨rfl, rfl, mem⟩
    · rw [Tree.frontier_birth, Finset.mem_singleton] at hf0
      subst hf0; exact ⟨rfl, rfl, mem⟩
  · exfalso
    rw [hR] at hf0
    have : f = freshTip M n (pieces st cert D.retained D.seeds) e := Finset.mem_singleton.mp hf0
    subst this
    have hh : (hullOf (pieces st cert D.retained D.seeds e) (M.a (n + 1))).wait = false := hw'
    simp at hh
  · have mem : t ∈ oldAtoms st cert := Finset.mem_biUnion.mpr ⟨r, hr, hf⟩
    rw [hR] at hf0
    have hfr : f = _ := Finset.mem_singleton.mp hf0
    exact ⟨hfr.trans hR.symm, by rw [hfr]; rfl, mem⟩

end Step

end ImbrieModel.CD
