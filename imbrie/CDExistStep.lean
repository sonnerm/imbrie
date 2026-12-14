import imbrie.CDExistRepl

/-! Destinations, the step and the induction over stages. -/

noncomputable section
namespace ImbrieModel.CD
open Finset

theorem Tree.Same.trans' {a b c : Object} (h : Tree.Same a b) (k : Tree.Same b c) :
    Tree.Same a c :=
  ⟨h.lo.trans k.lo, h.hi.trans k.hi, h.mass.trans k.mass, h.wait.trans k.wait⟩

theorem Params.A_pos' (M : Params) : 0 < M.A := by
  have hqpp : 0 < M.qp ^ M.p := Real.rpow_pos_of_pos (by linarith [M.one_le_qp]) _
  have hq0 : 0 < M.A / M.qp ^ M.p := by linarith [M.hG, M.hd, M.hHd, M.hAq]
  exact (div_pos_iff_of_pos_right hqpp).mp hq0

theorem Object.gap_self' (x : Object) : x.gap x = 0 := by
  have := x.ordered
  unfold Object.gap PR.gapI
  omega

theorem Apart.symm' {x y : Object} (h : Apart x y) : Apart y x := by
  unfold Apart at *; omega

theorem Apart.of_inside {x y z : Object} (h : Apart x y) (hz : Inside z y) : Apart x z := by
  unfold Apart Inside at *; omega

section Step
variable {M : Params} {occ : Key → Prop} {n : ℕ} {st : St} {cert : Object → Tree ID}
variable (I : Inv M occ n st cert) (D : StageData M occ n st)
include I D

/-! ### Destinations -/

theorem root_valid_same {P : Plan Unit'} (hP : P ∈ D.plans) :
    (D.rootTree cert P).Valid M.toGeometry ∧ Tree.Same (D.rootTree cert P).obj (P.eval uobj) := by
  have hS : (ghost cert P).atoms ⊆ inputs st cert D.seeds := ghost_atoms I D hP
  have h := Plan.exact_root_on (ghost cert P) (g := M.toGeometry) (old := Tree.obj)
    (ghost_legal I D hP) (ghost cert P).atoms subset_rfl (D.R cert)
    ⟨fun i hi => repl_valid I D (hS hi),
     fun i hi j hj => repl_separated I D (hS hi) (hS hj),
     fun i hi => repl_confined I D hP hi⟩
    (fun i hi => repl_initial I D (hS hi))
  exact ⟨h.1, h.2.trans' (ghost_same I D hP)⟩

theorem root_built {P : Plan Unit'} (hP : P ∈ D.plans) :
    Tree.Built {x | ∃ t ∈ (ghost cert P).atoms, x = D.R cert t} (D.rootTree cert P) := by
  have _ := And.intro I hP
  exact Tree.replay_built (ghost cert P) (↑(ghost cert P).atoms) (fun i hi => hi) (D.R cert)
    {x | ∃ t ∈ (ghost cert P).atoms, x = D.R cert t}
    (fun i hi => Tree.Built.base ⟨i, hi, rfl⟩) _ (Plan.first_mem _)

theorem eval_injective {P P' : Plan Unit'} (hP : P ∈ D.plans) (hP' : P' ∈ D.plans)
    (h : P.eval uobj = P'.eval uobj) : P = P' := by
  have _ := I
  by_contra hne
  cases hw : (P.eval uobj).wait
  · have hw' : (P'.eval uobj).wait = false := by rw [← h]; exact hw
    obtain ⟨u, hu0⟩ := Plan.eval_processed P uobj hw
    obtain ⟨u', hu0'⟩ := Plan.eval_processed P' uobj hw'
    have hu : u ∈ units st D.seeds := D.inside _ hP (by rw [hu0]; simp [Plan.atoms])
    have hu' : u' ∈ units st D.seeds := D.inside _ hP' (by rw [hu0']; simp [Plan.atoms])
    have h1 : (uobj u).wait = false := by rw [hu0] at hw; exact hw
    have h2 : (uobj u').wait = false := by rw [hu0'] at hw'; exact hw'
    have h3 : uobj u = uobj u' := by rw [hu0, hu0'] at h; exact h
    have huu : u = u' := by
      cases u with
      | inr s =>
        simp only [units, mem_union, mem_image] at hu
        rcases hu with ⟨r, _, hr⟩ | ⟨s', hs, hs'⟩
        · cases hr
        · cases hs'
          have := (D.seed_ok _ hs).wait
          simp only [uobj] at h1; rw [this] at h1; cases h1
      | inl r =>
        cases u' with
        | inr s' =>
          simp only [units, mem_union, mem_image] at hu'
          rcases hu' with ⟨r, _, hr⟩ | ⟨s'', hs, hs'⟩
          · cases hr
          · cases hs'
            have := (D.seed_ok _ hs).wait
            simp only [uobj] at h2; rw [this] at h2; cases h2
        | inl r' => simpa [uobj] using h3
    subst huu
    exact hne (D.unique P hP P' hP' u (by rw [hu0]; simp [Plan.atoms])
      (by rw [hu0']; simp [Plan.atoms]))
  · have := D.stable P hP P' hP' hne ⟨hw, by rw [← h]; exact hw⟩
    rw [← h, Object.gap_self'] at this
    have h0 : 0 ≤ M.A * ((P.eval uobj).mass : ℝ) ^ M.p :=
      mul_nonneg M.A_pos'.le (Real.rpow_nonneg (by simp) _)
    simp at this
    linarith

theorem newCert_cases {x : Object} (hx : x ∈ (nextSt M n st D.plans D.out).roots) :
    (∃ P ∈ eligPlans M n D.plans, x = D.out P ∧
        D.newCert cert x = .birth x (D.rootTree cert P)) ∨
      (∃ P ∈ D.plans, ¬ Eligible M n (P.eval uobj) ∧ x = P.eval uobj ∧
        x ∈ survivors M n D.plans D.out ∧ D.newCert cert x = D.rootTree cert P) := by
  simp only [nextSt, mem_union] at hx
  rcases hx with hs | hb
  · have hs' := hs
    simp only [survivors, mem_filter, mem_image] at hs'
    obtain ⟨⟨P, hPf, hPx⟩, hin⟩ := hs'
    right
    refine ⟨P, hPf.1, hPf.2, hPx.symm, hs, ?_⟩
    unfold StageData.newCert
    have h1 : ¬ ∃ P₁ ∈ eligPlans M n D.plans, D.out P₁ = x := by
      rintro ⟨P₁, hP₁, he⟩
      exact hin (D.out P₁) (mem_image.mpr ⟨P₁, hP₁, rfl⟩) (by rw [he]; exact ⟨le_rfl, le_rfl⟩)
    simp only [h1, ↓reduceDIte]
    have h2 : ∃ P ∈ D.plans, ¬ Eligible M n (P.eval uobj) ∧ P.eval uobj = x :=
      ⟨P, hPf.1, hPf.2, hPx⟩
    simp only [h2, ↓reduceDIte]
    have hc := h2.choose_spec
    rw [eval_injective I D hc.1 hPf.1 (hc.2.2.trans hPx.symm)]
  · simp only [bornCores, mem_image] at hb
    obtain ⟨P, hP, rfl⟩ := hb
    left
    refine ⟨P, hP, rfl, ?_⟩
    unfold StageData.newCert
    have h1 : ∃ P₁ ∈ eligPlans M n D.plans, D.out P₁ = D.out P := ⟨P, hP, rfl⟩
    simp only [h1, ↓reduceDIte]
    have hs := h1.choose_spec
    have hch : h1.choose = P := by
      by_contra hne
      have hap := D.born_apart _ hs.1 P hP hne
      rw [hs.2] at hap
      unfold Apart at hap
      have := (D.out P).ordered
      omega
    rw [hch]

omit I in
theorem wait_unit {P : Plan Unit'} (hP : P ∈ D.plans) (w : (P.eval uobj).wait = true) :
    ∃ u ∈ units st D.seeds, (uobj u).wait = true ∧ (uobj u).mass ≤ (P.eval uobj).mass := by
  obtain ⟨u, hu, hw⟩ := Plan.eval_wait P uobj (D.legal P hP) w
  exact ⟨u, D.inside P hP hu, hw, (Plan.eval_represents P uobj u hu).mass⟩

theorem unit_floor {u : Unit'} (hu : u ∈ units st D.seeds) (w : (uobj u).wait = true) :
    (∀ k, n = k + 1 → M.a k < (uobj u).mass) ∧ (n = 0 → M.a n < (uobj u).mass) := by
  simp only [units, mem_union, mem_image] at hu
  rcases hu with ⟨r, hr, rfl⟩ | ⟨s, hs, rfl⟩
  · refine ⟨fun k hk => I.floor_wait r hr w k hk, fun h0 => ?_⟩
    have := I.empty0 h0
    rw [this] at hr
    simp at hr
  · have hso := D.seed_ok s hs
    have hm : M.a (n + 1) ≤ (uobj (Sum.inr s)).mass := by
      simp only [uobj, Object.mass]
      rw [← hso.req]
      exact le_max_right _ _
    have hlt : M.a n < M.a (n + 1) := M.mono (Nat.lt_succ_self n)
    refine ⟨fun k hk => ?_, fun _ => lt_of_lt_of_le hlt hm⟩
    have : M.a k ≤ M.a n := M.mono.monotone (by omega)
    exact lt_of_le_of_lt this (lt_of_lt_of_le hlt hm)

theorem plan_floor {P : Plan Unit'} (hP : P ∈ D.plans) (w : (P.eval uobj).wait = true) :
    (∀ k, n = k + 1 → M.a k < (P.eval uobj).mass) ∧ (n = 0 → M.a n < (P.eval uobj).mass) := by
  obtain ⟨u, hu, hw, hm⟩ := wait_unit D hP w
  have h := unit_floor I D hu hw
  exact ⟨fun k hk => lt_of_lt_of_le (h.1 k hk) hm, fun h0 => lt_of_lt_of_le (h.2 h0) hm⟩

omit I in
theorem proc_root {P : Plan Unit'} (hP : P ∈ D.plans) (w : (P.eval uobj).wait = false) :
    ∃ r ∈ st.roots, P.eval uobj = r := by
  obtain ⟨u, hu0⟩ := Plan.eval_processed P uobj w
  have hu : u ∈ units st D.seeds := D.inside _ hP (by rw [hu0]; simp [Plan.atoms])
  have h1 : (uobj u).wait = false := by rw [hu0] at w; exact w
  simp only [units, mem_union, mem_image] at hu
  rcases hu with ⟨r, hr, rfl⟩ | ⟨s, hs, rfl⟩
  · exact ⟨r, hr, by rw [hu0]; rfl⟩
  · have := (D.seed_ok s hs).wait
    simp only [uobj] at h1
    rw [this] at h1
    cases h1

theorem rootTree_disj {P P' : Plan Unit'} (hP : P ∈ D.plans) (hP' : P' ∈ D.plans) (ne : P ≠ P') :
    Disjoint (D.rootTree cert P).ids (D.rootTree cert P').ids := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨b, ⟨t, ht, rfl⟩, hb⟩ := (root_built I D hP).ids i hi
  obtain ⟨b', ⟨t', ht', rfl⟩, hb'⟩ := (root_built I D hP').ids i hi'
  exact Finset.disjoint_left.mp (cross_disjoint I D hP hP' ne ht ht') hb hb'

theorem rootTree_owner {P : Plan Unit'} (hP : P ∈ D.plans) {i : ID}
    (hi : i ∈ (D.rootTree cert P).ids) : ∃ j < n + 1, KeyOK M j i.1 ∧ occ i.1 := by
  obtain ⟨b, ⟨t, ht, rfl⟩, hb⟩ := (root_built I D hP).ids i hi
  exact repl_owner I D (ghost_atoms I D hP ht) hb

theorem rootTree_tips {P : Plan Unit'} (hP : P ∈ D.plans) :
    Tree.AllTips (TipOK M (n + 1)) (D.rootTree cert P) := by
  refine (root_built I D hP).allTips ?_
  rintro b ⟨t, ht, rfl⟩
  exact repl_tips I D (ghost_atoms I D hP ht)

theorem ghost_inside {P : Plan Unit'} (hP : P ∈ D.plans) {t : Tree ID}
    (ht : t ∈ (ghost cert P).atoms) : Inside t.obj (P.eval uobj) := by
  have h := Plan.eval_represents (ghost cert P) Tree.obj t ht
  have s := ghost_same I D hP
  exact ⟨by rw [← s.lo]; exact h.lo, by rw [← s.hi]; exact h.hi⟩

theorem surv_frontier {P : Plan Unit'} (hP : P ∈ D.plans) {f : Tree ID}
    (hf : f ∈ (D.rootTree cert P).frontier) (w : f.obj.wait = false) :
    ∃ t ∈ (ghost cert P).atoms, f = D.R cert t ∧ f.obj = t.obj ∧ t ∈ oldAtoms st cert := by
  obtain ⟨b, ⟨t, ht, rfl⟩, hb⟩ := (root_built I D hP).frontier f hf
  obtain ⟨h1, h2, h3⟩ := repl_frontier I D (ghost_atoms I D hP ht) f hb w
  exact ⟨t, ht, h1, h2, h3⟩

theorem step_valid_same {x : Object} (hx : x ∈ (nextSt M n st D.plans D.out).roots) :
    (D.newCert cert x).Valid M.toGeometry ∧ Tree.Same (D.newCert cert x).obj x := by
  rcases newCert_cases I D hx with ⟨P, hPe, rfl, hc⟩ | ⟨P, hP, hne, hxe, hs, hc⟩
  · rw [hc]
    have hP := (mem_filter.mp hPe).1
    have hE := (mem_filter.mp hPe).2
    obtain ⟨hv, hsm⟩ := root_valid_same I D hP
    refine ⟨?_, Tree.same_refl _⟩
    have hw : (D.rootTree cert P).obj.wait = true := hsm.wait.trans hE.2.1
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hE.1; omega⟩
    refine Tree.Valid.birth hv hw (D.born_proc P hPe) ?_ ?_ ?_ ?_
    · rw [hsm.lo]; exact D.born_lo P hPe
    · rw [hsm.hi]; exact D.born_hi P hPe
    · rw [hsm.mass, D.born_tag P hPe]; exact hE.2.2
    · have hfl := (plan_floor I D hP hE.2.1).1 k hk
      have hlen := D.born_len P hPe
      have htag := D.born_tag P hPe
      have han : M.a n = M.a (k + 1) := by rw [hk]
      rw [han] at hlen htag
      rw [hsm.mass]
      exact M.birth_growth hfl hlen htag
  · rw [hc]
    obtain ⟨hv, hsm⟩ := root_valid_same I D hP
    rw [hxe]
    exact ⟨hv, hsm⟩

theorem step_disj : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    ∀ r' ∈ (nextSt M n st D.plans D.out).roots, r ≠ r' →
      Disjoint (D.newCert cert r).ids (D.newCert cert r').ids := by
  intro x hx x' hx' hne
  rcases newCert_cases I D hx with ⟨P, hPe, rfl, hc⟩ | ⟨P, hP, hEl, rfl, hs, hc⟩ <;>
  rcases newCert_cases I D hx' with ⟨P', hPe', rfl, hc'⟩ | ⟨P', hP', hEl', rfl, hs', hc'⟩
  · rw [hc, hc']
    exact rootTree_disj I D (mem_filter.mp hPe).1 (mem_filter.mp hPe').1
      (fun h => hne (by rw [h]))
  · rw [hc, hc']
    exact rootTree_disj I D (mem_filter.mp hPe).1 hP'
      (fun h => hEl' (by subst h; exact (mem_filter.mp hPe).2))
  · rw [hc, hc']
    exact rootTree_disj I D hP (mem_filter.mp hPe').1
      (fun h => hEl (by subst h; exact (mem_filter.mp hPe').2))
  · rw [hc, hc']
    exact rootTree_disj I D hP hP' (fun h => hne (by rw [h]))

theorem step_owners : ∀ r ∈ (nextSt M n st D.plans D.out).roots, ∀ i ∈ (D.newCert cert r).ids,
    ∃ j < n + 1, KeyOK M j i.1 ∧ occ i.1 := by
  intro x hx i hi
  rcases newCert_cases I D hx with ⟨P, hPe, rfl, hc⟩ | ⟨P, hP, hEl, rfl, hs, hc⟩
  · rw [hc] at hi
    exact rootTree_owner I D (mem_filter.mp hPe).1 hi
  · rw [hc] at hi
    exact rootTree_owner I D hP hi

theorem step_tips : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    Tree.AllTips (TipOK M (n + 1)) (D.newCert cert r) := by
  intro x hx
  rcases newCert_cases I D hx with ⟨P, hPe, rfl, hc⟩ | ⟨P, hP, hEl, rfl, hs, hc⟩
  · rw [hc]
    exact rootTree_tips I D (mem_filter.mp hPe).1
  · rw [hc]
    exact rootTree_tips I D hP

theorem step_floor_wait : ∀ r ∈ (nextSt M n st D.plans D.out).roots, r.wait = true →
    ∀ k, n + 1 = k + 1 → M.a k < r.mass := by
  intro x hx w k hk
  rw [show k = n by omega]
  rcases newCert_cases I D hx with ⟨P, hPe, rfl, _⟩ | ⟨P, hP, hne, hxe, _, _⟩
  · rw [D.born_proc P hPe] at w
    cases w
  · subst hxe
    by_cases h0 : n = 0
    · exact (plan_floor I D hP w).2 h0
    · by_contra hlt
      exact hne ⟨h0, w, not_lt.mp hlt⟩

theorem step_floor_proc : ∀ r ∈ (nextSt M n st D.plans D.out).roots, r.wait = false →
    ∀ k, n + 1 = k + 1 → (r.mass : ℝ) ≤ M.G * M.a k := by
  intro x hx w k hk
  rw [show k = n by omega]
  rcases newCert_cases I D hx with ⟨P, hPe, rfl, _⟩ | ⟨P, hP, hne, hxe, _, _⟩
  · exact M.born_mass (D.born_len P hPe) (D.born_tag P hPe)
  · subst hxe
    obtain ⟨r, hr, her⟩ := proc_root D hP w
    rw [her] at w ⊢
    have hn : n ≠ 0 := by
      intro h0
      have := I.empty0 h0
      rw [this] at hr
      simp at hr
    obtain ⟨k', hk'⟩ : ∃ k', n = k' + 1 := ⟨n - 1, by omega⟩
    have h1 := I.floor_proc r hr w k' hk'
    have hmono : (M.a k' : ℝ) ≤ M.a n := by exact_mod_cast M.mono.monotone (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_left hmono (by linarith [M.hG]))

theorem step_apart : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    ∀ r' ∈ (nextSt M n st D.plans D.out).roots,
    ∀ f ∈ (D.newCert cert r).frontier, ∀ f' ∈ (D.newCert cert r').frontier,
    f.obj.wait = false → f'.obj.wait = false → f ≠ f' → Apart f.obj f'.obj := by
  have born_vs_surv : ∀ {P P' : Plan Unit'}, P ∈ eligPlans M n D.plans → P' ∈ D.plans →
      P ≠ P' → P'.eval uobj ∈ survivors M n D.plans D.out → ∀ t' ∈ (ghost cert P').atoms,
      Apart (D.out P) t'.obj := by
    intro P P' hPe hP' hPP hs' t' ht'
    have hin := ghost_inside I D hP' ht'
    have key : Apart (D.out P) (P'.eval uobj) := by
      cases hw : (P'.eval uobj).wait
      · rcases D.born_swallow P hPe P' hP' hPP.symm hw with h | h
        · exact h
        · exact absurd h ((mem_filter.mp hs').2 (D.out P) (mem_image.mpr ⟨P, hPe, rfl⟩))
      · exact D.born_wait P hPe P' hP' hPP.symm hw
    exact key.of_inside hin
  intro x hx x' hx' f hf f' hf' w w' hne
  rcases newCert_cases I D hx with ⟨P, hPe, rfl, hc⟩ | ⟨P, hP, hEl, rfl, hs, hc⟩ <;>
  rcases newCert_cases I D hx' with ⟨P', hPe', rfl, hc'⟩ | ⟨P', hP', hEl', rfl, hs', hc'⟩
  · rw [hc, Tree.frontier_birth, mem_singleton] at hf
    rw [hc', Tree.frontier_birth, mem_singleton] at hf'
    subst hf hf'
    by_cases hPP : P = P'
    · subst hPP
      exact absurd rfl hne
    · exact D.born_apart P hPe P' hPe' hPP
  · rw [hc, Tree.frontier_birth, mem_singleton] at hf
    rw [hc'] at hf'
    subst hf
    obtain ⟨t', ht', _, hfo, _⟩ := surv_frontier I D hP' hf' w'
    rw [hfo]
    exact born_vs_surv hPe hP' (fun h => hEl' (by subst h; exact (mem_filter.mp hPe).2)) hs' t' ht'
  · rw [hc', Tree.frontier_birth, mem_singleton] at hf'
    rw [hc] at hf
    subst hf'
    obtain ⟨t, ht, _, hfo, _⟩ := surv_frontier I D hP hf w
    rw [hfo]
    exact (born_vs_surv hPe' hP (fun h => hEl (by subst h; exact (mem_filter.mp hPe').2)) hs t ht).symm'
  · rw [hc] at hf
    rw [hc'] at hf'
    obtain ⟨t, ht, hRt, hfo, hold⟩ := surv_frontier I D hP hf w
    obtain ⟨t', ht', hRt', hfo', hold'⟩ := surv_frontier I D hP' hf' w'
    have htt : t ≠ t' := by
      rintro rfl
      exact hne (hRt.trans hRt'.symm)
    obtain ⟨r, hr, htr⟩ := mem_biUnion.mp hold
    obtain ⟨r', hr', htr'⟩ := mem_biUnion.mp hold'
    rw [hfo, hfo']
    exact I.apart r hr r' hr' t htr t' htr' (by rw [← hfo]; exact w) (by rw [← hfo']; exact w') htt

/-- **One stage preserves the forest invariant.** -/
theorem step_inv : Inv M occ (n + 1) (nextSt M n st D.plans D.out) (D.newCert cert) where
  empty0 h := absurd h (Nat.succ_ne_zero n)
  valid _ hx := (step_valid_same I D hx).1
  same _ hx := (step_valid_same I D hx).2
  disj := step_disj I D
  owners := step_owners I D
  tips := step_tips I D
  floor_wait := step_floor_wait I D
  floor_proc := step_floor_proc I D
  apart := step_apart I D

end Step

/-- **Existence (paper C)**: after every finite run of the machine, every operational root
has a valid certificate tree with the root's interval, mass and type, distinct roots have
disjoint leaf identities, and every leaf owner is a retained key of an earlier stage. -/
theorem exists_forest {M : Params} {occ : Key → Prop} {n : ℕ} {st : St}
    (h : Reachable M occ n st) : ∃ cert, Inv M occ n st cert := by
  induction h with
  | zero =>
    have hempty : ∀ {α : Type} {P : Prop} {x : α}, x ∈ (∅ : Finset α) → P :=
      fun h => absurd h (notMem_empty _)
    refine ⟨fun _ => .tip ⟨((0, 0, 0), none), ⟨0, 0, le_rfl, 0, true⟩, 1⟩,
      ⟨fun _ => rfl, fun _ => hempty, fun _ => hempty, fun _ => hempty, fun _ => hempty,
       fun _ => hempty, fun _ => hempty, fun _ => hempty, fun _ => hempty⟩⟩
  | step _ hs ih =>
    obtain ⟨cert, I⟩ := ih
    obtain ⟨D, rfl⟩ := hs
    exact ⟨_, step_inv I D⟩

end ImbrieModel.CD
