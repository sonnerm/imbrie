import imbrie.CDBudget

/-! # Three more invariants of the forest (needed by the count, paper D)

* `term_apart`: distinct processed terminals anywhere in the forest are disjoint (paper D.4:
  "processed terminal anchors are distinct, including terminals inside uncut historical
  trees").
* `fresh_box`: a fresh leaf meets its owner's box (paper D.4: a fresh anchor "lies in its
  owner's original box").
* `births`: every birth tag is a scale `a k` of an earlier stage, and births nested inside a
  birth have strictly smaller tags (paper D.3: "retained nested births have strictly
  increasing actual scales going upward").

`exists_forest_more` carries them with `Inv` and `Extra` through every run. -/

noncomputable section
namespace ImbrieModel.CD
open Finset

namespace Tree
variable {κ : Type*}

/-- Every birth node of the tree has tag `< r`. -/
def BirthsBelow (r : ℕ) : Tree κ → Prop
  | .tip _ => True
  | .join a b => BirthsBelow r a ∧ BirthsBelow r b
  | .birth out t => out.req < r ∧ BirthsBelow r t

/-- Every birth tag is a scale, and births strictly inside a birth have smaller tags. -/
def BirthOK (M : Params) : Tree κ → Prop
  | .tip _ => True
  | .join a b => BirthOK M a ∧ BirthOK M b
  | .birth out t => (∃ k, M.a k = out.req) ∧ BirthsBelow out.req t ∧ BirthOK M t

theorem BirthsBelow.mono {r r' : ℕ} (h : r ≤ r') : ∀ {t : Tree κ}, BirthsBelow r t →
    BirthsBelow r' t
  | .tip _, _ => trivial
  | .join _ _, ⟨ha, hb⟩ => ⟨ha.mono h, hb.mono h⟩
  | .birth _ _, ⟨h1, h2⟩ => ⟨lt_of_lt_of_le h1 h, h2.mono h⟩

theorem frontier_pred [DecidableEq κ] {Q : Tree κ → Prop} (hj : ∀ a b, Q (.join a b) → Q a ∧ Q b) :
    ∀ (t : Tree κ), Q t → ∀ f ∈ t.frontier, Q f := by
  intro t
  induction t with
  | tip tp =>
    intro h f hf
    simp only [frontier, frontierPlan, Plan.atoms, mem_singleton] at hf
    subst hf; exact h
  | join a b ha hb =>
    intro h f hf
    simp only [frontier, frontierPlan, Plan.atoms, mem_union] at hf
    rcases hf with hf | hf
    · exact ha (hj a b h).1 f hf
    · exact hb (hj a b h).2 f hf
  | birth o u _ =>
    intro h f hf
    simp only [frontier, frontierPlan, Plan.atoms, mem_singleton] at hf
    subst hf; exact h

theorem Built.pred {B : Set (Tree κ)} {Q : Tree κ → Prop}
    (hj : ∀ a b, Q a → Q b → Q (.join a b)) {t : Tree κ} (h : Built B t)
    (hB : ∀ b ∈ B, Q b) : Q t := by
  induction h with
  | base hb => exact hB _ hb
  | join _ _ ha hb => exact hj _ _ ha hb

/-- Births of the pruned tree are births of the tree. -/
theorem prune_birthsBelow {r : ℕ} : ∀ {t : Tree κ}, BirthsBelow r t → BirthsBelow r (prune t)
  | .tip _, h => h
  | .birth _ _, ⟨h1, h2⟩ => ⟨h1, prune_birthsBelow h2⟩
  | .join a b, ⟨ha, hb⟩ => by
    have ha' := prune_birthsBelow ha
    have hb' := prune_birthsBelow hb
    simp only [prune]
    split
    · exact ha'
    · split
      · exact hb'
      · exact ⟨ha', hb'⟩

theorem prune_birthOK {M : Params} : ∀ {t : Tree κ}, BirthOK M t → BirthOK M (prune t)
  | .tip _, h => h
  | .birth _ _, ⟨h1, h2, h3⟩ => ⟨h1, prune_birthsBelow h2, prune_birthOK h3⟩
  | .join a b, ⟨ha, hb⟩ => by
    have ha' := prune_birthOK ha
    have hb' := prune_birthOK hb
    simp only [prune]
    split
    · exact ha'
    · split
      · exact hb'
      · exact ⟨ha', hb'⟩

end Tree

/-- The three additional invariants. -/
structure More (M : Params) (n : ℕ) (st : St) (cert : Object → Tree ID) : Prop where
  term_apart : ∀ r ∈ st.roots, ∀ r' ∈ st.roots, ∀ tp ∈ (cert r).tips, ∀ tp' ∈ (cert r').tips,
    tp.obj.wait = false → tp'.obj.wait = false → tp ≠ tp' → Apart tp.obj tp'.obj
  fresh_box : ∀ r ∈ st.roots, ∀ tp ∈ (cert r).tips, tp.obj.wait = true →
    lo tp.id.1 ≤ tp.obj.hi ∧ tp.obj.lo ≤ hi tp.id.1
  births : ∀ r ∈ st.roots, Tree.BirthOK M (cert r) ∧ Tree.BirthsBelow (M.a n) (cert r)

section Step
variable {M : Params} {occ : Key → Prop} {n : ℕ} {st : St} {cert : Object → Tree ID}
  {hist : ℕ → Finset Key}
variable (I : Inv M occ n st cert) (X : Extra M n st cert hist) (Y : More M n st cert)
  (D : StageData M occ n st)
include I X Y D

/-- A processed tip of a frontier input is inside a processed frontier. -/
theorem frontier_proc_of_tip {r : Object} (hr : r ∈ st.roots) {t : Tree ID}
    (hf : t ∈ (cert r).frontier) {tp : Tip ID} (htp : tp ∈ t.tips) (w : tp.obj.wait = false) :
    t.obj.wait = false := by
  have _ := X; have _ := Y; have _ := D
  cases h : t.obj.wait
  · rfl
  · obtain ⟨tp0, rfl⟩ := Tree.Valid.frontier_wait_tip (I.valid r hr) t hf h
    simp only [Tree.tips, mem_singleton] at htp
    subst htp
    simp [Tree.obj] at h
    rw [h] at w
    cases w

/-- Two leaves of one replacement owned by keys of the current packet are equal. -/
theorem cut_tip_unique {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) {tp tp' : Tip ID}
    (h : tp ∈ (D.R cert t).tips) (h' : tp' ∈ (D.R cert t).tips) (he : tp.id.1 ∈ D.retained) :
    tp = tp' := by
  have _ := And.intro X Y
  rcases R_shape I D ht with ⟨_, hR, r, hr, hf⟩ | ⟨e, _, _, hR⟩ | ⟨e, _, _, hR, _, _⟩
  · rw [hR] at h
    exact (old_tip_not_new I D hr (Tree.frontier_tips (cert r) t hf h) he rfl).elim
  · rw [hR] at h h'
    simp only [freshTip, Tree.tips, mem_singleton] at h h'
    rw [h, h']
  · rw [hR] at h h'
    simp only [Tree.tips, mem_singleton] at h h'
    rw [h, h']

theorem more_term_apart : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    ∀ r' ∈ (nextSt M n st D.plans D.out).roots,
    ∀ tp ∈ (D.newCert cert r).tips, ∀ tp' ∈ (D.newCert cert r').tips,
    tp.obj.wait = false → tp'.obj.wait = false → tp ≠ tp' → Apart tp.obj tp'.obj := by
  intro x hx x' hx' tp htp tp' htp' w w' hne
  obtain ⟨P, hP, t, ht, h⟩ := newCert_tips_cases I D hx htp
  obtain ⟨P', hP', t', ht', h'⟩ := newCert_tips_cases I D hx' htp'
  have ti := ghost_atoms I D hP ht
  have ti' := ghost_atoms I D hP' ht'
  -- a kept frontier and a cut frontier are different inputs
  have kept_ne_cut : ∀ {u u' : Tree ID}, (∀ i ∈ u.ids, ∀ e ∈ D.retained, Disjoint (box i.1) (box e)) →
      (∃ e ∈ D.retained, ∃ i ∈ u'.ids, ¬ Disjoint (box i.1) (box e)) → u ≠ u' := by
    rintro u u' hk ⟨e, he, i, hi, hmeet⟩ rfl
    exact hmeet (hk i hi e he)
  rcases R_tips_cases I D ti h with ⟨r, hr, hf, h1, hk⟩ | ⟨e, he, rfl⟩ |
    ⟨e, he, r, hr, hf, hw, rfl, i, hi, hmeet⟩ <;>
  rcases R_tips_cases I D ti' h' with ⟨r', hr', hf', h1', hk'⟩ | ⟨e', he', rfl⟩ |
    ⟨e', he', r', hr', hf', hw', rfl, i', hi', hmeet'⟩
  · exact Y.term_apart r hr r' hr' tp (Tree.frontier_tips (cert r) t hf h1) tp'
      (Tree.frontier_tips (cert r') t' hf' h1') w w' hne
  · simp at w'
  · -- kept old terminal against a cut terminal
    have tw := frontier_proc_of_tip I X Y D hr hf h1 w
    have htt : t ≠ t' := kept_ne_cut hk ⟨e', he', i', hi', hmeet'⟩
    have ap := I.apart r hr r' hr' t hf t' hf' tw hw' htt
    have hin := ((I.valid r hr).frontier_valid t hf).tip_inside h1
    exact (Apart.of_inside ap.symm' ⟨hin.1, hin.2⟩).symm'
  · simp at w
  · simp at w
  · simp at w
  · have tw' := frontier_proc_of_tip I X Y D hr' hf' h1' w'
    have htt : t' ≠ t := kept_ne_cut hk' ⟨e, he, i, hi, hmeet⟩
    have ap := I.apart r' hr' r hr t' hf' t hf tw' hw htt
    have hin := ((I.valid r' hr').frontier_valid t' hf').tip_inside h1'
    exact Apart.of_inside ap.symm' ⟨hin.1, hin.2⟩
  · simp at w'
  · have htt : t ≠ t' := by
      rintro rfl
      exact hne (cut_tip_unique I X Y D ti h h' he)
    exact I.apart r hr r' hr' t hf t' hf' hw hw' htt

theorem more_fresh_box : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    ∀ tp ∈ (D.newCert cert r).tips, tp.obj.wait = true →
      lo tp.id.1 ≤ tp.obj.hi ∧ tp.obj.lo ≤ hi tp.id.1 := by
  have _ := X
  intro x hx tp htp w
  obtain ⟨P, hP, t, ht, h⟩ := newCert_tips_cases I D hx htp
  have ti := ghost_atoms I D hP ht
  rcases R_tips_cases I D ti h with ⟨r, hr, hf, h1, _⟩ | ⟨e, he, rfl⟩ |
    ⟨e, he, r, hr, hf, hw, rfl, _⟩
  · exact Y.fresh_box r hr tp (Tree.frontier_tips (cert r) t hf h1) w
  · obtain ⟨s, hs, hse⟩ := D.seeded e he
    have hin : seedTree s ∈ inputs st cert D.seeds :=
      mem_union.mpr (.inr (mem_image.mpr ⟨s, hs, rfl⟩))
    have hp := mem_pieces D hin (action_seed I D hs)
    rw [hse] at hp
    have so := D.seed_ok s hs
    have cov := hullOf_covers (b := M.a (n + 1)) hp (by simp [seedTree, Tree.obj, so.req])
    have m := so.meets
    rw [hse] at m
    simp only [seedTree, Tree.obj] at cov
    exact ⟨m.2.trans cov.hi, cov.lo.trans m.1⟩
  · simp only at w
    rw [hw] at w
    cases w

theorem more_births : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    Tree.BirthOK M (D.newCert cert r) ∧ Tree.BirthsBelow (M.a (n + 1)) (D.newCert cert r) := by
  have _ := X
  have hlt : M.a n < M.a (n + 1) := M.mono (Nat.lt_succ_self n)
  have comp : ∀ P ∈ D.plans, Tree.BirthOK M (D.rootTree cert P) ∧
      Tree.BirthsBelow (M.a n) (D.rootTree cert P) := by
    intro P hP
    refine Tree.Built.pred (Q := fun t => Tree.BirthOK M t ∧ Tree.BirthsBelow (M.a n) t)
      (fun a b ha hb => ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩) (root_built I D hP) ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases R_shape I D (ghost_atoms I D hP ht) with ⟨_, hR, r, hr, hf⟩ | ⟨e, _, _, hR⟩ |
      ⟨e, _, _, hR, _, _⟩
    · rw [hR]
      exact Tree.frontier_pred (Q := fun t => Tree.BirthOK M t ∧ Tree.BirthsBelow (M.a n) t)
        (fun a b h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩) _ (Y.births r hr) t hf
    · rw [hR]; exact ⟨trivial, trivial⟩
    · rw [hR]; exact ⟨trivial, trivial⟩
  intro x hx
  rcases newCert_cases I D hx with ⟨P, hPe, rfl, hc⟩ | ⟨P, hP, _, _, _, hc⟩
  · rw [hc]
    have hP := (mem_filter.mp hPe).1
    have tag := D.born_tag P hPe
    obtain ⟨c1, c2⟩ := comp P hP
    refine ⟨⟨⟨n, tag.symm⟩, by rw [tag]; exact c2, c1⟩, ⟨by rw [tag]; exact hlt, c2.mono hlt.le⟩⟩
  · rw [hc]
    obtain ⟨c1, c2⟩ := comp P hP
    exact ⟨c1, c2.mono hlt.le⟩

theorem step_more : More M (n + 1) (nextSt M n st D.plans D.out) (D.newCert cert) where
  term_apart := more_term_apart I X Y D
  fresh_box := more_fresh_box I X Y D
  births := more_births I X Y D

end Step

/-- Every reachable state carries a forest with `Inv`, `Extra` and `More`. -/
theorem exists_forest_more {M : Params} {occ : Key → Prop} {n : ℕ} {st : St}
    (h : Reachable M occ n st) :
    ∃ cert hist, Inv M occ n st cert ∧ Extra M n st cert hist ∧ More M n st cert := by
  have key : ∃ cert hist, Inv M occ n st cert ∧ Extra M n st cert hist ∧ More M n st cert ∧
      (n = 0 → st.cores = ∅) := by
    induction h with
    | zero =>
      have hempty : ∀ {α : Type} {P : Prop} {x : α}, x ∈ (∅ : Finset α) → P :=
        fun h => absurd h (notMem_empty _)
      have I0 : Inv M occ 0 (⟨∅, ∅⟩ : St)
          (fun _ => .tip ⟨((0, 0, 0), none), ⟨0, 0, le_rfl, 0, true⟩, 1⟩) :=
        ⟨fun _ => rfl, fun _ => hempty, fun _ => hempty, fun _ => hempty, fun _ => hempty,
         fun _ => hempty, fun _ => hempty, fun _ => hempty, fun _ => hempty⟩
      refine ⟨_, fun _ => ∅, I0, ?_, ?_, fun _ => rfl⟩
      · exact ⟨fun _ _ => hempty, fun _ => hempty, fun _ => hempty, fun _ => hempty,
          fun _ => hempty, fun _ => hempty, fun _ => hempty, fun _ => hempty⟩
      · exact ⟨fun _ => hempty, fun _ => hempty, fun _ => hempty⟩
    | step _ hs ih =>
      obtain ⟨cert, hist, I, X, Y, hc0⟩ := ih
      obtain ⟨D, rfl⟩ := hs
      exact ⟨_, _, step_inv I D, step_extra I X D hc0, step_more I X Y D,
        fun h => absurd h (Nat.succ_ne_zero _)⟩
  obtain ⟨cert, hist, I, X, Y, _⟩ := key
  exact ⟨cert, hist, I, X, Y⟩

end ImbrieModel.CD
