import imbrie.CDExistStep

/-! # Copy budget and two colours for every run (paper C, "Copy budget and colours")

`Extra` adds to `Inv` the facts the budget and the colouring need: the retained packets
of past stages (deletion-minimal), cross-stage disjointness of surviving owner boxes,
separation and shape of live cores, every leaf in its owner's halo, and separation of
distinct terminals of one owner. `step_extra` proves that the forest of `step_inv`
preserves them; `budget` and `colours` are the consequences. -/

noncomputable section
namespace ImbrieModel.CD
open Finset

namespace Tree
variable {κ : Type*} [DecidableEq κ]

def tips : Tree κ → Finset (Tip κ)
  | .tip t => {t}
  | .join a b => a.tips ∪ b.tips
  | .birth _ t => t.tips

theorem allTips_iff {q : Tip κ → Prop} {t : Tree κ} : AllTips q t ↔ ∀ tp ∈ t.tips, q tp := by
  induction t with
  | tip t => simp [AllTips, tips]
  | join a b ha hb =>
    simp only [AllTips, ha, hb, tips, Finset.mem_union]
    exact ⟨fun h tp htp => htp.elim (h.1 tp) (h.2 tp), fun h => ⟨fun tp htp => h tp (Or.inl htp),
      fun tp htp => h tp (Or.inr htp)⟩⟩
  | birth o t ih => simpa only [AllTips, tips] using ih

theorem ids_eq_tips (t : Tree κ) : t.ids = t.tips.image Tip.id := by
  induction t with
  | tip t => simp [ids, tips]
  | join a b ha hb => simp [ids, tips, ha, hb, Finset.image_union]
  | birth o t ih => simpa only [ids, tips] using ih

/-- In a valid tree, tips with one identity coincide. -/
theorem Valid.tip_unique {g : Geometry} {t : Tree κ} (h : t.Valid g) {tp tp' : Tip κ}
    (htp : tp ∈ t.tips) (htp' : tp' ∈ t.tips) (e : tp.id = tp'.id) : tp = tp' := by
  induction h with
  | tip t _ _ =>
    simp only [tips, Finset.mem_singleton] at htp htp'
    rw [htp, htp']
  | @join a b va vb dj _ iha ihb =>
    simp only [tips, Finset.mem_union] at htp htp'
    rcases htp with h1 | h1 <;> rcases htp' with h2 | h2
    · exact iha h1 h2
    · exfalso
      have m1 : tp.id ∈ a.ids := by rw [ids_eq_tips]; exact Finset.mem_image_of_mem Tip.id h1
      have m2 : tp.id ∈ b.ids := by rw [ids_eq_tips, e]; exact Finset.mem_image_of_mem Tip.id h2
      exact Finset.disjoint_left.mp dj m1 m2
    · exfalso
      have m1 : tp.id ∈ a.ids := by rw [ids_eq_tips, e]; exact Finset.mem_image_of_mem Tip.id h2
      have m2 : tp.id ∈ b.ids := by rw [ids_eq_tips]; exact Finset.mem_image_of_mem Tip.id h1
      exact Finset.disjoint_left.mp dj m1 m2
    · exact ihb h1 h2
  | birth _ _ _ _ _ _ _ ih => exact ih htp htp'

theorem Valid.weight_eq {g : Geometry} {t : Tree κ} (h : t.Valid g) :
    t.weight = ∑ tp ∈ t.tips, tp.weight := by
  induction h with
  | tip t _ _ => simp [weight, tips]
  | @join a b va vb dj _ iha ihb =>
    have hd : Disjoint a.tips b.tips := by
      rw [Finset.disjoint_left]
      intro tp h1 h2
      have m1 : tp.id ∈ a.ids := by rw [ids_eq_tips]; exact Finset.mem_image_of_mem Tip.id h1
      have m2 : tp.id ∈ b.ids := by rw [ids_eq_tips]; exact Finset.mem_image_of_mem Tip.id h2
      exact Finset.disjoint_left.mp dj m1 m2
    simp only [weight, tips, iha, ihb, Finset.sum_union hd]
  | birth _ _ _ _ _ _ _ ih => exact ih

/-- The interval of a valid tree contains every tip interval. -/
theorem Valid.tip_inside {g : Geometry} {t : Tree κ} (h : t.Valid g) {tp : Tip κ}
    (htp : tp ∈ t.tips) : t.obj.lo ≤ tp.obj.lo ∧ tp.obj.hi ≤ t.obj.hi := by
  induction h with
  | tip t _ _ =>
    simp only [tips, Finset.mem_singleton] at htp
    subst htp; exact ⟨le_rfl, le_rfl⟩
  | join va vb dj _ iha ihb =>
    simp only [tips, Finset.mem_union] at htp
    simp only [obj, Object.join]
    rcases htp with h1 | h1
    · have := iha h1
      exact ⟨(min_le_left _ _).trans this.1, this.2.trans (le_max_left _ _)⟩
    · have := ihb h1
      exact ⟨(min_le_right _ _).trans this.1, this.2.trans (le_max_right _ _)⟩
  | birth _ _ _ lo hi _ _ ih =>
    simp only [tips] at htp
    have := ih htp
    exact ⟨lo.trans this.1, this.2.trans hi⟩

theorem frontier_tips (t : Tree κ) : ∀ f ∈ t.frontier, f.tips ⊆ t.tips := by
  induction t with
  | tip tp =>
    intro f hf
    simp only [frontier, frontierPlan, Plan.atoms, Finset.mem_singleton] at hf
    subst hf; exact Finset.Subset.rfl
  | join a b ha hb =>
    intro f hf
    simp only [frontier, frontierPlan, Plan.atoms, Finset.mem_union] at hf
    rcases hf with h | h
    · exact (ha f h).trans (by simp [tips])
    · exact (hb f h).trans (by simp [tips])
  | birth o u _ =>
    intro f hf
    simp only [frontier, frontierPlan, Plan.atoms, Finset.mem_singleton] at hf
    subst hf; exact Finset.Subset.rfl

theorem Built.tips {B : Set (Tree κ)} {t : Tree κ} (h : Built B t) :
    ∀ tp ∈ t.tips, ∃ b ∈ B, tp ∈ b.tips := by
  induction h with
  | base hb => exact fun tp htp => ⟨_, hb, htp⟩
  | join _ _ ha hb =>
    intro tp htp
    simp only [Tree.tips, Finset.mem_union] at htp
    rcases htp with h | h
    · exact ha tp h
    · exact hb tp h

end Tree

/-- Owners of a set of leaves and their unique weight `N`. -/
def owners (s : Finset (Tip ID)) : Finset Key := s.image (fun tp => tp.id.1)
def uweight (s : Finset (Tip ID)) : ℕ := ∑ e ∈ owners s, scale e

/-- The copy-budget constant `B = 1 + G/q₋ + G p (d+2H) / (A (p-1))`. -/
def Params.Bc (M : Params) : ℝ := 1 + M.G / M.qm + M.G * (M.p / (M.p - 1)) * (M.d + 2 * M.H) / M.A

/-- Extra invariant for the budget and the colours. `hist j` is the retained packet of
stage `j`. -/
structure Extra (M : Params) (n : ℕ) (st : St) (cert : Object → Tree ID)
    (hist : ℕ → Finset Key) : Prop where
  hist_min : ∀ j, CertificatePly.Minimal (hist j) lo hi
  hist_key : ∀ r ∈ st.roots, ∀ i ∈ (cert r).ids, ∃ j < n, i.1 ∈ hist j ∧ KeyOK M j i.1
  cross : ∀ r ∈ st.roots, ∀ r' ∈ st.roots, ∀ i ∈ (cert r).ids, ∀ i' ∈ (cert r').ids, ∀ j j',
    KeyOK M j i.1 → KeyOK M j' i'.1 → j < j' → Disjoint (box i.1) (box i'.1)
  cores_sep : ∀ c ∈ st.cores, ∀ c' ∈ st.cores, c ≠ c' →
    M.A * (min (c.req : ℝ) c'.req) ^ M.p < (c.gap c' : ℝ)
  core_shape : ∀ c ∈ st.cores, c.wait = false ∧ 1 ≤ c.req ∧ (c.len : ℝ) ≤ M.G * c.req ∧
    ∀ k, n = k + 1 → c.req ≤ M.a k
  frontier_core : ∀ r ∈ st.roots, ∀ f ∈ (cert r).frontier, f.obj.wait = false → f.obj ∈ st.cores
  halo : ∀ r ∈ st.roots, ∀ tp ∈ (cert r).tips, InHalo tp.obj tp.id.1 (M.H * scale tp.id.1) ∧
    (tp.obj.wait = true → tp.weight = scale tp.id.1) ∧
    (tp.obj.wait = false → 1 ≤ tp.obj.req ∧ M.qm * tp.obj.req ≤ scale tp.id.1 ∧
      (tp.obj.len : ℝ) ≤ M.G * tp.obj.req)
  term_sep : ∀ r ∈ st.roots, ∀ r' ∈ st.roots, ∀ tp ∈ (cert r).tips, ∀ tp' ∈ (cert r').tips,
    tp.obj.wait = false → tp'.obj.wait = false → tp.id.1 = tp'.id.1 → tp ≠ tp' →
    M.A * (min (tp.obj.req : ℝ) tp'.obj.req) ^ M.p < (tp.obj.gap tp'.obj : ℝ)

/-- A core in the halo transport: a core of length at most `G a_{n-1}` containing a point
within `(H + d) a_j` of a new box lies in the new `H`-halo. -/
theorem Params.core_transport (M : Params) {j k : ℕ} (hj : j ≤ k) {o : Object} {e : Key}
    {x : ℤ} (hx : o.lo ≤ x ∧ x ≤ o.hi)
    (hxe : (lo e : ℝ) - (M.H + M.d) * M.a j ≤ x ∧ (x : ℝ) ≤ hi e + (M.H + M.d) * M.a j)
    (hlen : (o.len : ℝ) ≤ M.G * M.a k) : InHalo o e (M.H * M.a (k + 1)) := by
  have hl : ((o.len : ℕ) : ℤ) = o.hi - o.lo + 1 := by
    unfold Object.len; have := o.ordered; omega
  have hl' : ((o.len : ℕ) : ℝ) = (o.hi : ℝ) - o.lo + 1 := by exact_mod_cast hl
  have hx1 : (o.lo : ℝ) ≤ x := by exact_mod_cast hx.1
  have hx2 : (x : ℝ) ≤ o.hi := by exact_mod_cast hx.2
  have hak : (0 : ℝ) ≤ M.a k := Nat.cast_nonneg _
  have hjk : (M.a j : ℝ) ≤ M.a k := by exact_mod_cast M.mono.monotone hj
  have haj : (0 : ℝ) ≤ M.a j := Nat.cast_nonneg _
  have hr := M.lo_ratio k
  have hH := M.H_nonneg
  have hHq := M.hHq
  have hG := M.hG
  have hd := M.hd
  have e1 : (M.H + M.d) * M.a j ≤ (M.H + M.d) * M.a k :=
    mul_le_mul_of_nonneg_left hjk (by linarith)
  have e2 : M.H * (M.qm * M.a k) ≤ M.H * M.a (k + 1) := mul_le_mul_of_nonneg_left hr hH
  have e3 : (M.d + M.G + 2) * M.a k ≤ M.H * (M.qm - 1) * M.a k :=
    mul_le_mul_of_nonneg_right hHq.le hak
  obtain ⟨h1, h2⟩ := hxe
  have hring : M.H * (M.qm - 1) * M.a k = M.H * (M.qm * M.a k) - M.H * M.a k := by ring
  have key : (M.H + M.d) * M.a j + M.G * M.a k ≤ M.H * M.a (k + 1) := by linarith
  constructor <;> linarith


theorem KeyOK.stage_unique {M : Params} {j j' : ℕ} {e : Key} (h : KeyOK M j e)
    (h' : KeyOK M j' e) : j = j' :=
  M.mono.injective (h.scale.symm.trans h'.scale)

theorem Tree.Valid.tips_valid {κ : Type*} [DecidableEq κ] {g : Geometry} {t : Tree κ}
    (h : t.Valid g) : ∀ tp ∈ t.tips, (Tree.tip tp).Valid g := by
  induction h with
  | tip t p z =>
    intro tp htp
    simp only [Tree.tips, Finset.mem_singleton] at htp
    subst htp
    exact .tip _ p z
  | join _ _ _ _ iha ihb =>
    intro tp htp
    simp only [Tree.tips, Finset.mem_union] at htp
    rcases htp with h | h
    · exact iha tp h
    · exact ihb tp h
  | birth _ _ _ _ _ _ _ ih => exact ih

section Helpers
variable {M : Params} {occ : Key → Prop} {n : ℕ} {st : St} {cert : Object → Tree ID}
variable (I : Inv M occ n st cert) (D : StageData M occ n st)
include I D

theorem R_tips_cases {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) {tp : Tip ID}
    (htp : tp ∈ (D.R cert t).tips) :
    (∃ r ∈ st.roots, t ∈ (cert r).frontier ∧ tp ∈ t.tips ∧
        ∀ i ∈ t.ids, ∀ e ∈ D.retained, Disjoint (box i.1) (box e)) ∨
    (∃ e ∈ D.retained, tp = ⟨(e, none),
        hullOf (pieces st cert D.retained D.seeds e) (M.a (n + 1)), scale e⟩) ∨
    (∃ e ∈ D.retained, ∃ r ∈ st.roots, t ∈ (cert r).frontier ∧ t.obj.wait = false ∧
        tp = ⟨(e, some (t.obj.lo, t.obj.hi)), t.obj, t.obj.mass⟩ ∧
        ∃ i ∈ t.ids, ¬ Disjoint (box i.1) (box e)) := by
  rcases R_shape I D ht with ⟨hk, hR, r, hr, hf⟩ | ⟨e, he, ha, hR⟩ | ⟨e, he, ha, hR, hw, r, hr, hf⟩
  · left
    rw [hR] at htp
    refine ⟨r, hr, hf, htp, ?_⟩
    have hc := old_action_eq I D hr hf
    rw [hk] at hc
    exact cutAction_keep hc.symm
  · right; left
    rw [hR] at htp
    simp only [freshTip, Tree.tips, Finset.mem_singleton] at htp
    exact ⟨e, he, htp⟩
  · right; right
    rw [hR] at htp
    simp only [Tree.tips, Finset.mem_singleton] at htp
    refine ⟨e, he, r, hr, hf, hw, htp, ?_⟩
    have hc := old_action_eq I D hr hf
    rw [ha] at hc
    exact (cutAction_source (Or.inr hc.symm)).2

theorem R_ids_cases {t : Tree ID} (ht : t ∈ inputs st cert D.seeds) {i : ID}
    (hi : i ∈ (D.R cert t).ids) :
    (∃ r ∈ st.roots, i ∈ (cert r).ids ∧ ∀ e ∈ D.retained, Disjoint (box i.1) (box e)) ∨
      i.1 ∈ D.retained := by
  rw [Tree.ids_eq_tips, Finset.mem_image] at hi
  obtain ⟨tp, htp, rfl⟩ := hi
  rcases R_tips_cases I D ht htp with ⟨r, hr, hf, h1, h2⟩ | ⟨e, he, rfl⟩ |
    ⟨e, he, r, hr, hf, hw, rfl, _⟩
  · left
    have hid : tp.id ∈ t.ids := by rw [Tree.ids_eq_tips]; exact Finset.mem_image_of_mem _ h1
    exact ⟨r, hr, Tree.frontier_ids _ t hf hid, h2 _ hid⟩
  · right; exact he
  · right; exact he

theorem newCert_tips_cases {x : Object} (hx : x ∈ (nextSt M n st D.plans D.out).roots)
    {tp : Tip ID} (htp : tp ∈ (D.newCert cert x).tips) :
    ∃ P ∈ D.plans, ∃ t ∈ (ghost cert P).atoms, tp ∈ (D.R cert t).tips := by
  have key : ∀ P ∈ D.plans, tp ∈ (D.rootTree cert P).tips →
      ∃ P ∈ D.plans, ∃ t ∈ (ghost cert P).atoms, tp ∈ (D.R cert t).tips := by
    intro P hP h
    obtain ⟨b, ⟨t, ht, rfl⟩, hb⟩ := (root_built I D hP).tips tp h
    exact ⟨P, hP, t, ht, hb⟩
  rcases newCert_cases I D hx with ⟨P, hPe, rfl, hc⟩ | ⟨P, hP, hEl, rfl, hs, hc⟩
  · rw [hc] at htp
    exact key P (mem_filter.mp hPe).1 (by simpa [Tree.tips] using htp)
  · rw [hc] at htp
    exact key P hP htp

theorem newCert_ids_cases {x : Object} (hx : x ∈ (nextSt M n st D.plans D.out).roots) {i : ID}
    (hi : i ∈ (D.newCert cert x).ids) :
    (∃ r ∈ st.roots, i ∈ (cert r).ids ∧ ∀ e ∈ D.retained, Disjoint (box i.1) (box e)) ∨
      i.1 ∈ D.retained := by
  rw [Tree.ids_eq_tips, Finset.mem_image] at hi
  obtain ⟨tp, htp, rfl⟩ := hi
  obtain ⟨P, hP, t, ht, h⟩ := newCert_tips_cases I D hx htp
  exact R_ids_cases I D (ghost_atoms I D hP ht)
    (by rw [Tree.ids_eq_tips]; exact Finset.mem_image_of_mem _ h)

theorem old_tip_not_new {r : Object} (hr : r ∈ st.roots) {tp : Tip ID} (htp : tp ∈ (cert r).tips)
    {e : Key} (he : e ∈ D.retained) (h : tp.id.1 = e) : False := by
  have hi : tp.id ∈ (cert r).ids := by
    rw [Tree.ids_eq_tips]; exact Finset.mem_image_of_mem _ htp
  obtain ⟨j, hj, kj, _⟩ := I.owners r hr tp.id hi
  rw [h] at kj
  have := kj.stage_unique (D.key_ok e he).1
  omega

theorem born_apart_atom {P P' : Plan Unit'} (hPe : P ∈ eligPlans M n D.plans)
    (hP' : P' ∈ D.plans) (hPP : P ≠ P') (hs' : P'.eval uobj ∈ survivors M n D.plans D.out)
    {t' : Tree ID} (ht' : t' ∈ (ghost cert P').atoms) : Apart (D.out P) t'.obj := by
  have hin := ghost_inside I D hP' ht'
  have key : Apart (D.out P) (P'.eval uobj) := by
    cases hw : (P'.eval uobj).wait
    · rcases D.born_swallow P hPe P' hP' hPP.symm hw with h | h
      · exact h
      · exact absurd h ((mem_filter.mp hs').2 (D.out P) (mem_image.mpr ⟨P, hPe, rfl⟩))
    · exact D.born_wait P hPe P' hP' hPP.symm hw
  exact key.of_inside hin

end Helpers

section Step
variable {M : Params} {occ : Key → Prop} {n : ℕ} {st : St} {cert : Object → Tree ID}
  {hist : ℕ → Finset Key}
variable (I : Inv M occ n st cert) (X : Extra M n st cert hist) (D : StageData M occ n st)
include I X D


theorem extra_hist_min : ∀ j, CertificatePly.Minimal (Function.update hist n D.retained j) lo hi := by
  have _ := I
  intro j
  by_cases h : j = n
  · subst h; rw [Function.update_self]; exact D.minimal
  · rw [Function.update_of_ne h]; exact X.hist_min j

theorem extra_hist_key : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    ∀ i ∈ (D.newCert cert r).ids,
      ∃ j < n + 1, i.1 ∈ Function.update hist n D.retained j ∧ KeyOK M j i.1 := by
  intro x hx i hi
  rcases newCert_ids_cases I D hx hi with ⟨r, hr, hir, _⟩ | hret
  · obtain ⟨j, hj, hm, hk⟩ := X.hist_key r hr i hir
    refine ⟨j, by omega, ?_, hk⟩
    rw [Function.update_of_ne (by omega)]; exact hm
  · refine ⟨n, Nat.lt_succ_self n, ?_, (D.key_ok _ hret).1⟩
    rw [Function.update_self]; exact hret

theorem extra_cross : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    ∀ r' ∈ (nextSt M n st D.plans D.out).roots,
    ∀ i ∈ (D.newCert cert r).ids, ∀ i' ∈ (D.newCert cert r').ids, ∀ j j',
    KeyOK M j i.1 → KeyOK M j' i'.1 → j < j' → Disjoint (box i.1) (box i'.1) := by
  intro x hx x' hx' i hi i' hi' j j' kj kj' hjj
  rcases newCert_ids_cases I D hx hi with ⟨r, hr, hir, hdis⟩ | hret <;>
  rcases newCert_ids_cases I D hx' hi' with ⟨r', hr', hir', hdis'⟩ | hret'
  · exact X.cross r hr r' hr' i hir i' hir' j j' kj kj' hjj
  · exact hdis _ hret'
  · exfalso
    have h1 := kj.stage_unique (D.key_ok _ hret).1
    obtain ⟨j'', hj'', kk, _⟩ := I.owners r' hr' i' hir'
    have h2 := kj'.stage_unique kk
    omega
  · exfalso
    have h1 := kj.stage_unique (D.key_ok _ hret).1
    have h2 := kj'.stage_unique (D.key_ok _ hret').1
    omega

omit I in
theorem extra_cores_sep : ∀ c ∈ (nextSt M n st D.plans D.out).cores,
    ∀ c' ∈ (nextSt M n st D.plans D.out).cores, c ≠ c' →
    M.A * (min (c.req : ℝ) c'.req) ^ M.p < (c.gap c' : ℝ) := by
  intro c hc c' hc' hne
  have mk : ∀ d ∈ (nextSt M n st D.plans D.out).cores, d ∉ bornCores M n D.plans D.out →
      d ∈ st.cores := by
    intro d hd hdb
    simp only [nextSt, mem_union] at hd
    rcases hd with h | h
    · exact (mem_filter.mp h).1
    · exact absurd h hdb
  by_cases hcb : c ∈ bornCores M n D.plans D.out
  · simp only [bornCores, mem_image] at hcb
    obtain ⟨P, hP, rfl⟩ := hcb
    have := D.born_sep P hP c' hc' (Ne.symm hne)
    rw [min_comm (c'.req : ℝ), Object.gap_comm c' (D.out P)] at this
    exact this
  by_cases hcb' : c' ∈ bornCores M n D.plans D.out
  · simp only [bornCores, mem_image] at hcb'
    obtain ⟨P, hP, rfl⟩ := hcb'
    exact D.born_sep P hP c hc hne
  · exact X.cores_sep c (mk c hc hcb) c' (mk c' hc' hcb') hne

theorem extra_core_shape (hc0 : n = 0 → st.cores = ∅) :
    ∀ c ∈ (nextSt M n st D.plans D.out).cores, c.wait = false ∧ 1 ≤ c.req ∧
      (c.len : ℝ) ≤ M.G * c.req ∧ ∀ k, n + 1 = k + 1 → c.req ≤ M.a k := by
  intro c hc
  simp only [nextSt, mem_union] at hc
  rcases hc with h | h
  · have hold := (mem_filter.mp h).1
    obtain ⟨w, h1, h2, h3⟩ := X.core_shape c hold
    refine ⟨w, h1, h2, fun k hk => ?_⟩
    have hk' : k = n := by omega
    subst hk'
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · have := hc0 h0
      rw [this] at hold
      simp at hold
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact (h3 k' hk').trans (M.mono.monotone (by omega))
  · simp only [bornCores, mem_image] at h
    obtain ⟨P, hP, rfl⟩ := h
    have ha1 : 1 ≤ M.a n := M.a0.trans (M.mono.monotone (Nat.zero_le n))
    refine ⟨D.born_proc P hP, by rw [D.born_tag P hP]; exact ha1, ?_, fun k hk => ?_⟩
    · have := D.born_len P hP
      rw [D.born_tag P hP]
      exact this
    · rw [D.born_tag P hP, show k = n by omega]

theorem extra_frontier_core : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    ∀ f ∈ (D.newCert cert r).frontier, f.obj.wait = false →
      f.obj ∈ (nextSt M n st D.plans D.out).cores := by
  intro x hx f hf w
  rcases newCert_cases I D hx with ⟨P, hPe, rfl, hc⟩ | ⟨P, hP, hEl, rfl, hs, hc⟩
  · rw [hc, Tree.frontier_birth, mem_singleton] at hf
    subst hf
    simp only [nextSt, mem_union, bornCores, mem_image, Tree.obj]
    right; exact ⟨P, hPe, rfl⟩
  · rw [hc] at hf
    obtain ⟨t, ht, hRt, hfo, hold⟩ := surv_frontier I D hP hf w
    obtain ⟨r, hr, htr⟩ := mem_biUnion.mp hold
    have wt : t.obj.wait = false := by rw [← hfo]; exact w
    have hcore := X.frontier_core r hr t htr wt
    rw [hfo]
    simp only [nextSt, mem_union]
    left
    refine mem_filter.mpr ⟨hcore, fun c' hc' hin => ?_⟩
    simp only [bornCores, mem_image] at hc'
    obtain ⟨P', hP', rfl⟩ := hc'
    have hne : P' ≠ P := fun h => hEl (h ▸ (mem_filter.mp hP').2)
    have ap := born_apart_atom I D hP' hP hne hs ht
    have := t.obj.ordered
    unfold Apart at ap
    unfold Inside at hin
    omega

theorem extra_halo : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    ∀ tp ∈ (D.newCert cert r).tips,
    InHalo tp.obj tp.id.1 (M.H * scale tp.id.1) ∧
    (tp.obj.wait = true → tp.weight = scale tp.id.1) ∧
    (tp.obj.wait = false → 1 ≤ tp.obj.req ∧ M.qm * tp.obj.req ≤ scale tp.id.1 ∧
      (tp.obj.len : ℝ) ≤ M.G * tp.obj.req) := by
  intro x hx tp htp
  obtain ⟨P, hP, t, ht, h⟩ := newCert_tips_cases I D hx htp
  have ti := ghost_atoms I D hP ht
  rcases R_tips_cases I D ti h with ⟨r, hr, hf, h1, _⟩ | ⟨e, he, rfl⟩ |
    ⟨e, he, r, hr, hf, hw, rfl, i, hid, hmeet⟩
  · exact X.halo r hr tp (Tree.frontier_tips (cert r) t hf h1)
  · have tok := Tree.allTips_iff.mp (repl_tips I D ti) _ h
    exact ⟨(tok.1 (by simp)).2.1, fun _ => rfl, fun h => by simp at h⟩
  · -- a cut terminal
    have hcore : t.obj ∈ st.cores := X.frontier_core r hr t hf hw
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := by
      refine ⟨n - 1, ?_⟩
      by_contra hn
      have := I.empty0 (by omega)
      rw [this] at hr
      simp at hr
    obtain ⟨_, hreq1, hlen, hreqk⟩ := X.core_shape t.obj hcore
    have hreq : t.obj.req ≤ M.a k := hreqk k hk
    have hreqR : (t.obj.req : ℝ) ≤ M.a k := by exact_mod_cast hreq
    have hscale : ((scale e : ℕ) : ℝ) = M.a (k + 1) := by
      rw [scale_eq D he, hk]
    have hlo := M.lo_ratio k
    have hak : (0 : ℝ) ≤ M.a k := Nat.cast_nonneg _
    have hqm := M.hqm
    have hlen' : (t.obj.len : ℝ) ≤ M.G * M.a k :=
      hlen.trans (mul_le_mul_of_nonneg_left hreqR (by linarith [M.hG]))
    refine ⟨?_, fun h => by simp [hw] at h, fun _ => ⟨hreq1, ?_, hlen⟩⟩
    · -- the halo
      have hi' : i ∈ (cert r).ids := Tree.frontier_ids _ t hf hid
      obtain ⟨j, hj, kj, _⟩ := I.owners r hr i hi'
      have hi2 : i ∈ t.tips.image Tip.id := by rw [← Tree.ids_eq_tips]; exact hid
      obtain ⟨tp0, htp0, rfl⟩ := Finset.mem_image.mp hi2
      have hh := (X.halo r hr tp0 (Tree.frontier_tips (cert r) t hf htp0)).1
      have hin := ((I.valid r hr).frontier_valid t hf).tip_inside htp0
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hmeet
      simp only [box, Finset.mem_Icc] at hz1 hz2
      have a1 : (lo tp0.id.1 : ℝ) ≤ z := by exact_mod_cast hz1.1
      have a2 : (z : ℝ) ≤ hi tp0.id.1 := by exact_mod_cast hz1.2
      have a3 : (lo e : ℝ) ≤ z := by exact_mod_cast hz2.1
      have a4 : (z : ℝ) ≤ hi e := by exact_mod_cast hz2.2
      have sm := kj.small
      push_cast at sm
      have hsc : ((scale tp0.id.1 : ℕ) : ℝ) = M.a j := by rw [kj.scale]
      rw [hsc] at hh
      have hb1 : (tp0.obj.lo : ℝ) ≤ tp0.obj.hi := by exact_mod_cast tp0.obj.ordered
      have hl1 : (t.obj.lo : ℝ) ≤ tp0.obj.lo := by exact_mod_cast hin.1
      have hl2 : (tp0.obj.hi : ℝ) ≤ t.obj.hi := by exact_mod_cast hin.2
      have hx : t.obj.lo ≤ tp0.obj.lo ∧ tp0.obj.lo ≤ t.obj.hi :=
        ⟨hin.1, (tp0.obj.ordered).trans hin.2⟩
      have := Params.core_transport M (j := j) (k := k) (by omega) hx
        (x := tp0.obj.lo) ⟨by obtain ⟨h1, h2⟩ := hh; linarith, by obtain ⟨h1, h2⟩ := hh; linarith⟩ hlen'
      rw [hscale]
      exact this
    · rw [hscale]
      exact (mul_le_mul_of_nonneg_left hreqR (by linarith)).trans hlo

theorem extra_term_sep : ∀ r ∈ (nextSt M n st D.plans D.out).roots,
    ∀ r' ∈ (nextSt M n st D.plans D.out).roots,
    ∀ tp ∈ (D.newCert cert r).tips, ∀ tp' ∈ (D.newCert cert r').tips,
    tp.obj.wait = false → tp'.obj.wait = false → tp.id.1 = tp'.id.1 → tp ≠ tp' →
    M.A * (min (tp.obj.req : ℝ) tp'.obj.req) ^ M.p < (tp.obj.gap tp'.obj : ℝ) := by
  intro x hx x' hx' tp htp tp' htp' w w' hid hne
  obtain ⟨P, hP, t, ht, h⟩ := newCert_tips_cases I D hx htp
  obtain ⟨P', hP', t', ht', h'⟩ := newCert_tips_cases I D hx' htp'
  have ti := ghost_atoms I D hP ht
  have ti' := ghost_atoms I D hP' ht'
  rcases R_tips_cases I D ti h with ⟨r, hr, hf, h1, _⟩ | ⟨e, he, rfl⟩ |
    ⟨e, he, r, hr, hf, hw, rfl, _⟩ <;>
  rcases R_tips_cases I D ti' h' with ⟨r', hr', hf', h1', _⟩ | ⟨e', he', rfl⟩ |
    ⟨e', he', r', hr', hf', hw', rfl, _⟩
  · exact X.term_sep r hr r' hr' tp (Tree.frontier_tips (cert r) t hf h1) tp'
      (Tree.frontier_tips (cert r') t' hf' h1') w w' hid hne
  · simp at w'
  · exact (old_tip_not_new I D hr (Tree.frontier_tips (cert r) t hf h1) he' hid).elim
  · simp at w
  · simp at w
  · simp at w
  · exact (old_tip_not_new I D hr' (Tree.frontier_tips (cert r') t' hf' h1') he hid.symm).elim
  · simp at w'
  · have htt : t ≠ t' := by
      rintro rfl
      exact hne (by simp only at hid; rw [hid])
    have ap := I.apart r hr r' hr' t hf t' hf' hw hw' htt
    have c1 := X.frontier_core r hr t hf hw
    have c2 := X.frontier_core r' hr' t' hf' hw'
    have hne' : t.obj ≠ t'.obj := by
      intro h0
      unfold Apart at ap
      have := t.obj.ordered
      rw [← h0] at ap
      omega
    exact X.cores_sep _ c1 _ c2 hne'

/-- **One stage preserves the budget and colour invariant.** The hypothesis that the core
registry is empty before the prefix is needed: `Inv`/`Extra` at stage 0 say nothing about
`st.cores`, and a stray core survives stage 0 (counterexample in `CD_log.md`). -/
theorem step_extra (hc0 : n = 0 → st.cores = ∅) :
    Extra M (n + 1) (nextSt M n st D.plans D.out) (D.newCert cert)
    (Function.update hist n D.retained) where
  hist_min := extra_hist_min I X D
  hist_key := extra_hist_key I X D
  cross := extra_cross I X D
  cores_sep := extra_cores_sep X D
  core_shape := extra_core_shape I X D hc0
  frontier_core := extra_frontier_core I X D
  halo := extra_halo I X D
  term_sep := extra_term_sep I X D

end Step

/-- Every reachable state carries a forest with both invariants. -/
theorem exists_forest_extra {M : Params} {occ : Key → Prop} {n : ℕ} {st : St}
    (h : Reachable M occ n st) :
    ∃ cert hist, Inv M occ n st cert ∧ Extra M n st cert hist := by
  have key : ∃ cert hist, Inv M occ n st cert ∧ Extra M n st cert hist ∧ (n = 0 → st.cores = ∅) := by
    induction h with
    | zero =>
      have hempty : ∀ {α : Type} {P : Prop} {x : α}, x ∈ (∅ : Finset α) → P :=
        fun h => absurd h (notMem_empty _)
      have I0 : Inv M occ 0 (⟨∅, ∅⟩ : St)
          (fun _ => .tip ⟨((0, 0, 0), none), ⟨0, 0, le_rfl, 0, true⟩, 1⟩) :=
        ⟨fun _ => rfl, fun _ => hempty, fun _ => hempty, fun _ => hempty, fun _ => hempty,
         fun _ => hempty, fun _ => hempty, fun _ => hempty, fun _ => hempty⟩
      refine ⟨_, fun _ => ∅, I0, ?_, fun _ => rfl⟩
      exact ⟨fun _ _ => hempty, fun _ => hempty, fun _ => hempty, fun _ => hempty,
        fun _ => hempty, fun _ => hempty, fun _ => hempty, fun _ => hempty⟩
    | step _ hs ih =>
      obtain ⟨cert, hist, I, X, hc0⟩ := ih
      obtain ⟨D, rfl⟩ := hs
      exact ⟨_, _, step_inv I D, step_extra I X D hc0, fun h => absurd h (Nat.succ_ne_zero _)⟩
  obtain ⟨cert, hist, I, X, _⟩ := key
  exact ⟨cert, hist, I, X⟩


theorem gap_le_abs (x y : Object) : (x.gap y : ℝ) ≤ |(x.lo : ℝ) - y.lo| := by
  have o1 : (x.lo : ℝ) ≤ x.hi := by exact_mod_cast x.ordered
  have o2 : (y.lo : ℝ) ≤ y.hi := by exact_mod_cast y.ordered
  unfold Object.gap PR.gapI
  push_cast
  simp only [max_le_iff]
  refine ⟨abs_nonneg _, ?_, ?_⟩
  · linarith [neg_le_abs ((x.lo : ℝ) - y.lo)]
  · linarith [le_abs_self ((x.lo : ℝ) - y.lo)]

theorem processed_packing (M : Params) (T : Finset (Tip ID)) (a lft : ℝ) (ha : 0 ≤ a)
    (hw : ∀ tp ∈ T, 1 ≤ tp.obj.req ∧ (tp.weight : ℝ) ≤ M.G * tp.obj.req ∧
      M.qm * tp.obj.req ≤ a ∧ lft ≤ tp.obj.lo ∧
      (tp.obj.lo : ℝ) ≤ lft + (M.d + 2 * M.H) * a)
    (hsep : ∀ tp ∈ T, ∀ tp' ∈ T, tp ≠ tp' →
      M.A * (min (tp.obj.req : ℝ) tp'.obj.req) ^ M.p < (tp.obj.gap tp'.obj : ℝ)) :
    ∑ tp ∈ T, (tp.weight : ℝ) ≤
      M.G * (a / M.qm + M.p / (M.p - 1) * ((M.d + 2 * M.H) * a) / M.A) := by
  classical
  have hA := M.A_pos'
  have hG : 0 ≤ M.G := by linarith [M.hG]
  have hqm : 0 < M.qm := by linarith [M.hqm]
  have hp1 : 0 < M.p - 1 := by linarith [M.hp]
  have hR : 0 ≤ (M.d + 2 * M.H) * a :=
    mul_nonneg (by linarith [M.hd, M.H_nonneg]) ha
  have hrhs : 0 ≤ M.G * (a / M.qm + M.p / (M.p - 1) * ((M.d + 2 * M.H) * a) / M.A) := by
    have : 0 ≤ M.p / (M.p - 1) * ((M.d + 2 * M.H) * a) / M.A :=
      div_nonneg (mul_nonneg (div_nonneg (by linarith [M.hp]) hp1.le) hR) hA.le
    exact mul_nonneg hG (add_nonneg (div_nonneg ha hqm.le) this)
  by_cases hT : T.Nonempty
  · obtain ⟨j, hjT, hjmax⟩ := Finset.exists_max_image T (fun tp => tp.obj.req) hT
    let f : Tip ID := ⟨((0, 0, 0), none), ⟨0, 0, le_rfl, 0, false⟩, 0⟩
    have := packet_packing (fun tp : Tip ID => tp.weight) T f (fun tp => tp.obj.req)
      (fun tp => (tp.obj.lo : ℝ)) M.A M.p lft ((M.d + 2 * M.H) * a) M.G (a / M.qm) ⟨j, hjT⟩
      hA M.hp hR hG (fun c hc => (hw c hc).1)
      (by
        intro c hc d hd hcd
        have := hsep c hc d hd hcd
        simp only [Nat.cast_min] at this ⊢
        exact this.trans_le (gap_le_abs _ _))
      (fun c hc => ⟨(hw c hc).2.2.2.1, by linarith [(hw c hc).2.2.2.2]⟩)
      (fun c hc => hjmax c hc)
      (by
        have := (hw j hjT).2.2.1
        rw [le_div_iff₀ hqm]
        linarith)
      (fun c hc => (hw c hc).2.1)
    simpa [f] using this
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simpa using hrhs

/-- **Copy budget**: for every root and every set of its leaves (in particular the leaves
of a pruned subtree), the leaves of one owner weigh at most `B` times its scale. -/
theorem budget_owner {M : Params} {occ : Key → Prop} {n : ℕ} {st : St} {cert : Object → Tree ID}
    {hist : ℕ → Finset Key} (I : Inv M occ n st cert) (X : Extra M n st cert hist)
    {r : Object} (hr : r ∈ st.roots) (e : Key) :
    (∑ tp ∈ (cert r).tips.filter (fun tp => tp.id.1 = e), (tp.weight : ℝ)) ≤ M.Bc * scale e := by
  classical
  have hA := M.A_pos'
  have hqm : 0 < M.qm := by linarith [M.hqm]
  have hp1 : 0 < M.p - 1 := by linarith [M.hp]
  have hG : 0 ≤ M.G := by linarith [M.hG]
  have hdH : 0 ≤ M.d + 2 * M.H := by linarith [M.hd, M.H_nonneg]
  have hBc : 0 ≤ M.Bc := by
    unfold Params.Bc
    have : 0 ≤ M.G * (M.p / (M.p - 1)) * (M.d + 2 * M.H) / M.A :=
      div_nonneg (mul_nonneg (mul_nonneg hG (div_nonneg (by linarith [M.hp]) hp1.le)) hdH) hA.le
    have : 0 ≤ M.G / M.qm := div_nonneg hG hqm.le
    linarith
  set S := (cert r).tips.filter (fun tp => tp.id.1 = e) with hS
  by_cases hne : S.Nonempty
  · obtain ⟨tp0, h0⟩ := hne
    obtain ⟨h0t, h0e⟩ := Finset.mem_filter.mp h0
    have hid0 : tp0.id ∈ (cert r).ids := by
      rw [Tree.ids_eq_tips]; exact Finset.mem_image_of_mem _ h0t
    obtain ⟨j, hj, _, kj⟩ := X.hist_key r hr tp0.id hid0
    rw [h0e] at kj
    have hsc : ((scale e : ℕ) : ℝ) = M.a j := by rw [kj.scale]
    have hsm := kj.small
    push_cast at hsm
    have hval := I.valid r hr
    have htok := Tree.allTips_iff.mp (I.tips r hr)
    -- waiting leaves
    have hW : ∑ tp ∈ S.filter (fun tp => tp.obj.wait = true), (tp.weight : ℝ) ≤ scale e := by
      have hcard : (S.filter (fun tp => tp.obj.wait = true)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u hu v hv
        obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
        obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
        obtain ⟨hu3, hu4⟩ := Finset.mem_filter.mp hu1
        obtain ⟨hv3, hv4⟩ := Finset.mem_filter.mp hv1
        have e1 := (htok u hu3).1 hu2
        have e2 := (htok v hv3).1 hv2
        refine hval.tip_unique hu3 hv3 (Prod.ext (hu4.trans hv4.symm) ?_)
        rw [e1.1, e2.1]
      have : ∀ tp ∈ S.filter (fun tp => tp.obj.wait = true), (tp.weight : ℝ) = scale e := by
        intro tp htp
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp htp
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
        have := (X.halo r hr tp h3).2.1 h2
        rw [this, h4]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      have : ((S.filter (fun tp => tp.obj.wait = true)).card : ℝ) ≤ 1 := by exact_mod_cast hcard
      have h0 : (0 : ℝ) ≤ scale e := Nat.cast_nonneg _
      exact (mul_le_mul_of_nonneg_right this h0).trans (by rw [one_mul])
    -- processed leaves
    have hT : ∑ tp ∈ S.filter (fun tp => ¬ tp.obj.wait = true), (tp.weight : ℝ) ≤
        M.G * ((M.a j : ℝ) / M.qm + M.p / (M.p - 1) * ((M.d + 2 * M.H) * M.a j) / M.A) := by
      have haj : (0 : ℝ) ≤ M.a j := Nat.cast_nonneg _
      refine processed_packing M _ (M.a j) (lo e - M.H * M.a j) haj ?_ ?_
      · intro tp htp
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp htp
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
        have hw : tp.obj.wait = false := by simpa using h2
        obtain ⟨hh, _, hh3⟩ := X.halo r hr tp h3
        obtain ⟨q1, q2, q3⟩ := hh3 hw
        rw [h4, hsc] at q2 hh
        have hv := hval.tips_valid tp h3
        have wmass : (tp.weight : ℝ) = (tp.obj.mass : ℝ) := by
          cases hv with
          | tip _ _ size =>
            simp only [hw, Bool.false_eq_true, ite_false] at size
            exact_mod_cast size.symm
        have hm : (tp.obj.mass : ℝ) = max (tp.obj.len : ℝ) (tp.obj.req : ℝ) := by
          simp [Object.mass]
        have hreq : (1 : ℝ) ≤ tp.obj.req := by exact_mod_cast q1
        refine ⟨q1, ?_, q2, ?_, ?_⟩
        · rw [wmass, hm]
          refine max_le q3 ?_
          exact le_mul_of_one_le_left (by linarith) M.hG
        · linarith [hh.1]
        · have o : (tp.obj.lo : ℝ) ≤ tp.obj.hi := by exact_mod_cast tp.obj.ordered
          have : (lo e : ℝ) ≤ hi e := by exact_mod_cast kj.ordered
          linarith [hh.2]
      · intro tp htp tp' htp' hne
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp htp
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
        obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp htp'
        obtain ⟨h3', h4'⟩ := Finset.mem_filter.mp h1'
        exact X.term_sep r hr r hr tp h3 tp' h3' (by simpa using h2) (by simpa using h2')
          (h4.trans h4'.symm) hne
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun tp => tp.obj.wait = true)
      (fun tp => (tp.weight : ℝ))
    rw [← hsplit]
    have hBe : M.Bc * (scale e : ℝ) = (scale e : ℝ) +
        M.G * ((M.a j : ℝ) / M.qm + M.p / (M.p - 1) * ((M.d + 2 * M.H) * M.a j) / M.A) := by
      unfold Params.Bc
      rw [hsc]
      ring
    rw [hBe]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simpa using mul_nonneg hBc (Nat.cast_nonneg (scale e))

/-- **`W ≤ B N`** for every subset of the leaves of a root. -/
theorem budget {M : Params} {occ : Key → Prop} {n : ℕ} {st : St} {cert : Object → Tree ID}
    {hist : ℕ → Finset Key} (I : Inv M occ n st cert) (X : Extra M n st cert hist)
    {r : Object} (hr : r ∈ st.roots) (s : Finset (Tip ID)) (hs : s ⊆ (cert r).tips) :
    (∑ tp ∈ s, (tp.weight : ℝ)) ≤ M.Bc * uweight s := by
  classical
  have hmaps : ∀ tp ∈ s, tp.id.1 ∈ owners s := fun tp htp =>
    Finset.mem_image_of_mem _ htp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold uweight
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _))
    (budget_owner I X hr e)
  intro tp htp
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp htp
  exact Finset.mem_filter.mpr ⟨hs h1, h2⟩

/-- **Two colours**: one colouring of all keys such that distinct owners of the same colour
anywhere in the forest have disjoint boxes. -/
theorem colours {M : Params} {occ : Key → Prop} {n : ℕ} {st : St} {cert : Object → Tree ID}
    {hist : ℕ → Finset Key} (I : Inv M occ n st cert) (X : Extra M n st cert hist) :
    ∃ col : Key → Bool, ∀ r ∈ st.roots, ∀ r' ∈ st.roots, ∀ i ∈ (cert r).ids,
      ∀ i' ∈ (cert r').ids, i.1 ≠ i'.1 → col i.1 = col i'.1 → Disjoint (box i.1) (box i'.1) := by
  classical
  have _ := I
  let idx : Key → ℕ := fun e => if h : ∃ j, KeyOK M j e then Classical.choose h else 0
  have hidx : ∀ e j, KeyOK M j e → idx e = j := by
    intro e j hk
    have h : ∃ j, KeyOK M j e := ⟨j, hk⟩
    simp only [idx, h, ↓reduceDIte]
    exact (Classical.choose_spec h).stage_unique hk
  let col : Key → Bool := fun e => (Classical.choose (CertificatePly.two_colours (X.hist_min (idx e)))) e
  refine ⟨col, ?_⟩
  intro r hr r' hr' i hi i' hi' hne hcol
  obtain ⟨j, hj, hm, kj⟩ := X.hist_key r hr i hi
  obtain ⟨j', hj', hm', kj'⟩ := X.hist_key r' hr' i' hi'
  rcases lt_trichotomy j j' with h | h | h
  · exact X.cross r hr r' hr' i hi i' hi' j j' kj kj' h
  · subst h
    have hc : ∀ e, KeyOK M j e → col e = Classical.choose (CertificatePly.two_colours (X.hist_min j)) e := by
      intro e he
      have key : ∀ k, k = j → Classical.choose (CertificatePly.two_colours (X.hist_min k)) e =
          Classical.choose (CertificatePly.two_colours (X.hist_min j)) e := by
        rintro k rfl; rfl
      exact key _ (hidx e j he)
    rw [hc _ kj, hc _ kj'] at hcol
    exact (Classical.choose_spec (CertificatePly.two_colours (X.hist_min j))) _ hm _ hm' hne hcol
  · exact (X.cross r' hr' r hr i' hi' i hi j' j kj' kj h).symm

end ImbrieModel.CD
