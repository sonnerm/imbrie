import imbrie.FHDefs
import imbrie.PPA4d

/-! # FH · tier 1, helpers for T1-5a (`adm_fk`) and T1-6 (`restrict_mem_LAdm`)

Nothing here changes a frozen statement. The invariant `SInv` of the formal register along a prefix
of a history, the one-commit lemma `commit_inv`, and the facts `rel_facts` about the register before
a record of an ordered admissible history (tags, far cores, cells split by the guard). `adm_far`
(in `FHTier1`) enters as a hypothesis `hfar` and is supplied there.
-/

set_option autoImplicit false

namespace PX.FH

open PP

/-! ## Lists -/

theorem filter_partition {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.Pairwise (fun a b => p b = true → p a = true) →
      l.filter p ++ l.filter (fun a => !p a) = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hp])]
      simp only [List.cons_append]
      rw [filter_partition p l h.2]
    · have hn : ∀ b ∈ l, p b = false := fun b hb => by
        by_contra hb'
        exact hp (h.1 b hb (by simpa using hb'))
      have h1 : l.filter p = [] := List.filter_eq_nil_iff.2 (fun b hb => by simp [hn b hb])
      have h2 : l.filter (fun a => !p a) = l :=
        List.filter_eq_self.2 (fun b hb => by simp [hn b hb])
      rw [List.filter_cons_of_neg hp, List.filter_cons_of_pos (by simpa using hp), h1, h2]
      rfl

/-! ## Intervals -/

theorem gap_comm' (I J : Iv) : I.gap J = J.gap I := by
  unfold Iv.gap
  rw [max_comm I.lo, min_comm I.hi]

theorem gap_le_len2 {B B' S S' : Iv} (hB : B.Sub S) (hB' : B'.Sub S') (h : S.Meets S') :
    B.gap B' ≤ S.len + S'.len := by
  have := B.le
  have := B'.le
  have := S.le
  have := S'.le
  unfold Iv.Sub at hB hB'
  unfold Iv.Meets at h
  unfold Iv.gap Iv.len
  omega

theorem subT {I J K : Iv} (h1 : I.Sub J) (h2 : J.Sub K) : I.Sub K :=
  ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

/-! ## The register along a prefix -/

theorem applyRecs_snoc (a : ℕ → ℕ) (x : CC) (L : Hist) (r : BirthRec) :
    applyRecs a x (L ++ [r]) = commitCC (a r.k) (applyRecs a x L) r.B r.S := by
  simp [applyRecs, List.foldl_append]

theorem mem_commit_cores (a : ℕ) (x : CC) (B S : Iv) (P : Core) :
    P ∈ (commitCC a x B S).cores ↔ (P ∈ x.cores ∧ ¬ P.iv.Sub B) ∨ P = ⟨B, a, S⟩ := by
  simp [commitCC]

theorem mem_commit_cells (a : ℕ) (x : CC) (B S c : Iv) :
    c ∈ (commitCC a x B S).cells ↔ (c ∈ x.cells ∧ ¬ c.Sub S) ∨ c = S := by
  simp [commitCC]

/-- Cores and cells of `applyRecs y M` are those of `y` or those created by `M`. -/
theorem applyRecs_mem (a : ℕ → ℕ) (M : Hist) : ∀ (y : CC),
    (∀ P ∈ (applyRecs a y M).cores, P ∈ y.cores ∨ ∃ m ∈ M, P = ⟨m.B, a m.k, m.S⟩) ∧
    (∀ c ∈ (applyRecs a y M).cells, c ∈ y.cells ∨ ∃ m ∈ M, c = m.S) := by
  induction M with
  | nil => intro y; exact ⟨fun P hP => Or.inl hP, fun c hc => Or.inl hc⟩
  | cons m M ih =>
    intro y
    obtain ⟨h1, h2⟩ := ih (commitCC (a m.k) y m.B m.S)
    refine ⟨fun P hP => ?_, fun c hc => ?_⟩
    · rcases h1 P hP with h | ⟨m', hm', e⟩
      · rcases (mem_commit_cores _ _ _ _ _).1 h with ⟨h, -⟩ | e
        · exact Or.inl h
        · exact Or.inr ⟨m, List.mem_cons_self, e⟩
      · exact Or.inr ⟨m', List.mem_cons_of_mem _ hm', e⟩
    · rcases h2 c hc with h | ⟨m', hm', e⟩
      · rcases (mem_commit_cells _ _ _ _ _).1 h with ⟨h, -⟩ | e
        · exact Or.inl h
        · exact Or.inr ⟨m, List.mem_cons_self, e⟩
      · exact Or.inr ⟨m', List.mem_cons_of_mem _ hm', e⟩

/-- The invariant of the register `x` after the records `L` (a prefix of an admissible history):
(K1), (K2) with the guard of every core inside a stored cell, (K3), disjoint cells, tags of the
records, no repeated core. -/
structure SInv (F : FPar) (x : CC) (L : Hist) : Prop where
  k1 : x.cores.Pairwise fun P Q => F.sep (min P.tag Q.tag) < P.iv.gap Q.iv
  k2c : ∀ P ∈ x.cores, ∃ c ∈ x.cells, P.guard.Sub c
  k2g : ∀ c ∈ x.cells, ∃ P ∈ x.cores, P.guard = c ∧
    (∀ Q ∈ x.cores, Q.iv.Sub c → Q.tag ≤ P.tag) ∧ ∀ Q ∈ x.cores, Q.guard = c → Q = P
  k3 : ∀ P ∈ x.cores, P.iv.Sub P.guard ∧ P.guard.len ≤ F.gl P.tag
  tag : ∀ P ∈ x.cores, ∃ r ∈ L, P.tag = F.a r.k
  cd : x.cells.Pairwise fun c c' => ¬ c.Meets c'
  nd : x.cores.Nodup

theorem sinv_empty (F : FPar) : SInv F CC.empty [] where
  k1 := List.Pairwise.nil
  k2c := fun P hP => absurd hP (by simp [CC.empty])
  k2g := fun c hc => absurd hc (by simp [CC.empty])
  k3 := fun P hP => absurd hP (by simp [CC.empty])
  tag := fun P hP => absurd hP (by simp [CC.empty])
  cd := List.Pairwise.nil
  nd := List.nodup_nil

/-- **One commit preserves the invariant**, given the three facts about the register before the
record (tags `≤ a_k`; every core inside `B` or far; every cell inside `S` or disjoint from it). -/
theorem commit_inv (F : FPar) (hsep : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k)) (L : Hist) (x : CC)
    (r : BirthRec) (h : SInv F x L)
    (F1 : ∀ P ∈ x.cores, P.tag ≤ F.a r.k)
    (F2 : ∀ P ∈ x.cores, P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv)
    (F3 : ∀ c ∈ x.cells, c.Sub r.S ∨ ¬ c.Meets r.S)
    (BS : r.B.Sub r.S) (glen : r.S.len ≤ F.gl (F.a r.k)) :
    SInv F (commitCC (F.a r.k) x r.B r.S) (L ++ [r]) := by
  have hnewB : ∀ P : Core, P ∈ x.cores → P.iv.Sub r.B → P.iv.Sub r.S := fun P _ h1 => subT h1 BS
  refine
    { k1 := ?_, k2c := ?_, k2g := ?_, k3 := ?_, tag := ?_, cd := ?_, nd := ?_ }
  · show (x.cores.filter _ ++ [_]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.sublist List.filter_sublist h.k1, List.pairwise_singleton _ _, ?_⟩
    intro P hP Q hQ
    rw [List.mem_singleton] at hQ
    subst hQ
    obtain ⟨hPx, hPn⟩ := List.mem_filter.1 hP
    have hPn' : ¬ P.iv.Sub r.B := by simpa using hPn
    have h1 := F1 P hPx
    show F.sep (min P.tag (F.a r.k)) < P.iv.gap r.B
    rw [min_eq_left h1]
    rcases F2 P hPx with h2 | h2
    · exact absurd h2 hPn'
    · rwa [gap_comm']
  · intro P hP
    rcases (mem_commit_cores _ _ _ _ _).1 hP with ⟨hPx, hPn⟩ | rfl
    · obtain ⟨c, hc, hsub⟩ := h.k2c P hPx
      by_cases hcS : c.Sub r.S
      · exact ⟨r.S, (mem_commit_cells _ _ _ _ _).2 (Or.inr rfl), subT hsub hcS⟩
      · exact ⟨c, (mem_commit_cells _ _ _ _ _).2 (Or.inl ⟨hc, hcS⟩), hsub⟩
    · exact ⟨r.S, (mem_commit_cells _ _ _ _ _).2 (Or.inr rfl), ⟨le_rfl, le_rfl⟩⟩
  · intro c hc
    rcases (mem_commit_cells _ _ _ _ _).1 hc with ⟨hcx, hcS⟩ | rfl
    · have hnm : ¬ c.Meets r.S := (F3 c hcx).resolve_left hcS
      obtain ⟨P, hP, hg, hmax, huniq⟩ := h.k2g c hcx
      have hPB : ¬ P.iv.Sub r.B := by
        intro hsub
        have h1 : P.iv.Sub c := hg ▸ (h.k3 P hP).1
        exact hnm (A4d.meets_of_common h1 (hnewB P hP hsub))
      refine ⟨P, (mem_commit_cores _ _ _ _ _).2 (Or.inl ⟨hP, hPB⟩), hg, ?_, ?_⟩
      · intro Q hQ hQc
        rcases (mem_commit_cores _ _ _ _ _).1 hQ with ⟨hQx, -⟩ | rfl
        · exact hmax Q hQx hQc
        · exact absurd (A4d.meets_of_common hQc BS) hnm
      · intro Q hQ hQg
        rcases (mem_commit_cores _ _ _ _ _).1 hQ with ⟨hQx, -⟩ | rfl
        · exact huniq Q hQx hQg
        · exact absurd (hQg ▸ A4d.meets_refl _ : c.Meets r.S) hnm
    · refine ⟨⟨r.B, F.a r.k, r.S⟩, (mem_commit_cores _ _ _ _ _).2 (Or.inr rfl), rfl, ?_, ?_⟩
      · intro Q hQ _
        rcases (mem_commit_cores _ _ _ _ _).1 hQ with ⟨hQx, -⟩ | rfl
        · exact F1 Q hQx
        · exact le_rfl
      · intro Q hQ hQg
        rcases (mem_commit_cores _ _ _ _ _).1 hQ with ⟨hQx, hQn⟩ | rfl
        · exfalso
          obtain ⟨hk1, hk2⟩ := h.k3 Q hQx
          obtain ⟨r', -, e⟩ := h.tag Q hQx
          have hs := hsep r'.k
          have hg2 : r.B.gap Q.iv ≤ r.S.len := by
            apply A4d.gap_le_len BS
            rw [hQg] at hk1
            exact hk1
          rcases F2 Q hQx with h2 | h2
          · exact hQn h2
          · rw [e] at h2 hk2
            rw [hQg] at hk2
            omega
        · rfl
  · intro P hP
    rcases (mem_commit_cores _ _ _ _ _).1 hP with ⟨hPx, -⟩ | rfl
    · exact h.k3 P hPx
    · exact ⟨BS, glen⟩
  · intro P hP
    rcases (mem_commit_cores _ _ _ _ _).1 hP with ⟨hPx, -⟩ | rfl
    · obtain ⟨r', hr', e⟩ := h.tag P hPx
      exact ⟨r', List.mem_append_left _ hr', e⟩
    · exact ⟨r, by simp, rfl⟩
  · show (x.cells.filter _ ++ [_]).Pairwise _
    rw [List.pairwise_append]
    refine ⟨List.Pairwise.sublist List.filter_sublist h.cd, List.pairwise_singleton _ _, ?_⟩
    intro c hc d hd
    rw [List.mem_singleton] at hd
    subst hd
    obtain ⟨hcx, hcn⟩ := List.mem_filter.1 hc
    have hcn' : ¬ c.Sub r.S := by simpa using hcn
    exact (F3 c hcx).resolve_left hcn'
  · show (x.cores.filter _ ++ [_]).Nodup
    rw [List.nodup_append]
    refine ⟨h.nd.filter _, List.nodup_singleton _, ?_⟩
    intro P hP Q hQ
    rw [List.mem_singleton] at hQ
    subst hQ
    obtain ⟨-, hPn⟩ := List.mem_filter.1 hP
    intro e
    have hPn' : ¬ P.iv.Sub r.B := by simpa using hPn
    exact hPn' (by rw [e]; exact ⟨le_rfl, le_rfl⟩)

/-- The closure loop ended: every core is inside `B` or far from it. -/
theorem closLoop_far (sep : ℕ → ℕ) (cores : List Core) (f : ℕ) :
    ∀ (B0 B : Iv), closLoop sep cores f B0 = some B →
      ∀ P ∈ cores, P.iv.Sub B ∨ sep P.tag < B.gap P.iv := by
  have key : ∀ (B0 B : Iv), B = B0 →
      Reg.firstCore (cores.filter (fun P => !decide (P.iv.Sub B0) &&
        decide (B0.gap P.iv ≤ sep P.tag))) = none →
      ∀ P ∈ cores, P.iv.Sub B ∨ sep P.tag < B.gap P.iv := by
    intro B0 B hB hn P hP
    subst hB
    have := A4d.firstCore_none hn
    by_contra hc
    obtain ⟨hc1, hc2⟩ := not_or.1 hc
    replace hc2 := not_lt.1 hc2
    have hm : P ∈ cores.filter (fun P => !decide (P.iv.Sub B) &&
        decide (B.gap P.iv ≤ sep P.tag)) := by
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]
      exact ⟨hP, hc1, hc2⟩
    rw [this] at hm
    simp at hm
  induction f with
  | zero =>
    intro B0 B h
    unfold closLoop at h
    split at h
    · rename_i hn
      simp only [Option.some.injEq] at h
      exact key B0 B h.symm hn
    · simp at h
  | succ f ih =>
    intro B0 B h
    unfold closLoop at h
    split at h
    · rename_i hn
      simp only [Option.some.injEq] at h
      exact key B0 B h.symm hn
    · exact ih _ _ h

theorem applyRecs_app'(a : ℕ → ℕ) (x : CC) (l1 l2 : Hist) :
    applyRecs a x (l1 ++ l2) = applyRecs a (applyRecs a x l1) l2 := by
  simp [applyRecs, List.foldl_append]

theorem ordered_mono {H : Hist} (h : H.Ordered) :
    H.Pairwise (fun a b => a.k ≤ b.k) :=
  h.imp fun hab => by rcases hab with h1 | ⟨h1, _⟩ <;> omega

/-- `H.before t` is a prefix of an ordered history. -/
theorem before_prefix {H : Hist} (h : H.Ordered) (t : ℕ) :
    H.before t ++ H.filter (fun m => !decide (m.k < t)) = H := by
  apply filter_partition
  refine (ordered_mono h).imp ?_
  intro a b hab hb
  have hb' : b.k < t := by simpa using hb
  simpa using lt_of_le_of_lt hab hb'

/-- **Facts about the register before a record** of an ordered admissible history: the tags are
`≤ a_k`, every core is inside `B` or far from it, every cell is inside `S` or disjoint from it. -/
theorem rel_facts (F : FPar) (hmono : Monotone F.a) (hsep : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k))
    (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (H : Hist)
    (hA : Adm F guard hard CC.empty H)
    (hfar : ∀ r ∈ H, ∀ P ∈ (fRegFrom F.a CC.empty H r.k).cores,
      P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv)
    (L L2 : Hist) (r : BirthRec) (hH : H = L ++ r :: L2)
    (h : SInv F (applyRecs F.a CC.empty L) L) :
    (∀ P ∈ (applyRecs F.a CC.empty L).cores, P.tag ≤ F.a r.k) ∧
    (∀ P ∈ (applyRecs F.a CC.empty L).cores, P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv) ∧
    (∀ c ∈ (applyRecs F.a CC.empty L).cells, c.Sub r.S ∨ ¬ c.Meets r.S) := by
  subst hH
  have hmem : r ∈ L ++ r :: L2 := by simp
  have hOrd := hA.ordered
  have hmo := ordered_mono hOrd
  unfold Hist.Ordered at hOrd
  rw [List.pairwise_append] at hOrd hmo
  obtain ⟨hOL, hOr, hOx⟩ := hOrd
  obtain ⟨-, hmor, hmox⟩ := hmo
  have hle : ∀ m ∈ L, m.k ≤ r.k := fun m hm => hmox m hm r List.mem_cons_self
  have hge : ∀ m ∈ L2, r.k ≤ m.k := by
    intro m hm
    rw [List.pairwise_cons] at hmor
    exact hmor.1 m hm
  have hpart : L.filter (fun m => decide (m.k < r.k)) ++
      L.filter (fun m => !decide (m.k < r.k)) = L := by
    apply filter_partition
    refine (ordered_mono hOL).imp ?_
    intro a b hab hb
    have hb' : b.k < r.k := by simpa using hb
    simpa using lt_of_le_of_lt hab hb'
  have hbefore : (L ++ r :: L2).before r.k = L.filter (fun m => decide (m.k < r.k)) := by
    unfold Hist.before
    rw [List.filter_append]
    have : (r :: L2).filter (fun m => decide (m.k < r.k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · simp
      · have := hge m hm
        simp
        omega
    rw [this, List.append_nil]
  have hxk : fRegFrom F.a CC.empty (L ++ r :: L2) r.k =
      applyRecs F.a CC.empty (L.filter (fun m => decide (m.k < r.k))) := by
    unfold fRegFrom; rw [hbefore]
  have hMk : ∀ m ∈ L.filter (fun m => !decide (m.k < r.k)), m.k = r.k := by
    intro m hm
    obtain ⟨hmL, hm2⟩ := List.mem_filter.1 hm
    have : ¬ m.k < r.k := by simpa using hm2
    exact le_antisymm (hle m hmL) (not_lt.1 this)
  have hx : applyRecs F.a CC.empty L =
      applyRecs F.a (applyRecs F.a CC.empty (L.filter (fun m => decide (m.k < r.k))))
        (L.filter (fun m => !decide (m.k < r.k))) := by
    rw [← applyRecs_app', hpart]
  have hrec := hA.recs r hmem
  rw [hxk] at hrec
  have hsepc := hA.sep
  unfold SameClockSep at hsepc
  rw [List.pairwise_append] at hsepc
  obtain ⟨-, -, hsepx⟩ := hsepc
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨m, hm, e⟩ := h.tag P hP
    rw [e]
    exact hmono (hle m hm)
  · intro P hP
    rw [hx] at hP
    rcases (applyRecs_mem F.a _ _).1 P hP with h1 | ⟨m, hm, e⟩
    · exact hfar r hmem P (by rw [hxk]; exact h1)
    · have hmL := (List.mem_filter.1 hm).1
      have hs := hsepx m hmL r List.mem_cons_self (hMk m hm)
      right
      rw [e]
      show F.sep (F.a m.k) < r.B.gap m.B
      rw [gap_comm']
      exact hs
  · intro c hc
    rw [hx] at hc
    rcases (applyRecs_mem F.a _ _).2 c hc with h1 | ⟨m, hm, e⟩
    · by_cases hmt : c.Meets r.S
      · exact Or.inl (hrec.cells c h1 hmt)
      · exact Or.inr hmt
    · right
      rw [e]
      intro hmeet
      have hmL := (List.mem_filter.1 hm).1
      have hrm := hA.recs m (List.mem_append_left _ hmL)
      have hs := hsepx m hmL r List.mem_cons_self (hMk m hm)
      have hg := gap_le_len2 hrm.BS hrec.BS hmeet
      have hgm := hrm.glen
      have hgr := hrec.glen
      have hs2 := hsep r.k
      rw [hMk m hm] at hs hgm
      omega

/-- **The invariant along every prefix** of an ordered admissible history. -/
theorem adm_inv (F : FPar) (hmono : Monotone F.a) (hsep : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k))
    (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (H : Hist)
    (hA : Adm F guard hard CC.empty H)
    (hfar : ∀ r ∈ H, ∀ P ∈ (fRegFrom F.a CC.empty H r.k).cores,
      P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv) :
    ∀ (L L2 : Hist), L ++ L2 = H → SInv F (applyRecs F.a CC.empty L) L := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro L2 _; exact sinv_empty F
  | append_singleton L r ih =>
    intro L2 hL
    have hH : H = L ++ r :: L2 := by rw [← hL]; simp
    have hIH := ih (r :: L2) hH.symm
    obtain ⟨F1, F2, F3⟩ := rel_facts F hmono hsep guard hard H hA hfar L L2 r hH hIH
    have hrec := hA.recs r (by rw [hH]; simp)
    rw [applyRecs_snoc]
    exact commit_inv F hsep L _ r hIH F1 F2 F3 hrec.BS hrec.glen

theorem adm_inv_before (F : FPar) (hmono : Monotone F.a)
    (hsep : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k))
    (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (H : Hist)
    (hA : Adm F guard hard CC.empty H)
    (hfar : ∀ r ∈ H, ∀ P ∈ (fRegFrom F.a CC.empty H r.k).cores,
      P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv) (t : ℕ) :
    SInv F (fReg F.a H t) (H.before t) :=
  adm_inv F hmono hsep guard hard H hA hfar (H.before t) _ (before_prefix hA.ordered t)

/-! ## Local histories -/

theorem meets_of_sub_meets {K I Q : Iv} (h : K.Sub I) (hm : K.Meets Q) : I.Meets Q := by
  unfold Iv.Sub at h
  unfold Iv.Meets at hm ⊢
  have := K.le
  omega

theorem snap_mono {cells cells' : List Iv} (h : ∀ c ∈ cells', c ∈ cells) (B : Iv) :
    (snap cells' B).Sub (snap cells B) := by
  set m := cells.filter (fun c => decide (c.Meets B)) with hm
  set m' := cells'.filter (fun c => decide (c.Meets B)) with hm'
  have hsub : ∀ c ∈ m', c ∈ m := by
    intro c hc
    simp only [hm, hm', List.mem_filter] at hc ⊢
    exact ⟨h c hc.1, hc.2⟩
  obtain ⟨L1, -⟩ := foldl_min_spec m B.lo
  obtain ⟨L1', L2'⟩ := foldl_min_spec m' B.lo
  obtain ⟨H1, -⟩ := foldl_max_spec m B.hi
  obtain ⟨H1', H2'⟩ := foldl_max_spec m' B.hi
  have hLI : snapLo cells B ≤ B.lo := foldl_min_le m _
  have hHI : B.hi ≤ snapHi cells B := le_foldl_max m _
  constructor
  · show snapLo cells B ≤ snapLo cells' B
    rcases L2' with h2 | ⟨e, he, h2⟩
    · rw [show snapLo cells' B = B.lo from h2]; exact hLI
    · rw [show snapLo cells' B = e.lo from h2]; exact L1 e (hsub e he)
  · show snapHi cells' B ≤ snapHi cells B
    rcases H2' with h2 | ⟨e, he, h2⟩
    · rw [show snapHi cells' B = B.hi from h2]; exact hHI
    · rw [show snapHi cells' B = e.hi from h2]; exact H1 e (hsub e he)

theorem nodup_cores (a : ℕ → ℕ) : ∀ L : Hist, (applyRecs a CC.empty L).cores.Nodup := by
  intro L
  induction L using List.reverseRecOn with
  | nil => exact List.nodup_nil
  | append_singleton L r ih =>
    rw [applyRecs_snoc]
    show (List.filter _ _ ++ [_]).Nodup
    rw [List.nodup_append]
    refine ⟨ih.filter _, List.nodup_singleton _, ?_⟩
    intro P hP Q hQ
    rw [List.mem_singleton] at hQ
    subst hQ
    obtain ⟨-, hPn⟩ := List.mem_filter.1 hP
    intro e
    have hPn' : ¬ P.iv.Sub r.B := by simpa using hPn
    exact hPn' (by rw [e]; exact ⟨le_rfl, le_rfl⟩)

/-- The invariant of the restricted register along a prefix: its cells and cores are among those of
the full register, and every cell meets `Q`, every core's guard meets `Q`. -/
structure RInv (F : FPar) (Q : Iv) (L : Hist) : Prop where
  cells : ∀ c ∈ (applyRecs F.a CC.empty (L.restrict Q)).cells,
    c ∈ (applyRecs F.a CC.empty L).cells
  cores : ∀ P ∈ (applyRecs F.a CC.empty (L.restrict Q)).cores,
    P ∈ (applyRecs F.a CC.empty L).cores
  cmeets : ∀ c ∈ (applyRecs F.a CC.empty (L.restrict Q)).cells, c.Meets Q
  gmeets : ∀ P ∈ (applyRecs F.a CC.empty (L.restrict Q)).cores, P.guard.Meets Q

theorem rinv_all (F : FPar) (hmono : Monotone F.a) (hsep : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k))
    (guard : ℕ → Iv → Iv) (hard : ℕ → Iv → Bool) (H : Hist)
    (hA : Adm F guard hard CC.empty H)
    (hfar : ∀ r ∈ H, ∀ P ∈ (fRegFrom F.a CC.empty H r.k).cores,
      P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv) (Q : Iv) :
    ∀ (L L2 : Hist), L ++ L2 = H → RInv F Q L := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro L2 _
    exact ⟨fun c hc => hc, fun P hP => hP, fun c hc => absurd hc (by simp [Hist.restrict, applyRecs, CC.empty]),
      fun P hP => absurd hP (by simp [Hist.restrict, applyRecs, CC.empty])⟩
  | append_singleton L r ih =>
    intro L2 hL
    have hH : H = L ++ r :: L2 := by rw [← hL]; simp
    have hIH := ih (r :: L2) hH.symm
    have hS := adm_inv F hmono hsep guard hard H hA hfar L (r :: L2) hH.symm
    obtain ⟨F1, F2, F3⟩ := rel_facts F hmono hsep guard hard H hA hfar L L2 r hH hS
    by_cases hr : r.S.Meets Q
    · have hres : Hist.restrict Q (L ++ [r]) = Hist.restrict Q L ++ [r] := by
        unfold Hist.restrict
        rw [List.filter_append]
        simp [hr]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hres, applyRecs_snoc]
      · intro c hc
        rcases (mem_commit_cells _ _ _ _ _).1 hc with ⟨h1, h2⟩ | rfl
        · exact (mem_commit_cells _ _ _ _ _).2 (Or.inl ⟨hIH.cells c h1, h2⟩)
        · exact (mem_commit_cells _ _ _ _ _).2 (Or.inr rfl)
      · intro P hP
        rcases (mem_commit_cores _ _ _ _ _).1 hP with ⟨h1, h2⟩ | rfl
        · exact (mem_commit_cores _ _ _ _ _).2 (Or.inl ⟨hIH.cores P h1, h2⟩)
        · exact (mem_commit_cores _ _ _ _ _).2 (Or.inr rfl)
      · intro c hc
        rcases (mem_commit_cells _ _ _ _ _).1 hc with ⟨h1, -⟩ | rfl
        · exact hIH.cmeets c h1
        · exact hr
      · intro P hP
        rcases (mem_commit_cores _ _ _ _ _).1 hP with ⟨h1, -⟩ | rfl
        · exact hIH.gmeets P h1
        · exact hr
    · have hres : Hist.restrict Q (L ++ [r]) = Hist.restrict Q L := by
        unfold Hist.restrict
        rw [List.filter_append]
        simp [hr]
      have hrec := hA.recs r (by rw [hH]; simp)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hres, applyRecs_snoc]
      · intro c hc
        refine (mem_commit_cells _ _ _ _ _).2 (Or.inl ⟨hIH.cells c hc, ?_⟩)
        intro hsub
        exact hr (meets_of_sub_meets hsub (hIH.cmeets c hc))
      · intro P hP
        refine (mem_commit_cores _ _ _ _ _).2 (Or.inl ⟨hIH.cores P hP, ?_⟩)
        intro hsub
        have hPx := hIH.cores P hP
        obtain ⟨cc, hcc, hg⟩ := hS.k2c P hPx
        have hiv : P.iv.Sub r.S := subT hsub hrec.BS
        have hiv2 : P.iv.Sub cc := subT (hS.k3 P hPx).1 hg
        have hm := A4d.meets_of_common hiv2 hiv
        rcases F3 cc hcc with h3 | h3
        · exact hr (meets_of_sub_meets (subT hg h3) (hIH.gmeets P hP))
        · exact h3 hm
      · exact hIH.cmeets
      · exact hIH.gmeets

end PX.FH
