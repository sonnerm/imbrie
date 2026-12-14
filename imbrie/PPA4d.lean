import imbrie.PPDefs
import imbrie.PPA2
import imbrie.PPA5c

/-!
# PPA4d: the new guards and the cells of a commit (`rule_spec.md` 3.a.2, 3.a.3, 3.a.5)

Three fields of `WFReg par (k+1) R'` for `R' = (commitAll c o R cs).1` (`cells_disjoint`, `K2`,
`K3`) and the disjointness of the new guards.  The fold of `commitOne` is described in closed
form (`fold_cells`, `fold_cores`, `fold_waiting`) under the hypothesis that the new guards (resp.
the new candidates) are pairwise disjoint.
-/

namespace PP.A4d

open PP Reg

/-! ### Small interval facts -/

theorem sub_meets {I J : Iv} (h : I.Sub J) : I.Meets J := by
  have := I.le
  unfold Iv.Sub at h
  unfold Iv.Meets
  omega

theorem meets_refl (I : Iv) : I.Meets I := sub_meets ⟨le_rfl, le_rfl⟩

theorem len_cast (I : Iv) : (I.len : ℝ) = (I.hi : ℝ) - I.lo + 1 := by
  have h : (I.len : ℤ) = I.hi - I.lo + 1 := by
    unfold Iv.len
    have := I.le
    omega
  have h2 : ((I.len : ℤ) : ℝ) = ((I.hi - I.lo + 1 : ℤ) : ℝ) := by rw [h]
  push_cast at h2
  exact h2

theorem len_le_of_sub' {I J : Iv} (h : I.Sub J) : I.len ≤ J.len := by
  have := I.le
  have := J.le
  unfold Iv.Sub at h
  unfold Iv.len
  omega

theorem gap_le_len {B Q S : Iv} (hB : B.Sub S) (hQ : Q.Sub S) : B.gap Q ≤ S.len := by
  have := B.le
  have := Q.le
  have := S.le
  unfold Iv.Sub at hB hQ
  unfold Iv.gap Iv.len
  omega

/-! ### The closure loop: what an `ok B` says about the cores and the other waiting intervals -/

theorem foldl_firstCore_some (l : List Core) (Q : Core) :
    ∃ Q', l.foldl (fun best P => match best with
        | none => some P
        | some Q => if P.iv.lexLT Q.iv then some P else best) (some Q) = some Q' := by
  induction l generalizing Q with
  | nil => exact ⟨Q, rfl⟩
  | cons P l ih =>
    simp only [List.foldl_cons]
    by_cases h : P.iv.lexLT Q.iv
    · simp only [h, ite_true]
      exact ih P
    · simp only [h]
      exact ih Q

theorem firstCore_none {l : List Core} (h : Reg.firstCore l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons P l =>
    exfalso
    unfold Reg.firstCore at h
    simp only [List.foldl_cons] at h
    obtain ⟨Q', hQ'⟩ := foldl_firstCore_some l P
    have := hQ'.symm.trans h
    cases this

theorem loop_closed (c : StepCfg) (R : Reg) (others : List Iv) (B0 : Iv) :
    ∀ (f : ℕ) (B : Iv) (ll lr : Option Core) (B' : Iv),
      R.closureLoop c others B0 f B ll lr = .ok B' →
      (∀ P ∈ R.cores, ¬ P.iv.Sub B' → ¬ B'.gap P.iv ≤ c.sep P.tag) ∧
      (∀ u ∈ others, ¬ B'.gap u ≤ c.sep c.a) := by
  intro f
  induction f with
  | zero =>
    intro B ll lr B' h
    unfold Reg.closureLoop at h
    split at h
    · cases h
    · split at h
      · dsimp only at h
        split at h <;> cases h
      · rename_i hspan
        split at h
        · simp at h
        · rename_i hfc
          split at h
          · cases h
          · rename_i hfind
            cases h
            refine ⟨fun P hP hns hg => ?_, fun u hu hg => ?_⟩
            · have := firstCore_none hfc
              rw [List.filter_eq_nil_iff] at this
              have h2 := this P hP
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                decide_eq_true_eq, not_and] at h2
              exact h2 hns hg
            · rw [List.find?_eq_none] at hfind
              have := hfind u hu
              simp only [decide_eq_true_eq] at this
              exact this hg
  | succ f ih =>
    intro B ll lr B' h
    unfold Reg.closureLoop at h
    split at h
    · cases h
    · split at h
      · dsimp only at h
        split at h <;> cases h
      · rename_i hspan
        split at h
        · exact ih _ _ _ _ h
        · rename_i hfc
          split at h
          · cases h
          · rename_i hfind
            cases h
            refine ⟨fun P hP hns hg => ?_, fun u hu hg => ?_⟩
            · have := firstCore_none hfc
              rw [List.filter_eq_nil_iff] at this
              have h2 := this P hP
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
                decide_eq_true_eq, not_and] at h2
              exact h2 hns hg
            · rw [List.find?_eq_none] at hfind
              have := hfind u hu
              simp only [decide_eq_true_eq] at this
              exact this hg

theorem cand_closed (c : StepCfg) (R : Reg) (C B : Iv) (h : R.cand c C = .ok B) :
    (∀ P ∈ R.cores, ¬ P.iv.Sub B → ¬ B.gap P.iv ≤ c.sep P.tag) ∧
    (∀ w ∈ R.waiting, w.iv ≠ C → ¬ B.gap w.iv ≤ c.sep c.a) := by
  unfold Reg.cand at h
  dsimp only at h
  obtain ⟨h1, h2⟩ := loop_closed c R _ _ _ _ _ _ _ h
  refine ⟨h1, fun w hw hne => h2 w.iv ?_⟩
  rw [A6.mem_sortIvs]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨w, ⟨hw, hne⟩, rfl⟩

/-! ### The fold of `commitOne`, in closed form -/

/-- Cells: the old cells not inside any new guard, then the new guards (in order). -/
theorem fold_cells (c : StepCfg) (g : Iv → Iv) :
    ∀ (cs : List (Iv × Iv)) (R : Reg),
      (cs.map (fun q => g q.2)).Pairwise (fun S S' => ¬ S.Meets S') →
      (cs.foldl (fun R' q => commitOne c R' q.1 q.2 (g q.2)) R).cells =
        R.cells.filter (fun d => decide (∀ q ∈ cs, ¬ d.Sub (g q.2))) ++ cs.map (fun q => g q.2) := by
  intro cs
  induction cs with
  | nil => intro R _; simp
  | cons q rest ih =>
    intro R hp
    rw [List.map_cons, List.pairwise_cons] at hp
    simp only [List.foldl_cons]
    rw [ih _ hp.2]
    simp only [commitOne]
    have hsingle : [g q.2].filter (fun d => decide (∀ q' ∈ rest, ¬ d.Sub (g q'.2))) = [g q.2] := by
      have : ∀ q' ∈ rest, ¬ (g q.2).Sub (g q'.2) :=
        fun q' hq' hs => hp.1 _ (List.mem_map_of_mem hq') (sub_meets hs)
      rw [List.filter_cons_of_pos (by simpa using this), List.filter_nil]
    have hfil : (R.cells.filter (fun d => !decide (d.Sub (g q.2)))).filter
        (fun d => decide (∀ q' ∈ rest, ¬ d.Sub (g q'.2))) =
        R.cells.filter (fun d => decide (∀ q' ∈ q :: rest, ¬ d.Sub (g q'.2))) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro d _
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        List.forall_mem_cons]
      tauto
    rw [List.filter_append, hsingle, hfil]
    simp

/-- Cores: the old cores not inside any new candidate, then the new cores in order. -/
theorem fold_cores (c : StepCfg) (g : Iv → Iv) :
    ∀ (cs : List (Iv × Iv)) (R : Reg),
      (cs.map (fun q => q.2)).Pairwise (fun B B' => ¬ B.Sub B') →
      (cs.foldl (fun R' q => commitOne c R' q.1 q.2 (g q.2)) R).cores =
        R.cores.filter (fun P => decide (∀ q ∈ cs, ¬ P.iv.Sub q.2)) ++
          cs.map (fun q => (⟨q.2, c.a, g q.2⟩ : Core)) := by
  intro cs
  induction cs with
  | nil => intro R _; simp
  | cons q rest ih =>
    intro R hp
    rw [List.map_cons, List.pairwise_cons] at hp
    simp only [List.foldl_cons]
    rw [ih _ hp.2]
    simp only [commitOne]
    have hsingle : [(⟨q.2, c.a, g q.2⟩ : Core)].filter
        (fun P => decide (∀ q' ∈ rest, ¬ P.iv.Sub q'.2)) = [⟨q.2, c.a, g q.2⟩] := by
      have : ∀ q' ∈ rest, ¬ q.2.Sub q'.2 :=
        fun q' hq' hs => hp.1 _ (List.mem_map_of_mem hq') hs
      rw [List.filter_cons_of_pos (by simpa using this), List.filter_nil]
    have hfil : (R.cores.filter (fun P => !decide (P.iv.Sub q.2))).filter
        (fun P => decide (∀ q' ∈ rest, ¬ P.iv.Sub q'.2)) =
        R.cores.filter (fun P => decide (∀ q' ∈ q :: rest, ¬ P.iv.Sub q'.2)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro d _
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        List.forall_mem_cons]
      tauto
    rw [List.filter_append, hsingle, hfil]
    simp

/-- Waiting: the waiting objects whose interval is none of the committed ones. -/
theorem fold_waiting (c : StepCfg) (g : Iv → Iv) :
    ∀ (cs : List (Iv × Iv)) (R : Reg),
      (cs.foldl (fun R' q => commitOne c R' q.1 q.2 (g q.2)) R).waiting =
        R.waiting.filter (fun w => decide (∀ q ∈ cs, w.iv ≠ q.1)) := by
  intro cs
  induction cs with
  | nil => intro R; simp
  | cons q rest ih =>
    intro R
    simp only [List.foldl_cons]
    rw [ih]
    simp only [commitOne]
    rw [List.filter_filter]
    apply List.filter_congr
    intro d _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, List.forall_mem_cons]
    tauto

/-! ### Constants and the guard of a candidate -/

theorem a_lt_succ' (par : RegParams) (n : ℕ) : par.a n < par.a (n + 1) := by
  have h := par.lo_ratio n
  have h1 : (0 : ℝ) < par.a n := by exact_mod_cast par.a_pos n
  have h2 := par.qm_gt
  have : (par.a n : ℝ) < par.a (n + 1) := by linarith [mul_lt_mul_of_pos_right h2 h1]
  exact_mod_cast this

/-- `A t^p ≥ (2G+2) t` and `A t^p < sep t + 1`, for a tag `t ≥ 1`. -/
theorem sep_big (par : RegParams) (k t : ℕ) (ht : 1 ≤ t) :
    (2 * par.G + 2) * (t : ℝ) ≤ par.A * (t : ℝ) ^ par.p ∧
    par.A * (t : ℝ) ^ par.p < ((par.cfg k).sep t : ℝ) + 1 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t : ℝ) ≤ (t : ℝ) ^ par.p := Real.self_le_rpow_of_one_le ht' par.p_gt.le
  have hA := par.A_gt
  have hA0 := A5Constants.A_pos par
  refine ⟨?_, ?_⟩
  · have h2 : par.A * (t : ℝ) ≤ par.A * (t : ℝ) ^ par.p := mul_le_mul_of_nonneg_left h1 hA0.le
    exact (mul_le_mul_of_nonneg_right hA.le (by linarith)).trans h2
  · have : (par.cfg k).sep t = ⌊par.A * (t : ℝ) ^ par.p⌋₊ := rfl
    rw [this]
    exact Nat.lt_floor_add_one _

/-- The guard of a candidate with at most `span` cells: it contains the candidate, has at most
`G a` sites, and lies in the box `B ± G a`. -/
theorem guard_facts (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (o : Oracle)
    (hO : o.Admissible (par.cfg k) R) (B : Iv) (hq : qcount R.cells B ≤ (par.cfg k).span) :
    B.Sub (o.guard B) ∧ ((o.guard B).len : ℝ) ≤ par.G * par.a (k + 1) ∧
    (B.lo : ℝ) - par.G * par.a (k + 1) ≤ (o.guard B).lo ∧
    ((o.guard B).hi : ℝ) ≤ B.hi + par.G * par.a (k + 1) := by
  have hd := hWF.cells_disjoint
  set d := sCells * (par.cfg k).b + 1 with hdd
  have hPm : UnionOfCells R.cells (preimage R.cells B d) :=
    (unionOfCells_preimage R.cells hd B d).1
  have hcount : (qcount R.cells (preimage R.cells B d) : ℝ) ≤ par.C0 * par.a (k + 1) := by
    rw [qcount_preimage R.cells hd B d]
    have hspan : ((par.cfg k).span : ℝ) ≤ par.D0 * par.a (k + 1) := by
      have : (par.cfg k).span = ⌊par.D0 * (par.a (k + 1) : ℝ)⌋₊ := rfl
      rw [this]
      exact Nat.floor_le (mul_nonneg (A5Constants.D0_pos par).le (Nat.cast_nonneg _))
    have hq' : (qcount R.cells B : ℝ) ≤ ((par.cfg k).span : ℝ) := by exact_mod_cast hq
    have hb : ((par.cfg k).b : ℝ) ≤ par.qp * par.a (k + 1) := par.hi_ratio (k + 1)
    have ha1 : (1 : ℝ) ≤ par.a (k + 1) := by exact_mod_cast par.a_pos (k + 1)
    have hs : (sCells : ℝ) = 3 := by norm_num [sCells]
    have hC := par.C0_eq
    rw [hs] at hC
    have hd' : (d : ℝ) = 3 * ((par.cfg k).b : ℝ) + 1 := by
      rw [hdd]
      push_cast
      rw [hs]
    push_cast
    rw [hd', hC]
    linarith
  have hlen := A3_Uprime par k R hWF _ hPm hcount
  have hSP := hO.guard_reach B
  have hBS : B.Sub (o.guard B) :=
    A2.sub_trans (unionOfCells_snap R.cells hd B).2 (hO.guard_contains B)
  have hBP : B.Sub (preimage R.cells B d) := A2.sub_trans hBS hSP
  have hl1 := len_cast (preimage R.cells B d)
  have hl2 := len_cast (o.guard B)
  have hle : ((o.guard B).len : ℝ) ≤ (preimage R.cells B d).len := by
    exact_mod_cast len_le_of_sub' hSP
  have e1 : ((preimage R.cells B d).lo : ℝ) ≤ B.lo := by exact_mod_cast hBP.1
  have e2 : (B.hi : ℝ) ≤ (preimage R.cells B d).hi := by exact_mod_cast hBP.2
  have e3 : ((preimage R.cells B d).lo : ℝ) ≤ (o.guard B).lo := by exact_mod_cast hSP.1
  have e4 : ((o.guard B).hi : ℝ) ≤ (preimage R.cells B d).hi := by exact_mod_cast hSP.2
  have e5 : (B.lo : ℝ) ≤ B.hi := by exact_mod_cast B.le
  refine ⟨hBS, le_trans hle hlen, ?_, ?_⟩ <;> linarith

/-! ### Far apart candidates have disjoint guards -/

theorem gap_cases (B B' : Iv) (sv : ℕ) (hgap : ¬ B.gap B' ≤ sv) :
    (B.hi < B'.lo ∧ (sv : ℤ) + 2 ≤ (B'.lo : ℤ) - B.hi) ∨
    (B'.hi < B.lo ∧ (sv : ℤ) + 2 ≤ (B.lo : ℤ) - B'.hi) := by
  obtain ⟨g0, g1, g2, -⟩ := gap_spec B B'
  rcases lt_or_ge B.hi B'.lo with h | h
  · left
    have := g1 h
    omega
  · rcases lt_or_ge B'.hi B.lo with h' | h'
    · right
      have := g2 h'
      omega
    · exfalso
      exact hgap (by rw [g0 ⟨h', h⟩]; exact Nat.zero_le _)

theorem guards_apart (B B' S S' : Iv) (g : ℝ) (sv : ℕ)
    (h1 : (B.lo : ℝ) - g ≤ S.lo ∧ (S.hi : ℝ) ≤ B.hi + g)
    (h2 : (B'.lo : ℝ) - g ≤ S'.lo ∧ (S'.hi : ℝ) ≤ B'.hi + g)
    (hgap : ¬ B.gap B' ≤ sv) (hsv : 2 * g ≤ sv + 1) : ¬ S.Meets S' := by
  intro hm
  obtain ⟨m1, m2⟩ := hm
  have m1' : (S.lo : ℝ) ≤ S'.hi := by exact_mod_cast m1
  have m2' : (S'.lo : ℝ) ≤ S.hi := by exact_mod_cast m2
  rcases gap_cases B B' sv hgap with ⟨_, h⟩ | ⟨_, h⟩
  · have : (sv : ℝ) + 2 ≤ (B'.lo : ℝ) - B.hi := by exact_mod_cast h
    linarith [h1.2, h2.1]
  · have : (sv : ℝ) + 2 ≤ (B.lo : ℝ) - B'.hi := by exact_mod_cast h
    linarith [h1.1, h2.2]

theorem guard_not_meets (B S X : Iv) (g : ℝ) (sv : ℕ)
    (h1 : (B.lo : ℝ) - g ≤ S.lo ∧ (S.hi : ℝ) ≤ B.hi + g)
    (hgap : ¬ B.gap X ≤ sv) (hsv : 2 * g ≤ sv + 1) : ¬ S.Meets X := by
  intro hm
  obtain ⟨m1, m2⟩ := hm
  have m1' : (S.lo : ℝ) ≤ X.hi := by exact_mod_cast m1
  have m2' : (X.lo : ℝ) ≤ S.hi := by exact_mod_cast m2
  rcases gap_cases B X sv hgap with ⟨_, h⟩ | ⟨_, h⟩
  · have : (sv : ℝ) + 2 ≤ (X.lo : ℝ) - B.hi := by exact_mod_cast h
    linarith [h1.2]
  · have : (sv : ℝ) + 2 ≤ (B.lo : ℝ) - X.hi := by exact_mod_cast h
    linarith [h1.1]

/-! ### The commit: what `round = done` says -/

theorem commit_data (c : StepCfg) (o : Oracle) (R R' : Reg) (evs : List Event)
    (h : R.round c o = .done R' evs) :
    (R.eligible c = [] ∧ R' = R ∧ evs = []) ∨
    ∃ cs : List (Iv × Iv), R' = (commitAll c o R cs).1 ∧
      evs = cs.map (fun q => Event.birth q.1 q.2 (o.guard q.2)) ∧
      (∀ q ∈ cs, R.cand c q.1 = .ok q.2 ∧ ∃ w ∈ R.waiting, w.iv = q.1) ∧
      cs.Pairwise (fun q q' => ¬ q.2.gap q'.2 ≤ c.sep c.a) := by
  rcases A6.round_done_cases c o R R' evs h with ⟨hE, hR, he⟩ | ⟨cs, hs, hp, _, hR, he⟩
  · exact Or.inl ⟨hE, hR, he⟩
  · refine Or.inr ⟨cs, hR, he, ?_, A6.pairStop_none c cs hp⟩
    obtain ⟨h1, h2⟩ := A6.allOk_facts c R cs hs hp
    intro q hq
    rw [h1] at hq
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hq
    obtain ⟨B, hB⟩ := h2.1 U hU
    have hBi : candIv c R U.iv = B := by simp [candIv, hB]
    obtain ⟨w, hw, hiv, _⟩ := A6.eligible_mem c R U hU
    exact ⟨by simpa [hBi] using hB, w, hw, hiv⟩

/-- Everything about the new guards of a commit that the three theorems use. -/
theorem commit_guards (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (o : Oracle)
    (hO : o.Admissible (par.cfg k) R) (cs : List (Iv × Iv))
    (hPQ : ∀ q ∈ cs, R.cand (par.cfg k) q.1 = .ok q.2 ∧ ∃ w ∈ R.waiting, w.iv = q.1)
    (hpw : cs.Pairwise (fun q q' => ¬ q.2.gap q'.2 ≤ (par.cfg k).sep (par.cfg k).a)) :
    (∀ q ∈ cs, q.2.Sub (o.guard q.2) ∧ ((o.guard q.2).len : ℝ) ≤ par.G * par.a (k + 1)) ∧
    (cs.map (fun q => o.guard q.2)).Pairwise (fun S S' => ¬ S.Meets S') ∧
    (cs.map (fun q => q.2)).Pairwise (fun B B' => ¬ B.Sub B') ∧
    (∀ q ∈ cs, ∀ w ∈ R.waiting, w.iv ≠ q.1 → ¬ (o.guard q.2).Meets w.iv) ∧
    (∀ q ∈ cs, ∀ P ∈ R.cores, ¬ P.iv.Sub q.2 → ¬ q.2.gap P.iv ≤ (par.cfg k).sep P.tag) := by
  have hfacts : ∀ q ∈ cs, q.2.Sub (o.guard q.2) ∧ ((o.guard q.2).len : ℝ) ≤ par.G * par.a (k + 1) ∧
      (q.2.lo : ℝ) - par.G * par.a (k + 1) ≤ (o.guard q.2).lo ∧
      ((o.guard q.2).hi : ℝ) ≤ q.2.hi + par.G * par.a (k + 1) := by
    intro q hq
    have hq1 := (hPQ q hq).1
    have hcl := (A5c.cand_loop (par.cfg k) R hWF.cells_disjoint q.1).1 q.2 hq1
    exact guard_facts par k R hWF o hO q.2 hcl.2
  have hsv : 2 * (par.G * par.a (k + 1)) ≤ ((par.cfg k).sep (par.cfg k).a : ℝ) + 1 := by
    have ha1 : 1 ≤ par.a (k + 1) := par.a_pos (k + 1)
    have hb := sep_big par k (par.a (k + 1)) ha1
    have ha1' : (1 : ℝ) ≤ par.a (k + 1) := by exact_mod_cast ha1
    have : (par.cfg k).a = par.a (k + 1) := rfl
    rw [this]
    linarith [hb.1, hb.2]
  refine ⟨fun q hq => ⟨(hfacts q hq).1, (hfacts q hq).2.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hpw
    intro q q' hq hq' hgap
    exact guards_apart q.2 q'.2 _ _ _ _
      ⟨(hfacts q hq).2.2.1, (hfacts q hq).2.2.2⟩ ⟨(hfacts q' hq').2.2.1, (hfacts q' hq').2.2.2⟩
      hgap hsv
  · rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ hpw
    intro q q' hgap hsub
    obtain ⟨h3, -, -, -⟩ := gap_spec q.2 q'.2
    exact hgap (by rw [h3 (sub_meets hsub)]; exact Nat.zero_le _)
  · intro q hq w hw hne
    exact guard_not_meets q.2 _ w.iv _ _ ⟨(hfacts q hq).2.2.1, (hfacts q hq).2.2.2⟩
      ((cand_closed _ R q.1 q.2 (hPQ q hq).1).2 w hw hne) hsv
  · intro q hq
    exact (cand_closed _ R q.1 q.2 (hPQ q hq).1).1

/-! ### Membership in the committed register -/

theorem mem_cells_iff (c : StepCfg) (o : Oracle) (R : Reg) (cs : List (Iv × Iv))
    (hgd : (cs.map (fun q => o.guard q.2)).Pairwise (fun S S' => ¬ S.Meets S')) (d : Iv) :
    d ∈ (commitAll c o R cs).1.cells ↔
      (d ∈ R.cells ∧ ∀ q ∈ cs, ¬ d.Sub (o.guard q.2)) ∨ ∃ q ∈ cs, d = o.guard q.2 := by
  have h := fold_cells c o.guard cs R hgd
  have h' : (commitAll c o R cs).1.cells = _ := h
  rw [h', List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩

theorem mem_cores_iff (c : StepCfg) (o : Oracle) (R : Reg) (cs : List (Iv × Iv))
    (hbd : (cs.map (fun q => q.2)).Pairwise (fun B B' => ¬ B.Sub B')) (Q : Core) :
    Q ∈ (commitAll c o R cs).1.cores ↔
      (Q ∈ R.cores ∧ ∀ q ∈ cs, ¬ Q.iv.Sub q.2) ∨
        ∃ q ∈ cs, Q = (⟨q.2, c.a, o.guard q.2⟩ : Core) := by
  have h := fold_cores c o.guard cs R hbd
  have h' : (commitAll c o R cs).1.cores = _ := h
  rw [h', List.mem_append, List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, rfl⟩

theorem mem_waiting_iff (c : StepCfg) (o : Oracle) (R : Reg) (cs : List (Iv × Iv)) (w : Wait) :
    w ∈ (commitAll c o R cs).1.waiting ↔ w ∈ R.waiting ∧ ∀ q ∈ cs, w.iv ≠ q.1 := by
  have h := fold_waiting c o.guard cs R
  have h' : (commitAll c o R cs).1.waiting = _ := h
  rw [h', List.mem_filter, decide_eq_true_eq]

theorem meets_of_common {K I J : Iv} (h1 : K.Sub I) (h2 : K.Sub J) : I.Meets J := by
  have := K.le
  unfold Iv.Sub at h1 h2
  unfold Iv.Meets
  omega

/-! ### The theorems -/

theorem done_cells_disjoint (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    R'.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  have _ := hS
  rcases commit_data (par.cfg k) o R R' evs h with ⟨_, rfl, rfl⟩ | ⟨cs, hR, _, hPQ, hpw⟩
  · exact hWF.cells_disjoint
  · obtain ⟨_, hgd, _, _, _⟩ := commit_guards par k R hWF o hO cs hPQ hpw
    have hc := fold_cells (par.cfg k) o.guard cs R hgd
    rw [hR]
    show (cs.foldl (fun R' q => commitOne (par.cfg k) R' q.1 q.2 (o.guard q.2)) R).cells.Pairwise _
    rw [hc, List.pairwise_append]
    refine ⟨hWF.cells_disjoint.sublist (List.filter_sublist), hgd, ?_⟩
    intro d hd S hS' hm
    rw [List.mem_filter, decide_eq_true_eq] at hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hS'
    exact hd.2 q hq (hO.guard_cells q.2 d hd.1 hm)

theorem done_k3 (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    R'.K3 par := by
  have _ := hS
  rcases commit_data (par.cfg k) o R R' evs h with ⟨_, rfl, rfl⟩ | ⟨cs, hR, _, hPQ, hpw⟩
  · exact hWF.k3
  · obtain ⟨hgf, _, hbd, _, _⟩ := commit_guards par k R hWF o hO cs hPQ hpw
    intro P hP
    rw [hR, mem_cores_iff _ o R cs hbd] at hP
    rcases hP with ⟨hP, _⟩ | ⟨q, hq, rfl⟩
    · exact hWF.k3 P hP
    · exact ⟨(hgf q hq).1, (hgf q hq).2⟩

theorem done_k2 (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (evs : List Event) (h : R.round (par.cfg k) o = .done R' evs) :
    R'.K2 := by
  have _ := hS
  rcases commit_data (par.cfg k) o R R' evs h with ⟨_, rfl, rfl⟩ | ⟨cs, hR, _, hPQ, hpw⟩
  · exact hWF.k2
  · obtain ⟨hgf, hgd, hbd, _, hclosed⟩ := commit_guards par k R hWF o hO cs hPQ hpw
    subst hR
    have hnd : (cs.map (fun q => o.guard q.2)).Nodup :=
      List.Pairwise.imp (fun {S S'} hn (e : S = S') => hn (e ▸ meets_refl S)) hgd
    have hunion : ∀ q ∈ cs, ∀ d ∈ R.cells, d.Meets (o.guard q.2) → d.Sub (o.guard q.2) :=
      fun q _ d hd hm => hO.guard_cells q.2 d hd hm
    have hcellsIn : ∀ q ∈ cs, o.guard q.2 ∈ (commitAll (par.cfg k) o R cs).1.cells := by
      intro q hq
      rw [mem_cells_iff _ o R cs hgd]
      exact Or.inr ⟨q, hq, rfl⟩
    refine ⟨?_, ?_⟩
    · intro P hP
      rw [mem_cores_iff _ o R cs hbd] at hP
      rcases hP with ⟨hP, hnot⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨d, hd, hsub⟩ := hWF.k2.1 P hP
        by_cases hin : ∃ q ∈ cs, d.Sub (o.guard q.2)
        · obtain ⟨q, hq, hs⟩ := hin
          exact ⟨o.guard q.2, hcellsIn q hq, A2.sub_trans hsub hs⟩
        · refine ⟨d, ?_, hsub⟩
          rw [mem_cells_iff _ o R cs hgd]
          exact Or.inl ⟨hd, fun q hq hs => hin ⟨q, hq, hs⟩⟩
      · exact ⟨o.guard q.2, hcellsIn q hq, (hgf q hq).1⟩
    · intro c hc
      rw [mem_cells_iff _ o R cs hgd] at hc
      rcases hc with ⟨hc, hnot⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨P0, hP0, hg0, hmax, huniq⟩ := hWF.k2.2 c hc
        have hP0sub : P0.iv.Sub c := hg0 ▸ (hWF.k3 P0 hP0).1
        have hsurv : ∀ q ∈ cs, ¬ P0.iv.Sub q.2 := by
          intro q hq hs
          exact hnot q hq (hunion q hq c hc (meets_of_common hP0sub (A2.sub_trans hs (hgf q hq).1)))
        refine ⟨P0, ?_, hg0, ?_, ?_⟩
        · rw [mem_cores_iff _ o R cs hbd]
          exact Or.inl ⟨hP0, hsurv⟩
        · intro Q hQ hQs
          rw [mem_cores_iff _ o R cs hbd] at hQ
          rcases hQ with ⟨hQ, _⟩ | ⟨q, hq, rfl⟩
          · exact hmax Q hQ hQs
          · exact absurd (hunion q hq c hc (meets_of_common hQs (hgf q hq).1)) (hnot q hq)
        · intro Q hQ hQg
          rw [mem_cores_iff _ o R cs hbd] at hQ
          rcases hQ with ⟨hQ, _⟩ | ⟨q, hq, rfl⟩
          · exact huniq Q hQ hQg
          · have hQg' : o.guard q.2 = c := hQg
            exact absurd (hQg' ▸ (⟨le_rfl, le_rfl⟩ : (o.guard q.2).Sub (o.guard q.2))) (hnot q hq)
      · refine ⟨⟨q.2, (par.cfg k).a, o.guard q.2⟩, ?_, rfl, ?_, ?_⟩
        · rw [mem_cores_iff _ o R cs hbd]
          exact Or.inr ⟨q, hq, rfl⟩
        · intro Q hQ _
          rw [mem_cores_iff _ o R cs hbd] at hQ
          rcases hQ with ⟨hQ, _⟩ | ⟨q', hq', rfl⟩
          · exact (hWF.k5 Q hQ).trans (a_lt_succ' par k).le
          · exact le_rfl
        · intro Q hQ hQg
          rw [mem_cores_iff _ o R cs hbd] at hQ
          rcases hQ with ⟨hQ, hQs⟩ | ⟨q', hq', rfl⟩
          · exfalso
            have hQg' : Q.guard = o.guard q.2 := hQg
            obtain ⟨hK1, hK2⟩ := hWF.k3 Q hQ
            obtain ⟨j, hj1, _, hj⟩ := hWF.tag_sched Q hQ
            have ht : 1 ≤ Q.tag := by rw [hj]; exact par.a_pos j
            have hcl := hclosed q hq Q hQ (hQs q hq)
            have hgl : q.2.gap Q.iv ≤ (o.guard q.2).len :=
              gap_le_len (hgf q hq).1 (by rw [← hQg']; exact hK1)
            have hlt : (par.cfg k).sep Q.tag < q.2.gap Q.iv := Nat.lt_of_not_le hcl
            have hlt' : (((par.cfg k).sep Q.tag : ℕ) : ℝ) + 1 ≤ (q.2.gap Q.iv : ℝ) := by
              exact_mod_cast hlt
            have hlen : ((o.guard q.2).len : ℝ) ≤ par.G * Q.tag := by rw [← hQg']; exact hK2
            have hgl' : (q.2.gap Q.iv : ℝ) ≤ (o.guard q.2).len := by exact_mod_cast hgl
            have hb := sep_big par k Q.tag ht
            have ht' : (1 : ℝ) ≤ Q.tag := by exact_mod_cast ht
            have hG := A5Constants.G_pos par
            have hGq : 0 < par.G * Q.tag := mul_pos hG (by linarith)
            linarith [hb.1, hb.2]
          · have hQg' : o.guard q'.2 = o.guard q.2 := hQg
            have := List.inj_on_of_nodup_map hnd hq' hq hQg'
            rw [this]

end PP.A4d
