import imbrie.PPDefs
import imbrie.PPLemmas
import imbrie.PPAPI
import imbrie.PPA6

/-!
# PPA2: (K4), no waiting interval and no quantum interval cuts a core (`rule_spec.md` 3.a.1, (X6))
-/

namespace PP

namespace A2

open Reg

theorem meets_symm {I J : Iv} (h : I.Meets J) : J.Meets I := ⟨h.2, h.1⟩

theorem A2_unionOfCells_noCut' (R : Reg) (hk2 : R.K2) (I : Iv) (hI : UnionOfCells R.cells I) :
    R.NoCut I := by
  intro P hP hm
  obtain ⟨c, hc, hsub⟩ := hk2.1 P hP
  have hcm : c.Meets I := by
    unfold Iv.Meets Iv.Sub at *
    have := P.iv.le
    omega
  have := hI c hc hcm
  unfold Iv.Sub at *
  omega

theorem gap_eq_zero_of_meets {I J : Iv} (h : I.Meets J) : I.gap J = 0 := by
  unfold Iv.gap
  obtain ⟨h1, h2⟩ := h
  have : max 0 (max I.lo J.lo - min I.hi J.hi - 1) = 0 := by
    apply max_eq_left
    have := I.le
    have := J.le
    omega
  rw [this]
  rfl

theorem A_nonneg (par : RegParams) : 0 ≤ par.A := by
  have h0 := par.hi_ratio 0
  have ha0 := par.a_pos 0
  have ha1 := par.a_pos 1
  have hqp : 0 < par.qp := by
    have h1 : (0 : ℝ) < par.a 1 := by exact_mod_cast ha1
    have h2 : (0 : ℝ) < par.a 0 := by exact_mod_cast ha0
    by_contra hc
    push Not at hc
    have : par.qp * par.a 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc h2.le
    linarith
  have hK0 := par.K0_ge
  have hD0 := par.D0_gt
  have hC0 := par.C0_eq
  have hqm := par.qm_gt
  have hs : (0 : ℝ) < sCells := by unfold sCells; norm_num
  have hsq : 0 < (sCells : ℝ) * par.qp := mul_pos hs hqp
  have hK0' : 0 < par.K0 := by linarith
  have hD0' : 0 < par.D0 := by linarith
  have hC0' : 0 < par.C0 := by linarith
  have hq : 0 < 1 - 1 / par.qm := by
    have : 1 / par.qm < 1 := by rw [div_lt_one (by linarith)]; exact hqm
    linarith
  have hG := par.G_ge
  have : 0 < 2 * par.C0 / (1 - 1 / par.qm) := by positivity
  have := par.A_gt
  linarith

/-- (K1) makes distinct cores disjoint. -/
theorem k1_not_meets (par : RegParams) (R : Reg) (hk1 : R.K1 par) {P Q : Core}
    (hP : P ∈ R.cores) (hQ : Q ∈ R.cores) (hne : P ≠ Q) : ¬ P.iv.Meets Q.iv := by
  have hA := A_nonneg par
  have key : R.cores.Pairwise (fun X Y => ¬ X.iv.Meets Y.iv) := by
    refine hk1.imp ?_
    intro X Y hXY hm
    rw [gap_eq_zero_of_meets hm] at hXY
    have : 0 ≤ par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p :=
      mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    simp only [Nat.cast_zero] at hXY
    linarith
  have : Std.Symm (fun X Y : Core => ¬ X.iv.Meets Y.iv) :=
    ⟨fun _ _ h hm => h (meets_symm hm)⟩
  exact key.forall hP hQ hne

theorem A2_hull_noCut' (R : Reg) (X Y : Iv) (hX : R.NoCut X) (hY : R.NoCut Y) :
    R.NoCut (X.hull Y) := by
  intro P hP hm
  by_cases h1 : P.iv.Meets X
  · have := hX P hP h1
    unfold Iv.Sub Iv.hull at *
    dsimp only at *
    omega
  · by_cases h2 : P.iv.Meets Y
    · have := hY P hP h2
      unfold Iv.Sub Iv.hull at *
      dsimp only at *
      omega
    · unfold Iv.Meets at h1 h2 hm
      unfold Iv.Sub Iv.hull at *
      have := X.le
      have := Y.le
      have := P.iv.le
      simp only [min_def, max_def] at *
      split_ifs at * <;> omega

/-- the first core of a list is a member (generalised over the accumulator) -/
theorem foldl_first_mem (l : List Core) :
    ∀ (best : Option Core) (Q : Core),
      l.foldl (fun best P => match best with
        | none => some P
        | some Q => if P.iv.lexLT Q.iv then some P else best) best = some Q →
      Q ∈ l ∨ best = some Q := by
  induction l with
  | nil => intro best Q h; exact Or.inr h
  | cons P l ih =>
    intro best Q h
    simp only [List.foldl_cons] at h
    have step := ih _ Q h
    rcases step with h1 | h1
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · cases best with
      | none =>
        simp only [Option.some.injEq] at h1
        subst h1
        exact Or.inl List.mem_cons_self
      | some Q0 =>
        simp only at h1
        split_ifs at h1
        · simp only [Option.some.injEq] at h1
          subst h1
          exact Or.inl List.mem_cons_self
        · exact Or.inr h1

theorem firstCore_mem {l : List Core} {Q : Core} (h : Reg.firstCore l = some Q) : Q ∈ l := by
  rcases foldl_first_mem l none Q h with h1 | h1
  · exact h1
  · cases h1

theorem sub_trans {I J K : Iv} (h1 : I.Sub J) (h2 : J.Sub K) : I.Sub K := by
  unfold Iv.Sub at *
  omega

/-- Membership facts about a stop of the closure loop. -/
def GoodOut (R : Reg) (others : List Iv) : Reg.CandOut → Prop
  | Reg.CandOut.stopA u => u ∈ others
  | Reg.CandOut.stopC1 u => u ∈ others
  | Reg.CandOut.stopB P => P ∈ R.cores
  | _ => True

/-- **Loop invariant of the closure.**  Along `closureLoop`, started from any `B` that cuts no core
(and whose end cores `ll`, `lr` are cores), the result is good (stops (a)/(c1) name a member of
`others`, stop (b) names a core of `R`) and an `ok B'` contains the starting `B` and cuts no core
(each step is a hull with a core). -/
theorem closureLoop_spec (c : StepCfg) (R : Reg) (others : List Iv) (B0 : Iv)
    (hcore : ∀ P ∈ R.cores, R.NoCut P.iv) :
    ∀ (f : ℕ) (B : Iv) (ll lr : Option Core),
      (∀ P, ll = some P → P ∈ R.cores) → (∀ P, lr = some P → P ∈ R.cores) →
      GoodOut R others (R.closureLoop c others B0 f B ll lr) ∧
      (∀ B', R.closureLoop c others B0 f B ll lr = .ok B' → R.NoCut B → B.Sub B' ∧ R.NoCut B') := by
  intro f
  induction f with
  | zero =>
    intro B ll lr hl hr
    unfold Reg.closureLoop
    split
    · rename_i u hu
      exact ⟨List.mem_of_find?_eq_some hu, fun B' h => by cases h⟩
    · split
      · dsimp only
        split
        · rename_i P hP
          refine ⟨?_, fun B' h => by cases h⟩
          show P ∈ R.cores
          split_ifs at hP
          · exact hl P hP
          · exact hr P hP
        · exact ⟨trivial, fun B' h => by cases h⟩
      · split
        · exact ⟨trivial, fun B' h => by cases h⟩
        · split
          · rename_i u hu
            exact ⟨List.mem_of_find?_eq_some hu, fun B' h => by cases h⟩
          · refine ⟨trivial, fun B' h hB => ?_⟩
            cases h
            exact ⟨⟨le_rfl, le_rfl⟩, hB⟩
  | succ f ih =>
    intro B ll lr hl hr
    unfold Reg.closureLoop
    split
    · rename_i u hu
      exact ⟨List.mem_of_find?_eq_some hu, fun B' h => by cases h⟩
    · split
      · dsimp only
        split
        · rename_i P hP
          refine ⟨?_, fun B' h => by cases h⟩
          show P ∈ R.cores
          split_ifs at hP
          · exact hl P hP
          · exact hr P hP
        · exact ⟨trivial, fun B' h => by cases h⟩
      · split
        · rename_i P hP
          have hPm := firstCore_mem hP
          rw [List.mem_filter] at hPm
          have h1 : ∀ Q, (if (B.hull P.iv).lo < B.lo then some P else ll) = some Q →
              Q ∈ R.cores := by
            intro Q hQ
            split_ifs at hQ
            · simp only [Option.some.injEq] at hQ
              subst hQ
              exact hPm.1
            · exact hl Q hQ
          have h2 : ∀ Q, (if B.hi < (B.hull P.iv).hi then some P else lr) = some Q →
              Q ∈ R.cores := by
            intro Q hQ
            split_ifs at hQ
            · simp only [Option.some.injEq] at hQ
              subst hQ
              exact hPm.1
            · exact hr Q hQ
          obtain ⟨g, o⟩ := ih (B.hull P.iv) _ _ h1 h2
          refine ⟨g, fun B' h hB => ?_⟩
          obtain ⟨o1, o2⟩ := o B' h (A2_hull_noCut' R B P.iv hB (hcore P hPm.1))
          exact ⟨sub_trans ⟨by unfold Iv.hull; simp, by unfold Iv.hull; simp⟩ o1, o2⟩
        · split
          · rename_i u hu
            exact ⟨List.mem_of_find?_eq_some hu, fun B' h => by cases h⟩
          · refine ⟨trivial, fun B' h hB => ?_⟩
            cases h
            exact ⟨⟨le_rfl, le_rfl⟩, hB⟩

/-- The candidate of any waiting interval, if it passed, cuts no core, and its stops name waiting
intervals or cores. -/
theorem cand_spec (c : StepCfg) (R : Reg) (hcore : ∀ P ∈ R.cores, R.NoCut P.iv)
    (hk2 : R.K2) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (C : Iv) :
    (∀ B, R.cand c C = .ok B → R.NoCut B) ∧
    (∀ u, R.cand c C = .stopA u → u ∈ R.waiting.map Wait.iv) ∧
    (∀ u, R.cand c C = .stopC1 u → u ∈ R.waiting.map Wait.iv) ∧
    (∀ P, R.cand c C = .stopB P → P ∈ R.cores) := by
  have hs := closureLoop_spec c R
    (sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ C))).map Wait.iv))
    (preimage R.cells C c.collar) hcore R.cores.length (preimage R.cells C c.collar) none none
    (by simp) (by simp)
  have hmem : ∀ u, u ∈ sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ C))).map Wait.iv) →
      u ∈ R.waiting.map Wait.iv := by
    intro u hu
    rw [A6.mem_sortIvs] at hu
    simp only [List.mem_map, List.mem_filter] at hu ⊢
    obtain ⟨w, ⟨hw, _⟩, rfl⟩ := hu
    exact ⟨w, hw, rfl⟩
  have hB0 : R.NoCut (preimage R.cells C c.collar) :=
    A2_unionOfCells_noCut' R hk2 _ (unionOfCells_preimage R.cells hd C c.collar).1
  unfold Reg.cand
  dsimp only
  refine ⟨fun B h => (hs.2 B h hB0).2, fun u h => ?_, fun u h => ?_, fun P h => ?_⟩
  · have := hs.1
    rw [h] at this
    exact hmem u this
  · have := hs.1
    rw [h] at this
    exact hmem u this
  · have := hs.1
    rw [h] at this
    exact this

/-- `scanC` stopping: the merged hull is `U.iv.hull X`, `U` among the scanned objects and `X` a
waiting interval or the interval of a core. -/
theorem scanC_stop' (c : StepCfg) (R : Reg) (hcore : ∀ P ∈ R.cores, R.NoCut P.iv)
    (hk2 : R.K2) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (Us : List Wait) :
    ∀ (acc : List (Iv × Iv)) (R' : Reg) (ev : Event), scanC c R Us acc = .stop R' ev →
      ∃ U ∈ Us, ∃ X : Iv, R' = R.merge (U.iv.hull X) ∧
        (X ∈ R.waiting.map Wait.iv ∨ ∃ P ∈ R.cores, X = P.iv) := by
  induction Us with
  | nil => intro acc R' ev h; simp [scanC] at h
  | cons U Us ih =>
    intro acc R' ev h
    obtain ⟨_, h2, h3, h4⟩ := cand_spec c R hcore hk2 hd U.iv
    simp only [scanC] at h
    cases hc : R.cand c U.iv with
    | ok B =>
      rw [hc] at h
      obtain ⟨V, hV, X, hX⟩ := ih _ _ _ h
      exact ⟨V, List.mem_cons_of_mem _ hV, X, hX⟩
    | stopA U' =>
      rw [hc] at h
      simp only [ScanOut.stop.injEq] at h
      exact ⟨U, List.mem_cons_self, U', h.1.symm, Or.inl (h2 U' hc)⟩
    | stopB P =>
      rw [hc] at h
      simp only [ScanOut.stop.injEq] at h
      exact ⟨U, List.mem_cons_self, P.iv, h.1.symm, Or.inr ⟨P, h4 P hc, rfl⟩⟩
    | stopC1 U' =>
      rw [hc] at h
      simp only [ScanOut.stop.injEq] at h
      exact ⟨U, List.mem_cons_self, U', h.1.symm, Or.inl (h3 U' hc)⟩
    | stuck => rw [hc] at h; cases h

theorem pairStop_mem (c : StepCfg) (C C' : Iv) :
    ∀ l : List (Iv × Iv), pairStop c l = some (C, C') →
      (∃ q ∈ l, q.1 = C) ∧ (∃ q ∈ l, q.1 = C') := by
  intro l
  induction l with
  | nil => intro h; simp [pairStop] at h
  | cons q rest ih =>
    intro h
    obtain ⟨C0, B⟩ := q
    unfold pairStop at h
    split at h
    · rename_i q' hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨(C0, B), List.mem_cons_self, rfl⟩,
        ⟨q', List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hq'), rfl⟩⟩
    · obtain ⟨⟨q1, h1, h2⟩, ⟨q2, h3, h4⟩⟩ := ih h
      exact ⟨⟨q1, List.mem_cons_of_mem _ h1, h2⟩, ⟨q2, List.mem_cons_of_mem _ h3, h4⟩⟩

end A2

/-- Cores are pairwise disjoint under (K1), so no core cuts another core's interval. -/
theorem A2_core_noCut (par : RegParams) (R : Reg) (hk1 : R.K1 par) (P : Core) (hP : P ∈ R.cores) :
    R.NoCut P.iv := by
  intro Q hQ hm
  by_cases h : Q = P
  · subst h
    exact ⟨le_rfl, le_rfl⟩
  · exact absurd hm (A2.k1_not_meets par R hk1 hQ hP h)

/-- **A2 (seeds)**: a union of cells cuts no core (a core lies in a cell, (K2)).  `3.a.1`, first
sentence. -/
theorem A2_unionOfCells_noCut (R : Reg) (hk2 : R.K2) (I : Iv) (hI : UnionOfCells R.cells I) :
    R.NoCut I :=
  A2.A2_unionOfCells_noCut' R hk2 I hI

/-- **A2 (hull)**: the hull of two intervals that cut no core cuts no core.  (`3.a.1`: "a core
straddling an end of the hull would straddle an end of one of the two".)  No hypothesis on the
register is needed. -/
theorem A2_hull_noCut (R : Reg) (X Y : Iv) (hX : R.NoCut X) (hY : R.NoCut Y) :
    R.NoCut (X.hull Y) :=
  A2.A2_hull_noCut' R X Y hX hY

/-- **A2 (units)**: `NoCut` is "is a union of units" (units: cores and free sites; `X6`). -/
theorem A2_noCut_iff_unionOfUnits (R : Reg) (I : Iv) : R.NoCut I ↔ R.UnionOfUnits I := by
  constructor
  · intro h u hu hne
    obtain ⟨x, hxu, hxI⟩ := hne
    rcases hu with ⟨P, hP, rfl⟩ | ⟨y, _, rfl⟩
    · have hm : P.iv.Meets I := ⟨hxu.1.trans hxI.2, hxI.1.trans hxu.2⟩
      have hs := h P hP hm
      intro z hz
      exact ⟨le_trans hs.1 hz.1, le_trans hz.2 hs.2⟩
    · have hxy : x = y := hxu
      subst hxy
      intro z hz
      have : z = x := hz
      subst this
      exact hxI
  · intro h P hP hm
    have hle := P.iv.le
    have hle' := I.le
    have h1 : max P.iv.lo I.lo ∈ P.iv.toSet := ⟨le_max_left _ _, max_le hle hm.2⟩
    have h2 : max P.iv.lo I.lo ∈ I.toSet := ⟨le_max_right _ _, max_le hm.1 hle'⟩
    have hsub := h P.iv.toSet (Or.inl ⟨P, hP, rfl⟩) ⟨_, h1, h2⟩
    exact ⟨(hsub (show P.iv.lo ∈ P.iv.toSet from ⟨le_rfl, hle⟩)).1,
      (hsub (show P.iv.hi ∈ P.iv.toSet from ⟨hle, le_rfl⟩)).2⟩

/-- **A2 (Merge)**: `Merge` of a hull that cuts no core keeps (K4): the new waiting interval cuts
no core, the others are unchanged. -/
theorem A2_merge_K4 (R : Reg) (h : Iv) (hK4 : R.K4) (hh : R.NoCut h) : (R.merge h).K4 := by
  intro w hw
  rw [API.mem_merge_waiting] at hw
  rcases hw with ⟨hw, _⟩ | rfl
  · exact hK4 w hw
  · exact hh

/-- **A2 (phase C)**: the candidate `B` of an eligible waiting object of a stable `WFReg` register
is a union of units.  (Every `B` of the closure is: the collar is a union of cells, each step is a
hull with a core.) -/
theorem A2_cand_noCut (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (U : Wait) (hU : U ∈ R.waiting) (B : Iv)
    (h : R.cand (par.cfg k) U.iv = .ok B) : R.NoCut B :=
  (A2.cand_spec (par.cfg k) R (fun P hP => A2_core_noCut par R hWF.k1 P hP) hWF.k2
    hWF.cells_disjoint U.iv).1 B (by have _ := hU; exact h)

end PP
