import imbrie.PPA0
import imbrie.PPA3
import imbrie.PPA6

/-!
# PPA5c: the bounds of the stops (c1) and (c2) of A5 (`rule_spec.md` 3.a.6)

Candidates `B` of the closure loop contain the collar `B0 ⊇ C_U`, have at most `span ≤ D_0 a` cells at
an `ok`/`stopC1` exit, and `B` lies in `snap B`, a union of cells with the same number of cells, so
(U′) gives `|B| ≤ G a`.
-/

namespace PP.A5c

open PP

/-- Loop invariant: an `ok B'` or the `B'` at a `stopC1` exit contains the collar and has at most
`span` cells; a `stopC1 u` names a member of `others` at `gap(B', u) ≤ sep a`. -/
theorem loop_spec (c : StepCfg) (R : Reg) (others : List Iv) (B0 : Iv) :
    ∀ (f : ℕ) (B : Iv) (ll lr : Option Core), B0.Sub B →
      (∀ B', R.closureLoop c others B0 f B ll lr = .ok B' →
        B0.Sub B' ∧ qcount R.cells B' ≤ c.span) ∧
      (∀ u, R.closureLoop c others B0 f B ll lr = .stopC1 u →
        u ∈ others ∧ ∃ B', B0.Sub B' ∧ qcount R.cells B' ≤ c.span ∧ B'.gap u ≤ c.sep c.a) := by
  intro f
  induction f with
  | zero =>
    intro B ll lr hB
    unfold Reg.closureLoop
    split
    · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    · rename_i hnone
      split
      · dsimp only
        split
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      · rename_i hspan
        split
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        · split
          · rename_i u hu
            refine ⟨(fun _ h => nomatch h), fun u' h => ?_⟩
            cases h
            exact ⟨List.mem_of_find?_eq_some hu, B, hB, not_lt.mp hspan, by
              simpa using List.find?_some hu⟩
          · refine ⟨fun B' h => ?_, (fun _ h => nomatch h)⟩
            cases h
            exact ⟨hB, not_lt.mp hspan⟩
  | succ f ih =>
    intro B ll lr hB
    unfold Reg.closureLoop
    split
    · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    · rename_i hnone
      split
      · dsimp only
        split
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      · rename_i hspan
        split
        · rename_i P hP
          have hB' : B0.Sub (B.hull P.iv) :=
            ⟨le_trans (min_le_left B.lo P.iv.lo) hB.1, le_trans hB.2 (le_max_left B.hi P.iv.hi)⟩
          exact ih _ _ _ hB'
        · split
          · rename_i u hu
            refine ⟨(fun _ h => nomatch h), fun u' h => ?_⟩
            cases h
            exact ⟨List.mem_of_find?_eq_some hu, B, hB, not_lt.mp hspan, by
              simpa using List.find?_some hu⟩
          · refine ⟨fun B' h => ?_, (fun _ h => nomatch h)⟩
            cases h
            exact ⟨hB, not_lt.mp hspan⟩

/-- The collar contains `C`. -/
theorem sub_collar (R : Reg) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (C : Iv) (d : ℕ) :
    C.Sub (preimage R.cells C d) :=
  let h1 := (unionOfCells_snap R.cells hd C).2
  let h2 := (unionOfCells_preimage R.cells hd C d).2
  ⟨le_trans h2.1 h1.1, le_trans h1.2 h2.2⟩

/-- Candidate spec: an `ok B` or the `B` at a `stopC1 u` exit contains `C`, has at most `span`
cells; `u` is a member of the list of other waiting intervals (sorted). -/
theorem cand_loop (c : StepCfg) (R : Reg) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (C : Iv) :
    (∀ B, R.cand c C = .ok B → C.Sub B ∧ qcount R.cells B ≤ c.span) ∧
    (∀ u, R.cand c C = .stopC1 u →
      u ∈ (R.waiting.filter (fun w => decide (w.iv ≠ C))).map Wait.iv ∧
      ∃ B, C.Sub B ∧ qcount R.cells B ≤ c.span ∧ B.gap u ≤ c.sep c.a) := by
  have hs := loop_spec c R (sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ C))).map Wait.iv))
    (preimage R.cells C c.collar) R.cores.length (preimage R.cells C c.collar) none none
    ⟨le_rfl, le_rfl⟩
  have hC := sub_collar R hd C c.collar
  unfold Reg.cand
  dsimp only
  refine ⟨fun B h => ?_, fun u h => ?_⟩
  · obtain ⟨h1, h2⟩ := hs.1 B h
    exact ⟨⟨le_trans h1.1 hC.1, le_trans hC.2 h1.2⟩, h2⟩
  · obtain ⟨h1, B, h2, h3, h4⟩ := hs.2 u h
    exact ⟨(A6.mem_sortIvs _ _).mp h1, B, ⟨le_trans h2.1 hC.1, le_trans hC.2 h2.2⟩, h3, h4⟩

/-- `|B| ≤ G a_k` for a set of at most `span` cells: `B ⊆ snap B`, a union of cells with the same
number of cells. -/
theorem len_le (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (B : Iv)
    (hq : qcount R.cells B ≤ (par.cfg k).span) :
    (B.len : ℝ) ≤ par.G * par.a (k + 1) := by
  obtain ⟨hU, hsub⟩ := unionOfCells_snap R.cells hWF.cells_disjoint B
  have hqs : qcount R.cells (snap R.cells B) = qcount R.cells B := by
    unfold qcount
    exact A0.q_snap hWF.cells_disjoint B
  have hspan : ((par.cfg k).span : ℝ) ≤ par.D0 * par.a (k + 1) := by
    have : (par.cfg k).span = ⌊par.D0 * (par.a (k + 1) : ℝ)⌋₊ := rfl
    rw [this]
    exact Nat.floor_le (mul_nonneg (A5Constants.D0_pos par).le (Nat.cast_nonneg _))
  have hC0 : par.D0 ≤ par.C0 := by
    have h1 : (0 : ℝ) < sCells := by unfold sCells; norm_num
    have h2 : 0 < par.qp := A5Constants.qp_pos par
    have h3 : 0 ≤ 2 * (sCells : ℝ) * par.qp := by positivity
    linarith [par.C0_eq]
  have ha : (0 : ℝ) ≤ par.a (k + 1) := Nat.cast_nonneg _
  have hq' : (qcount R.cells (snap R.cells B) : ℝ) ≤ par.C0 * par.a (k + 1) := by
    rw [hqs]
    exact le_trans (le_trans (by exact_mod_cast hq) hspan) (mul_le_mul_of_nonneg_right hC0 ha)
  have h1 := A3_Uprime par k R hWF _ hU hq'
  have h2 : B.len ≤ (snap R.cells B).len := by
    have := B.le
    have := (snap R.cells B).le
    unfold Iv.len
    unfold Iv.Sub at hsub
    omega
  exact le_trans (by exact_mod_cast h2) h1

/-- Crude gap arithmetic: shrinking both intervals changes the gap by at most their lengths. -/
theorem gap_le (C C' B B' : Iv) (h : C.Sub B) (h' : C'.Sub B') :
    C.gap C' ≤ B.gap B' + B.len + B'.len := by
  have hg : max B.lo B'.lo - min B.hi B'.hi - 1 ≤ (B.gap B' : ℤ) :=
    le_trans (le_max_right 0 _) (Int.self_le_toNat _)
  have hBl : (B.len : ℤ) = B.hi - B.lo + 1 := Int.toNat_of_nonneg (by linarith [B.le])
  have hB'l : (B'.len : ℤ) = B'.hi - B'.lo + 1 := Int.toNat_of_nonneg (by linarith [B'.le])
  change (max 0 (max C.lo C'.lo - min C.hi C'.hi - 1)).toNat ≤ _
  rw [Int.toNat_le]
  push_cast
  refine max_le (by positivity) ?_
  have hlo1 : B.lo ≤ max B.lo B'.lo := le_max_left _ _
  have hlo2 : B'.lo ≤ max B.lo B'.lo := le_max_right _ _
  have hhi1 : min B.hi B'.hi ≤ B.hi := min_le_left _ _
  have hhi2 : min B.hi B'.hi ≤ B'.hi := min_le_right _ _
  rcases le_total C.lo C'.lo with hlo | hlo <;> rcases le_total C.hi C'.hi with hhi | hhi
  · rw [max_eq_right hlo, min_eq_left hhi]
    linarith [h.1, h'.2, C.le, C'.le, hg, hBl, hB'l]
  · rw [max_eq_right hlo, min_eq_right hhi]
    linarith [C'.le, Nat.cast_nonneg (α := ℤ) (B.gap B'), B.le, B'.le, hBl, hB'l]
  · rw [max_eq_left hlo, min_eq_left hhi]
    linarith [C.le, Nat.cast_nonneg (α := ℤ) (B.gap B'), B.le, B'.le, hBl, hB'l]
  · rw [max_eq_left hlo, min_eq_right hhi]
    linarith [h.2, h'.1, C.le, C'.le, hg, hBl, hB'l]

theorem gap_le1 (C B u : Iv) (h : C.Sub B) : C.gap u ≤ B.gap u + B.len := by
  have hg : max B.lo u.lo - min B.hi u.hi - 1 ≤ (B.gap u : ℤ) :=
    le_trans (le_max_right 0 _) (Int.self_le_toNat _)
  have hBl : (B.len : ℤ) = B.hi - B.lo + 1 := Int.toNat_of_nonneg (by linarith [B.le])
  change (max 0 (max C.lo u.lo - min C.hi u.hi - 1)).toNat ≤ _
  rw [Int.toNat_le]
  push_cast
  refine max_le (by positivity) ?_
  have hlo1 : B.lo ≤ max B.lo u.lo := le_max_left _ _
  have hlo2 : u.lo ≤ max B.lo u.lo := le_max_right _ _
  have hhi1 : min B.hi u.hi ≤ B.hi := min_le_left _ _
  have hhi2 : min B.hi u.hi ≤ u.hi := min_le_right _ _
  rcases le_total C.lo u.lo with hlo | hlo <;> rcases le_total C.hi u.hi with hhi | hhi
  · rw [max_eq_right hlo, min_eq_left hhi]
    linarith [h.1, C.le, hg, hBl]
  · rw [max_eq_right hlo, min_eq_right hhi]
    linarith [u.le, Nat.cast_nonneg (α := ℤ) (B.gap u), B.le, hBl]
  · rw [max_eq_left hlo, min_eq_left hhi]
    linarith [C.le, Nat.cast_nonneg (α := ℤ) (B.gap u), B.le, hBl]
  · rw [max_eq_left hlo, min_eq_right hhi]
    linarith [h.2, C.le, hg, hBl]

theorem sep_le(par : RegParams) (k : ℕ) (t : ℕ) :
    ((par.cfg k).sep t : ℝ) ≤ par.A * (t : ℝ) ^ par.p := by
  have : (par.cfg k).sep t = ⌊par.A * (t : ℝ) ^ par.p⌋₊ := rfl
  rw [this]
  exact Nat.floor_le (mul_nonneg (A5Constants.A_pos par).le
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- A waiting object has mass `> a_k / q_+`. -/
theorem mass_gt (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (w : Wait)
    (hw : w ∈ R.waiting) : (par.a (k + 1) : ℝ) / par.qp < w.mass := by
  have h1 : (par.a k : ℝ) < w.mass := by exact_mod_cast hWF.w w hw
  have hq := A5Constants.qp_pos par
  rw [div_lt_iff₀ hq, mul_comm]
  exact lt_of_le_of_lt (par.hi_ratio k) (mul_lt_mul_of_pos_left h1 hq)

theorem c1_bounds (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U : Wait) (hU : U ∈ R.waiting) (hm : U.mass ≤ par.a (k + 1))
    (U' : Iv) (h : R.cand (par.cfg k) U.iv = .stopC1 U') :
    R.waitOf U' ∈ R.waiting ∧ U' ≠ U.iv ∧
    (U.iv.gap U' : ℝ) ≤ par.A * (par.a (k + 1) : ℝ) ^ par.p + par.G * par.a (k + 1) ∧
    (par.a (k + 1) : ℝ) / par.qp < U.mass ∧ (par.a (k + 1) : ℝ) / par.qp < (R.waitOf U').mass := by
  have _ := hS
  have _ := hm
  obtain ⟨hmem, B, hCB, hq, hg⟩ := (cand_loop (par.cfg k) R hWF.cells_disjoint U.iv).2 U' h
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
  obtain ⟨w, ⟨hw, hne⟩, rfl⟩ := hmem
  have hwo : R.waitOf w.iv ∈ R.waiting := by
    unfold Reg.waitOf
    cases hf : R.waiting.find? (fun x => decide (x.iv = w.iv)) with
    | none =>
      have := List.find?_eq_none.mp hf w hw
      simp at this
    | some w' => exact List.mem_of_find?_eq_some hf
  refine ⟨hwo, hne, ?_, mass_gt par k R hWF U hU, mass_gt par k R hWF _ hwo⟩
  have h1 := gap_le1 U.iv B w.iv hCB
  have hB := len_le par k R hWF B hq
  have h2 : (U.iv.gap w.iv : ℝ) ≤ (B.gap w.iv : ℝ) + B.len := by
    exact_mod_cast h1
  have h3 : (B.gap w.iv : ℝ) ≤ ((par.cfg k).sep (par.a (k + 1)) : ℝ) := by exact_mod_cast hg
  have h4 := sep_le par k (par.a (k + 1))
  linarith

theorem c2_bounds (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U U' : Wait) (hU : U ∈ R.waiting) (hU' : U' ∈ R.waiting)
    (hne : U.iv ≠ U'.iv) (hm : U.mass ≤ par.a (k + 1)) (hm' : U'.mass ≤ par.a (k + 1))
    (B B' : Iv) (hB : R.cand (par.cfg k) U.iv = .ok B) (hB' : R.cand (par.cfg k) U'.iv = .ok B')
    (hgap : B.gap B' ≤ (par.cfg k).sep (par.a (k + 1))) :
    (U.iv.gap U'.iv : ℝ) ≤ par.A * (par.a (k + 1) : ℝ) ^ par.p + 2 * par.G * par.a (k + 1) ∧
    (par.a (k + 1) : ℝ) / par.qp < U.mass ∧ (par.a (k + 1) : ℝ) / par.qp < U'.mass := by
  have _ := hS
  have _ := hm
  have _ := hm'
  have _ := hne
  obtain ⟨hCB, hq⟩ := (cand_loop (par.cfg k) R hWF.cells_disjoint U.iv).1 B hB
  obtain ⟨hCB', hq'⟩ := (cand_loop (par.cfg k) R hWF.cells_disjoint U'.iv).1 B' hB'
  refine ⟨?_, mass_gt par k R hWF U hU, mass_gt par k R hWF U' hU'⟩
  have h1 := gap_le U.iv U'.iv B B' hCB hCB'
  have hl := len_le par k R hWF B hq
  have hl' := len_le par k R hWF B' hq'
  have h2 : (U.iv.gap U'.iv : ℝ) ≤ (B.gap B' : ℝ) + B.len + B'.len := by
    exact_mod_cast h1
  have h3 : (B.gap B' : ℝ) ≤ ((par.cfg k).sep (par.a (k + 1)) : ℝ) := by exact_mod_cast hgap
  have h4 := sep_le par k (par.a (k + 1))
  linarith

end PP.A5c
