import imbrie.PPDefs
import imbrie.PPA0
import imbrie.PPA2
import imbrie.PPA5Constants

/-!
# PPA1Stuck: phase C is never `stuck`, a stop (b) has an exposed witness, a round makes progress

Proofs of `A1_cand_not_stuck`, `A5b_witness`, `A1_round_not_stuck`, `A1_round_potential`
(statements frozen in `PPA1.lean`, `PPA5.lean`), without importing those files.
-/

namespace PP.A1Stuck

open Reg

/-! ### Interval arithmetic -/

theorem sub_trans {I J K : Iv} (h1 : I.Sub J) (h2 : J.Sub K) : I.Sub K := by
  unfold Iv.Sub at *
  omega

theorem gap_mono {B B' u : Iv} (hs : B.Sub B') (h : B.gap u = 0) : B'.gap u = 0 := by
  unfold Iv.Sub at hs
  unfold Iv.gap at *
  omega

theorem gap_zero_of_sub {P w B' : Iv} (h1 : P.Sub w) (h2 : P.Sub B') : B'.gap w = 0 := by
  have := P.le
  unfold Iv.Sub at h1 h2
  unfold Iv.gap
  omega

theorem meets_of_sub {P B : Iv} (h : P.Sub B) : P.Meets B := by
  have := P.le
  unfold Iv.Sub at h
  unfold Iv.Meets
  omega

theorem meets_mono {P B B' : Iv} (hs : B.Sub B') (h : P.Meets B) : P.Meets B' := by
  unfold Iv.Sub at hs
  unfold Iv.Meets at *
  omega

theorem sub_hull_left (I J : Iv) : I.Sub (I.hull J) := by
  simp only [Iv.Sub, Iv.hull]; omega

theorem sub_hull_right (I J : Iv) : J.Sub (I.hull J) := by
  simp only [Iv.Sub, Iv.hull]; omega

/-! ### Counting cells -/

theorem qcountZ_le_len (cells : List Iv) (lo hi : ℤ) :
    qcountZ cells lo hi ≤ (hi - lo + 1).toNat := by
  unfold qcountZ
  have : 0 ≤ (cells.map (fun c => if 0 < min c.hi hi - max c.lo lo + 1
      then min c.hi hi - max c.lo lo else 0)).sum := by
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨c, _, rfl⟩ := hx
    split_ifs <;> omega
  omega

theorem qcountZ_le_three (cells : List Iv) (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    {lo lo0 hi0 hi : ℤ} (_h1 : lo ≤ lo0) (_h2 : hi0 ≤ hi) (_h0 : lo0 ≤ hi0) :
    qcountZ cells lo hi ≤ qcountZ cells lo (lo0 - 1) + qcountZ cells lo0 hi0 +
      qcountZ cells (hi0 + 1) hi := by
  rw [qcountZ_eq_card cells hd, qcountZ_eq_card cells hd, qcountZ_eq_card cells hd,
    qcountZ_eq_card cells hd]
  have hsub : Finset.Icc lo hi ⊆ Finset.Icc lo (lo0 - 1) ∪ Finset.Icc lo0 hi0 ∪
      Finset.Icc (hi0 + 1) hi := by
    intro x hx
    simp only [Finset.mem_Icc, Finset.mem_union] at hx ⊢
    omega
  calc ((Finset.Icc lo hi).image (cellIdx cells)).card
      ≤ ((Finset.Icc lo (lo0 - 1) ∪ Finset.Icc lo0 hi0 ∪ Finset.Icc (hi0 + 1) hi).image
          (cellIdx cells)).card := Finset.card_le_card (Finset.image_subset_image hsub)
    _ ≤ _ := by
      rw [Finset.image_union, Finset.image_union]
      refine (Finset.card_union_le _ _).trans ?_
      have := Finset.card_union_le ((Finset.Icc lo (lo0 - 1)).image (cellIdx cells))
        ((Finset.Icc lo0 hi0).image (cellIdx cells))
      omega

theorem countP_lt {α : Type*} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, q x = true → p x = true) (x : α) (hx : x ∈ l) (hp : p x = true)
    (hq : q x = false) : l.countP q < l.countP p := by
  induction l with
  | nil => simp at hx
  | cons y t ih =>
    have hle : t.countP q ≤ t.countP p :=
      List.countP_mono_left (fun a ha hqa => hpq a (List.mem_cons_of_mem _ ha) hqa)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp only [hp, hq]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      omega
    · have := ih (fun a ha hqa => hpq a (List.mem_cons_of_mem _ ha) hqa) hx'
      have hy := hpq y List.mem_cons_self
      cases hqy : q y <;> cases hpy : p y
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [ite_true, Bool.false_eq_true, ite_false]; omega
      · simp [hqy, hpy] at hy
      · simp only [ite_true]; omega

/-! ### The collar is below the span -/

theorem qcount_B0_le (par : RegParams) (k : ℕ) (R : Reg)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (U : Wait)
    (hm : U.mass ≤ par.a (k + 1)) :
    qcount R.cells (preimage R.cells U.iv (par.cfg k).collar) ≤ (par.cfg k).span := by
  rw [qcount_preimage R.cells hd]
  have h1 : qcount R.cells U.iv ≤ par.a (k + 1) := by
    have h := qcountZ_le_len R.cells U.iv.lo U.iv.hi
    have h2 : U.iv.len ≤ U.mass := le_max_left _ _
    unfold qcount
    unfold Iv.len at h2
    omega
  have hcol : (par.cfg k).collar = ⌈par.K0 * (par.a (k + 1) : ℝ)⌉₊ := rfl
  have hsp : (par.cfg k).span = ⌊par.D0 * (par.a (k + 1) : ℝ)⌋₊ := rfl
  rw [hcol, hsp]
  apply Nat.le_floor
  have ha : (1 : ℝ) ≤ par.a (k + 1) := by exact_mod_cast par.a_pos (k + 1)
  have hK := A5Constants.K0_pos par
  have hq := A5Constants.one_lt_qp par
  have hD := par.D0_gt
  have hc : (⌈par.K0 * (par.a (k + 1) : ℝ)⌉₊ : ℝ) < par.K0 * par.a (k + 1) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h1' : (qcount R.cells U.iv : ℝ) ≤ par.a (k + 1) := by exact_mod_cast h1
  push_cast
  have hX : 0 < par.D0 - (1 + 2 * par.K0) := by linarith
  have hmul : (par.D0 - (1 + 2 * par.K0)) * 1 ≤ (par.D0 - (1 + 2 * par.K0)) * par.a (k + 1) :=
    mul_le_mul_of_nonneg_left ha hX.le
  linarith

/-! ### No `stuck` -/

theorem loop_not_stuck (c : StepCfg) (R : Reg) (others : List Iv) (B0 : Iv)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hB0 : qcount R.cells B0 ≤ c.span) :
    ∀ (f : ℕ) (B : Iv) (ll lr : Option Core), B0.Sub B →
      (ll = none → B.lo = B0.lo) → (lr = none → B.hi = B0.hi) →
      R.cores.countP (fun P => !decide (P.iv.Sub B)) ≤ f →
      R.closureLoop c others B0 f B ll lr ≠ Reg.CandOut.stuck := by
  have span_side : ∀ (B : Iv) (ll lr : Option Core), B0.Sub B →
      (ll = none → B.lo = B0.lo) → (lr = none → B.hi = B0.hi) →
      c.span < qcount R.cells B →
      (if qcountZ R.cells (B0.hi + 1) B.hi ≤ qcountZ R.cells B.lo (B0.lo - 1)
        then ll else lr) ≠ none := by
    intro B ll lr hsub hl hr hspan
    have h3 := qcountZ_le_three R.cells hd (lo := B.lo) (lo0 := B0.lo) (hi0 := B0.hi)
      (hi := B.hi) hsub.1 hsub.2 B0.le
    have hB0' : qcount R.cells B0 = qcountZ R.cells B0.lo B0.hi := rfl
    have hBq : qcount R.cells B = qcountZ R.cells B.lo B.hi := rfl
    by_cases hle : qcountZ R.cells (B0.hi + 1) B.hi ≤ qcountZ R.cells B.lo (B0.lo - 1)
    · simp only [hle, ↓reduceIte]
      intro hn
      have hlo := hl hn
      have h4 := qcountZ_le_len R.cells B.lo (B0.lo - 1)
      omega
    · simp only [hle, ↓reduceIte]
      intro hn
      have hhi := hr hn
      have h4 := qcountZ_le_len R.cells (B0.hi + 1) B.hi
      omega
  intro f
  induction f with
  | zero =>
    intro B ll lr hsub hl hr hcnt
    unfold Reg.closureLoop
    split
    · intro h; cases h
    · split
      · rename_i hspan
        dsimp only
        have := span_side B ll lr hsub hl hr hspan
        split
        · intro h; cases h
        · rename_i hn
          exact absurd hn this
      · split
        · rename_i P hP
          exfalso
          have hPm := A2.firstCore_mem hP
          rw [List.mem_filter, Bool.and_eq_true] at hPm
          have : 0 < R.cores.countP (fun P => !decide (P.iv.Sub B)) :=
            List.countP_pos_iff.mpr ⟨P, hPm.1, by simpa using hPm.2.1⟩
          omega
        · split
          · intro h; cases h
          · intro h; cases h
  | succ f ih =>
    intro B ll lr hsub hl hr hcnt
    unfold Reg.closureLoop
    split
    · intro h; cases h
    · split
      · rename_i hspan
        dsimp only
        have := span_side B ll lr hsub hl hr hspan
        split
        · intro h; cases h
        · rename_i hn
          exact absurd hn this
      · split
        · rename_i P hP
          have hPm := A2.firstCore_mem hP
          rw [List.mem_filter, Bool.and_eq_true] at hPm
          have hPns : ¬ P.iv.Sub B := by simpa using hPm.2.1
          have hlt : R.cores.countP (fun Q => !decide (Q.iv.Sub (B.hull P.iv))) <
              R.cores.countP (fun Q => !decide (Q.iv.Sub B)) := by
            apply countP_lt
            · intro x _ hx
              simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx ⊢
              exact fun hs => hx (sub_trans hs ⟨by unfold Iv.hull; simp,
                by unfold Iv.hull; simp⟩)
            · exact hPm.1
            · simpa using hPns
            · simpa using sub_hull_right B P.iv
          refine ih _ _ _ (sub_trans hsub (sub_hull_left B P.iv)) ?_ ?_ (by omega)
          · intro h
            split_ifs at h with h1
            have := hl h
            unfold Iv.hull at h1 ⊢
            simp only at h1 ⊢
            omega
          · intro h
            split_ifs at h with h1
            have := hr h
            unfold Iv.hull at h1 ⊢
            simp only at h1 ⊢
            omega
        · split
          · intro h; cases h
          · intro h; cases h

/-! ### Facts on the initial collar -/

theorem B0_facts (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (C : Iv) :
    C.Sub (preimage R.cells C (par.cfg k).collar) ∧
      R.NoCut (preimage R.cells C (par.cfg k).collar) := by
  have hd := hWF.cells_disjoint
  refine ⟨sub_trans (unionOfCells_snap R.cells hd C).2
    (unionOfCells_preimage R.cells hd C _).2, ?_⟩
  exact A2.A2_unionOfCells_noCut' R hWF.k2 _ (unionOfCells_preimage R.cells hd C _).1

/-- **A1 (closure fuel, no `stuck`)** (statement of `A1_cand_not_stuck`). -/
theorem cand_not_stuck (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U : Wait) (hU : U ∈ R.waiting)
    (hm : U.mass ≤ par.a (k + 1)) :
    ∀ f, R.cores.length ≤ f →
      R.closureLoop (par.cfg k)
        (sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ U.iv))).map Wait.iv))
        (preimage R.cells U.iv (par.cfg k).collar) f
        (preimage R.cells U.iv (par.cfg k).collar) none none ≠ Reg.CandOut.stuck := by
  have _ := hS
  have _ := hU
  intro f hf
  refine loop_not_stuck (par.cfg k) R _ _ hWF.cells_disjoint
    (qcount_B0_le par k R hWF.cells_disjoint U hm) f _ none none ⟨le_rfl, le_rfl⟩
    (fun _ => rfl) (fun _ => rfl) (List.countP_le_length.trans hf)

/-! ### Stop (b) has an exposed witness outside `C_U` -/

theorem loop_stopB (c : StepCfg) (R : Reg) (others : List Iv) (C B0 : Iv)
    (hcore : ∀ P ∈ R.cores, R.NoCut P.iv) (hCB0 : C.Sub B0)
    (hoth : ∀ w ∈ R.waiting, w.iv = C ∨ w.iv ∈ others) :
    ∀ (f : ℕ) (B : Iv) (ll lr : Option Core) (P : Core), R.NoCut B → B0.Sub B →
      (∀ Q, ll = some Q → Q ∈ R.cores ∧ ¬ Q.iv.Meets B0 ∧
        (R.hiddenB Q = true → ∃ u ∈ others, B.gap u = 0)) →
      (∀ Q, lr = some Q → Q ∈ R.cores ∧ ¬ Q.iv.Meets B0 ∧
        (R.hiddenB Q = true → ∃ u ∈ others, B.gap u = 0)) →
      R.closureLoop c others B0 f B ll lr = .stopB P →
      P ∈ R.cores ∧ ¬ P.iv.Meets B0 ∧ R.hiddenB P = false := by
  have span_case : ∀ (B : Iv) (ll lr : Option Core) (P : Core),
      (∀ Q, ll = some Q → Q ∈ R.cores ∧ ¬ Q.iv.Meets B0 ∧
        (R.hiddenB Q = true → ∃ u ∈ others, B.gap u = 0)) →
      (∀ Q, lr = some Q → Q ∈ R.cores ∧ ¬ Q.iv.Meets B0 ∧
        (R.hiddenB Q = true → ∃ u ∈ others, B.gap u = 0)) →
      others.find? (fun u => decide (B.gap u = 0)) = none →
      (if qcountZ R.cells (B0.hi + 1) B.hi ≤ qcountZ R.cells B.lo (B0.lo - 1)
        then ll else lr) = some P →
      P ∈ R.cores ∧ ¬ P.iv.Meets B0 ∧ R.hiddenB P = false := by
    intro B ll lr P hl hr hfind hP
    have hnone := List.find?_eq_none.mp hfind
    have key : ∀ Q, (ll = some Q ∨ lr = some Q) →
        Q ∈ R.cores ∧ ¬ Q.iv.Meets B0 ∧ R.hiddenB Q = false := by
      intro Q hQ
      have hq : Q ∈ R.cores ∧ ¬ Q.iv.Meets B0 ∧
          (R.hiddenB Q = true → ∃ u ∈ others, B.gap u = 0) := by
        rcases hQ with h | h
        · exact hl Q h
        · exact hr Q h
      refine ⟨hq.1, hq.2.1, ?_⟩
      by_contra hne
      have hne' : R.hiddenB Q = true := by simpa using hne
      obtain ⟨u, hu, hgap⟩ := hq.2.2 hne'
      have := hnone u hu
      simp [hgap] at this
    split_ifs at hP
    · exact key P (Or.inl hP)
    · exact key P (Or.inr hP)
  intro f
  induction f with
  | zero =>
    intro B ll lr P hB hsub hl hr h
    unfold Reg.closureLoop at h
    split at h
    · cases h
    · rename_i hfind
      split at h
      · dsimp only at h
        split at h
        · rename_i P' hP'
          cases h
          exact span_case B ll lr _ hl hr hfind hP'
        · cases h
      · split at h
        · cases h
        · split at h <;> cases h
  | succ f ih =>
    intro B ll lr P hB hsub hl hr h
    unfold Reg.closureLoop at h
    split at h
    · cases h
    · rename_i hfind
      split at h
      · dsimp only at h
        split at h
        · rename_i P' hP'
          cases h
          exact span_case B ll lr _ hl hr hfind hP'
        · cases h
      · split at h
        · rename_i P0 hP0
          have hPm := A2.firstCore_mem hP0
          rw [List.mem_filter, Bool.and_eq_true] at hPm
          have hPns : ¬ P0.iv.Sub B := by simpa using hPm.2.1
          have hCB : C.Sub B := sub_trans hCB0 hsub
          have hnm : ¬ P0.iv.Meets B := fun hm => hPns (hB P0 hPm.1 hm)
          have hnm0 : ¬ P0.iv.Meets B0 := fun hm => hnm (meets_mono hsub hm)
          have hsubB' : B.Sub (B.hull P0.iv) := sub_hull_left B P0.iv
          have hnewinv : R.hiddenB P0 = true → ∃ u ∈ others, (B.hull P0.iv).gap u = 0 := by
            intro hh
            obtain ⟨w, hw, hsw⟩ := (API.hiddenB_eq_true_iff R P0).mp hh
            rcases hoth w hw with hwC | hwo
            · exfalso
              rw [hwC] at hsw
              exact hPns (sub_trans hsw hCB)
            · exact ⟨w.iv, hwo, gap_zero_of_sub hsw (sub_hull_right B P0.iv)⟩
          have lift : ∀ (l : Option Core),
              (∀ Q, l = some Q → Q ∈ R.cores ∧ ¬ Q.iv.Meets B0 ∧
                (R.hiddenB Q = true → ∃ u ∈ others, B.gap u = 0)) →
              ∀ Q, l = some Q → Q ∈ R.cores ∧ ¬ Q.iv.Meets B0 ∧
                (R.hiddenB Q = true → ∃ u ∈ others, (B.hull P0.iv).gap u = 0) := by
            intro l hl' Q hQ
            obtain ⟨a1, a2, a3⟩ := hl' Q hQ
            refine ⟨a1, a2, fun hh => ?_⟩
            obtain ⟨u, hu, hg⟩ := a3 hh
            exact ⟨u, hu, gap_mono hsubB' hg⟩
          refine ih _ _ _ P (A2.A2_hull_noCut' R B P0.iv hB (hcore P0 hPm.1))
            (sub_trans hsub hsubB') ?_ ?_ h
          · intro Q hQ
            by_cases h1 : (B.hull P0.iv).lo < B.lo
            · simp only [h1, ↓reduceIte, Option.some.injEq] at hQ
              subst hQ
              exact ⟨hPm.1, hnm0, hnewinv⟩
            · simp only [h1, ↓reduceIte] at hQ
              exact lift ll hl Q hQ
          · intro Q hQ
            by_cases h1 : B.hi < (B.hull P0.iv).hi
            · simp only [h1, ↓reduceIte, Option.some.injEq] at hQ
              subst hQ
              exact ⟨hPm.1, hnm0, hnewinv⟩
            · simp only [h1, ↓reduceIte] at hQ
              exact lift lr hr Q hQ
        · split at h <;> cases h

/-- **A5 stop (b), structure** (statement of `A5b_witness`). -/
theorem b_witness (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U : Wait) (hU : U ∈ R.waiting)
    (hm : U.mass ≤ par.a (k + 1))
    (P : Core) (h : R.cand (par.cfg k) U.iv = .stopB P) :
    P ∈ R.cores ∧ R.hiddenB P = false ∧ ¬ P.iv.Meets U.iv := by
  have _ := hS
  have _ := hU
  have _ := hm
  obtain ⟨hCB0, hB0cut⟩ := B0_facts par k R hWF U.iv
  have hcore : ∀ P ∈ R.cores, R.NoCut P.iv := fun P hP => A2_core_noCut par R hWF.k1 P hP
  have hoth : ∀ w ∈ R.waiting, w.iv = U.iv ∨ w.iv ∈
      sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ U.iv))).map Wait.iv) := by
    intro w hw
    by_cases hwU : w.iv = U.iv
    · exact Or.inl hwU
    · refine Or.inr ?_
      rw [A6.mem_sortIvs]
      exact List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simpa using hwU⟩, rfl⟩
  unfold Reg.cand at h
  obtain ⟨h1, h2, h3⟩ := loop_stopB (par.cfg k) R _ U.iv _ hcore hCB0 hoth R.cores.length _ none none P
    hB0cut ⟨le_rfl, le_rfl⟩ (by simp) (by simp) h
  exact ⟨h1, h3, fun hm => h2 (meets_mono hCB0 hm)⟩

/-! ### The round -/

theorem scanC_not_stuck (c : StepCfg) (R : Reg) (Us : List Wait)
    (h : ∀ U ∈ Us, R.cand c U.iv ≠ Reg.CandOut.stuck) :
    ∀ acc, scanC c R Us acc ≠ ScanOut.stuck := by
  induction Us with
  | nil => intro acc; simp [scanC]
  | cons U Us ih =>
    intro acc hs
    simp only [scanC] at hs
    cases hc : R.cand c U.iv with
    | ok B =>
      rw [hc] at hs
      exact ih (fun V hV => h V (List.mem_cons_of_mem _ hV)) _ hs
    | stopA U' => rw [hc] at hs; cases hs
    | stopB P => rw [hc] at hs; cases hs
    | stopC1 U' => rw [hc] at hs; cases hs
    | stuck => exact h U List.mem_cons_self hc

theorem elig_cand_ne_stuck (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (U : Wait) (hU : U ∈ R.eligible (par.cfg k)) :
    R.cand (par.cfg k) U.iv ≠ Reg.CandOut.stuck := by
  obtain ⟨w, hw, hiv, hm⟩ := A6.eligible_mem _ R U hU
  have := cand_not_stuck par k R hWF hS w hw hm R.cores.length le_rfl
  rw [hiv] at this
  exact this

set_option linter.unusedVariables false in
/-- **A1 (round)** (statement of `A1_round_not_stuck`). -/
theorem round_not_stuck (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R) :
    ∀ h : R.round (par.cfg k) o = .stuck, False := by
  intro h
  unfold Reg.round at h
  simp only at h
  split at h
  · cases h
  · split at h
    · rename_i hs
      exact scanC_not_stuck (par.cfg k) R _ (fun U hU => elig_cand_ne_stuck par k R hWF hS U hU)
        [] hs
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h

theorem cand_stop_wait (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) (C u : Iv)
    (h : R.cand (par.cfg k) C = .stopA u ∨ R.cand (par.cfg k) C = .stopC1 u) :
    ∃ w ∈ R.waiting, w.iv = u ∧ u ≠ C := by
  have hcore : ∀ P ∈ R.cores, R.NoCut P.iv := fun P hP => A2_core_noCut par R hWF.k1 P hP
  have hs := (A2.closureLoop_spec (par.cfg k) R
    (sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ C))).map Wait.iv))
    (preimage R.cells C (par.cfg k).collar) hcore R.cores.length
    (preimage R.cells C (par.cfg k).collar) none none (by simp) (by simp)).1
  have hc : R.cand (par.cfg k) C = R.closureLoop (par.cfg k)
    (sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ C))).map Wait.iv))
    (preimage R.cells C (par.cfg k).collar) R.cores.length
    (preimage R.cells C (par.cfg k).collar) none none := rfl
  have hmem : u ∈ sortIvs ((R.waiting.filter (fun w => decide (w.iv ≠ C))).map Wait.iv) := by
    rcases h with h | h
    · rw [← hc, h] at hs; exact hs
    · rw [← hc, h] at hs; exact hs
  rw [A6.mem_sortIvs] at hmem
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
  obtain ⟨w, ⟨hw, hne⟩, rfl⟩ := hmem
  exact ⟨w, hw, rfl, hne⟩

theorem wait_mem_ops (R : Reg) (w : Wait) (hw : w ∈ R.waiting) : Obj.wait w ∈ R.ops :=
  (API.mem_ops R _).mpr (Or.inl ⟨w, hw, rfl⟩)

theorem merge_lt_wait_wait (R : Reg) (h : Iv) (w w' : Wait) (hw : w ∈ R.waiting)
    (hw' : w' ∈ R.waiting) (hne : w.iv ≠ w'.iv) (h1 : w.iv.Sub h) (h2 : w'.iv.Sub h) :
    (R.merge h).opCount < R.opCount :=
  API.opCount_merge_lt R h (Obj.wait w) (Obj.wait w') (wait_mem_ops R w hw)
    (wait_mem_ops R w' hw') (fun he => hne (by cases he; rfl)) h1 h2

theorem scanC_stop_lt (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R)
    (hS : R.Stable (par.cfg k)) (Us : List Wait) :
    (∀ U ∈ Us, ∃ w ∈ R.waiting, w.iv = U.iv ∧ w.mass ≤ par.a (k + 1)) →
    ∀ (acc : List (Iv × Iv)) (R' : Reg) (ev : Event),
      scanC (par.cfg k) R Us acc = .stop R' ev →
      ev.isMerger = true ∧ R'.opCount < R.opCount := by
  induction Us with
  | nil => intro _ acc R' ev h; simp [scanC] at h
  | cons U Us ih =>
    intro hU acc R' ev h
    obtain ⟨w, hw, hwiv, hwm⟩ := hU U List.mem_cons_self
    simp only [scanC] at h
    cases hc : R.cand (par.cfg k) U.iv with
    | ok B =>
      rw [hc] at h
      exact ih (fun V hV => hU V (List.mem_cons_of_mem _ hV)) _ _ _ h
    | stopA U' =>
      rw [hc] at h
      simp only [ScanOut.stop.injEq] at h
      obtain ⟨w', hw', hw'iv, hne⟩ := cand_stop_wait par k R hWF U.iv U' (Or.inl hc)
      refine ⟨by rw [← h.2]; rfl, ?_⟩
      rw [← h.1]
      refine merge_lt_wait_wait R _ w w' hw hw' (by rw [hwiv, hw'iv]; exact hne.symm) ?_ ?_
      · rw [hwiv]; exact sub_hull_left _ _
      · rw [hw'iv]; exact sub_hull_right _ _
    | stopB P =>
      rw [hc] at h
      simp only [ScanOut.stop.injEq] at h
      obtain ⟨hP, hid, _⟩ := b_witness par k R hWF hS w hw hwm P (by rw [hwiv]; exact hc)
      refine ⟨by rw [← h.2]; rfl, ?_⟩
      rw [← h.1]
      refine API.opCount_merge_lt R _ (Obj.wait w) (Obj.core P) (wait_mem_ops R w hw)
        ((API.mem_ops R _).mpr (Or.inr ⟨P, (API.mem_exposedCores R P).mpr ⟨hP, hid⟩, rfl⟩))
        (fun he => by cases he) ?_ ?_
      · show w.iv.Sub _
        rw [hwiv]; exact sub_hull_left _ _
      · show P.iv.Sub _
        exact sub_hull_right _ _
    | stopC1 U' =>
      rw [hc] at h
      simp only [ScanOut.stop.injEq] at h
      obtain ⟨w', hw', hw'iv, hne⟩ := cand_stop_wait par k R hWF U.iv U' (Or.inr hc)
      refine ⟨by rw [← h.2]; rfl, ?_⟩
      rw [← h.1]
      refine merge_lt_wait_wait R _ w w' hw hw' (by rw [hwiv, hw'iv]; exact hne.symm) ?_ ?_
      · rw [hwiv]; exact sub_hull_left _ _
      · rw [hw'iv]; exact sub_hull_right _ _
    | stuck => rw [hc] at h; cases h

theorem pairStop_ne (c : StepCfg) (C C' : Iv) :
    ∀ l : List (Iv × Iv), (l.map Prod.fst).Nodup → pairStop c l = some (C, C') → C ≠ C' := by
  intro l
  induction l with
  | nil => intro _ h; simp [pairStop] at h
  | cons q rest ih =>
    intro hnd h
    obtain ⟨C0, B⟩ := q
    unfold pairStop at h
    split at h
    · rename_i q' hq'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.map_cons, List.nodup_cons] at hnd
      have hm : q'.1 ∈ rest.map Prod.fst :=
        List.mem_map_of_mem (List.mem_of_find?_eq_some hq')
      intro he
      exact hnd.1 (by rw [he]; exact hm)
    · rw [List.map_cons, List.nodup_cons] at hnd
      exact ih hnd.2 h

theorem eligible_nodup (par : RegParams) (k : ℕ) (R : Reg) (hWF : WFReg par k R) :
    ((R.eligible (par.cfg k)).map Wait.iv).Nodup := by
  rw [A6.eligible_iv, (sortIvs_spec _).1.nodup_iff]
  unfold List.Nodup
  rw [List.pairwise_map]
  refine (hWF.wait_disjoint.sublist List.filter_sublist).imp ?_
  intro w w' hn he
  apply hn
  rw [he]
  exact ⟨w'.iv.le, w'.iv.le⟩

theorem length_eligible (c : StepCfg) (R : Reg) :
    (R.eligible c).length = R.waiting.countP (fun w => decide (w.mass ≤ c.a)) := by
  have h1 : (R.eligible c).length = ((R.eligible c).map Wait.iv).length := by simp
  rw [h1, A6.eligible_iv, (sortIvs_spec _).1.length_eq, List.length_map,
    List.countP_eq_length_filter]

theorem a_lt_b (par : RegParams) (k : ℕ) : (par.cfg k).a < (par.cfg k).b := by
  have h := par.lo_ratio (k + 1)
  have ha : (0 : ℝ) < par.a (k + 1) := by exact_mod_cast par.a_pos (k + 1)
  have hq := par.qm_gt
  have h1 : (par.a (k + 1) : ℝ) < par.qm * par.a (k + 1) := lt_mul_of_one_lt_left ha hq
  have : (par.a (k + 1) : ℝ) < par.a (k + 2) := lt_of_lt_of_le h1 h
  exact_mod_cast this

/-- **A1 (each stop and each raise lowers a potential)** (statement of `A1_round_potential`). -/
theorem round_potential (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle)
    (hWF : WFReg par k R) (hS : R.Stable (par.cfg k)) (hO : o.Admissible (par.cfg k) R)
    (R' : Reg) (ev : Event) (h : R.round (par.cfg k) o = .next R' ev) :
    (ev.isMerger = true ∧ R'.opCount < R.opCount) ∨
    (ev.isRaise = true ∧ R'.opCount = R.opCount ∧
      (R'.eligible (par.cfg k)).length < (R.eligible (par.cfg k)).length) := by
  have _ := hO
  have helig : ∀ U ∈ R.eligible (par.cfg k), ∃ w ∈ R.waiting, w.iv = U.iv ∧
      w.mass ≤ par.a (k + 1) := fun U hU => A6.eligible_mem _ R U hU
  rcases A6.round_next_cases (par.cfg k) o R R' ev h with hs | ⟨cs, C, C', hs, hp, hR, hev⟩ |
    ⟨cs, q, hs, hp, hf, hR, hev⟩
  · exact Or.inl (scanC_stop_lt par k R hWF hS _ helig [] R' ev hs)
  · left
    have hcs : cs = (R.eligible (par.cfg k)).map (fun U => (U.iv, candIv (par.cfg k) R U.iv)) := by
      have := (A6.scanC_allOk (par.cfg k) R _ [] cs hs).1
      simpa using this
    have hne : C ≠ C' := by
      refine pairStop_ne (par.cfg k) C C' cs ?_ hp
      rw [hcs, List.map_map]
      exact eligible_nodup par k R hWF
    obtain ⟨⟨q1, hq1, hq1'⟩, ⟨q2, hq2, hq2'⟩⟩ := A2.pairStop_mem (par.cfg k) C C' cs hp
    rw [hcs, List.mem_map] at hq1 hq2
    obtain ⟨U1, hU1, rfl⟩ := hq1
    obtain ⟨U2, hU2, rfl⟩ := hq2
    obtain ⟨w1, hw1, hiv1, _⟩ := helig U1 hU1
    obtain ⟨w2, hw2, hiv2, _⟩ := helig U2 hU2
    simp only at hq1' hq2'
    refine ⟨by rw [hev]; rfl, ?_⟩
    rw [hR]
    refine merge_lt_wait_wait R _ w1 w2 hw1 hw2 (by rw [hiv1, hiv2, hq1', hq2']; exact hne) ?_ ?_
    · rw [hiv1, hq1']; exact sub_hull_left _ _
    · rw [hiv2, hq2']; exact sub_hull_right _ _
  · right
    have hcs : cs = (R.eligible (par.cfg k)).map (fun U => (U.iv, candIv (par.cfg k) R U.iv)) := by
      have := (A6.scanC_allOk (par.cfg k) R _ [] cs hs).1
      simpa using this
    have hq := List.mem_of_find?_eq_some hf
    rw [hcs, List.mem_map] at hq
    obtain ⟨U, hU, rfl⟩ := hq
    obtain ⟨w, hw, hiv, hwm⟩ := helig U hU
    simp only at hR hev
    refine ⟨by rw [hev]; rfl, by rw [hR]; exact API.raise_opCount _ _ _, ?_⟩
    rw [hR, length_eligible, length_eligible, API.raise_waiting, List.countP_map]
    have hab := a_lt_b par k
    have key : ∀ x : Wait, (if x.iv = U.iv then (⟨x.iv, (par.cfg k).b⟩ : Wait) else x).mass ≤
        (par.cfg k).a → x.mass ≤ (par.cfg k).a ∧ x.iv ≠ U.iv := by
      intro x hx
      by_cases h0 : x.iv = U.iv
      · simp only [h0, ↓reduceIte] at hx
        have : (par.cfg k).b ≤ Wait.mass ⟨U.iv, (par.cfg k).b⟩ := le_max_right _ _
        omega
      · simp only [h0, ↓reduceIte] at hx
        exact ⟨hx, h0⟩
    apply countP_lt
    · intro x _ hx
      simp only [Function.comp_apply, decide_eq_true_eq] at hx ⊢
      exact (key x hx).1
    · exact hw
    · exact decide_eq_true (show w.mass ≤ (par.cfg k).a from hwm)
    · simp only [Function.comp_apply, decide_eq_false_iff_not]
      intro hx
      exact (key w hx).2 hiv

end PP.A1Stuck
