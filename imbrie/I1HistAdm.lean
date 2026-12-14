import imbrie.FHTier1
import imbrie.I1Hist

/-!
# I1HistAdm: bridges to upstream admissibility `PX.FH.Adm` and finite-horizon run admissibility

Rebased on the maintainer's formal run `FH*`:
* `ofReg_mono`, `ofReg_sep`: upstream's hypotheses `hmono`, `hsep` at `FPar.ofReg par`.
* `cand_of_clos`: upstream's (A1) `Clos = some B` with the span bound gives PP's `cand = ok B`.
* `adm_of_FH`: upstream's `PX.FH.Adm` from the empty start implies `I1Geom.Adm` and `Ordered`.
* `OrAdm`, `fhAdm_runHist`: for oracles admissible at the first `n` steps only, continuing past `n`
  by `trivOracle` (`extReg`, `extOr`) applies `PX.FH.run_adm` to yield `PX.FH.Adm` for `runHist`.
-/

set_option autoImplicit false

namespace I1HistAdm

open PP I1Hist

theorem pairwise_or {α : Type*} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a := by
  intro l
  induction l with
  | nil => intro _ a b ha; exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    intro h a b ha hb hne
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with hax | ha'
    · rcases List.mem_cons.mp hb with hbx | hb'
      · exact absurd (hax.trans hbx.symm) hne
      · exact Or.inl (hax ▸ h.1 b hb')
    · rcases List.mem_cons.mp hb with hbx | hb'
      · exact Or.inr (hbx ▸ h.1 a ha')
      · exact ih h.2 ha' hb' hne

/-! ## Bridges to upstream's admissibility `PX.FH.Adm` (rebase R1)

Upstream's `Adm` (`FHDefs`) and the round's `I1Geom.Adm` read the same formal register
(`I1Geom.fReg_eq_FH`). `adm_of_FH`: upstream's (any guard and mask oracles, the empty start) implies the
round's and the order of Definition 2.1. The only nontrivial clause is
(A1): upstream's `Clos = some B` with the span bound is PP's `cand = ok B` without waiting objects
(`cand_of_clos`, the converse of `PX.FH.closureLoop_closLoop`; the span test passes on the way since
`qcount` is monotone for disjoint cells, `qcount_mono`). -/

/-- The tag schedule `FPar.ofReg par` is monotone (upstream's hypothesis `hmono`). -/
theorem ofReg_mono (par : RegParams) : Monotone (PX.FH.FPar.ofReg par).a :=
  fun _ _ h => (I1Geom.a_strictMono par).monotone (Nat.succ_le_succ h)

/-- `2⌊G a_k⌋ ≤ ⌊A a_k^p⌋` (from `A > 2G + 2`, `p > 1`, `a_k ≥ 1`): upstream's hypothesis `hsep`. -/
theorem ofReg_sep (par : RegParams) (k : ℕ) :
    2 * (PX.FH.FPar.ofReg par).gl ((PX.FH.FPar.ofReg par).a k) ≤
      (PX.FH.FPar.ofReg par).sep ((PX.FH.FPar.ofReg par).a k) := by
  have ha : 1 ≤ par.a (k + 1) := par.a_pos (k + 1)
  have hb := (A4d.sep_big par k (par.a (k + 1)) ha).1
  have hG := A5Constants.G_pos par
  have ha' : (0 : ℝ) ≤ par.a (k + 1) := Nat.cast_nonneg _
  have hf : (⌊par.G * (par.a (k + 1) : ℝ)⌋₊ : ℝ) ≤ par.G * par.a (k + 1) :=
    Nat.floor_le (mul_nonneg hG.le ha')
  show 2 * ⌊par.G * (par.a (k + 1) : ℝ)⌋₊ ≤ ⌊par.A * (par.a (k + 1) : ℝ) ^ par.p⌋₊
  apply Nat.le_floor
  push_cast
  linarith

/-- `qcount` is monotone for disjoint cells (it counts the cells of the partition meeting `I`). -/
theorem qcount_mono {cells : List Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c')) {I J : Iv}
    (h : I.Sub J) : qcount cells I ≤ qcount cells J := by
  unfold qcount
  rw [qcountZ_eq_card cells hd, qcountZ_eq_card cells hd]
  apply Finset.card_le_card
  apply Finset.image_subset_image
  intro x hx
  simp only [Finset.mem_Icc] at hx ⊢
  exact ⟨h.1.trans hx.1, hx.2.trans h.2⟩

/-- Upstream's closure loop ends above where it starts. -/
theorem closLoop_sub (sep : ℕ → ℕ) (cores : List Core) :
    ∀ (f : ℕ) (B B' : Iv), PX.FH.closLoop sep cores f B = some B' → B.Sub B' := by
  intro f
  induction f with
  | zero =>
    intro B B' h
    unfold PX.FH.closLoop at h
    split at h
    · cases h
      exact ⟨le_rfl, le_rfl⟩
    · simp at h
  | succ f ih =>
    intro B B' h
    unfold PX.FH.closLoop at h
    split at h
    · cases h
      exact ⟨le_rfl, le_rfl⟩
    · rename_i P _
      exact A2.sub_trans (show B.Sub (B.hull P.iv) from ⟨min_le_left _ _, le_max_left _ _⟩)
        (ih _ _ h)

/-- **Upstream's closure loop is PP's, without waiting objects** (the converse of
`PX.FH.closureLoop_closLoop`): with disjoint cells, if upstream's loop returns `B'` and `B'` meets at
most `span` cells, PP's loop with no other waiting interval returns `ok B'`. -/
theorem loop_of_closLoop (c : StepCfg) (R : Reg) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (B0 : Iv) : ∀ (f : ℕ) (B : Iv) (ll lr : Option Core) (B' : Iv),
      PX.FH.closLoop c.sep R.cores f B = some B' → qcount R.cells B' ≤ c.span →
      R.closureLoop c [] B0 f B ll lr = .ok B' := by
  intro f
  induction f with
  | zero =>
    intro B ll lr B' h hs
    have hq : ¬ c.span < qcount R.cells B :=
      not_lt.mpr ((qcount_mono hd (closLoop_sub c.sep R.cores 0 B B' h)).trans hs)
    unfold PX.FH.closLoop at h
    unfold Reg.closureLoop
    simp only [List.find?_nil, hq, ↓reduceIte]
    split at h
    · rename_i hfc
      cases h
      simp only [hfc]
    · simp at h
  | succ f ih =>
    intro B ll lr B' h hs
    have hq : ¬ c.span < qcount R.cells B :=
      not_lt.mpr ((qcount_mono hd (closLoop_sub c.sep R.cores (f + 1) B B' h)).trans hs)
    unfold PX.FH.closLoop at h
    unfold Reg.closureLoop
    simp only [List.find?_nil, hq, ↓reduceIte]
    split at h
    · rename_i hfc
      cases h
      simp only [hfc]
    · rename_i P hfc
      simp only [hfc]
      exact ih _ _ _ _ h hs

/-- **(A1) in upstream's form gives PP's candidate**: in a register without waiting object and with
disjoint cells, `Clos_k(C) = B` (upstream's `PX.FH.Clos`) and `B` meeting at most `span` cells give
`cand C = ok B`. -/
theorem cand_of_clos (c : StepCfg) (R : Reg) (hw : R.waiting = [])
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) (C B : Iv)
    (h : PX.FH.Clos c (PX.FH.Reg.cc R) C = some B) (hs : qcount R.cells B ≤ c.span) :
    R.cand c C = .ok B := by
  unfold Reg.cand
  dsimp only
  rw [hw]
  exact loop_of_closLoop c R hd _ _ _ _ _ _ h hs

/-- **Upstream's admissibility implies the round's** (rebase R1): a history admissible in the sense of
`PX.FH.Adm` (any guard and mask oracles, the empty start, tags `FPar.ofReg par`) is admissible in the
sense of `I1Geom.Adm` and in the order of Definition 2.1. -/
theorem adm_of_FH {par : RegParams} {guard : ℕ → Iv → Iv} {hard : ℕ → Iv → Bool} {H : Hist}
    (hA : PX.FH.Adm (PX.FH.FPar.ofReg par) guard hard PX.FH.CC.empty H) :
    I1Geom.Adm par H ∧ Ordered H := by
  have ho : Ordered H := hA.ordered
  refine ⟨⟨ho.sorted, ho.nodup, fun r hr => ?_⟩, ho⟩
  have hrec := hA.recs r hr
  have hx : PX.FH.fRegFrom (PX.FH.FPar.ofReg par).a PX.FH.CC.empty H r.k =
      PX.FH.Reg.cc (I1Geom.fReg par H r.k) := (I1Geom.fReg_eq_FH par H r.k).symm
  rw [hx] at hrec
  have hd : (I1Geom.fReg par H r.k).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    have h1 := (PX.FH.adm_fk _ _ _ H hA (ofReg_mono par) (ofReg_sep par) r.k).cells_disjoint
    rw [← I1Geom.fReg_eq_FH] at h1
    exact h1
  refine
    { CB := hrec.CB
      BS := hrec.BS
      noCut := hrec.noCut
      clos := cand_of_clos _ _ (I1Geom.fReg_waiting par H r.k) hd _ _ hrec.clos hrec.span
      guard := hrec.cells
      apart := ?_
      len := ?_ }
  · intro r' hr' hne hk
    rcases pairwise_or hA.sep hr hr' (Ne.symm hne) with h1 | h1
    · exact h1 hk.symm
    · have h2 := h1 hk
      rw [hk, A4a.gap_comm] at h2
      exact h2
  · have hG : 0 ≤ par.G * ((PX.FH.FPar.ofReg par).a r.k : ℝ) :=
      mul_nonneg (A5Constants.G_pos par).le (Nat.cast_nonneg _)
    exact (Nat.cast_le.2 hrec.glen).trans (Nat.floor_le hG)

/-! ## The run continued past `n` (to apply upstream's `run_adm`, whose hypotheses are on every step) -/

/-- An oracle admissible for every register with disjoint cells: no seed, the guard `snap`, no gate. -/
def trivOracle (R : Reg) : Oracle := ⟨[], snap R.cells, fun _ _ => false⟩

theorem trivOracle_adm (c : StepCfg) (R : Reg)
    (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c')) : (trivOracle R).Admissible c R where
  seed_cells := fun _ hs => absurd hs List.not_mem_nil
  guard_cells := fun B => (unionOfCells_snap R.cells hd B).1
  guard_contains := fun _ => ⟨le_rfl, le_rfl⟩
  guard_reach := fun B => (unionOfCells_preimage R.cells hd B _).2

/-- The register run with the oracles `o j` for `j < n`, continued by `trivOracle` after. -/
noncomputable def extReg (par : RegParams) (o : ℕ → Oracle) (R0 : Reg) (n : ℕ) : ℕ → Reg
  | 0 => R0
  | j + 1 => strongReg (par.cfg j) (if j < n then o j else trivOracle (extReg par o R0 n j))
      (extReg par o R0 n j)

/-- Its oracles. -/
noncomputable def extOr (par : RegParams) (o : ℕ → Oracle) (R0 : Reg) (n j : ℕ) : Oracle :=
  if j < n then o j else trivOracle (extReg par o R0 n j)

theorem extReg_le (par : RegParams) (o : ℕ → Oracle) (R0 : Reg) (n : ℕ) :
    ∀ j, j ≤ n → extReg par o R0 n j = regRun par o R0 j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hjn : j < n := by omega
    show strongReg (par.cfg j) (if j < n then o j else trivOracle (extReg par o R0 n j))
        (extReg par o R0 n j) = strongReg (par.cfg j) (o j) (regRun par o R0 j)
    simp only [hjn, ↓reduceIte, ih (by omega)]

/-- Two histories of logs that agree below `n` agree at `n`. -/
theorem histOf_congr {logs logs' : ℕ → List Event} :
    ∀ n, (∀ j < n, logs j = logs' j) → PX.FH.histOf logs n = PX.FH.histOf logs' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show PX.FH.histOf logs n ++ PX.FH.atClock n (PX.FH.birthsOf (logs n)) =
      PX.FH.histOf logs' n ++ PX.FH.atClock n (PX.FH.birthsOf (logs' n))
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

section Run
variable (par : RegParams) (o : ℕ → Oracle) (R0 : Reg)

/-- The oracles are admissible along the first `n` steps of the run: `o j` for the register before
`Strong_j`, `j < n`. -/
def OrAdm (n : ℕ) : Prop := ∀ j, j < n → (o j).Admissible (par.cfg j) (regRun par o R0 j)

theorem extOr_adm (n j : ℕ) (hW : WFReg par j (extReg par o R0 n j)) (hO : OrAdm par o R0 n) :
    (extOr par o R0 n j).Admissible (par.cfg j) (extReg par o R0 n j) := by
  unfold extOr
  by_cases hj : j < n
  · simp only [hj, ↓reduceIte]
    rw [extReg_le par o R0 n j hj.le]
    exact hO j hj
  · simp only [hj, ↓reduceIte]
    exact trivOracle_adm _ _ hW.cells_disjoint

theorem extReg_wf (n : ℕ) (hWF : WFReg par 0 R0) (hO : OrAdm par o R0 n) :
    ∀ j, WFReg par j (extReg par o R0 n j) := by
  intro j
  induction j with
  | zero => exact hWF
  | succ j ih => exact A4e.theoremK par j _ (extOr par o R0 n j) ih (extOr_adm par o R0 n j ih hO)

/-- **The run's history is admissible in upstream's sense** (`PX.FH.Adm` from the start's cells and
cores, the mask oracle `true`), for oracles admissible at the first `n` steps only: upstream's T1-4
`PX.FH.run_adm` applied to the run continued past `n` by `trivOracle` (its history up to `n` is the
run's). -/
theorem fhAdm_runHist (hWF : WFReg par 0 R0) (n : ℕ) (hO : OrAdm par o R0 n) :
    ∃ g : ℕ → Iv → Iv, PX.FH.Adm (PX.FH.FPar.ofReg par) g (fun _ _ => true) (PX.FH.Reg.cc R0)
      (runHist par o R0 n) := by
  have hA := PX.FH.run_adm par (extOr par o R0 n) (extReg par o R0 n) (fun _ _ => true)
    (fun _ => rfl) (extReg_wf par o R0 n hWF hO)
    (fun j => extOr_adm par o R0 n j (extReg_wf par o R0 n hWF hO j) hO) (fun _ _ _ _ => rfl) n
  have he : PX.FH.histOf
      (fun j => (strongRegLog (par.cfg j) (extOr par o R0 n j) (extReg par o R0 n j)).2) n =
      runHist par o R0 n := by
    apply histOf_congr n
    intro j hj
    have h1 : extOr par o R0 n j = o j := by
      unfold extOr
      simp only [hj, ↓reduceIte]
    show (strongRegLog (par.cfg j) (extOr par o R0 n j) (extReg par o R0 n j)).2 =
      (strongRegLog (par.cfg j) (o j) (regRun par o R0 j)).2
    rw [h1, extReg_le par o R0 n j hj.le]
  rw [he] at hA
  exact ⟨_, hA⟩

end Run

end I1HistAdm
