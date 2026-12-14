import imbrie.CDTarget
import imbrie.QDSignPf
import imbrie.QPRun
import imbrie.QDFrame
import imbrie.STFloor

/-!
# QDBridgeQP · the deterministic half for DP's radius `QPRun.RuleFam.R` (QA round, designer DD)

Two definitions of the readout radius were written in parallel: `QXRadius.R Θ` (DD, `Conv` =
`RU.GRunW.FloorDiv`, `Nat.find`) and `QPRun.RuleFam.R F` (DP, `Conv` = the name-free `Once` of
`ST.floorDiv_iff_once`, `⨆`, and `R = L` outside the basic range `0 < |γ| < γb`). They are the
same run (by `rfl`) and the same cell radius (`cellRadAt_eq`). This file makes the
deterministic half independent of the choice:

* `cleared_step`: along the canonical run, under `FC.LegalRunHypL` on the unit box, "no live
  nonzero origin of grade `≤ N`" propagates once `a_{j+1} > N` (`ST.cleared_step` at `PSJ`, for
  general parameters, from `FC.run_from_startY`);
* `conv_of_once`: DP's `Conv` (`Once`) gives DD's `Conv` (`FloorDiv`) along the run on the unit
  box under `LegalRunHypL`;
* `capR_le_capR`: DD's capped radius is at most DP's;
* `deterministicOn_QP`: `AJTarget.DeterministicOn` for DP's radius at every coupling of its range,
  from the same bundle `QDFrame.DetHyp`;
* `TopQP`, `qaStatement_of_topQP`: the top-level structure and the target for DP's radius.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QDBridgeQP

open ImbrieModel PX PX.RP

/-- DP's rule family at one coupling, as DD's run parameters. -/
def toRunPar (F : QPRun.RuleFam) (γ : ℝ) : QXRadius.RunPar :=
  ⟨F.bp, F.P γ, F.par, F.n γ, F.plus, F.D⟩

theorem cellRadAt_eq (Rg : PP.Reg) (x : ℤ) :
    QPRun.RuleFam.cellRadAt Rg x = QXRadius.cellRad Rg x := by
  unfold QPRun.RuleFam.cellRadAt QXRadius.cellRad
  generalize Rg.cells = l
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hx : d.lo ≤ x ∧ x ≤ d.hi
    · rw [List.filter_cons_of_pos (by simpa using hx), List.map_cons, List.map_cons,
        List.foldr_cons, List.foldr_cons, ih]
      congr 1
      unfold QXRadius.ivRad QPRun.RuleFam.cellRad
      simp only [hx, and_self, ↓reduceIte]
      omega
    · have e : QXRadius.ivRad x d = 0 := by
        unfold QXRadius.ivRad
        simp only [hx, ↓reduceIte]
      rw [List.filter_cons_of_neg (by simpa using hx), List.map_cons, List.foldr_cons, ih, e,
        max_eq_right (Nat.zero_le _)]

section Run
variable {θ : QXRadius.RunPar} {C θ0 β' : ℝ} {K : Count.Consts} {lam βb : ℝ}

/-- **The cleared property propagates** along the canonical run (general parameters). -/
theorem cleared_step (h : FC.LegalRunHypL θ.P θ.par θ.n C θ0 β' K lam βb) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L : ℕ} (j N : ℕ) (hN : N < θ.P.a (j + 1))
    (hc : QPRun.RuleFam.Cleared (QXRadius.run θ ω L j).1 N) :
    QPRun.RuleFam.Cleared (QXRadius.run θ ω L (j + 1)).1 N := by
  have hH := FC.hypY_withRq θ.bp 0 (h.hypY hω)
  have hS' := SJ.withRq_small θ.bp θ.P ω 0 h.small_θ
  have hK' := SJ.withRq_compat θ.bp θ.P ω 0 h.compat
  obtain ⟨hk, -, -, -, -, heq⟩ := FC.run_from_startY (o := 0) (θ.plus L) (θ.D L)
    (ruleGate θ.bp (RT.withRq θ.bp θ.P ω 0) ω 0) θ0 K hH hS' hK' j
  set Pr := RT.withRq θ.bp θ.P ω 0 with hPr
  set Yj := (QXRadius.run θ ω L j).1 with hYj
  set Rj := (QXRadius.run θ ω L j).2 with hRj
  show QPRun.RuleFam.Cleared (safeDataZ Pr θ.par (θ.D L) (ruleGate θ.bp Pr ω 0) Yj Rj).out N
  rw [heq]
  rintro (o' | ⟨i, hi⟩) hl hnz
  · change (Yj.geo.live o' && _) = true at hl
    have hl' : Yj.geo.live o' = true := by
      simp only [Bool.and_eq_true] at hl; exact hl.1
    exact hc o' hl' hnz
  · have h1 : Pr.a Yj.st.k ≤ (Yj.st.ord.entry i).grade := PX.ST.sel_grade_ge Pr Yj.st i hi
    rw [hk] at h1
    exact lt_of_lt_of_le hN h1

/-- **DP's `Conv` (name-free `Once`) gives DD's `Conv` (`FloorDiv`)** on the unit box. -/
theorem conv_of_once (h : FC.LegalRunHypL θ.P θ.par θ.n C θ0 β' K lam βb) {ω : Disorder}
    (hω : AJGood.UnitBox ω) {L : ℕ}
    (hc : ∀ N : ℕ, ∃ j, N < θ.P.a (j + 1) ∧ QPRun.RuleFam.Cleared (QXRadius.run θ ω L j).1 N) :
    QXRadius.Conv θ ω L := by
  intro N
  obtain ⟨j, hN, hcl⟩ := hc N
  refine ⟨j, fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base => exact hcl
  | succ k hjk ih =>
    exact cleared_step h hω k N
      (lt_of_lt_of_le hN (h.valid.a_mono.monotone (by omega : j + 1 ≤ k + 1))) ih

end Run

/-- **DD's capped radius is at most DP's** (same run, same cells, DP's sector inside DD's). -/
theorem capR_le_capR (F : QPRun.RuleFam) {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts} {lam βb : ℝ}
    (h : FC.LegalRunHypL (F.P γ) F.par (F.n γ) C θ0 β' K lam βb) (L : ℕ) (i : Fin L)
    (ω : Disorder) : QXRadius.capR (toRunPar F γ) L i ω ≤ F.capR γ L i ω := by
  unfold QPRun.RuleFam.capR
  split_ifs with hs
  · have hS : QXRadius.Sector (toRunPar F γ) ω L :=
      ⟨hs.1, conv_of_once (θ := toRunPar F γ) h hs.1 hs.2⟩
    refine (QXRadius.capR_le_iff hS _).2 fun k => ?_
    have hb : BddAbove (Set.range fun j : ℕ =>
        min L (QPRun.RuleFam.cellRadAt (F.runAt γ ω L j).2 (i : ℤ))) :=
      ⟨L, by rintro _ ⟨j, rfl⟩; exact min_le_left _ _⟩
    have := le_ciSup hb k
    rw [cellRadAt_eq] at this
    exact this
  · exact QXRadius.capR_le_self

/-- **The deterministic half for DP's radius**, at every coupling of its range, from the bundle. -/
theorem deterministicOn_QP (F : QPRun.RuleFam) {γ : ℝ} (hγ : F.InRange γ)
    (h : QDFrame.DetHyp (toRunPar F γ) γ) (hs : γ < 0 → QDSign.SignFacts) :
    AJTarget.DeterministicOn (fun γ L i m => {ω | F.R γ L i ω ≤ m}) γ h.Kw h.μ := by
  intro L
  obtain ⟨V, hV⟩ := QDFrame.deterministicOn_of (Θ := toRunPar F) h hs L
  refine ⟨V, fun ω i m hω => hV ω i m ?_⟩
  change QXRadius.capR (toRunPar F γ) L i ω ≤ m
  have hω' : F.R γ L i ω ≤ m := hω
  rw [F.R_of_inRange hγ] at hω'
  exact (capR_le_capR F h.legal L i ω).trans hω'

/-- **The top-level structure for DP's radius** (`QXAssembly.Top` with `QPRun.RuleFam.R`; the sign
symmetry is `QDSignPf.signFacts`, not a field). -/
structure TopQP (P : DisorderLaw) where
  F : QPRun.RuleFam
  δ : ℝ → ℝ → ℝ
  δ_pos : ∀ ν C : ℝ, 0 < ν → 1 ≤ C → 0 < δ ν C
  /-- the threshold stays in the family's basic range. -/
  δ_le : ∀ ν C : ℝ, 0 < ν → 1 ≤ C → δ ν C ≤ F.γb
  machine : ∀ ν C γ : ℝ, 0 < ν → 1 ≤ C → 0 < |γ| → |γ| < δ ν C → LLA P γ ν C →
    ∃ M : CD.Params, ReserveFunction.alpha M.p < 1 / 2 ∧ Nonempty (CD.MachineReadout M P (F.R γ))
  det : ∀ ν C γ : ℝ, 0 < ν → 1 ≤ C → 0 < |γ| → |γ| < δ ν C → LLA P γ ν C →
    Nonempty (QDFrame.DetHyp (toRunPar F γ) γ)

/-- **The target from the top-level structure for DP's radius** (assembly). -/
theorem qaStatement_of_topQP {P : DisorderLaw} (T : TopQP P) : QAStatement P :=
  AJRate.qa_of_twoHalvesOnLe <| CD.twoHalves_of_machine T.F.R fun ν C hν hC =>
    ⟨T.δ ν C, T.δ_pos ν C hν hC, fun γ h1 h2 hl => by
      obtain ⟨M, hα, hM⟩ := T.machine ν C γ hν hC h1 h2 hl
      obtain ⟨hd⟩ := T.det ν C γ hν hC h1 h2 hl
      exact ⟨M, hα, hM, hd.Kw, hd.μ, hd.one_le_Kw, hd.μ_pos,
        deterministicOn_QP T.F ⟨h1, lt_of_lt_of_le h2 (T.δ_le ν C hν hC)⟩ hd
          fun _ => QDSignPf.signFacts⟩⟩

end QDBridgeQP
