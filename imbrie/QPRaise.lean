import imbrie.QPKeys
import imbrie.FCGenRun
import imbrie.QPMembers
import imbrie.QPRun
import imbrie.QPEvents
import imbrie.QPLadder

/-! # QPRaise · the anatomy of a raise and the mask half of (E-raise)

Round QA (2026-12-07), package **KEYS** of `QP_workorder.md` (design `QP_design.md` §2, row R8).
Log: `QP_KEYS_log.md`. Paper: RS 3.c.1 ("When does a mask failure have its key"), 3.c.2;
`CP2_Register_Readout.md` §§3, 9; `machine_readout_run.md` §7.

* `raise_of_log` (generic, any configuration, oracle, register): a `.raise C` in the log of
  `PP.strongRegLog` is the event of a round `R1.round c o = .next (R1.raise C c.b) (.raise C)` at an
  intermediate register `R1` of the step (`RS.rsB_Inv` relative to the register after G1).
* `anatomy`: at stage `j + 1` of the run, with `PP.A6_raise`: `R1`, an eligible `U` with `U.iv = C`,
  its candidate `B` (`R1.cand c C = .ok B`), all candidates passed (`CandsPass`), and the rule's gate
  failed on `(C, B)` — **read with the register `(S j).2` before the step** (the oracle's gate is
  `F.gate γ ω L (gpassZ Pr (S j).1) (S j).2`; `R1` has the same cells) — so either the mask clause
  failed (`hardB … B = false`) or the mask clause passed and the gap test failed.
* `no_raise_zero`: stage `0` (the prefix step) logs no raise.
* `jb_geom`: `C ∩ Λ ≠ ∅`, `C ⊆ B ⊆ S_B`, `|S_B| ≤ G a`, so `J_B := clip(S_B^{(K_cmp a)})` lies in
  `Λ`, contains a point of `C`, and `|J_B| ≤ (G + 2K_cmp) a ≤ C_cmp a`.
* `mask`: a mask failure on the hard unit sector has the key `(a, J_B)` with `MaskKey`, `KeyOK`,
  `ω ∈ maskSet τ0 J_B`, `MeetsIv`.
* `GapOwner` (the interface of wave-2 package CI2) and `raiseCover_of_gap : … → RaiseCover M F γ`.
* `RunExtra` (two register facts along the run besides `RunFacts`) and `runExtra_of_legal`: proved
  from `LegalRunHyp` by `FC.rule_run_legalY_of` and `RS.rule_admissible`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPMembers QPRun QPEvents QPLadder

namespace QPRaise

/-! ## Abbreviations for stage `j + 1` of the run -/

/-- The configuration of the register step of machine stage `j + 1` (PX clock `j + 1`). -/
abbrev cfgS (F : RuleFam) (j : ℕ) : PP.StepCfg := cfg F.par (j + 1)

/-- The intermediate state of the pass of stage `j + 1`. -/
abbrev passZ (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : GState L :=
  gpassZ (F.Pr γ ω) (F.runAt γ ω L j).1

/-- The oracle of the register step of stage `j + 1`. -/
abbrev orc (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) : PP.Oracle :=
  oracleG (F.Pr γ ω) (F.gate γ ω L) (gpassZ (F.Pr γ ω)) (F.runAt γ ω L j).1 (F.runAt γ ω L j).2

/-- The mask clause of the gate (RS (X7), G5): `Q_B ∩ Λ` has a hard site. -/
abbrev hard (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (B : PP.Iv) : Bool :=
  hardB F.bp (F.Pr γ ω) ω 0 (passZ F γ ω L j) (F.runAt γ ω L j).2 B

/-- The gap test of the gate (G5): every slice of `K_B` on `B ∩ Λ` is Hermitian with all spectral
gaps `≥ r_{Q_B} ε^{κ_B a}`. -/
def GapTest (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (C B : PP.Iv) : Prop :=
  ∀ e : BHFibers.Outside (clip L B),
    ∃ h : (BHFibers.slice (clip L B) (birthOp (F.Pr γ ω) (passZ F γ ω L j) C B) e).IsHermitian,
      ∀ x y, x ≠ y →
        thrB F.bp (F.Pr γ ω) ω 0 (passZ F γ ω L j) (F.runAt γ ω L j).2 B ≤
          |h.eigenvalues x - h.eigenvalues y|

/-- The guard `S_B` (G5). -/
abbrev guardS (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (B : PP.Iv) : PP.Iv :=
  guardIv (passZ F γ ω L j) (F.runAt γ ω L j).2 B

/-- `J_B := clip(S_B^{(K_cmp a)})`, `a = a (j+1)` (RS 3.c.1). -/
def JB (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (B : PP.Iv) : Birth.Geometry.Ival :=
  boxOf 0 L (guardS F γ ω L j B) (F.bp.Kcmp * (F.P γ).a (j + 1))

/-- The mask key `(a, J_B)`. -/
def maskKey (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (B : PP.Iv) : CD.Key :=
  ((F.P γ).a (j + 1), (JB F γ ω L j B).lo, (JB F γ ω L j B).hi)

/-- The gap key `(a, Ĵ_B)`, `Ĵ_B = [min J_B − 1, max J_B]` (RS 3.c.1 [rev2: J2 change 9]). -/
def gapKey (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (B : PP.Iv) : CD.Key :=
  ((F.P γ).a (j + 1), (JB F γ ω L j B).lo - 1, (JB F γ ω L j B).hi)

/-! ## A raise in the log of a register step -/

theorem raise_of_run (c : PP.StepCfg) (o : PP.Oracle) (R0 : PP.Reg) (C : PP.Iv) (f : ℕ) :
    ∀ (R : PP.Reg) (log : List PP.Event) (R' : PP.Reg) (log' : List PP.Event), rsB_Inv R0 R →
      PP.runFuel c o f R log = .done R' log' → PP.Event.raise C ∈ log' →
      PP.Event.raise C ∈ log ∨
        ∃ R1, rsB_Inv R0 R1 ∧ R1.round c o = .next (R1.raise C c.b) (.raise C) := by
  induction f with
  | zero => intro R log R' log' _ h; simp [PP.runFuel] at h
  | succ f ih =>
    intro R log R' log' hI h hC
    rcases hc : R.coalesce c R.opCount with _ | ⟨R1, evs⟩
    · simp [PP.runFuel, hc] at h
    · have hI1 : rsB_Inv R0 R1 :=
        rsB_coalesce_ind c (rsB_Inv R0) (fun R x y hI hf => rsB_Inv_findPair c hI hf) _ R R1 evs
          hI hc
      have hev := (PP.A1Fuel.coalesce_events c _ R R1 evs hc).2
      have hnot : PP.Event.raise C ∉ evs := by
        intro hm
        obtain ⟨x, y, hxy⟩ := hev _ hm
        cases hxy
      cases hr : R1.round c o with
      | next R3 ev =>
        simp only [PP.runFuel, hc, hr] at h
        rcases ih R3 _ R' log' (rsB_Inv_next c o hr hI1) h hC with hm | hm
        · simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with (hm | hm) | hm
          · exact Or.inl hm
          · exact absurd hm hnot
          · subst hm
            obtain ⟨-, -, -, hR⟩ := PP.A6_raise c o R1 R3 C hr
            subst hR
            exact Or.inr ⟨R1, hI1, hr⟩
        · exact Or.inr hm
      | done R2 evs2 =>
        simp only [PP.runFuel, hc, hr, PP.Result.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.mem_append] at hC
        rcases hC with (hm | hm) | hm
        · exact Or.inl hm
        · exact absurd hm hnot
        · exfalso
          rcases PP.A6.round_done_cases c o R1 R2 evs2 hr with ⟨-, -, rfl⟩ |
            ⟨cs, -, -, -, -, rfl⟩
          · simp at hm
          · obtain ⟨q, -, hq⟩ := List.mem_map.mp hm
            cases hq
      | stuck => simp [PP.runFuel, hc, hr] at h

/-- **A raise in the log of a register step** is the event of a round at an intermediate register
of the step. -/
theorem raise_of_log (c : PP.StepCfg) (o : PP.Oracle) (R : PP.Reg) (C : PP.Iv)
    (h : PP.Event.raise C ∈ (PP.strongRegLog c o R).2) :
    ∃ R1, rsB_Inv (R.g1 c o.seeds) R1 ∧ R1.round c o = .next (R1.raise C c.b) (.raise C) := by
  unfold PP.strongRegLog at h
  split at h
  · rename_i R' log hd
    rcases raise_of_run c o _ C _ _ [] R' log (rsB_Inv_refl _) hd h with hm | hm
    · simp at hm
    · exact hm
  · simp at h

/-! ## Stage 0 logs no raise -/

/-- **The prefix step logs no raise** (nothing is eligible: every requirement is `b = a_0 > a_pre`;
the argument of `RS.first_clock`). -/
theorem no_raise_zero (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) (C : PP.Iv) :
    PP.Event.raise C ∉ F.logAt γ ω L 0 := by
  intro hmem
  set c := cfg F.par 0 with hc
  set o := PX.SB.oracle (F.Pr γ ω) (F.n γ) ω 0 L
  set R0 := emptyReg.g1 c o.seeds with hR0
  have hP0 : PP.A4a.WFPre F.par 0 R0 ∧ R0.cores = [] ∧ R0.cells = [] := by
    have hcores : R0.cores = [] := rfl
    have hwait : ∀ w ∈ R0.waiting, w.req = c.b := by
      intro w hw
      simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append, List.mem_map] at hw
      obtain ⟨I, _, rfl⟩ := hw
      rfl
    have hab : F.par.a 0 < c.b := PP.A4a.a_lt_succ F.par 0
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcores, rfl⟩
    · simp [PP.Reg.K1, hcores]
    · simp [PP.Reg.K2, hR0, PP.Reg.g1, emptyReg]
    · simp [PP.Reg.K3, hcores]
    · intro w _ P hP; simp [hcores] at hP
    · simp [PP.Reg.K5, hcores]
    · simp [PP.Reg.TagSched, hcores]
    · intro w hw
      have h1 := hwait w hw
      have h2 : w.req ≤ w.mass := le_max_right _ _
      omega
    · simp [hR0, PP.Reg.g1, emptyReg]
    · intro e he hl hnz
      simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append, List.mem_map] at he
      obtain ⟨s, hs, rfl⟩ := he
      refine ⟨⟨s.iv, c.b⟩, ?_, ⟨le_rfl, le_rfl⟩⟩
      simp only [hR0, PP.Reg.g1, emptyReg, List.nil_append]
      refine List.mem_map.mpr ⟨s.iv, ?_, rfl⟩
      rw [PP.A4a.mem_dedup]
      exact Or.inr (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, hnz⟩, rfl⟩)
  have hind : ∀ (R : PP.Reg) (x y : PP.Obj),
      (PP.A4a.WFPre F.par 0 R ∧ R.cores = [] ∧ R.cells = []) → R.findPair c = some (x, y) →
      (PP.A4a.WFPre F.par 0 (R.merge (x.iv.hull y.iv)) ∧ (R.merge (x.iv.hull y.iv)).cores = [] ∧
        (R.merge (x.iv.hull y.iv)).cells = []) := by
    intro R x y ⟨hP, hco, hce⟩ hf
    obtain ⟨hx, hy⟩ := PP.A1Fuel.findPair_mem c R x y hf
    obtain ⟨_, hw, _⟩ := PP.A1Fuel.findPair_spec c R x y hf
    refine ⟨PP.A4a.wfPre_merge F.par 0 R _ hP ?_ (PP.A4a.obj_wait_sub R x y hx hy hw), hco, hce⟩
    intro P hP; simp [hco] at hP
  obtain ⟨⟨R1, evs⟩, hco⟩ :=
    Option.isSome_iff_exists.mp (PP.A1Fuel.coalesce_fuel c R0 R0.opCount le_rfl)
  obtain ⟨hP1, -, -⟩ := rsB_coalesce_ind c _ hind _ R0 R1 evs hP0 hco
  have hS1 : R1.Stable c := PP.A6_coalesce_stable c _ R0 R1 evs hco
  have hW1 : PP.WFReg F.par 0 R1 := PP.A4a.wfReg_of_pre_stable F.par 0 c R1 hP1 hS1
  have hev := (PP.A1Fuel.coalesce_events c _ R0 R1 evs hco).2
  have hE : R1.eligible c = [] := by
    have hf : R1.waiting.filter (fun w => decide (w.mass ≤ c.a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      have := hW1.w w hw
      have ha : c.a = F.par.a 0 := rfl
      simp only [decide_eq_true_eq, not_le]
      omega
    unfold PP.Reg.eligible
    simp only [hf]
    rfl
  have hr : R1.round c o = .done R1 [] := by
    unfold PP.Reg.round
    simp [hE]
  have hres : PP.strongRegResult c o emptyReg = .done R1 ([] ++ evs ++ []) := by
    unfold PP.strongRegResult PP.fuelBound
    rw [← hR0]
    simp only [PP.runFuel, hco, hr]
  have hlog : PP.strongRegLog c o emptyReg = (R1, [] ++ evs ++ []) := by
    unfold PP.strongRegLog; rw [hres]
  have hm : PP.Event.raise C ∈ (PP.strongRegLog c o emptyReg).2 := hmem
  rw [hlog] at hm
  simp only [List.nil_append, List.append_nil] at hm
  obtain ⟨x, y, hxy⟩ := hev _ hm
  cases hxy

/-! ## The anatomy of a raise at stage `j + 1` -/

/-- **The anatomy of a raise** (RS 3.c.1, A6): every `.raise C` of stage `j + 1` comes from a round
of the register step at an intermediate register `R1` (relative to the register after G1), at which
every eligible object has a candidate and every pair passed (`CandsPass`); `C` is the interval of an
eligible object whose candidate is `B`; the rule's gate failed on `(C, B)`; hence the mask clause
failed, or it passed and the gap test failed. -/
theorem anatomy (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ) (C : PP.Iv)
    (h : PP.Event.raise C ∈ F.logAt γ ω L (j + 1)) :
    ∃ (R1 : PP.Reg) (B : PP.Iv),
      rsB_Inv ((F.runAt γ ω L j).2.g1 (cfgS F j) (orc F γ ω L j).seeds) R1 ∧
      R1.round (cfgS F j) (orc F γ ω L j) = .next (R1.raise C (cfgS F j).b) (.raise C) ∧
      PP.CandsPass (cfgS F j) R1 ∧
      (∃ U ∈ R1.eligible (cfgS F j), U.iv = C) ∧
      R1.cand (cfgS F j) C = .ok B ∧
      F.gate γ ω L (passZ F γ ω L j) (F.runAt γ ω L j).2 C B = false ∧
      (hard F γ ω L j B = false ∨ (hard F γ ω L j B = true ∧ ¬ GapTest F γ ω L j C B)) := by
  have h' : PP.Event.raise C ∈ (PP.strongRegLog (cfg F.par (F.runAt γ ω L j).1.st.k)
      (orc F γ ω L j) (F.runAt γ ω L j).2).2 := h
  rw [QPKeys.clock] at h'
  obtain ⟨R1, hI, hr⟩ := raise_of_log _ _ _ C h'
  obtain ⟨hCP, ⟨U, hU, hUC, hg⟩, -, -⟩ := PP.A6_raise _ _ R1 _ C hr
  obtain ⟨B, hB⟩ := hCP.1 U hU
  rw [hUC] at hB
  have hcB : PP.candIv (cfgS F j) R1 C = B := by
    unfold PP.candIv; rw [hB]
  rw [hcB] at hg
  have hg' : F.gate γ ω L (passZ F γ ω L j) (F.runAt γ ω L j).2 C B = false := hg
  refine ⟨R1, B, hI, hr, hCP, ⟨U, hU, hUC⟩, hB, hg', ?_⟩
  have hg2 := hg'
  simp only [RuleFam.gate, ruleGate, gapGate, Bool.and_eq_false_iff] at hg2
  rcases hg2 with hh | hgap
  · exact Or.inl hh
  · cases hhd : hard F γ ω L j B
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, fun ht => ?_⟩
      exact (decide_eq_false_iff_not.mp hgap) ht

/-! ## Register facts along the run besides `RunFacts` -/

/-- **Two register facts along the run** that `RunFacts` does not carry: every waiting interval
meets `Λ` (`RS.WΛ`, a clause of `RS.RInv`), and the oracle of every step is admissible
(`RS.rule_admissible`). Both follow from `FC.rule_run_legalY_of` (`runExtra_of_legal`). -/
structure RunExtra (F : RuleFam) (γ : ℝ) : Prop where
  wait : ∀ L ω, AJGood.UnitBox ω → ∀ j, WΛ L (F.runAt γ ω L j).2
  adm : ∀ L ω, AJGood.UnitBox ω → ∀ j,
    (orc F γ ω L j).Admissible (F.par.cfg j) (F.runAt γ ω L j).2

/-- **`RunExtra` from `LegalRunHyp`** (`FC.rule_run_legalY_of`: `RInv`, `GInv`; `RS.inter_of_ginv`;
`RS.rule_admissible`). -/
theorem runExtra_of_legal {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (h : PX.FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) : RunExtra F γ := by
  have key : ∀ L ω, AJGood.UnitBox ω → ∀ j,
      RInv F.par (F.runAt γ ω L j).1 (F.runAt γ ω L j).2 ∧
        (orc F γ ω L j).Admissible (F.par.cfg j) (F.runAt γ ω L j).2 := by
    intro L ω hω j
    have H := PX.FC.rule_run_legalY_of h F.bp ω hω 0 (F.plus L) (F.D L)
    have Hj := (H.1 j).1.1
    have hR : RInv F.par (F.runAt γ ω L j).1 (F.runAt γ ω L j).2 := Hj.2.2.1
    have hG : GInv (F.Pr γ ω) ω 0 (F.runAt γ ω L j).1 := Hj.2.1
    have hH := PX.FC.hypY_withRq F.bp 0 (h.hypY hω)
    have hI := (inter_of_ginv θ0 K hH.hyp.valid (PX.SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ)
      (PX.SJ.withRq_compat F.bp (F.P γ) ω 0 h.compat) hω hG).1
    have hA := rule_admissible (F.gate γ ω L) hH.hyp.sched hI hR
    rw [QPKeys.clock] at hA
    exact ⟨hR, ⟨hA.seed_cells, hA.guard_cells, hA.guard_contains, hA.guard_reach⟩⟩
  exact ⟨fun L ω hω j => (key L ω hω j).1.wait, fun L ω hω j => (key L ω hω j).2⟩

/-! ## The geometry of `J_B` -/

/-- The constants of the raise keys (RS 1.1 step 3: `K_cmp ≥ C_org ≥ 1`, `C_cmp := G + 2K_cmp`
[2026-12-07, MR §10 item 3]). -/
structure KeyConsts (F : RuleFam) : Prop where
  Kcmp_pos : 1 ≤ F.bp.Kcmp
  Ccmp_ge : F.par.G + 2 * (F.bp.Kcmp : ℝ) ≤ F.Ccmp

theorem boxOf_mono {L : ℕ} (J : PP.Iv) {r r' : ℕ} (h : r ≤ r') (h1 : J.lo ≤ (L : ℤ) - 1)
    (h2 : 0 ≤ J.hi) :
    (boxOf 0 L J r').lo ≤ (boxOf 0 L J r).lo ∧ (boxOf 0 L J r).hi ≤ (boxOf 0 L J r').hi := by
  rw [QPKeys.boxOf_lo, QPKeys.boxOf_lo, QPKeys.boxOf_hi, QPKeys.boxOf_hi]
  have _ := h2
  have hrr : (r : ℤ) ≤ r' := Int.ofNat_le.mpr h
  have hle : J.lo ≤ J.hi := J.le
  have hadd : ∀ a b : ℤ, a + max (b - a) 0 = max b a := fun a b => by
    rcases le_total a b with hab | hba
    · rw [max_eq_left (sub_nonneg.mpr hab), max_eq_left hab, add_sub_cancel]
    · rw [max_eq_right (sub_nonpos.mpr hba), max_eq_right hba, add_zero]
  rw [hadd, hadd]
  refine ⟨max_le_max_right 0 (sub_le_sub_left hrr _), max_le ?_ ?_⟩
  · exact le_max_of_le_left (min_le_min_right _ (by omega))
  · exact max_le (le_max_of_le_left (le_min (by omega) (by omega)))
      (le_max_of_le_right (le_max_right _ _))

/-- A seed interval of stage `j + 1` meets `Λ`. -/
theorem seed_meets {L : ℕ} (hL : 1 ≤ L) (P : PX.Params) (Y : GState L) (R : PP.Reg)
    {s : PP.Seed} (hs : s ∈ seedList P Y R) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ (L : ℤ) - 1 ∧ s.iv.lo ≤ x ∧ x ≤ s.iv.hi := by
  simp only [seedList, List.mem_map, Finset.mem_toList] at hs
  obtain ⟨i, -, rfl⟩ := hs
  obtain ⟨x, h0, h1, -, -, b1, b2⟩ := QPKeys.common_site Y hL i
  have s1 := QPKeys.snap_lo_le R.cells (ivOf (Y.st.part.phys (Weak.base Y.st i)))
  have s2 := QPKeys.le_snap_hi R.cells (ivOf (Y.st.part.phys (Weak.base Y.st i)))
  exact ⟨x, h0, h1, by simp only [seedOf]; omega, by simp only [seedOf]; omega⟩

/-- **The geometry of `J_B`** at a raise of stage `j + 1` (RS 3.c.1, CP2-R §9): a point `x` of
`C ∩ Λ` lies in `J_B ⊆ Λ`; `|J_B| ≤ C_cmp a`. -/
theorem jb_geom {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hC : Consts M F P lam) (hK : KeyConsts F) (hRF : RunFacts F γ) (hX : RunExtra F γ)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) (hL : 1 ≤ L) {j : ℕ} {C B : PP.Iv} {R1 : PP.Reg}
    (hI : rsB_Inv ((F.runAt γ ω L j).2.g1 (cfgS F j) (orc F γ ω L j).seeds) R1)
    (hU : ∃ U ∈ R1.eligible (cfgS F j), U.iv = C) (hB : R1.cand (cfgS F j) C = .ok B) :
    ∃ x : ℤ, 0 ≤ x ∧ x ≤ (L : ℤ) - 1 ∧ C.lo ≤ x ∧ x ≤ C.hi ∧
      (guardS F γ ω L j B).lo ≤ x ∧ x ≤ (guardS F γ ω L j B).hi ∧
      0 ≤ (JB F γ ω L j B).lo ∧ (JB F γ ω L j B).hi ≤ (L : ℤ) - 1 ∧
      (JB F γ ω L j B).lo ≤ x ∧ x ≤ (JB F γ ω L j B).hi ∧
      (((JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 : ℤ) : ℝ) ≤ F.Ccmp * (F.P γ).a (j + 1) := by
  set R := (F.runAt γ ω L j).2 with hRdef
  have hWF : PP.WFReg F.par j R := hRF.wf L ω hu j
  -- a point of `C ∩ Λ`
  obtain ⟨U, hU, hUC⟩ := hU
  obtain ⟨w, hw, hwU, -⟩ := PP.A6.eligible_mem _ R1 U hU
  obtain ⟨w0, hw0, hsub⟩ := hI.2.2.2 w hw
  have hpt : ∃ x : ℤ, 0 ≤ x ∧ x ≤ (L : ℤ) - 1 ∧ w0.iv.lo ≤ x ∧ x ≤ w0.iv.hi := by
    rcases rsB_g1_waiting _ R _ w0 hw0 with hw0 | ⟨s, hs, -, hsw⟩
    · obtain ⟨i, hi⟩ := hX.wait L ω hu j w0 hw0
      rw [mem_clip] at hi
      have := i.isLt
      exact ⟨i.val, by omega, by omega, hi.1, hi.2⟩
    · obtain ⟨x, h0, h1, h2, h3⟩ := seed_meets hL _ _ _ hs
      exact ⟨x, h0, h1, hsw ▸ h2, hsw ▸ h3⟩
  obtain ⟨x, hx0, hxL, hx1, hx2⟩ := hpt
  have hxC : C.lo ≤ x ∧ x ≤ C.hi := by
    rw [← hUC, ← hwU]; exact ⟨le_trans hsub.1 hx1, le_trans hx2 hsub.2⟩
  -- `C ⊆ B ⊆ S_B`, `|S_B| ≤ G a`
  have hcells : R1.cells = R.cells := hI.1
  have hd : R1.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hcells]; exact hWF.cells_disjoint
  obtain ⟨hCB, hq⟩ := (PP.A5c.cand_loop _ R1 hd C).1 B hB
  rw [hcells] at hq
  obtain ⟨hBS, hlen, -, -⟩ :=
    PP.A4d.guard_facts F.par j R hWF (orc F γ ω L j) (hX.adm L ω hu j) B hq
  have hS : (orc F γ ω L j).guard B = guardS F γ ω L j B := rfl
  rw [hS] at hBS hlen
  have hxS : (guardS F γ ω L j B).lo ≤ x ∧ x ≤ (guardS F γ ω L j B).hi := by
    unfold PP.Iv.Sub at hCB hBS
    omega
  have hSle := (guardS F γ ω L j B).le
  obtain ⟨j0, j1⟩ := QPKeys.boxOf_sub (J := guardS F γ ω L j B)
    (F.bp.Kcmp * (F.P γ).a (j + 1)) hL (by omega)
  obtain ⟨m0, m1⟩ := QPKeys.mem_boxOf (L := L) (r := F.bp.Kcmp * (F.P γ).a (j + 1)) hxS.1 hxS.2
    hx0 hxL
  have hw := QPKeys.boxOf_width L (guardS F γ ω L j B) (F.bp.Kcmp * (F.P γ).a (j + 1))
  refine ⟨x, hx0, hxL, hxC.1, hxC.2, hxS.1, hxS.2, j0, j1, m0, m1, ?_⟩
  have hSl : (((guardS F γ ω L j B).len : ℕ) : ℤ) =
      (guardS F γ ω L j B).hi - (guardS F γ ω L j B).lo + 1 := by
    unfold PP.Iv.len; omega
  have hwZ : (JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 ≤
      ((guardS F γ ω L j B).len : ℤ) + 2 * ((F.bp.Kcmp * (F.P γ).a (j + 1) : ℕ) : ℤ) := by
    unfold JB; omega
  have hwR : (((JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 : ℤ) : ℝ) ≤
      ((guardS F γ ω L j B).len : ℝ) + 2 * ((F.bp.Kcmp : ℝ) * ((F.P γ).a (j + 1) : ℝ)) := by
    have := (Int.cast_le (R := ℝ)).mpr hwZ
    push_cast at this ⊢
    exact this
  have hpa : (F.par.a (j + 1) : ℝ) = (F.P γ).a (j + 1) := by rw [hC.sched_P]
  rw [hpa] at hlen
  have ha0 : (0 : ℝ) ≤ (F.P γ).a (j + 1) := Nat.cast_nonneg _
  have hcc := hK.Ccmp_ge
  calc _ ≤ ((guardS F γ ω L j B).len : ℝ) + 2 * ((F.bp.Kcmp : ℝ) * ((F.P γ).a (j + 1) : ℝ)) := hwR
    _ ≤ (F.par.G + 2 * (F.bp.Kcmp : ℝ)) * (F.P γ).a (j + 1) := by linarith
    _ ≤ F.Ccmp * (F.P γ).a (j + 1) := mul_le_mul_of_nonneg_right hcc ha0

/-! ## The mask half -/

/-- `1 ≤ a_0 = (P γ).a 1` and `1 ≤ a (j+1)`. -/
theorem a_pos {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hC : Consts M F P lam) (n : ℕ) : 1 ≤ (F.P γ).a (n + 1) := by
  rw [hC.sched_P, ← hC.sched_M]
  have h0 := M.a0
  have h1 : M.a 0 < M.a (n + 1) := M.mono (by omega)
  omega

/-- **The mask half of (E-raise)** (RS 3.c.1 "When does a mask failure have its key"; CP2-R §9): at
a raise of stage `j + 1` on the hard unit sector whose candidate `B` failed the mask clause, the key
`(a, J_B)` is a mask key, `KeyOK`, meets `C`, and its mask event contains the sample. -/
theorem mask {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hC : Consts M F P lam) (hK : KeyConsts F) (hRF : RunFacts F γ) (hX : RunExtra F γ)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) (hh : F.HardIn L ω) {j : ℕ} {C B : PP.Iv}
    {R1 : PP.Reg}
    (hI : rsB_Inv ((F.runAt γ ω L j).2.g1 (cfgS F j) (orc F γ ω L j).seeds) R1)
    (hU : ∃ U ∈ R1.eligible (cfgS F j), U.iv = C) (hB : R1.cand (cfgS F j) C = .ok B)
    (hm : hard F γ ω L j B = false) :
    MaskKey F γ L (maskKey F γ ω L j B) ∧ CD.KeyOK M (j + 1) (maskKey F γ ω L j B) ∧
      ω ∈ maskSet F.bp.τ0 (CD.box (maskKey F γ ω L j B)) ∧ MeetsIv (maskKey F γ ω L j B) C := by
  have hL := QPKeys.L_pos_of_hard hh
  obtain ⟨x, hx0, hxL, hxC1, hxC2, hxS1, hxS2, j0, j1, m0, m1, hwid⟩ :=
    jb_geom hC hK hRF hX hu hL hI hU hB
  -- the sites of `J_B` are sites of `Q_B`, all soft
  have hk : (passZ F γ ω L j).st.k = j + 1 := by
    rw [gpassZ_k]; exact QPKeys.clock F γ ω L j
  have hsoft : ∀ y, (JB F γ ω L j B).lo ≤ y → y ≤ (JB F γ ω L j B).hi →
      |transverse ω y| < F.bp.τ0 := by
    intro y hy1 hy2
    have hm' := hm
    simp only [hard, hardB, decide_eq_false_iff_not, not_exists, not_and, not_le] at hm'
    apply hm' y
    have hmono := boxOf_mono (L := L) (guardS F γ ω L j B)
      (r := F.bp.Kcmp * (F.P γ).a (j + 1))
      (r' := F.bp.Kcmp * (F.Pr γ ω).a (passZ F γ ω L j).st.k +
        (reach F.bp (F.Pr γ ω) (passZ F γ ω L j).st.k +
          F.bp.Cinv * (F.Pr γ ω).a (passZ F γ ω L j).st.k + 3))
      (by rw [hk, RuleFam.Pr_a]; omega) (by omega) (by omega)
    have hbB : boxB F.bp (F.Pr γ ω) 0 (passZ F γ ω L j) (F.runAt γ ω L j).2 B =
        boxOf 0 L (guardS F γ ω L j B)
          (F.bp.Kcmp * (F.Pr γ ω).a (passZ F γ ω L j).st.k +
            (reach F.bp (F.Pr γ ω) (passZ F γ ω L j).st.k +
              F.bp.Cinv * (F.Pr γ ω).a (passZ F γ ω L j).st.k + 3)) := rfl
    rw [hbB]
    simp only [Birth.Geometry.Ival.sites, Finset.mem_Icc]
    unfold JB at hy1 hy2
    exact ⟨le_trans hmono.1 hy1, le_trans hy2 hmono.2⟩
  have ha := a_pos hC (γ := γ) j
  have ha1 := a_pos hC (γ := γ) 0
  refine ⟨⟨⟨j, rfl⟩, j0, by simp only [maskKey, CD.hi]; omega, by simp only [maskKey, CD.lo, CD.hi]; omega,
    ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- `a ≤ a_0 |J_B|`: an unclipped collar, or `J_B = Λ` (excluded by the hard site)
    simp only [maskKey, CD.lo, CD.hi, CD.scale]
    set S := guardS F γ ω L j B
    set r := F.bp.Kcmp * (F.P γ).a (j + 1)
    have hJlo : (JB F γ ω L j B).lo = max (S.lo - r) 0 := QPKeys.boxOf_lo L S r
    have hJhi : (JB F γ ω L j B).hi = min (S.hi + r) ((L : ℤ) - 1) := by
      have h := QPKeys.boxOf_hi L S r
      change (JB F γ ω L j B).hi = _ at h
      have hle : max (S.lo - r) 0 ≤ min (S.hi + r) ((L : ℤ) - 1) :=
        max_le (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
      rw [h, max_eq_left (sub_nonneg.mpr hle), add_sub_cancel]
    have hKa : ((F.P γ).a (j + 1) : ℤ) ≤ (r : ℤ) :=
      Int.ofNat_le.mpr (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hK.Kcmp_pos))
    have hwide : ((F.P γ).a (j + 1) : ℤ) ≤ (JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 := by
      by_contra hcon
      -- then `J_B = Λ`
      have hlo : (JB F γ ω L j B).lo = 0 := by
        rw [hJlo]; apply max_eq_right
        by_contra hpos
        have : (JB F γ ω L j B).lo = S.lo - r := by rw [hJlo, max_eq_left (by omega)]
        omega
      have hhi : (JB F γ ω L j B).hi = (L : ℤ) - 1 := by
        rw [hJhi]; apply min_eq_right
        by_contra hlt
        have : (JB F γ ω L j B).hi = S.hi + r := by rw [hJhi, min_eq_left (by omega)]
        omega
      obtain ⟨y, hy, hyh⟩ := hh
      have := hsoft y (by rw [hlo]; omega) (by rw [hhi]; omega)
      linarith
    have h1 : (1 : ℤ) ≤ ((F.P γ).a 1 : ℤ) := Int.ofNat_le.mpr ha1
    have h2 : (0 : ℤ) ≤ (JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 := by omega
    calc ((F.P γ).a (j + 1) : ℤ)
        ≤ 1 * ((JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1) := by rw [one_mul]; exact hwide
      _ ≤ ((F.P γ).a 1 : ℤ) * ((JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1) :=
          mul_le_mul_of_nonneg_right h1 h2
  · show (F.P γ).a (j + 1) = M.a (j + 1)
    rw [hC.sched_P, hC.sched_M]
  · simp only [maskKey, CD.lo, CD.hi]; omega
  · simp only [maskKey, CD.lo, CD.hi]
    have hd := hC.d_cmp
    have haM : ((F.P γ).a (j + 1) : ℝ) = M.a (j + 1) := by rw [hC.sched_P, hC.sched_M]
    rw [haM] at hwid
    have ha0 : (0 : ℝ) ≤ M.a (j + 1) := Nat.cast_nonneg _
    calc _ ≤ (F.Ccmp : ℝ) * M.a (j + 1) := hwid
      _ ≤ M.d * M.a (j + 1) := mul_le_mul_of_nonneg_right (by linarith) ha0
  · intro y hy
    simp only [CD.box, maskKey, CD.lo, CD.hi, Finset.mem_Icc] at hy
    exact hsoft y hy.1 hy.2
  · simp only [maskKey, CD.hi]; omega
  · simp only [maskKey, CD.lo]; omega

/-- The mask half in the form of `RaiseCover.owner`: `ω ∈ maskMem`. -/
theorem mask_mem {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hC : Consts M F P lam) (hK : KeyConsts F) (hRF : RunFacts F γ) (hX : RunExtra F γ)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) (hh : F.HardIn L ω) {j : ℕ} {C B : PP.Iv}
    {R1 : PP.Reg}
    (hI : rsB_Inv ((F.runAt γ ω L j).2.g1 (cfgS F j) (orc F γ ω L j).seeds) R1)
    (hU : ∃ U ∈ R1.eligible (cfgS F j), U.iv = C) (hB : R1.cand (cfgS F j) C = .ok B)
    (hm : hard F γ ω L j B = false) :
    CD.KeyOK M (j + 1) (maskKey F γ ω L j B) ∧ ω ∈ maskMem F γ L (maskKey F γ ω L j B) ∧
      MeetsIv (maskKey F γ ω L j B) C := by
  obtain ⟨hk, hok, hω, hmt⟩ := mask hC hK hRF hX hu hh hI hU hB hm
  refine ⟨hok, ?_, hmt⟩
  simp only [maskMem, hk, ↓reduceIte]
  exact hω

/-! ## The gap half: the interface of CI2 -/

/-- **The gap half of (E-raise), as the interface of wave-2 package CI2** (CI-run: CP2-I Theorem
CP2-CI (§7); RS 3.c.1 (CI-raise); MR §6). At a raise `C` of stage `j + 1` on the hard unit sector,
in the anatomy's context (intermediate register `R1` of the step, `CandsPass`, `C` the interval of
an eligible object, its candidate `B`), if the mask clause **passed** and the gap test **failed**,
then the sample is in the original-box gap event of `Ĵ_B = [min J_B − 1, max J_B]` at the scale
`a = a (j+1)`, with the run's coupling and the threshold `δ_a = (√(C_dim a) + 1)ε^{κ_B a}`.
Only the spectral statement is asked: `GapKey`, `KeyOK`, `MeetsIv` of the key are proved here
(`gap_mem`). (`M` is not read; it is a parameter for the interface's name.) -/
structure GapOwner (M : CD.Params) (F : RuleFam) (γ : ℝ) : Prop where
  gap : ∀ L ω, AJGood.UnitBox ω → F.HardIn L ω → ∀ (j : ℕ) (C B : PP.Iv) (R1 : PP.Reg),
    PP.Event.raise C ∈ F.logAt γ ω L (j + 1) →
    rsB_Inv ((F.runAt γ ω L j).2.g1 (cfgS F j) (orc F γ ω L j).seeds) R1 →
    R1.round (cfgS F j) (orc F γ ω L j) = .next (R1.raise C (cfgS F j).b) (.raise C) →
    PP.CandsPass (cfgS F j) R1 →
    (∃ U ∈ R1.eligible (cfgS F j), U.iv = C) →
    R1.cand (cfgS F j) C = .ok B →
    hard F γ ω L j B = true → ¬ GapTest F γ ω L j C B →
    ω ∈ gapSet (F.P γ).γ (gapThr F.Cdim (F.P γ).ε F.bp.κB ((F.P γ).a (j + 1)))
      ((JB F γ ω L j B).lo - 1) (JB F γ ω L j B).hi

/-- The gap key `(a, Ĵ_B)` is a `GapKey`, `KeyOK` and meets `C`; so the spectral statement of
`GapOwner` puts the sample into `gapMem`. -/
theorem gap_mem {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hC : Consts M F P lam) (hK : KeyConsts F) (hRF : RunFacts F γ) (hX : RunExtra F γ)
    {L : ℕ} {ω : Disorder} (hu : AJGood.UnitBox ω) (hh : F.HardIn L ω) {j : ℕ} {C B : PP.Iv}
    {R1 : PP.Reg}
    (hI : rsB_Inv ((F.runAt γ ω L j).2.g1 (cfgS F j) (orc F γ ω L j).seeds) R1)
    (hU : ∃ U ∈ R1.eligible (cfgS F j), U.iv = C) (hB : R1.cand (cfgS F j) C = .ok B)
    (hg : ω ∈ gapSet (F.P γ).γ (gapThr F.Cdim (F.P γ).ε F.bp.κB ((F.P γ).a (j + 1)))
      ((JB F γ ω L j B).lo - 1) (JB F γ ω L j B).hi) :
    GapKey F γ L (gapKey F γ ω L j B) ∧ CD.KeyOK M (j + 1) (gapKey F γ ω L j B) ∧
      ω ∈ gapMem F γ L (gapKey F γ ω L j B) ∧ MeetsIv (gapKey F γ ω L j B) C := by
  have hL := QPKeys.L_pos_of_hard hh
  obtain ⟨x, hx0, hxL, hxC1, hxC2, -, -, j0, j1, m0, m1, hwid⟩ :=
    jb_geom hC hK hRF hX hu hL hI hU hB
  have ha := a_pos hC (γ := γ) j
  have hwZ : (JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 ≤
      (F.Ccmp : ℤ) * ((F.P γ).a (j + 1) : ℤ) := by
    have : (((JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 : ℤ) : ℝ) ≤
        (((F.Ccmp : ℤ) * ((F.P γ).a (j + 1) : ℤ) : ℤ) : ℝ) := by
      push_cast at hwid ⊢; exact hwid
    exact_mod_cast this
  have hGK : GapKey F γ L (gapKey F γ ω L j B) := by
    refine ⟨⟨j, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> simp only [gapKey, CD.lo, CD.hi, CD.scale] <;> omega
  refine ⟨hGK, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · show (F.P γ).a (j + 1) = M.a (j + 1)
    rw [hC.sched_P, hC.sched_M]
  · simp only [gapKey, CD.lo, CD.hi]; omega
  · simp only [gapKey, CD.lo, CD.hi]
    have hd := hC.d_cmp
    have haM : ((F.P γ).a (j + 1) : ℝ) = M.a (j + 1) := by rw [hC.sched_P, hC.sched_M]
    rw [haM] at hwid
    have ha1 : (1 : ℝ) ≤ M.a (j + 1) := by rw [← haM]; exact_mod_cast ha
    have e : (((JB F γ ω L j B).hi - ((JB F γ ω L j B).lo - 1) + 1 : ℤ) : ℝ) =
        (((JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 : ℤ) : ℝ) + 1 := by push_cast; ring
    rw [e]
    calc (((JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 : ℤ) : ℝ) + 1
        ≤ (F.Ccmp : ℝ) * M.a (j + 1) + M.a (j + 1) := by linarith
      _ = ((F.Ccmp : ℝ) + 1) * M.a (j + 1) := by ring
      _ ≤ M.d * M.a (j + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · simp only [gapMem, hGK, ↓reduceIte]
    exact hg
  · simp only [MeetsIv, gapKey, CD.lo, CD.hi]; omega

/-! ## `RaiseCover` from the anatomy, the mask half and the gap interface -/

/-- **`RaiseCover`** (rows R8 + R9): from the gap interface `GapOwner` (CI2), the constants, the run
facts. Stage `0` raises nothing; at stage `j + 1` the anatomy splits a raise into the mask case
(`mask_mem`) and the gap case (`GapOwner`, `gap_mem`). -/
theorem raiseCover_of_gap {M : CD.Params} {F : RuleFam} {P : DisorderLaw} {lam γ : ℝ}
    (hG : GapOwner M F γ) (hC : Consts M F P lam) (hK : KeyConsts F) (hRF : RunFacts F γ)
    (hX : RunExtra F γ) : RaiseCover M F γ := by
  refine ⟨fun L ω hu hh j C hC' => ?_⟩
  have hlog : PP.Event.raise C ∈ F.logAt γ ω L j := by
    simp only [RuleFam.raisesAt, List.mem_filterMap] at hC'
    obtain ⟨e, he, hec⟩ := hC'
    cases e <;> simp at hec
    subst hec
    exact he
  cases j with
  | zero => exact absurd hlog (no_raise_zero F γ ω L C)
  | succ j =>
    obtain ⟨R1, B, hI, hr, hCP, hU, hB, -, hcase⟩ := anatomy F γ ω L j C hlog
    rcases hcase with hm | ⟨hm, hgap⟩
    · obtain ⟨hok, hmem, hmt⟩ := mask_mem hC hK hRF hX hu hh hI hU hB hm
      exact ⟨_, hok, Or.inl hmem, hmt⟩
    · have hg := hG.gap L ω hu hh j C B R1 hlog hI hr hCP hU hB hm hgap
      obtain ⟨-, hok, hmem, hmt⟩ := gap_mem hC hK hRF hX hu hh hI hU hB hg
      exact ⟨_, hok, Or.inr hmem, hmt⟩

end QPRaise
