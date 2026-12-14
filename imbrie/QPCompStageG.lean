import imbrie.PPDefs
import imbrie.QPCompStageE
import imbrie.QPCompStageF
import imbrie.QPLadder

/-! # QPCompStageG · COMP1: Theorem R for one register step

Package COMP1 (`QP_workorder.md`, tag `COMP1`), CP2_Register_Readout §§2, 4, 5, 6:

* §2 the deletion-minimal retained subfamily of the owners of the seeds and raises
  (`exists_owners`, `QPCompStageA`);
* §4 the plans from the merge log (`planInv_g1`, `planInv_merge`, `planInv_raise`, carried along
  the run by `trace_plan`);
* §5 legality (`legal_of_mergeLegal`);
* §6 stability after the final G2 pass and the births via Theorem K (`final_stage`).

The headline `theoremR_stage` is the statement frozen in `QP_COMP1_log.md`. -/

set_option autoImplicit false

noncomputable section

namespace QPCompStage

open ImbrieModel PP

theorem mem_rIvs (l : List Event) (C : Iv) : C ∈ rIvs l ↔ Event.raise C ∈ l := by
  unfold rIvs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    cases e <;> simp at h
    subst h; exact he
  · intro h
    exact ⟨_, h, rfl⟩

theorem seedObj_len (b : ℕ) (I : Iv) : (seedObj b I).len = I.len := rfl

theorem hiddenTag_g1 (c : StepCfg) (R : Reg) (seeds : List Seed) (hHT : HiddenTag R)
    (htag : ∀ P ∈ R.cores, P.tag ≤ c.b) : HiddenTag (R.g1 c seeds) := by
  intro w hw P hP hPw
  rw [g1_waiting, List.mem_append] at hw
  rw [g1_cores] at hP
  rcases hw with hw | hw
  · exact hHT w hw P hP hPw
  · obtain ⟨I, -, rfl⟩ := List.mem_map.mp hw
    exact htag P hP

theorem reqLe_g1 (c : StepCfg) (R : Reg) (seeds : List Seed) (hRQ : ReqLe c.b R) :
    ReqLe c.b (R.g1 c seeds) := by
  intro w hw
  rw [g1_waiting, List.mem_append] at hw
  rcases hw with hw | hw
  · exact hRQ w hw
  · obtain ⟨I, -, rfl⟩ := List.mem_map.mp hw
    exact le_rfl

/-- The births of a `done` round contain no raise. -/
theorem no_raise_done (c : StepCfg) (o : Oracle) (R R' : Reg) (evs : List Event)
    (h : R.round c o = .done R' evs) (C : Iv) : Event.raise C ∉ evs := by
  intro hC
  have h0 := (A1Total.done_births c o R R' evs h).2
  unfold raiseCount at h0
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
  exact absurd rfl (h0 _ hC)

open scoped Classical in
/-- **Theorem R for one register step** (CP2_Register_Readout §§2, 4, 5, 6), abstract over the
oracle: the step `R ↦ R' = strongReg (RS.cfg par (k+1)) o R` compiles to one machine stage
`n = k + 1`, and the two invariants pass to `R'` at the next index. -/
theorem theoremR_stage (M : CD.Params) (par : PP.RegParams) (occ : CD.Key → Prop) (k : ℕ)
    (hsched : ∀ n, M.a n = par.a n) (hp : M.p = par.p) (hA : M.A ≤ par.A)
    (hAg : par.Ageom ≤ M.Ag) (hG : par.G ≤ M.G)
    (R : PP.Reg) (o : PP.Oracle) (hWF : PP.WFReg par k R)
    (hO : o.Admissible (PX.RS.cfg par (k + 1)) R)
    (hHT : HiddenTag R) (hRQ : ReqLe (par.a (k + 1)) R)
    (hsize : ∀ s ∈ o.seeds, s.nz = true → (s.iv.len : ℝ) ≤ M.d * M.a (k + 1))
    (hseed : ∀ s ∈ o.seeds, s.nz = true →
      ∃ e, CD.KeyOK M (k + 1) e ∧ occ e ∧ QPLadder.MeetsIv e s.iv)
    (hraise : ∀ C, PP.Event.raise C ∈ (PP.strongRegLog (PX.RS.cfg par (k + 1)) o R).2 →
      ∃ e, CD.KeyOK M (k + 1) e ∧ occ e ∧ QPLadder.MeetsIv e C) :
    CD.Stage M occ (k + 1) (QPRun.compile R)
        (QPRun.compile (PP.strongRegLog (PX.RS.cfg par (k + 1)) o R).1) ∧
      HiddenTag (PP.strongRegLog (PX.RS.cfg par (k + 1)) o R).1 ∧
      ReqLe (par.a (k + 2)) (PP.strongRegLog (PX.RS.cfg par (k + 1)) o R).1 := by
  rw [PX.RS.cfg_succ] at hO hraise ⊢
  set c := par.cfg k with hc
  set b := c.b with hb
  have hbv : b = par.a (k + 2) := rfl
  obtain ⟨R', log, -, -, hlog, T⟩ := A1Total.strong_trace par k R o hWF hO
  rw [hlog] at hraise ⊢
  simp only
  set SI := seedIvs o.seeds with hSI
  -- the owners (CP2-R §2)
  set SO : Finset CD.Object := ((SI ++ rIvs log).map (seedObj b)).toFinset with hSO
  let f : CD.Object → CD.Key := fun z =>
    if h : ∃ e, CD.KeyOK M (k + 1) e ∧ occ e ∧ QPLadder.MeetsIv e (ivOfObj z) then
      Classical.choose h else (0, 0, 0)
  have hfz : ∀ z ∈ SO, CD.KeyOK M (k + 1) (f z) ∧ occ (f z) ∧
      QPLadder.MeetsIv (f z) (ivOfObj z) := by
    intro z hz
    have hex : ∃ e, CD.KeyOK M (k + 1) e ∧ occ e ∧ QPLadder.MeetsIv e (ivOfObj z) := by
      rw [hSO, List.mem_toFinset, List.mem_map] at hz
      obtain ⟨I, hI, rfl⟩ := hz
      rw [ivOfObj_seedObj]
      rcases List.mem_append.mp hI with hI | hI
      · obtain ⟨s, hs, hnz, rfl⟩ := (mem_seedIvs _ _).mp hI
        exact hseed s hs hnz
      · exact hraise I ((mem_rIvs _ _).mp hI)
    have : f z = Classical.choose hex := dite_eq_left_of_eq_true (eq_true hex)
    rw [this]
    exact Classical.choose_spec hex
  obtain ⟨ret, own, hsub, hmin, hown, hcov⟩ := exists_owners SO f CD.Object.lo CD.Object.hi
    (fun z _ => z.ordered) (fun z hz => (hfz z hz).1.ordered)
    (fun z hz => (hfz z hz).2.2)
  -- the plan state after G1 (CP2-R §4)
  have htag : ∀ P ∈ R.cores, P.tag ≤ b := fun P hP =>
    (hWF.k5 P hP).trans (A4a.a_lt_cfg_b par k).le
  have hreqb : ∀ w ∈ R.waiting, w.req < b := fun w hw =>
    lt_of_le_of_lt (hRQ w hw) (A4a.a_lt_succ par (k + 1))
  have hI0 := planInv_g1 M.toGeometry c R o.seeds own
    (fun P hP => lt_of_le_of_lt (hWF.k5 P hP) (A4a.a_lt_cfg_b par k)) hreqb
  rw [← usedOf_nil R own b SI] at hI0
  have hHT0 := hiddenTag_g1 c R o.seeds hHT htag
  have hRQ0 := reqLe_g1 c R o.seeds (fun w hw => (hreqb w hw).le)
  -- the run (CP2-R §§4, 5)
  obtain ⟨Rl, pre', evs2, pl', hWFl, hSl, hrl, hlog', hIl, hHTl, hRQl, hcl, hcel, hrr⟩ :=
    trace_plan M par hp hAg hG k o R own SI T _ hI0 hHT0 hRQ0 rfl rfl
  have hOl : o.Admissible c Rl := A1Total.adm_of_cells c R Rl o hO hcel
  -- the seeds of the stage
  set seeds := seedsOf own b SI pre' with hseeds
  have hraise_log : ∀ I ∈ rIvs pre', I ∈ rIvs log := by
    intro I hI
    rw [mem_rIvs] at hI ⊢
    rw [hlog']
    exact List.mem_append_left _ hI
  have hSOmem : ∀ I ∈ SI ++ rIvs pre', seedObj b I ∈ SO := by
    intro I hI
    rw [hSO, List.mem_toFinset, List.mem_map]
    refine ⟨I, ?_, rfl⟩
    rcases List.mem_append.mp hI with hI | hI
    · exact List.mem_append_left _ hI
    · exact List.mem_append_right _ (hraise_log I hI)
  have hmemS : ∀ s, s ∈ seeds ↔ ∃ I ∈ SI ++ rIvs pre', s = (own (seedObj b I), seedObj b I) := by
    intro s
    rw [hseeds, seedsOf, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨I, hI, rfl⟩; exact ⟨I, hI, rfl⟩
    · rintro ⟨I, hI, rfl⟩; exact ⟨I, hI, rfl⟩
  have hkey : ∀ e ∈ ret, CD.KeyOK M (k + 1) e ∧ occ e := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hsub he)
    exact ⟨(hfz z hz).1, (hfz z hz).2.1⟩
  have hsok : ∀ s ∈ seeds, CD.SeedOK M (k + 1) ret s := by
    intro s hs
    obtain ⟨I, hI, rfl⟩ := (hmemS s).mp hs
    obtain ⟨h1, h2, h3⟩ := hown _ (hSOmem I hI)
    refine ⟨h1, rfl, ?_, ⟨h2, h3⟩, ?_⟩
    · show b = M.a (k + 1 + 1)
      rw [hsched]
      rfl
    · rw [seedObj_len]
      rcases List.mem_append.mp hI with hI | hI
      · obtain ⟨s', hs', hnz, rfl⟩ := (mem_seedIvs _ _).mp hI
        exact hsize s' hs' hnz
      · rcases hrr I hI with h | h
        · simp [rIvs] at h
        · have h' : (I.len : ℝ) ≤ M.a (k + 1) := by rw [hsched]; exact_mod_cast h
          exact h'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) M.hd)
  have hsd : ∀ e ∈ ret, ∃ s ∈ seeds, s.1 = e := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := hcov e he
    rw [hSO, List.mem_toFinset, List.mem_map] at hz
    obtain ⟨I, hI, rfl⟩ := hz
    refine ⟨_, (hmemS _).mpr ⟨I, ?_, rfl⟩, rfl⟩
    rcases List.mem_append.mp hI with hI | hI
    · exact List.mem_append_left _ hI
    · refine List.mem_append_right _ ?_
      rw [mem_rIvs] at hI ⊢
      rw [hlog', List.mem_append] at hI
      rcases hI with hI | hI
      · exact hI
      · exact absurd hI (no_raise_done c o Rl R' evs2 hrl I)
  -- the machine stage (CP2-R §6)
  have hIl' : PlanInv M.toGeometry Rl (CD.units (QPRun.compile R) seeds) pl' := hIl
  refine ⟨final_stage M par occ k hsched hp hA hG o R Rl R' evs2 hWFl hSl hOl hrl hcl ret seeds pl'
    hIl' hmin hkey hsok hsd, ?_, ?_⟩
  · -- HiddenTag of `R'`
    obtain ⟨-, hcoresR', hwaitR', -⟩ := final_commit par k o Rl R' evs2 hWFl hOl hrl
    intro w hw P hP hPw
    obtain ⟨hwl, hwm⟩ := (hwaitR' w).mp hw
    rcases (hcoresR' P).mp hP with ⟨hPl, -⟩ | ⟨w', hw', hm', rfl⟩
    · exact hHTl w hwl P hPl hPw
    · have hne : w ≠ w' := fun h => hwm (h ▸ hm')
      exact absurd hPw (not_sub_of_gap_pos'
        ((born_geom par k o Rl R' evs2 hWFl hOl hrl w' hw' hm').2.2.1 w hwl hne))
  · -- ReqLe of `R'`
    obtain ⟨-, -, hwaitR', -⟩ := final_commit par k o Rl R' evs2 hWFl hOl hrl
    intro w hw
    exact hRQl w ((hwaitR' w).mp hw).1

end QPCompStage
