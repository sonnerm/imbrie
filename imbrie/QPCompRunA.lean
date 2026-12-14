import imbrie.PPDefs
import imbrie.QPCompStageA
import imbrie.QPCompStageB
import imbrie.QPCompStageD
import imbrie.QPCompStageE
import imbrie.QPCompStageF
import imbrie.QPLadder

/-! # QPCompRunA · COMP2: stage 0, the prefix's register step

Package COMP2 (`QP_workorder.md`, tag `COMP2`), CP2_Register_Readout §§3–6 at the prefix:
the register step of PX clock 0 (`PP.strongRegLog (RS.cfg par 0) o RS.emptyReg`) compiles to the
machine stage `n = 0` from the empty machine state `⟨∅, ∅⟩`.

COMP1's `theoremR_stage` covers the steps `RS.cfg par (k+1) = par.cfg k` only. At clock 0 there is
no core and no cell; the step is G1 then G2 (nothing is eligible: every requirement is
`b = par.a 1 > par.a 0 = a`, as in `RS.first_clock`). The plans are COMP1's (`planInv_g1`,
`planInv_merge`); legality is A5's computation with no core (`legal0`); stability is COMP1's
`stable_obj` for the configuration of clock 0 (`stable0`); no plan is eligible at `n = 0`
(`CD.Eligible` excludes `n = 0`), so every `born_*` field is vacuous and the next machine state is
the set of evaluated plans. -/

set_option autoImplicit false

noncomputable section

namespace QPCompRun

open ImbrieModel PP QPCompStage

/-- With no core, every operational object is waiting. -/
theorem ops_wait {X : Reg} (hc : X.cores = []) {z : Obj} (hz : z ∈ X.ops) : z.isWait = true := by
  rcases (API.mem_ops X z).mp hz with ⟨w, -, rfl⟩ | ⟨P, hP, rfl⟩
  · rfl
  · have := ((API.mem_exposedCores_iff X P).mp hP).1
    rw [hc] at this
    simp at this

/-- **Legality of a G2 merger at clock 0** (A5's computation; no core is involved). -/
theorem legal0 (M : CD.Params) (par : RegParams) (hp : M.p = par.p) (hAg : par.Ageom ≤ M.Ag)
    (hG : par.G ≤ M.G) (X : Reg) (hc : X.cores = []) (x y : Obj)
    (h : X.findPair (PX.RS.cfg par 0) = some (x, y)) :
    CD.Object.Legal M.toGeometry (objOf x) (objOf y) := by
  obtain ⟨-, hw, hgap⟩ := A1Fuel.findPair_spec _ X x y h
  obtain ⟨hx, hy⟩ := A1Fuel.findPair_mem _ X x y h
  have hxw := ops_wait hc hx
  have hyw := ops_wait hc hy
  have hApos := A5Constants.A_pos par
  have hAg' := A5Constants.A_le_Ageom par
  have hpp := A5Constants.p_pos par
  refine legal_of_mergeLegal M par hp hAg hG ⟨hw, ?_, ?_, ?_⟩
  · have h2 : (x.iv.gap y.iv : ℝ) ≤ (((PX.RS.cfg par 0).sep (min x.tag y.tag) : ℕ) : ℝ) := by
      exact_mod_cast hgap
    have h1 : (x.iv.gap y.iv : ℝ) ≤ par.A * ((min x.tag y.tag : ℕ) : ℝ) ^ par.p :=
      h2.trans (Nat.floor_le (mul_nonneg hApos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    have hm : ((min x.tag y.tag : ℕ) : ℝ) ≤ min (x.mass : ℝ) (y.mass : ℝ) := by
      rw [Nat.cast_min]
      exact min_le_min (by exact_mod_cast A5Legal.tag_le_mass x)
        (by exact_mod_cast A5Legal.tag_le_mass y)
    calc (x.iv.gap y.iv : ℝ) ≤ par.A * ((min x.tag y.tag : ℕ) : ℝ) ^ par.p := h1
      _ ≤ par.Ageom * (min (x.mass : ℝ) (y.mass : ℝ)) ^ par.p :=
        mul_le_mul hAg' (Real.rpow_le_rpow (Nat.cast_nonneg _) hm hpp.le)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hApos.le.trans hAg')
  · intro h'
    rw [hxw] at h'
    cases h'
  · intro h'
    rw [hyw] at h'
    cases h'

/-- **One G2 merger at clock 0** carries the plan state, "no core" and "every requirement is
`par.a 1`". -/
theorem merge0 (M : CD.Params) (par : RegParams) (hp : M.p = par.p) (hAg : par.Ageom ≤ M.Ag)
    (hG : par.G ≤ M.G) (X : Reg) (Uu : Finset CD.Unit') (pl : CD.Object → UPlan)
    (hI : PlanInv M.toGeometry X Uu pl) (hc : X.cores = [])
    (hreq : ∀ w ∈ X.waiting, w.req = par.a 1) (x y : Obj)
    (h : X.findPair (PX.RS.cfg par 0) = some (x, y)) :
    (∃ pl', PlanInv M.toGeometry (X.merge (x.iv.hull y.iv)) Uu pl') ∧
      (X.merge (x.iv.hull y.iv)).cores = [] ∧
      ∀ w ∈ (X.merge (x.iv.hull y.iv)).waiting, w.req = par.a 1 := by
  obtain ⟨hx, hy⟩ := A1Fuel.findPair_mem _ X x y h
  obtain ⟨-, hw, -⟩ := A1Fuel.findPair_spec _ X x y h
  have hnc : ∀ P ∈ X.cores, False := fun P hP => by rw [hc] at hP; simp at hP
  refine ⟨planInv_merge _ X Uu pl hI x y hx hy hw (legal0 M par hp hAg hG X hc x y h)
    (fun P hP => absurd (hnc P hP) id) (fun P hP => absurd (hnc P hP) id), hc, ?_⟩
  intro w hw'
  rcases (API.mem_merge_waiting X _ w).mp hw' with ⟨hw'', -⟩ | rfl
  · exact hreq w hw''
  · show API.mergeReq X _ = par.a 1
    apply le_antisymm
    · exact API.mergeReq_le (fun v hv _ => (hreq v hv).le) (fun P hP => absurd (hnc P hP) id)
    · have hx' : x.iv.Sub (x.iv.hull y.iv) := A1Fuel.Sub_hull_left _ _
      rcases (API.mem_ops X x).mp hx with ⟨v, hv, rfl⟩ | ⟨P, hP, -⟩
      · rw [← hreq v hv]
        exact API.le_mergeReq_wait hv hx'
      · exact absurd (hnc P ((API.mem_exposedCores_iff X P).mp hP).1) id

/-- **G2 at clock 0** (induction on the fuel of `coalesce`). -/
theorem coalesce0 (M : CD.Params) (par : RegParams) (hp : M.p = par.p) (hAg : par.Ageom ≤ M.Ag)
    (hG : par.G ≤ M.G) (f : ℕ) :
    ∀ (X X1 : Reg) (evs : List Event) (Uu : Finset CD.Unit') (pl : CD.Object → UPlan),
      PlanInv M.toGeometry X Uu pl → X.cores = [] → (∀ w ∈ X.waiting, w.req = par.a 1) →
      X.coalesce (PX.RS.cfg par 0) f = some (X1, evs) →
      (∃ pl', PlanInv M.toGeometry X1 Uu pl') ∧ X1.cores = [] ∧
        ∀ w ∈ X1.waiting, w.req = par.a 1 := by
  induction f with
  | zero =>
    intro X X1 evs Uu pl hI hc hr h
    unfold Reg.coalesce at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨pl, hI⟩, hc, hr⟩
    · cases h
  | succ f ih =>
    intro X X1 evs Uu pl hI hc hr h
    unfold Reg.coalesce at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨pl, hI⟩, hc, hr⟩
    · rename_i x y hf
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨R2, ev2⟩, h2, h3⟩ := h
      simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨⟨pl', hI'⟩, hc', hr'⟩ := merge0 M par hp hAg hG X Uu pl hI hc hr x y hf
      exact ih _ _ _ Uu pl' hI' hc' hr' h2

/-- **The step of clock 0 is G1 then G2**: once the requirements after G2 are `par.a 1`, nothing
is eligible and the step returns the register after G2. -/
theorem log0_of (par : RegParams) (o : Oracle) (R1 : Reg) (evs : List Event)
    (hco : (PX.RS.emptyReg.g1 (PX.RS.cfg par 0) o.seeds).coalesce (PX.RS.cfg par 0)
        (PX.RS.emptyReg.g1 (PX.RS.cfg par 0) o.seeds).opCount = some (R1, evs))
    (hreq : ∀ w ∈ R1.waiting, w.req = par.a 1) :
    PP.strongRegLog (PX.RS.cfg par 0) o PX.RS.emptyReg = (R1, evs) := by
  set c := PX.RS.cfg par 0 with hc
  have hE : R1.eligible c = [] := by
    have hf : R1.waiting.filter (fun w => decide (w.mass ≤ c.a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w hw
      have h1 := hreq w hw
      have h2 : w.req ≤ w.mass := le_max_right _ _
      have h3 : c.a < par.a 1 := A4a.a_lt_succ par 0
      simp only [decide_eq_true_eq, not_le]
      omega
    unfold Reg.eligible
    simp only [hf]
    rfl
  have hr : R1.round c o = .done R1 [] := by
    unfold Reg.round
    simp [hE]
  have hres : PP.strongRegResult c o PX.RS.emptyReg = .done R1 ([] ++ evs ++ []) := by
    unfold PP.strongRegResult PP.fuelBound
    simp only [PP.runFuel, hco, hr]
  unfold PP.strongRegLog
  rw [hres]
  simp

/-- **Stability after G2 at clock 0** (COMP1's `stable_obj` for the configuration of clock 0). -/
theorem stable0 (M : CD.Params) (par : RegParams) (hp : M.p = par.p) (hA : M.A ≤ par.A)
    (X : Reg) (hS : X.Stable (PX.RS.cfg par 0)) (z z' : CD.Object) (hz : z ∈ objs X)
    (hz' : z' ∈ objs X) (hne : z ≠ z') (hw : z.wait = true) (hw' : z'.wait = true) :
    M.A * (min (z.mass : ℝ) z'.mass) ^ M.p < (z.gap z' : ℝ) := by
  have hwait : ∀ y ∈ objs X, y.wait = true → ∃ v ∈ X.waiting, y = QPRun.waitObj v := by
    intro y hy hyw
    rcases (mem_objs X y).mp hy with h | ⟨P, -, rfl⟩
    · exact h
    · simp [QPRun.coreObj] at hyw
  obtain ⟨v, hv, rfl⟩ := hwait z hz hw
  obtain ⟨v', hv', rfl⟩ := hwait z' hz' hw'
  have hvne : Obj.wait v ≠ Obj.wait v' := fun h => hne (by cases h; rfl)
  have hp1 := A1Fuel.sortObjs_perm X.ops
  have key : ∀ x y : Wait, [Obj.wait x, Obj.wait y].Sublist (Reg.sortObjs X.ops) →
      par.A * (min (x.mass : ℝ) y.mass) ^ par.p < (x.iv.gap y.iv : ℝ) := by
    intro x y hs
    have h := A4a.findPair_none_spec _ X hS _ _ hs (Or.inl rfl)
    have h2 : ⌊par.A * ((min x.mass y.mass : ℕ) : ℝ) ^ par.p⌋₊ < x.iv.gap y.iv := h
    have hpos : 0 ≤ par.A * ((min x.mass y.mass : ℕ) : ℝ) ^ par.p :=
      mul_nonneg (A5Constants.A_pos par).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h3 := (Nat.floor_lt hpos).mp h2
    rw [Nat.cast_min] at h3
    exact h3
  have hmain : par.A * (min (v.mass : ℝ) v'.mass) ^ par.p < (v.iv.gap v'.iv : ℝ) := by
    rcases pair_sublist hvne (hp1.mem_iff.mpr (wait_mem_ops hv))
        (hp1.mem_iff.mpr (wait_mem_ops hv')) with hs | hs
    · exact key v v' hs
    · have := key v' v hs
      rw [min_comm, A4a.gap_comm]; exact this
  rw [waitObj_eq, waitObj_eq, gap_ivObj, ivObj_mass, ivObj_mass, hp]
  have hm1 : max v.iv.len v.req = v.mass := rfl
  have hm2 : max v'.iv.len v'.req = v'.mass := rfl
  rw [hm1, hm2]
  have hx : (0 : ℝ) ≤ (min (v.mass : ℝ) v'.mass) ^ par.p :=
    Real.rpow_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  push_cast
  calc M.A * (min (v.mass : ℝ) v'.mass) ^ par.p ≤ par.A * (min (v.mass : ℝ) v'.mass) ^ par.p :=
        mul_le_mul_of_nonneg_right hA hx
    _ < _ := hmain

open scoped Classical in
/-- **Theorem R at stage 0** (CP2_Register_Readout §§2–6 at the prefix): the register step of PX
clock 0 from the empty register compiles to the machine stage `n = 0` from `⟨∅, ∅⟩`, given the
seed sizes `≤ d·a_pre` and an owner `KeyOK M 0 ∧ occ ∧ MeetsIv` for every nonzero seed (the step
logs no raise). The register after it satisfies `HiddenTag` and `ReqLe (par.a 1)`. -/
theorem stage_zero (M : CD.Params) (par : RegParams) (occ : CD.Key → Prop)
    (hsched : ∀ n, M.a n = par.a n) (hp : M.p = par.p) (hA : M.A ≤ par.A)
    (hAg : par.Ageom ≤ M.Ag) (hG : par.G ≤ M.G) (o : Oracle)
    (hsize : ∀ s ∈ o.seeds, s.nz = true → (s.iv.len : ℝ) ≤ M.d * M.a 0)
    (hseed : ∀ s ∈ o.seeds, s.nz = true →
      ∃ e, CD.KeyOK M 0 e ∧ occ e ∧ QPLadder.MeetsIv e s.iv) :
    CD.Stage M occ 0 (QPRun.compile PX.RS.emptyReg)
        (QPRun.compile (PP.strongRegLog (PX.RS.cfg par 0) o PX.RS.emptyReg).1) ∧
      HiddenTag (PP.strongRegLog (PX.RS.cfg par 0) o PX.RS.emptyReg).1 ∧
      ReqLe (par.a 1) (PP.strongRegLog (PX.RS.cfg par 0) o PX.RS.emptyReg).1 := by
  set c := PX.RS.cfg par 0 with hc
  set b := c.b with hb
  set SI := seedIvs o.seeds with hSI
  -- the owners (CP2-R §2)
  set SO : Finset CD.Object := (SI.map (seedObj b)).toFinset with hSO
  let f : CD.Object → CD.Key := fun z =>
    if h : ∃ e, CD.KeyOK M 0 e ∧ occ e ∧ QPLadder.MeetsIv e (ivOfObj z) then
      Classical.choose h else (0, 0, 0)
  have hfz : ∀ z ∈ SO, CD.KeyOK M 0 (f z) ∧ occ (f z) ∧ QPLadder.MeetsIv (f z) (ivOfObj z) := by
    intro z hz
    have hex : ∃ e, CD.KeyOK M 0 e ∧ occ e ∧ QPLadder.MeetsIv e (ivOfObj z) := by
      rw [hSO, List.mem_toFinset, List.mem_map] at hz
      obtain ⟨I, hI, rfl⟩ := hz
      rw [ivOfObj_seedObj]
      obtain ⟨s, hs, hnz, rfl⟩ := (mem_seedIvs _ _).mp hI
      exact hseed s hs hnz
    have : f z = Classical.choose hex := dite_eq_left_of_eq_true (eq_true hex)
    rw [this]
    exact Classical.choose_spec hex
  obtain ⟨ret, own, hsub, hmin, hown, hcov⟩ := exists_owners SO f CD.Object.lo CD.Object.hi
    (fun z _ => z.ordered) (fun z hz => (hfz z hz).1.ordered)
    (fun z hz => (hfz z hz).2.2)
  -- the plan state after G1 (CP2-R §4)
  have hI0 := planInv_g1 M.toGeometry c PX.RS.emptyReg o.seeds own
    (fun P hP => by simp [PX.RS.emptyReg] at hP) (fun w hw => by simp [PX.RS.emptyReg] at hw)
  have hc0 : (PX.RS.emptyReg.g1 c o.seeds).cores = [] := rfl
  have hr0 : ∀ w ∈ (PX.RS.emptyReg.g1 c o.seeds).waiting, w.req = par.a 1 := by
    intro w hw
    rw [g1_waiting] at hw
    simp only [PX.RS.emptyReg, List.nil_append, List.mem_map] at hw
    obtain ⟨I, -, rfl⟩ := hw
    rfl
  -- G2 (CP2-R §§4, 5)
  obtain ⟨⟨R1, evs⟩, hco⟩ := Option.isSome_iff_exists.mp
    (A1Fuel.coalesce_fuel c (PX.RS.emptyReg.g1 c o.seeds)
      (PX.RS.emptyReg.g1 c o.seeds).opCount le_rfl)
  obtain ⟨⟨pl, hI⟩, hc1, hr1⟩ :=
    coalesce0 M par hp hAg hG _ _ R1 evs _ _ hI0 hc0 hr0 hco
  have hS1 : R1.Stable c := A6_coalesce_stable c _ _ R1 evs hco
  rw [log0_of par o R1 evs hco hr1]
  simp only
  -- the seeds of the stage
  set seeds := seedsOf own b SI [] with hseeds
  have hIu : PlanInv M.toGeometry R1 (CD.units (QPRun.compile PX.RS.emptyReg) seeds) pl := by
    have h' := hI
    rw [← usedOf_nil] at h'
    exact h'
  have hmemS : ∀ s, s ∈ seeds ↔ ∃ I ∈ SI, s = (own (seedObj b I), seedObj b I) := by
    intro s
    rw [hseeds, seedsOf, List.mem_toFinset, List.mem_map]
    have hr : rIvs ([] : List Event) = [] := rfl
    rw [hr, List.append_nil]
    constructor
    · rintro ⟨I, hI, rfl⟩; exact ⟨I, hI, rfl⟩
    · rintro ⟨I, hI, rfl⟩; exact ⟨I, hI, rfl⟩
  have hSOmem : ∀ I ∈ SI, seedObj b I ∈ SO := by
    intro I hI
    rw [hSO, List.mem_toFinset, List.mem_map]
    exact ⟨I, hI, rfl⟩
  have hkey : ∀ e ∈ ret, CD.KeyOK M 0 e ∧ occ e := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hsub he)
    exact ⟨(hfz z hz).1, (hfz z hz).2.1⟩
  have hsok : ∀ s ∈ seeds, CD.SeedOK M 0 ret s := by
    intro s hs
    obtain ⟨I, hI, rfl⟩ := (hmemS s).mp hs
    obtain ⟨h1, h2, h3⟩ := hown _ (hSOmem I hI)
    refine ⟨h1, rfl, ?_, ⟨h2, h3⟩, ?_⟩
    · show b = M.a (0 + 1)
      rw [hsched]
      rfl
    · change (I.len : ℝ) ≤ M.d * M.a 0
      obtain ⟨s', hs', hnz, rfl⟩ := (mem_seedIvs _ _).mp hI
      exact hsize s' hs' hnz
  have hsd : ∀ e ∈ ret, ∃ s ∈ seeds, s.1 = e := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := hcov e he
    rw [hSO, List.mem_toFinset, List.mem_map] at hz
    obtain ⟨I, hI, rfl⟩ := hz
    exact ⟨_, (hmemS _).mpr ⟨I, hI, rfl⟩, rfl⟩
  -- the machine stage (CP2-R §6, with no eligible plan)
  set plans : Finset UPlan := (objs R1).image pl with hplans
  set out : UPlan → CD.Object := fun P => P.eval CD.uobj with hout
  have hev := hIu.eval
  have hmemP : ∀ P, P ∈ plans ↔ ∃ z ∈ objs R1, pl z = P := fun P => Finset.mem_image
  have helig : CD.eligPlans M 0 plans = ∅ := by
    unfold CD.eligPlans
    rw [Finset.filter_eq_empty_iff]
    intro P _ h
    exact h.1 rfl
  have hne : ∀ P, P ∉ CD.eligPlans M 0 plans := by
    intro P hP
    rw [helig] at hP
    simp at hP
  have hborn : CD.bornCores M 0 plans out = ∅ := by
    unfold CD.bornCores
    rw [helig, Finset.image_empty]
  have hsurv : CD.survivors M 0 plans out = objs R1 := by
    unfold CD.survivors
    rw [hborn]
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨P, hP, rfl⟩, -⟩
      rw [Finset.mem_filter] at hP
      obtain ⟨z, hz, rfl⟩ := (hmemP _).mp hP.1
      rw [hev z hz]
      exact hz
    · intro hx
      refine ⟨⟨pl x, ?_, hev x hx⟩, fun c' hc' => by simp at hc'⟩
      rw [Finset.mem_filter]
      exact ⟨(hmemP _).mpr ⟨x, hx, rfl⟩, fun h => h.1 rfl⟩
  have hnext : CD.nextSt M 0 (QPRun.compile PX.RS.emptyReg) plans out = QPRun.compile R1 := by
    unfold CD.nextSt
    rw [hsurv, hborn, Finset.union_empty, Finset.union_empty]
    have hcs0 : (QPRun.compile PX.RS.emptyReg).cores = ∅ := rfl
    rw [hcs0, Finset.filter_empty]
    have hcs : (QPRun.compile R1).cores = ∅ := by
      show (R1.cores.map QPRun.coreObj).toFinset = ∅
      rw [hc1]
      rfl
    rw [← hcs]
    rfl
  refine ⟨⟨⟨ret, seeds, plans, out, hmin, hkey, hsok, hsd, ?_, ?_, ?_, ?_, ?_,
    fun P hP => absurd hP (hne P), fun P hP => absurd hP (hne P),
    fun P hP => absurd hP (hne P), fun P hP => absurd hP (hne P),
    fun P hP => absurd hP (hne P), fun P hP => absurd hP (hne P),
    fun P hP => absurd hP (hne P), fun P hP => absurd hP (hne P),
    fun P hP => absurd hP (hne P), fun P hP => absurd hP (hne P)⟩, hnext⟩, ?_, ?_⟩
  · -- inside
    intro P hP
    obtain ⟨z, hz, rfl⟩ := (hmemP P).mp hP
    exact hIu.atoms z hz
  · -- cover
    intro u hu
    obtain ⟨z, hz, hu'⟩ := hIu.cover u hu
    exact ⟨pl z, (hmemP _).mpr ⟨z, hz, rfl⟩, hu'⟩
  · -- unique
    intro P hP P' hP' u h1 h2
    obtain ⟨z, hz, rfl⟩ := (hmemP P).mp hP
    obtain ⟨z', hz', rfl⟩ := (hmemP P').mp hP'
    by_contra hne'
    have hzz : z ≠ z' := fun h => hne' (h ▸ rfl)
    exact Finset.disjoint_left.mp (hIu.disj z hz z' hz' hzz) h1 h2
  · -- legal
    intro P hP
    obtain ⟨z, hz, rfl⟩ := (hmemP P).mp hP
    exact hIu.legal z hz
  · -- stable
    intro P hP P' hP' hne' hw
    obtain ⟨z, hz, rfl⟩ := (hmemP P).mp hP
    obtain ⟨z', hz', rfl⟩ := (hmemP P').mp hP'
    rw [hev z hz, hev z' hz'] at hw ⊢
    exact stable0 M par hp hA R1 hS1 z z' hz hz' (fun h => hne' (h ▸ rfl)) hw.1 hw.2
  · -- HiddenTag
    intro w _ P hP
    rw [hc1] at hP
    simp at hP
  · -- ReqLe
    intro w hw
    exact (hr1 w hw).le

end QPCompRun
