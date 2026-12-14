import imbrie.PPDefs
import imbrie.PPA1Total
import imbrie.PPA5Legal
import imbrie.QPCompStageC
import imbrie.QPCompStageD

/-! # QPCompStageE · COMP1: the plan state along the run of one register step

Package COMP1 (`QP_workorder.md`), CP2-R §§4, 5: the plan state of `QPCompStageB` is carried
through the whole run of `strongReg` (the G2 mergers, the stops of the rounds and the raises), up
to the stable register `Rl` of the final (`done`) round.

* `loop_stopB`, `stopB_exposed`: the endpoint core of a stop (b) is exposed (CP2-R §4: a stop (b)
  merges an operational object), re-derived from the closure loop.
* `coTrace_plan`: the G2 mergers (closure by `findPair` minimality, `QPCompStageC`).
* `round_plan`: one `next` round (stop: closure by disjointness of the waiting objects; raise:
  the raise seed).
* `trace_plan`: the induction over `A1Total.Trace`. -/

set_option autoImplicit false

noncomputable section

namespace QPCompStage

open ImbrieModel PP

/-! ## The stop (b) core is exposed -/

theorem loop_stopB (c : StepCfg) (R : Reg) (others : List Iv) (B0 : Iv) :
    ∀ (f : ℕ) (B : Iv) (ll lr : Option Core), B0.Sub B →
      (∀ P, ll = some P → P ∈ R.cores ∧ P.iv.Sub B ∧ ¬ P.iv.Sub B0) →
      (∀ P, lr = some P → P ∈ R.cores ∧ P.iv.Sub B ∧ ¬ P.iv.Sub B0) →
      ∀ P, R.closureLoop c others B0 f B ll lr = .stopB P →
        P ∈ R.cores ∧ ¬ P.iv.Sub B0 ∧ ∃ B', P.iv.Sub B' ∧ ∀ u ∈ others, B'.gap u ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro B ll lr hB0 hl hr P h
    unfold Reg.closureLoop at h
    split at h
    · cases h
    · rename_i hnone
      have hall : ∀ u ∈ others, B.gap u ≠ 0 := by
        intro u hu h0
        exact List.find?_eq_none.mp hnone u hu (decide_eq_true h0)
      split at h
      · dsimp only at h
        split at h
        · rename_i Q hQ
          cases h
          by_cases hc : qcountZ R.cells (B0.hi + 1) B.hi ≤ qcountZ R.cells B.lo (B0.lo - 1)
          · simp only [hc, ↓reduceIte] at hQ
            obtain ⟨h1, h2, h3⟩ := hl _ hQ
            exact ⟨h1, h3, B, h2, hall⟩
          · simp only [hc, ↓reduceIte] at hQ
            obtain ⟨h1, h2, h3⟩ := hr _ hQ
            exact ⟨h1, h3, B, h2, hall⟩
        · cases h
      · split at h
        · cases h
        · split at h <;> cases h
  | succ f ih =>
    intro B ll lr hB0 hl hr P h
    unfold Reg.closureLoop at h
    split at h
    · cases h
    · rename_i hnone
      have hall : ∀ u ∈ others, B.gap u ≠ 0 := by
        intro u hu h0
        exact List.find?_eq_none.mp hnone u hu (decide_eq_true h0)
      split at h
      · dsimp only at h
        split at h
        · rename_i Q hQ
          cases h
          by_cases hc : qcountZ R.cells (B0.hi + 1) B.hi ≤ qcountZ R.cells B.lo (B0.lo - 1)
          · simp only [hc, ↓reduceIte] at hQ
            obtain ⟨h1, h2, h3⟩ := hl _ hQ
            exact ⟨h1, h3, B, h2, hall⟩
          · simp only [hc, ↓reduceIte] at hQ
            obtain ⟨h1, h2, h3⟩ := hr _ hQ
            exact ⟨h1, h3, B, h2, hall⟩
        · cases h
      · split at h
        · rename_i Q hQ
          have hQm := A2.firstCore_mem hQ
          rw [List.mem_filter] at hQm
          obtain ⟨hQc, hQf⟩ := hQm
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq] at hQf
          have hBB : B.Sub (B.hull Q.iv) := A1Fuel.Sub_hull_left _ _
          have hQB : Q.iv.Sub (B.hull Q.iv) := A1Fuel.Sub_hull_right _ _
          have hnew : ¬ Q.iv.Sub B0 := fun hs => hQf.1 (A2.sub_trans hs hB0)
          refine ih (B.hull Q.iv) _ _ (A2.sub_trans hB0 hBB) ?_ ?_ P h
          · intro P' hP'
            split at hP'
            · cases hP'; exact ⟨hQc, hQB, hnew⟩
            · obtain ⟨h1, h2, h3⟩ := hl _ hP'
              exact ⟨h1, A2.sub_trans h2 hBB, h3⟩
          · intro P' hP'
            split at hP'
            · cases hP'; exact ⟨hQc, hQB, hnew⟩
            · obtain ⟨h1, h2, h3⟩ := hr _ hP'
              exact ⟨h1, A2.sub_trans h2 hBB, h3⟩
        · split at h <;> cases h

/-- **The stop (b) core is exposed** (CP2-R §4). -/
theorem stopB_exposed (c : StepCfg) (R : Reg) (hd : R.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (U : Wait) (P : Core) (h : R.cand c U.iv = .stopB P) :
    P ∈ R.exposedCores := by
  unfold Reg.cand at h
  dsimp only at h
  obtain ⟨hP, hn, B', hPB, hall⟩ := loop_stopB c R _ _ _ _ none none ⟨le_rfl, le_rfl⟩
    (fun _ h => by cases h) (fun _ h => by cases h) P h
  rw [API.mem_exposedCores_iff]
  refine ⟨hP, fun w hw hPw => ?_⟩
  by_cases he : w.iv = U.iv
  · exact hn (A2.sub_trans hPw (he ▸ A5c.sub_collar R hd U.iv c.collar))
  · apply hall w.iv
    · rw [A6.mem_sortIvs]
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨w, ⟨hw, he⟩, rfl⟩
    · exact A2.gap_eq_zero_of_meets (A4d.meets_of_common hPB hPw)

/-- A stop of phase C, with the merged register and the event. -/
theorem scanC_stop_full (c : StepCfg) (R : Reg) (Us : List Wait) :
    ∀ (acc : List (Iv × Iv)) (R' : Reg) (ev : Event), Reg.scanC c R Us acc = .stop R' ev →
      ∃ U ∈ Us, ∃ X : Iv, R' = R.merge (U.iv.hull X) ∧
        ((R.cand c U.iv = .stopA X ∧ ev = .stopA (.wait U) (.wait (R.waitOf X))) ∨
         (∃ P, R.cand c U.iv = .stopB P ∧ X = P.iv ∧ ev = .stopB (.wait U) (.core P)) ∨
         (R.cand c U.iv = .stopC1 X ∧ ev = .stopC1 (.wait U) (.wait (R.waitOf X)))) := by
  induction Us with
  | nil => intro acc R' ev h; cases h
  | cons U Us ih =>
    intro acc R' ev h
    simp only [Reg.scanC] at h
    cases hc : R.cand c U.iv with
    | ok B =>
      rw [hc] at h
      obtain ⟨V, hV, hh⟩ := ih _ _ _ h
      exact ⟨V, List.mem_cons_of_mem _ hV, hh⟩
    | stopA U' =>
      rw [hc] at h
      simp only [Reg.ScanOut.stop.injEq] at h
      exact ⟨U, List.mem_cons_self, U', h.1.symm, Or.inl ⟨hc, h.2.symm⟩⟩
    | stopB P =>
      rw [hc] at h
      simp only [Reg.ScanOut.stop.injEq] at h
      exact ⟨U, List.mem_cons_self, P.iv, h.1.symm, Or.inr (Or.inl ⟨P, hc, rfl, h.2.symm⟩)⟩
    | stopC1 U' =>
      rw [hc] at h
      simp only [Reg.ScanOut.stop.injEq] at h
      exact ⟨U, List.mem_cons_self, U', h.1.symm, Or.inr (Or.inr ⟨hc, h.2.symm⟩)⟩
    | stuck => rw [hc] at h; cases h

/-! ## The units used along the run -/

/-- The intervals raised in a log. -/
def rIvs (l : List Event) : List Iv :=
  l.filterMap (fun e => match e with | .raise C => some C | _ => none)

theorem rIvs_append (l1 l2 : List Event) : rIvs (l1 ++ l2) = rIvs l1 ++ rIvs l2 :=
  List.filterMap_append

theorem rIvs_stable {l : List Event} (h : ∀ e ∈ l, ∃ x y, e = Event.stable x y) : rIvs l = [] := by
  unfold rIvs
  rw [List.filterMap_eq_nil_iff]
  intro e he
  obtain ⟨x, y, rfl⟩ := h e he
  rfl

theorem rIvs_single (ev : Event) (h : ∀ C, ev ≠ Event.raise C) : rIvs [ev] = [] := by
  cases ev <;> first | rfl | exact absurd rfl (h _)

theorem rIvs_raise (C : Iv) : rIvs [Event.raise C] = [C] := rfl

/-- The machine seeds after the log `pre`: one per fresh seed interval, one per raise. -/
def seedsOf (own : CD.Object → CD.Key) (b : ℕ) (SI : List Iv) (pre : List Event) :
    Finset (CD.Key × CD.Object) :=
  ((SI ++ rIvs pre).map (fun I => (own (seedObj b I), seedObj b I))).toFinset

/-- The inputs used after the log `pre`. -/
def usedOf (R : Reg) (own : CD.Object → CD.Key) (b : ℕ) (SI : List Iv) (pre : List Event) :
    Finset CD.Unit' :=
  (objs R).image Sum.inl ∪ (seedsOf own b SI pre).image Sum.inr

theorem usedOf_nil (R : Reg) (own : CD.Object → CD.Key) (b : ℕ) (SI : List Iv) :
    usedOf R own b SI [] = used0 R b own SI := by
  unfold usedOf seedsOf used0
  ext u
  simp only [rIvs, List.filterMap_nil, List.append_nil, Finset.mem_union, Finset.mem_image,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro (h | ⟨_, ⟨I, hI, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨I, hI, rfl⟩
  · rintro (h | ⟨I, hI, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨I, hI, rfl⟩, rfl⟩

theorem usedOf_append_nil (R : Reg) (own : CD.Object → CD.Key) (b : ℕ) (SI : List Iv)
    (pre l : List Event) (h : rIvs l = []) :
    usedOf R own b SI (pre ++ l) = usedOf R own b SI pre := by
  unfold usedOf seedsOf
  rw [rIvs_append, h, List.append_nil]

theorem usedOf_append_raise (R : Reg) (own : CD.Object → CD.Key) (b : ℕ) (SI : List Iv)
    (pre : List Event) (C : Iv) :
    usedOf R own b SI (pre ++ [Event.raise C]) =
      insert (Sum.inr (own (seedObj b C), seedObj b C)) (usedOf R own b SI pre) := by
  unfold usedOf seedsOf
  rw [rIvs_append, rIvs_raise, ← List.append_assoc, List.map_append, List.toFinset_append,
    Finset.image_union]
  ext u
  simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.map_nil,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.image_singleton,
    Finset.mem_singleton]
  tauto

/-! ## The two moves with the invariants -/

/-- A merger of two operational objects carries the plan state, `HiddenTag` and the requirement
bound `b`. -/
theorem merge_step (M : CD.Params) (par : RegParams) (hp : M.p = par.p)
    (hAg : par.Ageom ≤ M.Ag) (hG : par.G ≤ M.G) (k : ℕ) (X : Reg) (Uu : Finset CD.Unit')
    (pl : CD.Object → UPlan) (hI : PlanInv M.toGeometry X Uu pl) (hWP : A4a.WFPre par k X)
    (hRQ : ReqLe (par.cfg k).b X) (hHT : HiddenTag X) (x y : Obj) (hx : x ∈ X.ops)
    (hy : y ∈ X.ops) (hL : MergeLegal par x y) (hcl : MergeClosed X (x.iv.hull y.iv)) :
    (∃ pl', PlanInv M.toGeometry (X.merge (x.iv.hull y.iv)) Uu pl') ∧
      HiddenTag (X.merge (x.iv.hull y.iv)) ∧ ReqLe (par.cfg k).b (X.merge (x.iv.hull y.iv)) := by
  have hfloor : ∀ P ∈ X.cores, ∀ w ∈ X.waiting, P.tag < w.mass :=
    fun P hP w hw => lt_of_le_of_lt (hWP.k5 P hP) (hWP.w w hw)
  refine ⟨planInv_merge _ X Uu pl hI x y hx hy hL.1 (legal_of_mergeLegal M par hp hAg hG hL)
    hfloor hcl, hiddenTag_merge X _ hHT, ?_⟩
  intro w hw
  rcases (API.mem_merge_waiting X _ w).mp hw with ⟨hw', _⟩ | rfl
  · exact hRQ w hw'
  · exact API.mergeReq_le (fun w hw _ => hRQ w hw)
      (fun P hP _ => (hWP.k5 P hP).trans (A4a.a_lt_cfg_b par k).le)

/-- A raise of an eligible waiting object carries the plan state (with the raise seed),
`HiddenTag` and the requirement bound `b`. -/
theorem raise_step (g : CD.Geometry) (par : RegParams) (k : ℕ) (X : Reg) (Uu : Finset CD.Unit')
    (pl : CD.Object → UPlan) (hI : PlanInv g X Uu pl) (hWF : WFReg par k X)
    (hRQ : ReqLe (par.cfg k).b X) (hHT : HiddenTag X) (U : Wait) (hU : U ∈ X.waiting)
    (hm : U.mass ≤ par.a (k + 1)) (s : CD.Key) :
    (∃ pl', PlanInv g (X.raise U.iv (par.cfg k).b)
        (insert (Sum.inr (s, seedObj (par.cfg k).b U.iv)) Uu) pl') ∧
      HiddenTag (X.raise U.iv (par.cfg k).b) ∧ ReqLe (par.cfg k).b (X.raise U.iv (par.cfg k).b) := by
  have hb : U.mass < (par.cfg k).b := by
    show U.mass < par.a (k + 2)
    exact lt_of_le_of_lt hm (A4a.a_lt_succ par (k + 1))
  refine ⟨planInv_raise g X Uu pl hI U hU _ hb hWF.wait_disjoint s,
    hiddenTag_raise X _ _ hHT (fun P hP => (hWF.k5 P hP).trans (A4a.a_lt_cfg_b par k).le), ?_⟩
  intro w hw
  rcases (API.mem_raise_waiting X _ _ w).mp hw with ⟨v, hv, _, e⟩ | ⟨v, hv, _, e⟩
  · rw [e]; exact hRQ v hv
  · rw [e]

/-! ## G2 -/

/-- **The G2 mergers** (CP2-R §4, closure by `findPair` minimality). -/
theorem coTrace_plan (M : CD.Params) (par : RegParams) (hp : M.p = par.p)
    (hAg : par.Ageom ≤ M.Ag) (hG : par.G ≤ M.G) (k : ℕ) {X X1 : Reg} {evs : List Event}
    (t : A1Total.CoTrace par k X evs X1) :
    ∀ (Uu : Finset CD.Unit') (pl : CD.Object → UPlan), PlanInv M.toGeometry X Uu pl →
      HiddenTag X → ReqLe (par.cfg k).b X →
      (∃ pl', PlanInv M.toGeometry X1 Uu pl') ∧ HiddenTag X1 ∧ ReqLe (par.cfg k).b X1 ∧
        X1.cores = X.cores ∧ X1.cells = X.cells := by
  induction t with
  | nil R _ => intro Uu pl hI hHT hRQ; exact ⟨⟨pl, hI⟩, hHT, hRQ, rfl, rfl⟩
  | cons R x y evs R1 hP h _ ih =>
    intro Uu pl hI hHT hRQ
    obtain ⟨hx, hy⟩ := A1Fuel.findPair_mem _ R x y h
    obtain ⟨⟨pl', hI'⟩, hHT', hRQ'⟩ := merge_step M par hp hAg hG k R Uu pl hI hP hRQ hHT x y
      hx hy (A5Legal.legal_stable par k R x y hP h) (mergeClosed_findPair par k R hP hHT x y h)
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih Uu pl' hI' hHT' hRQ'
    exact ⟨h1, h2, h3, h4, h5⟩

/-! ## One `next` round -/

theorem wait_mem_ops {X : Reg} {w : Wait} (hw : w ∈ X.waiting) : Obj.wait w ∈ X.ops :=
  List.mem_append_left _ (List.mem_map_of_mem hw)

theorem core_mem_ops {X : Reg} {P : Core} (hP : P ∈ X.exposedCores) : Obj.core P ∈ X.ops :=
  List.mem_append_right _ (List.mem_map_of_mem hP)

/-- **One `next` round** (CP2-R §4): a stop is a merger of two operational objects (closure by
disjointness of the waiting objects of the stable `WFReg` register); a raise is the raise seed of an
eligible object. -/
theorem round_plan (M : CD.Params) (par : RegParams) (hp : M.p = par.p)
    (hAg : par.Ageom ≤ M.Ag) (hG : par.G ≤ M.G) (k : ℕ) (o : Oracle) (X R3 : Reg) (ev : Event)
    (Uu : Finset CD.Unit') (pl : CD.Object → UPlan) (hI : PlanInv M.toGeometry X Uu pl)
    (hWF : WFReg par k X) (hS : X.Stable (par.cfg k)) (hRQ : ReqLe (par.cfg k).b X)
    (hHT : HiddenTag X) (hr : X.round (par.cfg k) o = .next R3 ev) (own : CD.Object → CD.Key) :
    R3.cores = X.cores ∧ R3.cells = X.cells ∧ HiddenTag R3 ∧ ReqLe (par.cfg k).b R3 ∧
      (((∀ C, ev ≠ Event.raise C) ∧ ∃ pl', PlanInv M.toGeometry R3 Uu pl') ∨
       ∃ C, ev = Event.raise C ∧ C.len ≤ par.a (k + 1) ∧
         ∃ pl', PlanInv M.toGeometry R3
           (insert (Sum.inr (own (seedObj (par.cfg k).b C), seedObj (par.cfg k).b C)) Uu) pl') := by
  have hWP := A4a.WFReg.toPre hWF
  have hcl : ∀ x y, x ∈ X.ops → y ∈ X.ops → MergeClosed X (x.iv.hull y.iv) :=
    fun x y hx hy => mergeClosed_of_disjoint X hHT hWF.k4 hWF.wait_disjoint x y hx hy
  have hLeg := A5Legal.legal_next par k o X R3 ev hWF hS hr
  -- the generic merger conclusion
  have hmerge : ∀ x y, x ∈ X.ops → y ∈ X.ops → ev.mergedPair = some (x, y) →
      (∀ C, ev ≠ Event.raise C) → R3 = X.merge (x.iv.hull y.iv) →
      R3.cores = X.cores ∧ R3.cells = X.cells ∧ HiddenTag R3 ∧ ReqLe (par.cfg k).b R3 ∧
      (((∀ C, ev ≠ Event.raise C) ∧ ∃ pl', PlanInv M.toGeometry R3 Uu pl') ∨
       ∃ C, ev = Event.raise C ∧ C.len ≤ par.a (k + 1) ∧
         ∃ pl', PlanInv M.toGeometry R3
           (insert (Sum.inr (own (seedObj (par.cfg k).b C), seedObj (par.cfg k).b C)) Uu) pl') := by
    intro x y hx hy hev hnr hR3
    subst hR3
    obtain ⟨h1, h2, h3⟩ := merge_step M par hp hAg hG k X Uu pl hI hWP hRQ hHT x y hx hy
      (hLeg x y hev) (hcl x y hx hy)
    exact ⟨rfl, rfl, h2, h3, Or.inl ⟨hnr, h1⟩⟩
  -- the waiting object of an interval of another waiting object
  have hwo : ∀ w ∈ X.waiting, X.waitOf w.iv = w := fun w hw =>
    A5Legal.waitOf_self hWF.wait_disjoint hw
  rcases A6.round_next_cases _ o X R3 ev hr with hs | ⟨cs, C, C', hs, hpS, hR3, hev⟩ |
      ⟨cs, q, hs, hpS, hf, hR3, hev⟩
  · obtain ⟨U, hU, Y, hR3, hcase⟩ := scanC_stop_full _ X _ [] R3 ev hs
    obtain ⟨hUw, _⟩ := A5Legal.elig_wait par k X hWF U hU
    rcases hcase with ⟨hc, hev⟩ | ⟨P, hc, hY, hev⟩ | ⟨hc, hev⟩
    · have hout := A5b.cand_out par k X hWF U.iv
      rw [hc] at hout
      obtain ⟨hmem, -⟩ := hout
      rw [A6.mem_sortIvs] at hmem
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hmem
      rw [hwo w hw] at hev
      subst hev
      exact hmerge (.wait U) (.wait w) (wait_mem_ops hUw) (wait_mem_ops hw) rfl
        (fun C h => by cases h) hR3
    · subst hev hY
      exact hmerge (.wait U) (.core P) (wait_mem_ops hUw)
        (core_mem_ops (stopB_exposed _ X hWF.cells_disjoint U P hc)) rfl
        (fun C h => by cases h) hR3
    · obtain ⟨hmem, -⟩ := (A5c.cand_loop _ X hWF.cells_disjoint U.iv).2 Y hc
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hmem
      rw [hwo w hw] at hev
      subst hev
      exact hmerge (.wait U) (.wait w) (wait_mem_ops hUw) (wait_mem_ops hw) rfl
        (fun C h => by cases h) hR3
  · obtain ⟨h1, _⟩ := A6.scanC_allOk _ X _ [] cs hs
    simp only [List.reverse_nil, List.nil_append] at h1
    obtain ⟨⟨q1, hq1, hq1e⟩, ⟨q2, hq2, hq2e⟩⟩ := A2.pairStop_mem _ C C' cs hpS
    rw [h1] at hq1 hq2
    obtain ⟨U1, hU1, rfl⟩ := List.mem_map.mp hq1
    obtain ⟨U2, hU2, rfl⟩ := List.mem_map.mp hq2
    obtain ⟨hU1w, _⟩ := A5Legal.elig_wait par k X hWF U1 hU1
    obtain ⟨hU2w, _⟩ := A5Legal.elig_wait par k X hWF U2 hU2
    simp only at hq1e hq2e
    subst hq1e hq2e
    rw [hwo U1 hU1w, hwo U2 hU2w] at hev
    subst hev
    exact hmerge (.wait U1) (.wait U2) (wait_mem_ops hU1w) (wait_mem_ops hU2w) rfl
      (fun C h => by cases h) hR3
  · obtain ⟨h1, -⟩ := A6.allOk_facts _ X cs hs hpS
    have hq := List.mem_of_find?_eq_some hf
    rw [h1] at hq
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hUw, hUm⟩ := A5Legal.elig_wait par k X hWF U hU
    subst hR3 hev
    obtain ⟨h1, h2, h3⟩ := raise_step M.toGeometry par k X Uu pl hI hWF hRQ hHT U hUw hUm
      (own (seedObj (par.cfg k).b U.iv))
    exact ⟨rfl, rfl, h2, h3, Or.inr ⟨U.iv, rfl, (le_max_left _ _).trans hUm, h1⟩⟩

/-! ## The run -/

/-- **The plan state along the run** (CP2-R §§4, 5): from the register after G1 with a plan state
on the inputs `usedOf … pre`, the final round is a `done` round on a stable `WFReg` register `Rl`
carrying a plan state on the inputs `usedOf … pre'`, `log = pre' ++ evs2`. -/
theorem trace_plan (M : CD.Params) (par : RegParams) (hp : M.p = par.p)
    (hAg : par.Ageom ≤ M.Ag) (hG : par.G ≤ M.G) (k : ℕ) (o : Oracle) (R : Reg)
    (own : CD.Object → CD.Key) (SI : List Iv) {X : Reg} {pre : List Event} {R' : Reg}
    {log : List Event} (T : A1Total.Trace par k o X pre R' log) :
    ∀ pl, PlanInv M.toGeometry X (usedOf R own (par.cfg k).b SI pre) pl → HiddenTag X →
      ReqLe (par.cfg k).b X → X.cores = R.cores → X.cells = R.cells →
      ∃ (Rl : Reg) (pre' evs2 : List Event) (pl' : CD.Object → UPlan),
        WFReg par k Rl ∧ Rl.Stable (par.cfg k) ∧ Rl.round (par.cfg k) o = .done R' evs2 ∧
        log = pre' ++ evs2 ∧ PlanInv M.toGeometry Rl (usedOf R own (par.cfg k).b SI pre') pl' ∧
        HiddenTag Rl ∧ ReqLe (par.cfg k).b Rl ∧ Rl.cores = R.cores ∧ Rl.cells = R.cells ∧
        ∀ C ∈ rIvs pre', C ∈ rIvs pre ∨ C.len ≤ par.a (k + 1) := by
  induction T with
  | done X pre evsc R1 R2 evs2 t hW hS hr =>
    intro pl hI hHT hRQ hc hce
    obtain ⟨⟨pl1, hI1⟩, hHT1, hRQ1, hc1, hce1⟩ := coTrace_plan M par hp hAg hG k t _ pl hI hHT hRQ
    have hst := rIvs_stable (A1Total.CoTrace.stable_events t)
    refine ⟨R1, pre ++ evsc, evs2, pl1, hW, hS, hr, rfl, ?_, hHT1, hRQ1, hc1.trans hc,
      hce1.trans hce, ?_⟩
    · rwa [usedOf_append_nil _ _ _ _ _ _ hst]
    · intro C hC
      rw [rIvs_append, hst, List.append_nil] at hC
      exact Or.inl hC
  | next X pre evsc R1 R3 ev R' log t hW hS hr rest ih =>
    intro pl hI hHT hRQ hc hce
    obtain ⟨⟨pl1, hI1⟩, hHT1, hRQ1, hc1, hce1⟩ := coTrace_plan M par hp hAg hG k t _ pl hI hHT hRQ
    have hst := rIvs_stable (A1Total.CoTrace.stable_events t)
    rw [← usedOf_append_nil _ _ _ _ _ _ hst] at hI1
    obtain ⟨hc3, hce3, hHT3, hRQ3, hcase⟩ :=
      round_plan M par hp hAg hG k o R1 R3 ev _ pl1 hI1 hW hS hRQ1 hHT1 hr own
    have hcores : R3.cores = R.cores := hc3.trans (hc1.trans hc)
    have hcells : R3.cells = R.cells := hce3.trans (hce1.trans hce)
    rcases hcase with ⟨hnr, pl3, hI3⟩ | ⟨C, rfl, hClen, pl3, hI3⟩
    · rw [← usedOf_append_nil _ _ _ _ (pre ++ evsc) [ev] (rIvs_single ev hnr)] at hI3
      obtain ⟨Rl, pre', evs2, pl', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        ih pl3 hI3 hHT3 hRQ3 hcores hcells
      refine ⟨Rl, pre', evs2, pl', h1, h2, h3, h4, h5, h6, h7, h8, h9, fun C hC => ?_⟩
      rcases h10 C hC with hC | hC
      · rw [rIvs_append, rIvs_append, hst, rIvs_single ev hnr] at hC
        simp only [List.append_nil] at hC
        exact Or.inl hC
      · exact Or.inr hC
    · rw [← usedOf_append_raise] at hI3
      obtain ⟨Rl, pre', evs2, pl', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        ih pl3 hI3 hHT3 hRQ3 hcores hcells
      refine ⟨Rl, pre', evs2, pl', h1, h2, h3, h4, h5, h6, h7, h8, h9, fun D hD => ?_⟩
      rcases h10 D hD with hD | hD
      · rw [rIvs_append, rIvs_append, hst, rIvs_raise] at hD
        simp only [List.append_nil, List.mem_append, List.mem_singleton] at hD
        rcases hD with hD | rfl
        · exact Or.inl hD
        · exact Or.inr hClen
      · exact Or.inr hD

end QPCompStage
