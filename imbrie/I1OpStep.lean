import imbrie.RPStep
import imbrie.FHTier1

/-!
# I1OpStep: the strong step of the rule as a function of the births (tier 2, the step)

Source: `imbrie/formal_run.md` §3.2 ((f2), Lemma R), §11 tier L2 ("`opStep (X) (commits) : X′`
… and the statement that the rule's step factors: `Strong_k X R = (opStep X (births log), R′)`
with `(R′, log) = strongRegLog c (oracleOf X) R`"); brief FR12 (`imbrie/fables_opinion.md`
§293.3 item 3). The objects are the rule's own: `PX.RP.ruleDataG`, `PX.RP.regG`, `PX.RP.bsG`,
`PX.RP.oracleG`, `PP.strongRegLog`. Log: `I1Op_log.md`.

* `cc R`: the formal part of a register (stored cells and cores; no waiting object, no origin),
  the shape of `I1Geom.fReg`. `strip Y`: a `GState` whose register view has no waiting object
  (`(strip Y).st = Y.st`; origins, their liveness and the view of the cores are kept). These two
  delete exactly what is not a function of the births (`formal_run.md` 2.2: the log is not an
  index).
* `stepData P D Z R' bs : GData Z`: `PX.RP.ruleDataG` with the three things it reads as
  arguments: the intermediate state `Z`, the register after the step `R'`, the births `bs`
  (`ruleDataG_eq_stepData`, by `rfl`).
* `commitBs c F bs`: the commits (`PP.Reg.commitOne`) of the births `bs` on a register.
* **`opStep P D c Z F bs`**: the action of the commits `bs` on the operator state `Z` with the
  formal register `F`: the output of `stepData` at the formal register `cc (commitBs c F bs)`,
  with that register. No gate, no oracle, no seed, no waiting object, no sample.
* `reg_factor`: on cells and cores the register step is the commit of the births of its log (every
  configuration, oracle and register).
* **`step_factor`** (the factorisation): for a pass that commutes with `strip` (`gpassZ P`:
  `strip_gpassZ`), the stripped step of the rule is `opStep` at the births of the log of
  `PP.strongRegLog` at the oracle computed from the state.

**Against the maintainer's formal run `FH*`** (rebase R1, `I1FH_rebase_log.md`). `reg_factor` is now a
**corollary of upstream's T1-1** `PX.FH.strongRegLog_cc` (`cc R` is upstream's `(Reg.cc R).toReg`,
`cc_eq_FH`; `commitBs` on cells and cores is upstream's `stepCC`, `commitBs_FH`); `births_append` is
upstream's `PX.FH.birthsOf_append` (`PX.RS.births` is `PX.FH.birthsOf` by definition). The
objects stay the round's: `strip` keeps the clipped view of the cores (upstream's `stripW` drops it),
`opStep` returns the register with the state, `stepData` is upstream's `opData` (`I1FHBridge`), so
`step_factor` is a variant of `PX.FH.factor`, not a duplicate: it holds for every pass that commutes
with `strip` and determines the core view and the register, which `factor` forgets.

What the paper supplies as hypotheses: nothing; these are identities.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1OpStep

open MBL Matrix ImbrieModel PX.PW PX.RS PX.RP

/-! ## The formal part of a register -/

/-- The formal part of a register: the stored cells and the cores (`I1Geom.fReg` has this
form). -/
def cc (R : PP.Reg) : PP.Reg := ⟨[], R.cores, R.cells, []⟩

theorem cc_cells (R : PP.Reg) : (cc R).cells = R.cells := rfl

theorem cc_cores (R : PP.Reg) : (cc R).cores = R.cores := rfl

theorem cc_cc (R : PP.Reg) : cc (cc R) = cc R := rfl

/-- A register without waiting object and without origin is its own formal part. -/
theorem cc_of {R : PP.Reg} (hw : R.waiting = []) (ho : R.origins = []) : cc R = R := by
  cases R with
  | mk w co ce og =>
    simp only at hw ho
    subst hw ho
    rfl

/-- The commits of a list of births `(C, B, S)` on a register, in list order. -/
def commitBs (c : PP.StepCfg) (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) : PP.Reg :=
  bs.foldl (fun R q => R.commitOne c q.1 q.2.1 q.2.2) F

theorem commitBs_nil (c : PP.StepCfg) (F : PP.Reg) : commitBs c F [] = F := rfl

theorem cc_commitOne (c : PP.StepCfg) (R : PP.Reg) (C B S : PP.Iv) :
    cc (R.commitOne c C B S) = (cc R).commitOne c C B S := rfl

theorem cc_commitBs (c : PP.StepCfg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    ∀ F : PP.Reg, cc (commitBs c F bs) = commitBs c (cc F) bs := by
  induction bs with
  | nil => intro F; rfl
  | cons q bs ih =>
    intro F
    show cc (commitBs c (F.commitOne c q.1 q.2.1 q.2.2) bs) =
      commitBs c ((cc F).commitOne c q.1 q.2.1 q.2.2) bs
    rw [ih, cc_commitOne]

/-- A commit of births on a formal register is a formal register. -/
theorem cc_commitBs_cc (c : PP.StepCfg) (F : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    cc (commitBs c (cc F) bs) = commitBs c (cc F) bs := by
  rw [cc_commitBs, cc_cc]

/-- `PX.RS.births` is upstream's `PX.FH.birthsOf` (the same body): its append law is upstream's. -/
theorem births_append (l1 l2 : List PP.Event) : births (l1 ++ l2) = births l1 ++ births l2 :=
  PX.FH.birthsOf_append l1 l2

theorem births_nobirth (l : List PP.Event) (h : ∀ e ∈ l, e.isBirth = false) : births l = [] := by
  unfold births
  rw [List.filterMap_eq_nil_iff]
  intro e he
  have := h e he
  cases e <;> first | rfl | cases this

theorem births_commit (g : PP.Iv → PP.Iv) (cs : List (PP.Iv × PP.Iv)) :
    births (cs.map (fun q => PP.Event.birth q.1 q.2 (g q.2))) =
      cs.map (fun q => (q.1, q.2, g q.2)) := by
  induction cs with
  | nil => rfl
  | cons q rest ih =>
    unfold births at ih ⊢
    simp only [List.map_cons, List.filterMap_cons, ih]

/-- `cc R` is upstream's `(cells, cores)` part of `R` as a register (`PX.FH.CC.toReg`). -/
theorem cc_eq_FH (R : PP.Reg) : cc R = (PX.FH.Reg.cc R).toReg := rfl

/-- On cells and cores the commits of births are upstream's `PX.FH.stepCC`. -/
theorem commitBs_FH (c : PP.StepCfg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    ∀ F : PP.Reg, PX.FH.Reg.cc (commitBs c F bs) = PX.FH.stepCC c.a (PX.FH.Reg.cc F) bs := by
  induction bs with
  | nil => intro F; rfl
  | cons q bs ih =>
    intro F
    show PX.FH.Reg.cc (commitBs c (F.commitOne c q.1 q.2.1 q.2.2) bs) = _
    rw [ih]
    rfl

/-- **The register step on cells and cores is the commit of the births of its log.** Every
configuration, oracle and register; no well-formedness, no admissibility. **A corollary of upstream's
T1-1** `PX.FH.strongRegLog_cc` (with `commitBs_FH`, `cc_eq_FH`). -/
theorem reg_factor (c : PP.StepCfg) (o : PP.Oracle) (R : PP.Reg) :
    cc (PP.strongRegLog c o R).1 = commitBs c (cc R) (births (PP.strongRegLog c o R).2) := by
  have h1 : PX.FH.Reg.cc (PP.strongRegLog c o R).1 =
      PX.FH.stepCC c.a (PX.FH.Reg.cc R) (births (PP.strongRegLog c o R).2) :=
    PX.FH.strongRegLog_cc c o R
  have h2 : PX.FH.Reg.cc (commitBs c (cc R) (births (PP.strongRegLog c o R).2)) =
      PX.FH.stepCC c.a (PX.FH.Reg.cc R) (births (PP.strongRegLog c o R).2) :=
    commitBs_FH c _ (cc R)
  rw [← cc_commitBs_cc, cc_eq_FH, cc_eq_FH (commitBs _ _ _), h1, h2]

/-! ## The operator part of a state -/

section Strip
variable {L : ℕ}

/-- A register view without waiting objects, written with the empty list of waiting objects in
the form `geoView` produces (so that `stripGeo_geoView` is `rfl`). -/
def stripGeo (G : Geo L) : Geo L :=
  { G with
    wIdx := Fin ([] : List PP.Wait).length
    wInt := fun w => clip L (([] : List PP.Wait).get w).iv
    wReq := fun w => (([] : List PP.Wait).get w).mass }

/-- **The operator part of a state with its register view**: the state, the origins with their
liveness, the origin of every pending record, the view of the cores; no waiting object. -/
def strip (Y : GState L) : GState L := ⟨Y.st, stripGeo Y.geo, Y.orig⟩

/-- The operator part of a pair (state, register). -/
def stripPair (x : GState L × PP.Reg) : GState L × PP.Reg := (strip x.1, cc x.2)

theorem stripGeo_geoView (G : Geo L) (ret : G.oIdx → Bool) (R' : PP.Reg) :
    stripGeo (geoView G ret R') = geoView G ret (cc R') := rfl

/-! Equalities of the structures with type-valued fields. The definitions of the pass and of the
step use `match` on index types that mention the whole state (`passGeo`, `passOrig`,
`GData.outSt`), so `Y` and `strip Y` give terms that are equal but not definitionally equal;
these lemmas reduce such equalities to the fields. -/

theorem geo_ext {G G' : Geo L} (h0 : G.oIdx = G'.oIdx) (h1 : HEq G.origin G'.origin)
    (h2 : HEq G.live G'.live) (h3 : G.wIdx = G'.wIdx) (h4 : HEq G.wInt G'.wInt)
    (h5 : HEq G.wReq G'.wReq) (h6 : G.cIdx = G'.cIdx) (h7 : HEq G.core G'.core)
    (h8 : HEq G.tag G'.tag) (h9 : HEq G.guard G'.guard) : G = G' := by
  cases G
  cases G'
  cases h0; cases h3; cases h6
  cases h1; cases h2; cases h4; cases h5; cases h7; cases h8; cases h9
  rfl

theorem gstate_ext {Y Y' : GState L} (h1 : Y.st = Y'.st) (h2 : Y.geo = Y'.geo)
    (h3 : HEq Y.orig Y'.orig) : Y = Y' := by
  cases Y
  cases Y'
  cases h1; cases h2; cases h3
  rfl

theorem ledger_ext {n : ℕ} {A A' : PX.Ledger L n} (h1 : A.idx = A'.idx)
    (h2 : HEq A.entry A'.entry) : A = A' := by
  cases A
  cases A'
  cases h1; cases h2
  rfl

theorem state_ext {X X' : PX.State L} (hk : X.k = X'.k) (hpart : X.part = X'.part)
    (hisPart : HEq X.isPart X'.isPart) (hgate : HEq X.gate X'.gate) (hU : X.U = X'.U)
    (hplus : X.plus = X'.plus) (haIdx : X.aIdx = X'.aIdx) (haFin : HEq X.aFin X'.aFin)
    (hatom : HEq X.atom X'.atom) (hord : HEq X.ord X'.ord) (hpend : HEq X.pend X'.pend)
    (hNpos : X.Npos = X'.Npos) (hNres : X.Nres = X'.Nres) : X = X' := by
  cases X
  cases X'
  cases hk; cases hpart; cases hisPart; cases hgate; cases hU; cases hplus; cases haIdx
  cases haFin; cases hatom; cases hord; cases hpend; cases hNpos; cases hNres
  rfl

/-- The register view of the pass on the operator part. -/
theorem passGeo_strip (P : PX.Params) (Y : GState L) :
    passGeo P (strip Y) = stripGeo (passGeo P Y) := by
  have ho : (passGeo P (strip Y)).origin = (passGeo P Y).origin := by
    funext x
    cases x <;> rfl
  have hl : (passGeo P (strip Y)).live = (passGeo P Y).live := by
    funext x
    cases x <;> rfl
  exact geo_ext rfl (heq_of_eq ho) (heq_of_eq hl) rfl HEq.rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl

/-- **(ZN) pass.** `gpassZ` does not read the waiting objects: it commutes with `strip`. -/
theorem strip_gpassZ (P : PX.Params) (Y : GState L) : gpassZ P (strip Y) = strip (gpassZ P Y) := by
  have ho : passOrigZ P (strip Y) = passOrigZ P Y := by
    funext x
    rcases x with (q | i | w | w) | z <;> rfl
  exact gstate_ext rfl (passGeo_strip P Y) (heq_of_eq ho)

end Strip

/-! ## The step as a function of the intermediate state, the register after it and the births -/

/-- The partition after the step: the one of the stored cells of the register after it. -/
def sPart (L : ℕ) (R' : PP.Reg) : PX.Partition L := partOf L R'.cells

/-- The new tables of a list of births: those whose quantum interval meets `Λ`. -/
abbrev TIx (L : ℕ) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :=
  {τ : Fin bs.length // (clip L (bs.get τ).2.1).Nonempty}

section Data
variable {L : ℕ}

/-- `C_τ`. -/
def tC {bs : List (PP.Iv × PP.Iv × PP.Iv)} (τ : TIx L bs) : PP.Iv := (bs.get τ.1).1

/-- `B_τ`. -/
def tB {bs : List (PP.Iv × PP.Iv × PP.Iv)} (τ : TIx L bs) : PP.Iv := (bs.get τ.1).2.1

variable (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
  (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- The cell of a new table: the cell of the leftmost site of `B ∩ Λ`. -/
def sCell (τ : TIx L bs) : Fin (sPart L R').n :=
  (sPart L R').cellOf ((clip L (tB τ)).min' τ.2)

/-- The rotation `T_B` of a birth, read from the intermediate state `Z` (the rule `D` applied to
the slices of the birth matrix). -/
def sRot (C B : PP.Iv) : unitaryGroup (Config L) ℂ :=
  BHFibers.controlled (clip L B) fun e =>
    D.U (clip L B) (BHFibers.slice (clip L B) (birthOp P Z C B) e)

/-- The operator side of the step (`PX.RP.ruleStrongG` with `Z`, `R'`, `bs` as arguments). -/
def stepStrong : PX.StrongData Z.inter where
  part := sPart L R'
  isPart := flagOf L R'.cells (sPart L R')
  T := fun c' =>
    if h : ∃ τ : TIx L bs, sCell R' bs τ = c' then
      sRot P D Z (tC (Classical.choose h)) (tB (Classical.choose h))
    else 1
  plus := Z.st.plus
  tIdx := TIx L bs
  tFin := inferInstance
  tCell := sCell R' bs
  tCore := fun τ => clip L (tB τ)
  asgA := fun j =>
    if h : ∃ τ : TIx L bs, AsgAtom Z (tB τ) j then
      some (Classical.choose h)
    else none
  asgQ := fun q =>
    if h : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q then
      some (Classical.choose h)
    else none

/-- Retirement: a live origin with `I_o ⊆ C` for a committed `C`. -/
def sRet (o : Z.geo.oIdx) : Bool :=
  decide (Z.geo.live o = true ∧ ∃ τ : TIx L bs, (Z.geo.origin o).I ⊆ clip L (tC τ))

/-- **The step datum of a list of births** on the intermediate state `Z`, with the register `R'`
after the step: `PX.RP.ruleDataG` with what it reads as arguments. -/
def stepData : GData Z :=
  { stepStrong P D Z R' bs with
    rel := fun q => decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && sRet Z bs (Z.orig q)
    ret := sRet Z bs
    geo' := geoView Z.geo (sRet Z bs) R'
    omap := id }

end Data

/-- **`opStep`: the action of the commits `bs` of one strong step on the operator state.** `Z` is
the state after the weak pass, `F` the formal register before the step, `c` the configuration of
the clock (read only through the tag `c.a` of the new cores). The register after the step is the
formal part of the commits of `bs` on `F`. -/
def opStep {L : ℕ} (P : PX.Params) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) : GState L × PP.Reg :=
  ((stepData P D Z (cc (commitBs c F bs)) bs).out, cc (commitBs c F bs))

/-! ## The factorisation -/

section Factor
variable {L : ℕ} (P : PX.Params) (par : PP.RegParams) (D : Diag L)

/-- The rule's step datum is `stepData` at the intermediate state, the register after the step
and the births of the log. -/
theorem ruleDataG_eq_stepData (gate : GateRule L) (pass : Pass L) (Y : GState L) (R : PP.Reg) :
    ruleDataG P par D gate pass Y R =
      stepData P D (pass Y) (regG P par gate pass Y R) (bsG P par gate pass Y R) := rfl

/-- The oracle written out: seeds of the selection, guard and gate read from the state. -/
theorem oracleG_eq (gate : GateRule L) (pass : Pass L) (Y : GState L) (R : PP.Reg) :
    oracleG P gate pass Y R = ⟨seedList P Y R, guardIv (pass Y) R, gate (pass Y) R⟩ := rfl

private theorem strip_out_aux (Z : GState L) (S : PX.StrongData Z.inter)
    (rel : Z.st.pend.idx → Bool) (ret : Z.geo.oIdx → Bool) (R' : PP.Reg) :
    strip (GData.mk (Z := Z) S rel ret (geoView Z.geo ret R') id).out =
      (GData.mk (Z := strip Z) S rel ret (geoView (stripGeo Z.geo) ret (cc R')) id).out := by
  have hord : (GData.mk (Z := Z) S rel ret (geoView Z.geo ret R') id).outSt.ord =
      (GData.mk (Z := strip Z) S rel ret (geoView (stripGeo Z.geo) ret (cc R')) id).outSt.ord := by
    refine ledger_ext rfl (heq_of_eq ?_)
    funext i
    cases i <;> rfl
  exact gstate_ext (state_ext rfl rfl HEq.rfl HEq.rfl rfl rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq hord) HEq.rfl rfl rfl) rfl HEq.rfl

/-- The stripped output of a step datum reads the intermediate state through `strip` and the
register after the step through its formal part. -/
theorem strip_out (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    strip (stepData P D Z R' bs).out = (stepData P D (strip Z) (cc R') bs).out :=
  strip_out_aux Z (stepStrong P D Z R' bs) _ (sRet Z bs) R'

/-- **F. The factorisation of the rule's step.** For a pass that commutes with `strip`: the
operator part of the rule's step (state and register) is `opStep` at the births of the log of the
register step, applied to the pass of the operator part of the state and the formal part of the
register. The sample enters the right side only through `bsG`, the births of the log of
`PP.strongRegLog` at the oracle computed from the state. -/
theorem step_factor (gate : GateRule L) (pass : Pass L)
    (hpass : ∀ Y, pass (strip Y) = strip (pass Y)) (Y : GState L) (R : PP.Reg) :
    stripPair ((ruleDataG P par D gate pass Y R).out, regG P par gate pass Y R) =
      opStep P D (cfg par Y.st.k) (pass (strip Y)) (cc R) (bsG P par gate pass Y R) := by
  have hreg : cc (commitBs (cfg par Y.st.k) (cc R) (bsG P par gate pass Y R)) =
      cc (regG P par gate pass Y R) := by
    rw [cc_commitBs_cc]
    exact (reg_factor (cfg par Y.st.k) (oracleG P gate pass Y R) R).symm
  show (strip (ruleDataG P par D gate pass Y R).out, cc (regG P par gate pass Y R)) = _
  unfold opStep
  rw [hreg, hpass Y, ruleDataG_eq_stepData, strip_out]

end Factor

end I1OpStep
