import imbrie.I1WAgree
import imbrie.I1TAdm
import imbrie.I1TAdmOp
import imbrie.I1TRun
import imbrie.I1KRun
import imbrie.SJRule
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.I1TCover

/-!
# I1MRule: `ClockOK`, `CovT` and `split_rule` for `𝔚` at the rule's own history
(worker T7, task M-3)

The run: `rX` = the rule's run from the prefix at its window and gate (`RP.runStW` at
`RT.withRq bp P ω o`, `RP.ruleGate`), `rH N` its history of `N` steps, `rRun ϑ N` = `𝔚` from the prefix
at the rule's mask along `rH N` (the objects of `I1WAgree.wRun_rule`). By `wRun_rule`, at every clock
`j ≤ N` the state of `𝔚` is the rule's state, stripped, and every gate is one (`ident`), so the completed
pass is the rule's (ZN) pass there (`wPass_eq`), and the rule's invariants of the tree apply:
`SJ.rule_run_from_prefix` (`GInv`, `RInv`, `WFReg`), `RP.gpassZ_laws` (`InterWF`, `PendInter`, `GHist`
after the pass), `RS.rsG_facts` / `RP.rpst_*` (the facts of the rule's register step and (G4) for the
(ZN) pass, `rpst_asgPend_base`), the rule's gate (`I1WAgree.gapOK_rule_step`).

* `GC` (every frozen guard of a current core lies in a stored cell): kept by every commit
  (`gc_commitOne`), hence along the rule's run (`gc_rX`); `cores_disj_of_k1`, `core_eq_of_clip`.
* **`opH_rule`**: T5's operator clauses `I1TAdmOp.OpH` at a clock of the rule's run, from the rule's
  invariants: (A0), supports (J0)/(J2)/(X2), (P2), (A2) (the births carry the rule's guard), (G4), and
  finitely many nonzero assigned pending records. `opH_at`: the same at the state of `𝔚`.
* `clockH_rule` (T5's `ClockH` from the rule's step facts and `GC`), `passH_rule`, **`stepH_rule`**,
  `stepH_at`: T5's `StepH` at the rule's clock, with (H5) (`ctx`) as the only input not derived.
* **`clockOK_rule`**: T5's `ClockOK` at every clock `< N` of `𝔚` along the rule's history, given the split
  agreement and (H5); **`covT_rule`**: the cover `CovT` and (X2) `TabCoh` at every clock `≤ N` (with T6's
  start `I1KRun.start_prefix`).
* With T6's `splitAgree_clock` (`split_rule`: the split from `CtlOK` and `CoreOK`):
  **`cov_rule`** — the cover `CovT` and `TabCoh` for `𝔚` at the rule's own history, every clock `≤ N`,
  under the hypotheses of `wRun_rule` and the three per-clock inputs `CtlAt` (T6's `CtlOK`), `CoreAt`
  (T6's `CoreOK`; its frame clause (c) is void since every gate is one) and (H5) at the births.

Log: `imbrie/I1M_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1MRule

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1WRun I1TCover I1TAdmOp I1WAgree
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## Registers: disjoint cores, and every frozen guard inside a stored cell -/

theorem cores_disj_of_k1 {par : PP.RegParams} {R : PP.Reg} (h : R.K1 par) :
    R.cores.Pairwise (fun P Q => ¬ P.iv.Meets Q.iv) := by
  have hA := PP.A2.A_nonneg par
  refine List.Pairwise.imp ?_ h
  intro X Y hXY hm
  rw [PP.A2.gap_eq_zero_of_meets hm] at hXY
  have : 0 ≤ par.A * ((min X.tag Y.tag : ℕ) : ℝ) ^ par.p :=
    mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  simp only [Nat.cast_zero] at hXY
  linarith

theorem pairwise_two {α : Type} {r : α → α → Prop} (hr : ∀ {a b}, r a b → r b a) {l : List α}
    (hl : l.Pairwise r) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : r a b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact hl.1 b hb'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact hr (hl.1 a ha')
      · exact ih hl.2 ha' hb'

/-- Two current cores with the same nonempty clip are equal. -/
theorem core_eq_of_clip {R : PP.Reg} (hd : R.cores.Pairwise (fun P Q => ¬ P.iv.Meets Q.iv))
    {P Q : PP.Core} (hP : P ∈ R.cores) (hQ : Q ∈ R.cores) (h : clip L P.iv = clip L Q.iv)
    (hne : (clip L P.iv).Nonempty) : P = Q := by
  by_contra hPQ
  have hsym : ∀ {a b : PP.Core}, ¬ a.iv.Meets b.iv → ¬ b.iv.Meets a.iv :=
    fun hab hba => hab (PP.A2.meets_symm hba)
  have h1 := pairwise_two hsym hd hP hQ hPQ
  apply h1
  apply I1UBirth.meets_of_clip
  rw [Finset.not_disjoint_iff_nonempty_inter, ← h, Finset.inter_self]
  exact hne

/-- Every frozen guard of a current core lies in a stored cell. -/
def GC (R : PP.Reg) : Prop := ∀ P ∈ R.cores, ∃ d ∈ R.cells, P.guard.Sub d

theorem gc_commitOne (c : PP.StepCfg) (R : PP.Reg) (C B S : PP.Iv) (h : GC R) :
    GC (R.commitOne c C B S) := by
  intro P hP
  have hP' : P ∈ R.cores.filter (fun P => !decide (P.iv.Sub B)) ++ [⟨B, c.a, S⟩] := hP
  have hcells : (R.commitOne c C B S).cells = R.cells.filter (fun d => !decide (d.Sub S)) ++ [S] := rfl
  rcases List.mem_append.mp hP' with h1 | h1
  · obtain ⟨d, hd, hsub⟩ := h P (List.mem_filter.mp h1).1
    by_cases hdS : d.Sub S
    · exact ⟨S, by rw [hcells]; exact List.mem_append_right _ (List.mem_singleton_self _),
        I1VFrame.iv_sub_trans hsub hdS⟩
    · refine ⟨d, ?_, hsub⟩
      rw [hcells]
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨hd, ?_⟩)
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      exact hdS
  · rw [List.mem_singleton] at h1
    subst h1
    exact ⟨S, by rw [hcells]; exact List.mem_append_right _ (List.mem_singleton_self _),
      I1VFrame.iv_sub_refl S⟩

theorem gc_commitBs (c : PP.StepCfg) : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv)) (R : PP.Reg),
    GC R → GC (commitBs c R bs)
  | [], _, h => h
  | q :: bs, R, h => gc_commitBs c bs _ (gc_commitOne c R q.1 q.2.1 q.2.2 h)

/-- `GC` through the register step of the rule (on cells and cores it is the commit of its births). -/
theorem gc_strongRegLog (c : PP.StepCfg) (o : PP.Oracle) (R : PP.Reg) (h : GC R) :
    GC (PP.strongRegLog c o R).1 := by
  have e := reg_factor c o R
  have h1 : GC (cc (PP.strongRegLog c o R).1) := by
    rw [e]
    exact gc_commitBs c _ (cc R) h
  exact h1

/-! ## The rule's clock: `OpH` from the rule's invariants -/

section Clock
variable (P : PX.Params) (par : PP.RegParams) {ω : Disorder} {o : ℤ} (gate : GateRule L)
  (Y : GState L) (R : PP.Reg)

theorem facts (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter)
    (hp : PendInter P (gpassZ P Y)) (hR : RInv par Y R) :
    StepFacts par Y.st.k (oracleG P gate (gpassZ P) Y R) R :=
  rsG_facts (rpstGate P gate Y) hS (rpst_interWF hI) (rpst_pendInter hp) hR

theorem tcoh_gpassZ (hR : RInv par Y R) : TCoh (gpassZ P Y).st R := by
  rintro (j | ⟨i, hi⟩) K ρ hk
  · exact hR.table j K ρ hk
  · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
    cases hk

/-- **The operator clauses `OpH` at a clock of the rule's own run** (state `Y`, register `R`; the
completed pass is `gpassZ` there, stripped), from the rule's invariants. -/
theorem opH_rule (W : WPar) (hW : W.P = P) (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter)
    (hp : PendInter P (gpassZ P Y)) (hR : RInv par Y R) (hk1 : R.K1 par)
    (hH : GHist P ω o (gpassZ P Y).st) :
    OpH W (strip (gpassZ P Y)) (cc R) (bsG P par gate (gpassZ P) Y R) := by
  subst hW
  have hF := facts W.P par gate Y R hS hI hp hR
  have hd := cores_disj_of_k1 hk1
  refine ⟨fun q hq => (hF.sub q hq).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j ht
    show MFI.SupportedOn ((gpassZ W.P Y).st.part.phys ((gpassZ W.P Y).st.atom j).book)
      ((gpassZ W.P Y).st.atom j).op
    rcases hk : ((gpassZ W.P Y).st.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
    · obtain ⟨h1, h2⟩ := hI.j0.bare j src hk
      have h1' : ((gpassZ W.P Y).st.atom j).op = bareTerm ω o src := h1
      have h2' : ((gpassZ W.P Y).st.atom j).book = (gpassZ W.P Y).st.part.meeting (bareSites src) := h2
      rw [h1', h2']
      exact MFI.SupportedOn.mono (bareTerm_supported ω o src) (Partition.subset_phys_meeting _ _)
    · exact (hI.j2.pos j p x α I0 hk).1
    · exact absurd ⟨K, ρ, hk⟩ ht
  · intro j K ρ hk Pc hPc hcl
    obtain ⟨Pc0, hPc0, hK0, hne, hsupp⟩ := tcoh_gpassZ W.P par Y R hR j K ρ hk
    have hPcR : Pc ∈ R.cores := hPc
    have e : Pc = Pc0 := core_eq_of_clip hd hPcR hPc0 (hcl.trans hK0) (hcl ▸ hne)
    subst e
    exact hsupp
  · intro q
    exact (hI.j2.pend q).1
  · intro q
    exact (hp.p2.ival q).2
  · intro τ
    have hS' : I1VCompose.tS τ = guardIv (gpassZ W.P Y) R (tB τ) :=
      (hF.sub _ (List.get_mem _ _)).2.2
    rw [hS']
    exact I1UBirth.asgSites_sub_guard (gpassZ W.P Y) R (tB τ)
  · intro τ q h
    exact rpst_asgPend_base gate hS hI hp hR τ q h
  · intro τ
    have hfin : {q | ((gpassZ W.P Y).st.pend.entry q).grade < W.P.b (gpassZ W.P Y).st.k}.Finite := by
      have e : {q | ((gpassZ W.P Y).st.pend.entry q).grade < W.P.b (gpassZ W.P Y).st.k} =
          ⋃ p ∈ Finset.range (W.P.b (gpassZ W.P Y).st.k),
            {q | ((gpassZ W.P Y).st.pend.entry q).grade = p} := by
        ext q
        simp
      rw [e]
      exact Set.Finite.biUnion (Finset.finite_toSet _) fun p _ => hH.pendGF p
    exact hfin.subset fun q hq => hq.1.1

end Clock


/-! ## The rule's clock: the register clauses, the pass and the step hypotheses of `ClockOK` -/

section Clock2
variable (P : PX.Params) (par : PP.RegParams) {ω : Disorder} {o : ℤ} (gate : GateRule L)
  (Y : GState L) (R : PP.Reg)

/-- **T5's register clauses `ClockH` at a clock of the rule's run.** -/
theorem clockH_rule {k : ℕ} (hF : StepFacts par Y.st.k (oracleG P gate (gpassZ P) Y R) R)
    (hwf : PP.WFReg par k R) (hgc : GC R) :
    I1TStep.ClockH (cc R) (bsG P par gate (gpassZ P) Y R) := by
  refine ⟨fun q hq => (hF.sub q hq).2.1, ?_, fun q hq Pc hPc hm => hF.a2b q hq Pc hPc hm, ?_,
    fun Pc hPc => (hwf.k3 Pc hPc).1, cores_disj_of_k1 hwf.k1⟩
  · intro i i' hii'
    have hg := List.pairwise_iff_get.1 hF.guards
    rcases lt_or_gt_of_ne hii' with hlt | hlt
    · exact hg _ _ hlt
    · exact fun hm => hg _ _ hlt (PP.A2.meets_symm hm)
  · intro q hq Pc hPc hm
    obtain ⟨d, hd, hsub⟩ := hgc Pc hPc
    have hS : q.2.2 = guardIv (gpassZ P Y) R q.2.1 := (hF.sub q hq).2.2
    have hU := (PP.unionOfCells_snap R.cells hwf.cells_disjoint
      (hullS (PP.snap R.cells q.2.1) (asgSites (gpassZ P Y) q.2.1))).1
    rw [hS] at hm ⊢
    have hdm : d.Meets (guardIv (gpassZ P Y) R q.2.1) :=
      PP.A2.meets_symm (I1UBirth.meets_mono (PP.A2.meets_symm hm) hsub)
    exact I1VFrame.iv_sub_trans hsub (hU d hd hdm)

/-- **T5's pass hypotheses `PassH` at a clock of the rule's run.** -/
theorem passH_rule {k : ℕ} (x : WSt L) (hY : x.Y = strip Y) (hFx : x.F = cc R)
    (hG : GInv P ω o Y) (hR : RInv par Y R) (hwf : PP.WFReg par k R) (hgc : GC R) :
    I1TPass.PassH P x.Y x.F x.gt := by
  obtain ⟨xY, xF, xgt⟩ := x
  simp only at hY hFx
  subst hY hFx
  refine ⟨fun i _ => physLoc_of _ hG.wf.j1.gate _ (hG.wf.j2.ord i).1, ?_⟩
  intro Pc hPc hne
  have hPcR : Pc ∈ R.cores := hPc
  obtain ⟨d, hd, hsub⟩ := hgc Pc hPcR
  obtain ⟨i, hi⟩ := hne
  have hiG : i ∈ clip L Pc.guard := clip_mono (hwf.k3 Pc hPcR).1 hi
  have hid : i ∈ clip L d := clip_mono hsub hiG
  refine ⟨Y.st.part.cellOf i, ?_⟩
  show clip L Pc.guard ⊆ Y.st.part.cell (Y.st.part.cellOf i)
  cases hc : Y.st.isPart (Y.st.part.cellOf i)
  · exfalso
    obtain ⟨i', he, hn⟩ := hR.part.free _ hc
    have hi' : i ∈ ({i'} : Finset (Fin L)) := he ▸ Y.st.part.mem_cellOf i
    rw [Finset.mem_singleton] at hi'
    exact hn d hd (hi' ▸ hid)
  · obtain ⟨d', hd', he⟩ := hR.part.stored _ hc
    have hid' : i ∈ clip L d' := he ▸ Y.st.part.mem_cellOf i
    have e : d = d' := by
      by_contra hne'
      have hsym : ∀ {a b : PP.Iv}, ¬ a.Meets b → ¬ b.Meets a :=
        fun hab hba => hab (PP.A2.meets_symm hba)
      exact pairwise_two hsym hwf.cells_disjoint hd hd' hne' (rsG_meets_of_mem hid hid')
    rw [he, ← e]
    exact clip_mono hsub

theorem partOK_rule (hR : RInv par Y R) : I1TAdm.PartOK (strip (gpassZ P Y)).st (cc R) := by
  intro c
  cases hc : Y.st.isPart c
  · obtain ⟨i, he, -⟩ := hR.part.free c hc
    exact Or.inr ⟨i, he⟩
  · obtain ⟨d, hd, he⟩ := hR.part.stored c hc
    exact Or.inl ⟨d, hd, he⟩

theorem herm_rule (hI : InterWF P ω o (gpassZ P Y).inter) : I1WHerm.HermSt (strip (gpassZ P Y)).st :=
  ⟨fun i => (hI.j0.ord i).1, fun q => (hI.j0.pend q).1, fun j => hI.j0.atom_herm j⟩

/-- **T5's step hypotheses `StepH` at a clock of the rule's run**, given (X2) `TabCoh` at the state after
the pass (supplied by T5's induction) and the frame split (H5). -/
theorem stepH_rule (bp : BoxPar) (ϑ : ℝ → ℝ) (hτ : 0 < bp.τ0) (hε : 0 < P.ε) {k : ℕ}
    (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter) (hp : PendInter P (gpassZ P Y))
    (hR : RInv par Y R) (hwf : PP.WFReg par k R) (hgc : GC R) (hH : GHist P ω o (gpassZ P Y).st)
    (hT : TabCoh (strip (gpassZ P Y)).st (cc R))
    (hctx : ∀ τ : TIx L (bsG P par (ruleGate bp P ω o) (gpassZ P) Y R),
      I1UGate.CtxSplit ((strip (gpassZ P Y)).st.S : Op L) (clip L (tB τ)) (clip L (I1VCompose.tS τ))) :
    I1TStep.StepH ⟨P, par, bp, ϑ⟩ ω o (cfg par Y.st.k) (strip (gpassZ P Y)) (cc R)
      (bsG P par (ruleGate bp P ω o) (gpassZ P) Y R) := by
  have hF := facts P par (ruleGate bp P ω o) Y R hS hI hp hR
  have hC := clockH_rule P par (ruleGate bp P ω o) Y R hF hwf hgc
  have hO := opH_rule P par (ruleGate bp P ω o) Y R ⟨P, par, bp, ϑ⟩ rfl hS hI hp hR hwf.k1 hH
  have hreg : commitBs (cfg par Y.st.k) (cc R) (bsG P par (ruleGate bp P ω o) (gpassZ P) Y R) =
      cc (regG P par (ruleGate bp P ω o) (gpassZ P) Y R) :=
    (reg_factor (cfg par Y.st.k) (oracleG P (ruleGate bp P ω o) (gpassZ P) Y R) R).symm
  have hd' : (commitBs (cfg par Y.st.k) (cc R)
      (bsG P par (ruleGate bp P ω o) (gpassZ P) Y R)).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hreg, cc_cells]
    exact regInv_cells_disjoint hF.wf
  have hcell := I1TAdm.cellS_of (L := L) hC hd'
  have hFA : I1VFrame.FA (strip (gpassZ P Y)).st := hI.j1.gate
  have hFC : I1VFrame.FC (strip (gpassZ P Y)).st := hI.j9.diag
  exact
    { toClockH := hC
      tab := hT
      FA := hFA
      FC := hFC
      herm := herm_rule P Y hI
      loc := birthLoc_of hC hT hO hcell
      sep := birthSep_of hC hT hO hFC hcell
      coarsen := I1TAdm.coarsen_of (partOK_rule P par Y R hR) hd'
      cellS := hcell
      suppA := hO.suppA
      suppT := hO.suppT
      A2 := hO.A2
      pendLoc := fun τ q ha => pendLoc_of hO hFA τ q ha
      pendFin := hO.pendFin
      gpos := fun τ => (I1WAgree.gapOK_rule_step bp P par ϑ ω o hτ hε Y R (List.get_mem _ _)).1
      ctx := hctx }

end Clock2


/-! ## Transport to a state of `𝔚` that is a stripped state of the rule's run with all gates one -/

section Transport
variable (P : PX.Params) (par : PP.RegParams) {ω : Disorder} {o : ℤ}

theorem wPass_eq (bp : BoxPar) (ϑ : ℝ → ℝ) (Y : GState L) (R : PP.Reg) (gt : PP.Iv → ℝ × ℝ)
    (h1 : AllOneSt (⟨strip Y, cc R, gt⟩ : WSt L)) :
    wPass ⟨P, par, bp, ϑ⟩ ⟨strip Y, cc R, gt⟩ = strip (gpassZ P Y) := by
  show I1WPass.cpassZ P (strip Y) (I1WPrim.compPrim P (I1WPrim.coreUnits (cc R) gt) (strip Y).st) = _
  rw [I1WPrim.cpassZ_allOne P h1, strip_gpassZ]

/-- **`StepH` at a state of `𝔚` that is a stripped state of the rule's run** (all gates one). -/
theorem stepH_at (bp : BoxPar) (ϑ : ℝ → ℝ) (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (x : WSt L)
    (Y : GState L) (R : PP.Reg) (hY : x.Y = strip Y) (hFx : x.F = cc R) (h1 : AllOneSt x)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hbs : bs = bsG P par (ruleGate bp P ω o) (gpassZ P) Y R)
    {k : ℕ} (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter) (hp : PendInter P (gpassZ P Y))
    (hR : RInv par Y R) (hwf : PP.WFReg par k R) (hgc : GC R) (hH : GHist P ω o (gpassZ P Y).st)
    (hT : TabCoh (wPass ⟨P, par, bp, ϑ⟩ x).st x.F)
    (hctx : ∀ τ : TIx L bs, I1UGate.CtxSplit ((wPass ⟨P, par, bp, ϑ⟩ x).st.S : Op L)
      (clip L (tB τ)) (clip L (I1VCompose.tS τ))) :
    I1TStep.StepH ⟨P, par, bp, ϑ⟩ ω o (cfg par x.Y.st.k) (wPass ⟨P, par, bp, ϑ⟩ x) x.F bs := by
  obtain ⟨xY, xF, xgt⟩ := x
  simp only at hY hFx
  subst hY hFx hbs
  rw [wPass_eq P par bp ϑ Y R xgt h1] at hT hctx ⊢
  exact stepH_rule P par Y R bp ϑ hτ hε hS hI hp hR hwf hgc hH hT hctx

/-- **`OpH` at a state of `𝔚` that is a stripped state of the rule's run** (all gates one). -/
theorem opH_at (bp : BoxPar) (ϑ : ℝ → ℝ) (x : WSt L) (Y : GState L) (R : PP.Reg)
    (hY : x.Y = strip Y) (hFx : x.F = cc R) (h1 : AllOneSt x)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hbs : bs = bsG P par (ruleGate bp P ω o) (gpassZ P) Y R)
    (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter) (hp : PendInter P (gpassZ P Y))
    (hR : RInv par Y R) (hk1 : R.K1 par) (hH : GHist P ω o (gpassZ P Y).st) :
    OpH ⟨P, par, bp, ϑ⟩ (wPass ⟨P, par, bp, ϑ⟩ x) x.F bs := by
  obtain ⟨xY, xF, xgt⟩ := x
  simp only at hY hFx
  subst hY hFx hbs
  rw [wPass_eq P par bp ϑ Y R xgt h1]
  exact opH_rule P par (ruleGate bp P ω o) Y R ⟨P, par, bp, ϑ⟩ rfl hS hI hp hR hk1 hH

end Transport

/-! ## The rule's own run from the prefix -/

section Run
variable (bp : BoxPar) (P : PX.Params) (par : PP.RegParams) (n : Numerics) (ω : Disorder) (o : ℤ)
  (plus : Config L) (D : Diag L)

/-- The rule's run from the prefix at the rule's window and gate (the run of `I1WAgree.wRun_rule`). -/
abbrev rX : ℕ → GState L × PP.Reg :=
  runStW (RT.withRq bp P ω o) par D (ruleGate bp (RT.withRq bp P ω o) ω o)
    (SB.start (RT.withRq bp P ω o) n ω o L par plus) (SB.startReg (RT.withRq bp P ω o) n ω o L par)

/-- The history of its first `N` steps. -/
abbrev rH (N : ℕ) : I1Hist.Hist :=
  I1OpRun.runHist (RT.withRq bp P ω o) par (gpassZ (RT.withRq bp P ω o)) (ruleGate bp (RT.withRq bp P ω o) ω o)
    (rX bp P par n ω o plus D) N

/-- The fixed data of `𝔚` at the rule's parameters. -/
abbrev rW (ϑ : ℝ → ℝ) : WPar := ⟨RT.withRq bp P ω o, par, bp, ϑ⟩

/-- The start of `𝔚` (the prefix at the rule's mask). -/
abbrev rY0 : GState L := I1OpStart.fstart (RT.withRq bp P ω o) n ω o L (SB.mask n ω) plus

/-- **`𝔚` along the rule's own history** (`wRunP` of `wRun_rule`). -/
abbrev rRun (ϑ : ℝ → ℝ) (N : ℕ) : ℕ → WSt L :=
  wRun (rW bp P par ω o ϑ) D ω o (rY0 bp P n ω o plus) I1Geom.reg0 (rH bp P par n ω o plus D N)

private theorem gc_runStW_zero {P : PX.Params} {par : PP.RegParams} {D : Diag L} {gate : GateRule L}
    {Y0 : GState L} {R0 : PP.Reg} (h : (cc R0).cores = []) :
    GC (runStW P par D gate Y0 R0 0).2 := by
  intro Pc hPc
  have h' : Pc ∈ (cc R0).cores := hPc
  rw [h] at h'
  exact absurd h' List.not_mem_nil

theorem gc_rX : ∀ j, GC (rX bp P par n ω o plus D j).2
  | 0 => gc_runStW_zero (congrArg PP.Reg.cores (I1OpStart.cc_startReg (RT.withRq bp P ω o) n ω o L par))
  | j + 1 => gc_strongRegLog _ _ _ (gc_rX j)

/-- The invariants of the rule's run that this file uses, at step `j`. -/
theorem inv_rX (θ0 : ℝ) (K : Count.Consts) {C : ℝ} (h : SB.Hyp P par n C ω) (hSm : P.Small θ0)
    (hK : P.Compat K) (j : ℕ) :
    GInv (RT.withRq bp P ω o) ω o (rX bp P par n ω o plus D j).1 ∧
      RInv par (rX bp P par n ω o plus D j).1 (rX bp P par n ω o plus D j).2 ∧
      PP.WFReg par j (rX bp P par n ω o plus D j).2 ∧ Sched (RT.withRq bp P ω o) par ∧
      InterWF (RT.withRq bp P ω o) ω o (gpassZ (RT.withRq bp P ω o) (rX bp P par n ω o plus D j).1).inter ∧
      PendInter (RT.withRq bp P ω o) (gpassZ (RT.withRq bp P ω o) (rX bp P par n ω o plus D j).1) ∧
      GHist (RT.withRq bp P ω o) ω o (gpassZ (RT.withRq bp P ω o) (rX bp P par n ω o plus D j).1).st := by
  obtain ⟨-, hG, hR, hwf, -⟩ := SJ.rule_run_from_prefix (o := o) bp plus D θ0 K h hSm hK j
  have h' := SJ.withRq_hyp bp P ω o h
  have hL := gpassZ_laws (L := L) (RT.withRq bp P ω o) ω o θ0 K h'.valid
    (SJ.withRq_small bp P ω o hSm) (SJ.withRq_compat bp P ω o hK) h.unit
  exact ⟨hG, hR, hwf, h'.sched, hL.inter _ hG, hL.pend _ hG, hL.hist _ hG⟩

end Run

/-! ## `ClockOK` along the rule's own history, the cover, and W11 (a)–(c), W9, W12 -/

section Main
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
  {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts) (h : SB.Hyp P par n C ω)
  (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
  (hτ : 0 < bp.τ0) (hε : 0 < P.ε)
include h hSm hK hϑ hτ hε

/-- At every clock `≤ N`, `𝔚` along the rule's history is the rule's state, stripped, with every
gate one (`I1WAgree.wRun_rule`). -/
theorem ident (j : ℕ) (hj : j ≤ N) :
    (rRun bp P par n ω o plus D ϑ N j).Y = strip (rX bp P par n ω o plus D j).1 ∧
      (rRun bp P par n ω o plus D ϑ N j).F = cc (rX bp P par n ω o plus D j).2 ∧
      AllOneSt (rRun bp P par n ω o plus D ϑ N j) := by
  obtain ⟨h1, h2⟩ := wRun_rule (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj
  exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm, h2⟩

theorem regDisj_rule (j : ℕ) (hj : j ≤ N) : RegDisj (rRun bp P par n ω o plus D ϑ N j).F := by
  rw [(ident bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj).2.1]
  exact cores_disj_of_k1 (inv_rX bp P par n ω o plus D θ0 K h hSm hK j).2.2.1.k1

/-- **`ClockOK` at every clock `< N` of `𝔚` along the rule's own history**, from the hypotheses of
`wRun_rule`, given the split agreement and the frame split (H5) at the clocks `< N`. -/
theorem clockOK_rule (par' : I1FRun.Params)
    (hsplit : ∀ j < N, SplitAgree par' (rRun bp P par n ω o plus D ϑ N j).Y
      (rRun bp P par n ω o plus D ϑ N j).F (rRun bp P par n ω o plus D ϑ N j).gt)
    (hctx : ∀ j < N, ∀ τ : TIx L (I1OpRun.birthsAt (rH bp P par n ω o plus D N) j),
      I1UGate.CtxSplit ((wPass (rW bp P par ω o ϑ) (rRun bp P par n ω o plus D ϑ N j)).st.S : Op L)
        (clip L (tB τ)) (clip L (I1VCompose.tS τ))) :
    ∀ j < N, I1TRun.ClockOK par' (rW bp P par ω o ϑ) D ω o (rY0 bp P n ω o plus) I1Geom.reg0
      (rH bp P par n ω o plus D N) j := by
  intro j hj
  obtain ⟨hY, hF, h1⟩ := ident bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj.le
  obtain ⟨hG, hR, hwf, hS, hI, hp, hH⟩ := inv_rX bp P par n ω o plus D θ0 K h hSm hK j
  have hgc := gc_rX bp P par n ω o plus D j
  have hbs : I1OpRun.birthsAt (rH bp P par n ω o plus D N) j =
      bsG (RT.withRq bp P ω o) par (ruleGate bp (RT.withRq bp P ω o) ω o) (gpassZ (RT.withRq bp P ω o))
        (rX bp P par n ω o plus D j).1 (rX bp P par n ω o plus D j).2 :=
    I1OpRun.birthsAt_runHist _ _ _ _ _ N j hj
  refine ⟨hsplit j hj, passH_rule (RT.withRq bp P ω o) par _ _ _ hY hF hG hR hwf hgc,
    regDisj_rule bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj.le, fun hT => ?_⟩
  exact stepH_at (RT.withRq bp P ω o) par bp ϑ hτ hε _ _ _ hY hF h1 _ hbs hS hI hp hR hwf hgc hH hT
    (hctx j hj)

/-- **`𝔚` along the rule's own history is covered up to the horizon** (cover `CovT` and (X2)
`TabCoh` at every clock `≤ N`): T5's `covT_wRun_upto` with T6's start (`I1KRun.start_prefix`) and
`clockOK_rule`. -/
theorem covT_rule (par' : I1FRun.Params) (hϑ' : par'.ϑ = ϑ)
    (hsplit : ∀ j < N, SplitAgree par' (rRun bp P par n ω o plus D ϑ N j).Y
      (rRun bp P par n ω o plus D ϑ N j).F (rRun bp P par n ω o plus D ϑ N j).gt)
    (hctx : ∀ j < N, ∀ τ : TIx L (I1OpRun.birthsAt (rH bp P par n ω o plus D N) j),
      I1UGate.CtxSplit ((wPass (rW bp P par ω o ϑ) (rRun bp P par n ω o plus D ϑ N j)).st.S : Op L)
        (clip L (tB τ)) (clip L (I1VCompose.tS τ))) :
    ∀ j ≤ N, CovT par' (rRun bp P par n ω o plus D ϑ N j).Y (rRun bp P par n ω o plus D ϑ N j).F
        (rRun bp P par n ω o plus D ϑ N j).gt ∧
      TabCoh (rRun bp P par n ω o plus D ϑ N j).Y.st (rRun bp P par n ω o plus D ϑ N j).F :=
  I1TRun.covT_wRun_upto par' (rW bp P par ω o ϑ) D ω o (rY0 bp P n ω o plus) I1Geom.reg0
    (rH bp P par n ω o plus D N) hϑ'
    (I1KRun.start_prefix par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N)).1
    (I1KRun.start_prefix par' (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus (rH bp P par n ω o plus D N)).2
    N (clockOK_rule bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hsplit hctx)

end Main

/-! ## The split from T6's `CtlOK`, `CoreOK`, and the cover -/

/-- T6's control clause (IS (G3)) at a state of `𝔚`. -/
abbrev CtlAt (x : WSt L) : Prop :=
  I1KSplitAux.CtlOK (Finset.univ.filter fun i => ∀ P ∈ coreList x.Y.st x.F x.gt, i ∉ P.B)
    (coreList x.Y.st x.F x.gt)

/-- T6's core clause (`CoreOK`: table, gap, frame) at a state of `𝔚`. -/
abbrev CoreAt (x : WSt L) : Prop := ∀ P ∈ coreList x.Y.st x.F x.gt, I1KSplitAux.CoreOK x.Y.st.S P

section Head
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
  {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts) (h : SB.Hyp P par n C ω)
  (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
  (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (par' : I1FRun.Params) (hϑ' : par'.ϑ = ϑ)
  (hctl : ∀ j ≤ N, CtlAt (rRun bp P par n ω o plus D ϑ N j))
  (hok : ∀ j ≤ N, CoreAt (rRun bp P par n ω o plus D ϑ N j))
  (hctx : ∀ j < N, ∀ τ : TIx L (I1OpRun.birthsAt (rH bp P par n ω o plus D N) j),
    I1UGate.CtxSplit ((wPass (rW bp P par ω o ϑ) (rRun bp P par n ω o plus D ϑ N j)).st.S : Op L)
      (clip L (tB τ)) (clip L (I1VCompose.tS τ)))
include h hSm hK hϑ hτ hε hϑ' hctl hok hctx

omit hϑ' hctx in
/-- The split agreement at every clock `≤ N` of `𝔚` along the rule's history (T6's
`splitAgree_clock`). -/
theorem split_rule (j : ℕ) (hj : j ≤ N) :
    SplitAgree par' (rRun bp P par n ω o plus D ϑ N j).Y (rRun bp P par n ω o plus D ϑ N j).F
      (rRun bp P par n ω o plus D ϑ N j).gt :=
  I1KRun.splitAgree_clock par' (rW bp P par ω o ϑ) D ω o (rY0 bp P n ω o plus) I1Geom.reg0
    (rH bp P par n ω o plus D N) j (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl)
    (regDisj_rule bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj) (hctl j hj) (hok j hj)

theorem cov_rule (j : ℕ) (hj : j ≤ N) :
    CovT par' (rRun bp P par n ω o plus D ϑ N j).Y (rRun bp P par n ω o plus D ϑ N j).F
        (rRun bp P par n ω o plus D ϑ N j).gt ∧
      TabCoh (rRun bp P par n ω o plus D ϑ N j).Y.st (rRun bp P par n ω o plus D ϑ N j).F :=
  covT_rule bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hϑ'
    (fun i hi => split_rule bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε par' hctl hok i hi.le)
    hctx j hj

end Head

end I1MRule
