import imbrie.QUGSepWit
import imbrie.QUDelRun
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QLRun
import imbrie.QPEXBRun
import imbrie.LR3cAux

/-! # QULgFull · the full run of a Type II record: every clock condition of `CClock` but one margin

Round of 2026-12-07 19:00, worker QULg (item 3, `T2Loc`); log `QU_LG_log.md`.

The full run of a Type II record is `QPT2RL.fullRun T F γ L ω j` = `wRunC` from the canonical start at
the rule's mask along the actual history `rHY … j`. `QUGSep` reduced its `CClock.step` to `StepRest`, and
noted that the admissibility it had for `rHY` (`QPBX.adm_rHY`) uses the rule's guard oracle, not the run's
`GF.gC`. Here:

* **The guard oracle.** No bridge is needed: upstream's `GF.admC_rule` (GF round, N1) already proves that
  the rule's history is `AdmC` for the completed run, i.e. `FH.Adm` with the completed run's OWN oracle
  `gC` and the mask oracle `hardRule` (`admC_full`). So `QUGSep.stepRestC_wPassC` applies
  (`stepRestC_full`).
* **The completed run IS its formal run.** Along the rule's history the completed primitives are the
  rule's at every clock (`QPEXB.primAt_rule`: split agreement and gates one). Then the completed pass is
  `gpassF` (`QPEXB.wPassC_eq_gpassF`) and, after `stripW` (which keeps the state, the origins, their
  liveness and the origin map), the formal states `fZ k` and `gpassF (fZ k)` ARE the completed states
  (`stripW_fZ_eq`, `stripW_mid_eq`). Every clause read by `AsgSt`, `InterOK`, `NearOK` is invariant under
  `stripW` (`asgSt_stripW`, `interOK_stripW`, `nearOK_stripW`), so the formal half of every clock
  condition is the completed half (`stepRest_full`: the formal state's `AsgSt`, which is QULe's open
  item for Type I, is free here).
* **What disappears from the Type I list.** The gate margin (cores of gate `< 1`): every gate is one.
  The local Lemma G (`PassC.lg`): the two passes are equal (`lg_full`, by `LocEq.refl`). The formal
  state's `AsgSt`, `interF`, `nearF`: copies of the completed ones. `interC` (`P2` and pending
  `book ⊆ base` after the pass): proved from `GInv` of the actual run (`RunFacts`, Theorem A) and the
  roster (`interC_full`). `NearOK`: proved but its closure clause. `ValSt`: proved but its closure clause
  (including `rq`: the window `rqW` reads the partition's cells, the physical booking and the clock).
* **What is left on the full side**: ONE margin per clock, `AllClos (Km k) (K k)` on the actual state
  (every atom whose booking meets `Km k` lies in `K k`); it gives `PosClos` too (`cClockG_full`,
  `cRunCG_full`). Moreover `locC`/`midC` hold for EVERY box on this side (`locC_full`, `midC_full`):
  the full side's `CRun` is needed only because `QPLR.TwoRuns` asks it.

Headlines: `admC_full`, `stepRest_full`, `interC_full`, `lg_full`, `cClockG_full`, `cRunCG_full`,
`locC_full`, `midC_full`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QLRun

namespace QULg

variable {L : ℕ}

/-! ## 1. The clauses read by the clock conditions do not see `stripW` -/

theorem asgIn_stripW {P : Params} {K : Finset (Fin L)} {Z : GState L} {C B : PP.Iv} :
    QPGLoc.AsgIn P K (FH.stripW Z) C B ↔ QPGLoc.AsgIn P K Z C B :=
  ⟨fun h => ⟨h.atom, h.pend⟩, fun h => ⟨h.atom, h.pend⟩⟩

theorem asgSt_stripW {P : Params} {Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)} :
    QUGSep.AsgSt P (FH.stripW Z) bs ↔ QUGSep.AsgSt P Z bs :=
  ⟨fun h => ⟨fun c hc hB => asgIn_stripW.1 (h.asg c hc hB), h.aop, h.pop⟩,
   fun h => ⟨fun c hc hB => asgIn_stripW.2 (h.asg c hc hB), h.aop, h.pop⟩⟩

theorem p2_stripW {Z : GState L} : PW.P2 (FH.stripW Z) ↔ PW.P2 Z :=
  ⟨fun h => ⟨h.ival, h.sub, h.anchor⟩, fun h => ⟨h.ival, h.sub, h.anchor⟩⟩

theorem interOK_stripW {Z : GState L} : I1RLRun.InterOK (FH.stripW Z) ↔ I1RLRun.InterOK Z :=
  ⟨fun h => ⟨p2_stripW.1 h.1, h.2⟩, fun h => ⟨p2_stripW.2 h.1, h.2⟩⟩

theorem nearOK_stripW {P : Params} {K K' : Finset (Fin L)} {Z : GState L} :
    I1RPPass.NearOK P K K' (FH.stripW Z) ↔ I1RPPass.NearOK P K K' Z :=
  ⟨fun h => ⟨h.selFin, ⟨h.book.ord, h.book.anchor, h.book.pos⟩, h.clos, h.bb⟩,
   fun h => ⟨h.selFin, ⟨h.book.ord, h.book.anchor, h.book.pos⟩, h.clos, h.bb⟩⟩

/-- `AllClos` reads only the state. -/
theorem allClos_of_st_eq {S K : Finset (Fin L)} {Y Y' : GState L} (h : Y'.st = Y.st)
    (hc : QLShell.AllClos S K Y) : QLShell.AllClos S K Y' := by
  unfold QLShell.AllClos I1RLDefs.aSupp at hc ⊢
  rw [h]
  exact hc

/-- **Two states with the same stripped form are `LocEq` on every box.** -/
theorem locEq_of_stripW_eq {Y Y' : GState L} (h : FH.stripW Y = FH.stripW Y') (K : Finset (Fin L)) :
    LocEq K Y Y' := by
  have h2 : LocEq K (FH.stripW Y) Y' := by
    rw [h]
    exact (QPLR.locEq_stripW K Y').symm
  exact QPLR.locEq_trans (QPLR.locEq_stripW K Y) h2

/-- **The refusal window `rqW` of a record reads only the partition's cells, its physical booking and
the clock**: along any `LocIso` between two states with the same `State`, the window factors agree. -/
theorem rq_of_st_eq {bp : BoxPar} {P0 : Params} {ω : Disorder} {o : ℤ} {K' : Finset (Fin L)}
    {Y Y' : GState L} (hst : Y'.st = Y.st) (e : I1RLDefs.LocIso K' Y Y') (g : I1RLDefs.OSub K' Y) :
    (RT.withRq bp P0 ω o).rq L Y'.st.part (Y'.st.ord.entry (e.eo g).1).book Y'.st.k =
      (RT.withRq bp P0 ω o).rq L Y.st.part (Y.st.ord.entry g.1).book Y.st.k := by
  have hpc : RT.pcells Y'.st.part = RT.pcells Y.st.part := by rw [hst]
  show RT.rqW bp P0 ω o L Y'.st.part _ Y'.st.k = RT.rqW bp P0 ω o L Y.st.part _ Y.st.k
  unfold RT.rqW RT.boxP RT.ctxP
  rw [e.eo_book g, e.k_eq, hpc]

/-! ## 2. Where the completed primitives are the rule's, the completed run is its formal run -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
  (Y0 : GState L) (H : I1Hist.Hist)

/-- **The formal state is the completed state after `stripW`**, at every clock `k` whose earlier
clocks have the rule's primitives (start at PX clock `1`, clock-sorted history). -/
theorem stripW_fZ_eq (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (k : ℕ)
    (hP : ∀ i < k, QPEXB.PrimAt par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H i)) :
    FH.stripW (QPLR.fZ W D Y0 I1Geom.reg0 H k) =
      FH.stripW (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k).Y := by
  have h1 := (QPEXB.wRunC_eq_formalRunF par W D ω o Y0 I1Geom.reg0 H k hP k le_rfl).1
  have h2 := (FC.formalRun_F W.P W.par D Y0 I1Geom.reg0 hk hs k).1
  rw [h1, h2]
  cases k with
  | zero => rfl
  | succ k =>
    rw [QPEXB.opRunF_strip_succ]
    rfl

/-- **The formal intermediate state is the completed intermediate state after `stripW`.** -/
theorem stripW_mid_eq (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (k : ℕ)
    (hP : ∀ i ≤ k, QPEXB.PrimAt par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H i)) :
    FH.stripW (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) =
      FH.stripW (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k)) := by
  rw [← FC.gpassF_strip, stripW_fZ_eq par W D ω o Y0 H hk hs k (fun i hi => hP i hi.le),
    FC.gpassF_strip, QPEXB.wPassC_eq_gpassF (hP k le_rfl)]

end Run

/-! ## 3. The full run of a Type II record -/

/-- The start of the full run (the canonical formal start at the rule's mask). -/
abbrev Y0F (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) : GState L :=
  FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)

/-- The actual history of the first `j` steps. -/
abbrev HF (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) : I1Hist.Hist :=
  FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j

/-- The full run in the form `QPLR.CRun` reads it (`= QPT2RL.fullRun T F γ L ω j`). -/
abbrev RF (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) : ℕ → I1WRun.WSt L :=
  FC.wRunC T.fp (wpar T F γ ω) (F.D L) ω 0 (Y0F T F γ L ω) I1Geom.reg0 (HF F γ L ω j)

/-- Its formal run. -/
abbrev ZF (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (k : ℕ) : GState L :=
  QPLR.fZ (wpar T F γ ω) (F.D L) (Y0F T F γ L ω) I1Geom.reg0 (HF F γ L ω j) k

section Full
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- **The rule's history is `AdmC` for the full run** (the completed run's own guard oracle `gC`):
upstream's `GF.admC_rule`, no record being refused along the actual run (`FC.noRefRun_of`). -/
theorem admC_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j : ℕ) :
    GF.AdmC T.fp (wpar T F γ ω) (F.D L) ω 0 (Y0F T F γ L ω) I1Geom.reg0 (HF F γ L ω j) :=
  PX.GF.admC_rule F.bp (F.plus L) (F.D L) θ0 K (h.hypY hu) h.small_θ h.compat j T.ϑ hϑ hτ
    h.valid.ε_pos T.fp (fun i hi => FC.noRefRun_of h F.bp ω hu (F.plus L) (F.D L) j i hi)

/-- **The completed primitives are the rule's at every clock `≤ j` of the full run.** -/
theorem primAt_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j : ℕ) : ∀ k ≤ j, QPEXB.PrimAt T.fp (wpar T F γ ω) (RF T F γ L ω j k) :=
  QPEXB.primAt_rule F.bp (F.plus L) (F.D L) θ0 K (h.hypY hu) h.small_θ h.compat j T.ϑ hϑ hτ
    h.valid.ε_pos T.fp (fun i hi => FC.noRefRun_of h F.bp ω hu (F.plus L) (F.D L) j i hi)

theorem sorted_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j : ℕ) : (HF F γ L ω j).Pairwise (fun β β' => β.k ≤ β'.k) :=
  (GF.adm_of_admC (admC_full (T := T) h hϑ hτ hu L j)).1.1

/-- The formal state of the full run is its completed state after `stripW` (clock `k ≤ j`). -/
theorem stripW_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) : FH.stripW (ZF T F γ L ω j k) = FH.stripW (RF T F γ L ω j k).Y :=
  stripW_fZ_eq T.fp (wpar T F γ ω) (F.D L) ω 0 (Y0F T F γ L ω) (HF F γ L ω j) rfl
    (sorted_full h hϑ hτ hu L j) k fun i hi => primAt_full h hϑ hτ hu L j i (hi.le.trans hk)

theorem st_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) : (ZF T F γ L ω j k).st = (RF T F γ L ω j k).Y.st := by
  have e := congrArg GState.st (stripW_full h hϑ hτ hu L j k hk)
  exact e

/-- The formal intermediate state of the full run is its completed one after `stripW`. -/
theorem stripW_mid_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) :
    FH.stripW (I1JPass.gpassF (wpar T F γ ω).P (ZF T F γ L ω j k)) =
      FH.stripW (FC.wPassC T.fp (wpar T F γ ω) (RF T F γ L ω j k)) :=
  stripW_mid_eq T.fp (wpar T F γ ω) (F.D L) ω 0 (Y0F T F γ L ω) (HF F γ L ω j) rfl
    (sorted_full h hϑ hτ hu L j) k fun i hi => primAt_full h hϑ hτ hu L j i (hi.trans hk)

/-- **`WellFormed` of the full run's state** at clock `k ≤ j` (Theorem A: it is the actual state). -/
theorem wf_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) : WellFormed (F.Pr γ ω) ω 0 (RF T F γ L ω j k).Y.st := by
  have R := QUDelRun.runFacts (T := T) h hϑ hτ (L := L) hu
  have e : (F.runAt γ ω L k).1.st = (RF T F γ L ω j k).Y.st := R.st_eq j k hk
  rw [← e]
  exact (R.ginv k).wf

theorem gf_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) : (RF T F γ L ω j k).Y.st.GradedFinite := by
  have R := QUDelRun.runFacts (T := T) h hϑ hτ (L := L) hu
  have e : (F.runAt γ ω L k).1.st = (RF T F γ L ω j k).Y.st := R.st_eq j k hk
  rw [← e]
  exact (R.ginv k).gf

/-- Pending bookings inside the bases, before the pass (`J0` of the actual state). -/
theorem bb_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) :
    ∀ q, ((RF T F γ L ω j k).Y.st.pend.entry q).book ⊆ ((RF T F γ L ω j k).Y.st.pend.entry q).base :=
  fun q => ((wf_full h hϑ hτ hu L j k hk).j0.pend q).2.2.2

/-- Pending bookings inside the bases, after the completed pass (= `gpassF`, `LR.bb_cpass`). -/
theorem bbZ_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) :
    ∀ q, ((FC.wPassC T.fp (wpar T F γ ω) (RF T F γ L ω j k)).st.pend.entry q).book ⊆
      ((FC.wPassC T.fp (wpar T F γ ω) (RF T F γ L ω j k)).st.pend.entry q).base := by
  rw [QPEXB.wPassC_eq_gpassF (primAt_full h hϑ hτ hu L j k hk)]
  exact PX.LR.bb_cpass _ _ _ (bb_full h hϑ hτ hu L j k hk)

/-- GF's metadata invariants along the full run (roster, register, PX clock). -/
theorem runM_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) :
    GF.RunM T.fp (wpar T F γ ω) (F.D L) ω 0 (Y0F T F γ L ω) I1Geom.reg0 (HF F γ L ω j) k := by
  obtain ⟨hY, -, hP, -⟩ := QUDRSupp.hyp_pr h hu
  exact GF.runM_wRunC (W := wpar T F γ ω) hP (GF.adm_of_admC (admC_full h hϑ hτ hu L j)).1
    (GF.startM_fstartY hY 0 L (F.plus L)) k

/-- **`CClock.interC` on the full run**: `P2` and pending `book ⊆ base` after the completed pass. -/
theorem interC_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) :
    I1RLRun.InterOK (FC.wPassC T.fp (wpar T F γ ω) (RF T F γ L ω j k)) :=
  ⟨(runM_full h hϑ hτ hu L j k).rosterZ.p2, bbZ_full h hϑ hτ hu L j k hk⟩

/-- **`CClock.interF` on the full run**: the formal intermediate state is the completed one. -/
theorem interF_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) :
    I1RLRun.InterOK (I1JPass.gpassF (wpar T F γ ω).P (ZF T F γ L ω j k)) := by
  refine interOK_stripW.1 ?_
  rw [stripW_mid_full h hϑ hτ hu L j k hk]
  exact interOK_stripW.2 (interC_full h hϑ hτ hu L j k hk)

/-- **The completed half of `StepRest` on the full run** (`QUGSep.stepRestC_wPassC` at `admC_full`;
`T.fp.ϑ = T.ϑ` for GF's split-diagonal lemma, true at `T2of`). -/
theorem stepRestC_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {ω : Disorder}
    (hu : AJGood.UnitBox ω) (L j k : ℕ) (hk : k ≤ j) :
    QUGSep.StepRestC (wpar T F γ ω).P (FC.wPassC T.fp (wpar T F γ ω) (RF T F γ L ω j k))
      ((HF F γ L ω j).trips k) := by
  have hA := admC_full h hϑ hτ hu L j
  obtain ⟨hY, hS, hP, hε⟩ := QUDRSupp.hyp_pr h hu
  exact QUGSep.stepRestC_wPassC hA hS hP (GF.startM_fstartY hY 0 L (F.plus L))
    (GF.startS_fstartY hY 0 L (F.plus L)) (QUGSep.posIn_fstartY _ _ _ _ _ _ _)
    (GF.gd_diag_fstartY (F.plus L) hY hA hS hP hfp hε) k (bbZ_full h hϑ hτ hu L j k hk)

/-- **`StepRest` on the full run, both states** (`osup`, `psup`; `asg`, `aop`, `pop` on the completed
AND on the formal intermediate state), at every clock `k ≤ j`. -/
theorem stepRest_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {ω : Disorder}
    (hu : AJGood.UnitBox ω) (L j k : ℕ) (hk : k ≤ j) :
    QUGSep.StepRest (wpar T F γ ω).P (FC.wPassC T.fp (wpar T F γ ω) (RF T F γ L ω j k))
      (I1JPass.gpassF (wpar T F γ ω).P (ZF T F γ L ω j k)) ((HF F γ L ω j).trips k) := by
  have hC := stepRestC_full h hϑ hτ hfp hu L j k hk
  refine QUGSep.StepRest.of hC (asgSt_stripW.1 ?_)
  rw [stripW_mid_full h hϑ hτ hu L j k hk]
  exact asgSt_stripW.2 hC.st

/-- **`PassC.lg` on the full run**: the completed pass IS `gpassF` (no local Lemma G, no gate
margin). -/
theorem lg_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) (Km : Finset (Fin L)) :
    LocEq Km (FC.wPassC T.fp (wpar T F γ ω) (RF T F γ L ω j k))
      (I1JPass.gpassF (wpar T F γ ω).P (RF T F γ L ω j k).Y) := by
  rw [QPEXB.wPassC_eq_gpassF (primAt_full h hϑ hτ hu L j k hk)]
  exact LocEq.refl _ _

/-- **`PassC.nearC` on the full run from one margin** (`AllClos`, which gives `PosClos`). -/
theorem nearC_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) {Km Kk : Finset (Fin L)}
    (hcl : QLShell.AllClos Km Kk (RF T F γ L ω j k).Y) :
    I1RPPass.NearOK (wpar T F γ ω).P Km Kk (RF T F γ L ω j k).Y where
  selFin := I1RPRun.selFin_of_gf (gf_full h hϑ hτ hu L j k hk)
  book := ⟨fun i => (runM_full h hϑ hτ hu L j k).roster.st.ordBk i,
    fun i => (runM_full h hϑ hτ hu L j k).roster.st.ordAnc i,
    fun j' ⟨p, x, α, I0, hk'⟩ => (runM_full h hϑ hτ hu L j k).roster.st.posBk j' p x α I0 hk'⟩
  clos := fun j' _ hj => hcl j' hj
  bb := bb_full h hϑ hτ hu L j k hk

/-- **`PassC.val` on the full run from the same margin.** -/
theorem val_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) {Km Kk : Finset (Fin L)}
    (hcl : QLShell.AllClos Km Kk (RF T F γ L ω j k).Y) :
    ValSt (wpar T F γ ω).P (wpar T F γ ω).P Km Kk (RF T F γ L ω j k).Y (ZF T F γ L ω j k) where
  sv := QLShell.SameVal.refl _
  osup := fun i => ((wf_full h hϑ hτ hu L j k hk).j2.ord i).1
  asup := QUT1Ref.atomSupp_of_wellFormed (wf_full h hϑ hτ hu L j k hk)
  asup' := by
    have hs := QUT1Ref.atomSupp_of_wellFormed (wf_full h hϑ hτ hu L j k hk)
    rw [← st_full h hϑ hτ hu L j k hk] at hs
    exact hs
  clos := hcl
  clos' := allClos_of_st_eq (st_full h hϑ hτ hu L j k hk) hcl
  rq := fun e g _ => rq_of_st_eq (st_full h hϑ hτ hu L j k hk) e g

/-- **Every condition of one clock of the full run, from one margin** (`QUGSep.CClockG`, i.e.
`QPLR.CClock` with `step` as `StepRest`): at clock `k ≤ j`, from `AllClos (Km k) (K k)` on the
actual state. -/
theorem cClockG_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {ω : Disorder}
    (hu : AJGood.UnitBox ω) (L j k : ℕ) (hk : k ≤ j) {Kf Kmf : ℕ → Finset (Fin L)}
    (hcl : QLShell.AllClos (Kmf k) (Kf k) (RF T F γ L ω j k).Y) :
    QUGSep.CClockG T.fp (wpar T F γ ω) (F.D L) ω 0 (Y0F T F γ L ω) (HF F γ L ω j) Kf Kmf k where
  pass :=
    { lg := lg_full h hϑ hτ hu L j k hk (Kmf k)
      nearC := nearC_full h hϑ hτ hu L j k hk hcl
      nearF := by
        refine nearOK_stripW.1 ?_
        rw [stripW_full h hϑ hτ hu L j k hk]
        exact nearOK_stripW.2 (nearC_full h hϑ hτ hu L j k hk hcl)
      val := val_full h hϑ hτ hu L j k hk hcl }
  interC := interC_full h hϑ hτ hu L j k hk
  interF := interF_full h hϑ hτ hu L j k hk
  rest := stepRest_full h hϑ hτ hfp hu L j k hk

/-- **The full side of `QUGSep.TwoRunsG` from the box conditions and one margin per clock.** -/
theorem cRunCG_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {ω : Disorder}
    (hu : AJGood.UnitBox ω) (L j : ℕ) {Kf Kmf : ℕ → Finset (Fin L)} (hmK : ∀ k, Kmf k ⊆ Kf k)
    (hKm1 : ∀ k, Kf (k + 1) ⊆ Kmf k)
    (hcl : ∀ k < j + 1, QLShell.AllClos (Kmf k) (Kf k) (RF T F γ L ω j k).Y) :
    QUGSep.CRunCG T.fp (wpar T F γ ω) (F.D L) ω 0 (Y0F T F γ L ω) (HF F γ L ω j) Kf Kmf (j + 1) :=
  ⟨hmK, hKm1, fun k hk => cClockG_full h hϑ hτ hfp hu L j k (Nat.lt_succ_iff.1 hk) (hcl k hk)⟩

/-- **On the full side Lemma RL (iv) between the completed and the formal run holds for every
box** (`QPLR.locC`'s conclusion without `CRun`), at every clock `k ≤ j`. -/
theorem locC_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) (Kk : Finset (Fin L)) :
    LocEq Kk (RF T F γ L ω j k).Y (ZF T F γ L ω j k) :=
  locEq_of_stripW_eq (stripW_full h hϑ hτ hu L j k hk).symm Kk

/-- **The same after the pass** (`QPLR.midC`'s conclusion without `CRun`). -/
theorem midC_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    (L j k : ℕ) (hk : k ≤ j) (Km : Finset (Fin L)) :
    LocEq Km (FC.wPassC T.fp (wpar T F γ ω) (RF T F γ L ω j k))
      (I1JPass.gpassF (wpar T F γ ω).P (ZF T F γ L ω j k)) :=
  locEq_of_stripW_eq (stripW_mid_full h hϑ hτ hu L j k hk).symm Km

end Full

end QULg
