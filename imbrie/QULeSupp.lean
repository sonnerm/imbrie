import imbrie.QULeAsg
import imbrie.PPDefs
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1QRel
import imbrie.QPT1Def

/-! # QULeSupp · the operator-support invariants along the formal run `opRunF` (worker QULe)

Round of 2026-12-07 19:00, item 3 (root locality), row `QULe`; log `QU_LE_log.md`.

The fields `aop`, `pop` of `QUGSep.AsgSt` on the FORMAL state `gpassF (opRunF k)` are statements on
operators (an atom acts on its support `aSupp`, a pending record on `pSupp`). Upstream carries the support
invariant only along the completed run (GF SP2: `GF.SP2.runSC_upto`, `QUDRSupp.atomSupp_wRunC`). Here it is
carried along the formal run with the same lemmas, against the completed run's register:

* `SuppF X F`: T7's `I1MPass.SInv`, (X2), (F-a), W12, `TabCoh` and `QUDRSupp.TabSupp` (the fields of SP2's
  `RunSC`, plus `TabSupp`);
* **the formal pass** (`suppF_gpassF`): the rule's primitives are `PrimOK` (`primOK_rule`: the rule's
  split `pinch F` is diagonal and supported where `F` is; its shells are PV shells on their bookings), so
  `GF.SP2.sinv_cpassC` etc. apply with **no split hypothesis** (on the completed run SP2 needs
  `SplitDiagC`);
* **the formal step** (`suppF_step`): T3's (BL), (BS) from T5's `OpH` on the formal intermediate state.
  Its support clauses come from `SuppF`; its metadata clauses (P2), (A2), (G4) are the completed state's
  (`GF.orig_wRunC`, `GF.a2_of_admC`, `GF.g4_wRunC`), carried by the run-level roster identity
  (`opM_rIso`, `QULe.sameRoster_run`); (A0) is the history's; finiteness from per-grade finiteness;
* `fZ_succ_st`: the formal state of clock `j + 1` is `I1OpStep.opStep` of the formal intermediate state with
  the completed run's register (start at PX clock `1`, sorted history);
* **`suppF_run`**: `SuppF` and `PCoh` at every clock of `opRunF`, at an `AdmC` history from a metadata and
  support start (`GF.StartM`, `GF.StartS`), `Sched`, `Valid`;
* **`aop_pop_formal`**, **`aop_pop_runT`**: the fields `aop`, `pop` of `CClockF.st'` at every clock (at a
  row witness from `LegalRunHyp`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULe

open ImbrieModel PP PX PX.PW PX.RS PX.FC
open I1RLDefs I1OpStep I1OpRun I1WRun I1QRel QPT1Def

variable {L : ℕ}

/-! ## 1. The rule's primitives -/

/-- **The rule's primitives are `PrimOK`** on every state whose records and positive atoms have T7's
pass supports: the split `pinch F` is diagonal and acts where `F` acts; the shells are the rule's PV
shells, on their shell bookings, commuting with the diagonal operators that commute entrywise with
`g^off`. -/
theorem primOK_rule (P : Params) {X : State L} (hX : I1MSupp.PassSupp X) :
    I1MSupp.PrimOK X (I1WPass.rulePrim P X) where
  gd_supp i h := by
    show MFI.SupportedOn _ (Matrix.diagonal (X.ord.entry i).op.diag)
    exact CrowdedRun.diagonal_supported h
  gd_diag _ := Matrix.isDiag_diagonal _
  A_supp i t ht := I1MSupp.A_supp P t (hX.ord i).2 (hX.ord i).1 (I1MSupp.conns_ival hX ht)
  A_comm i t _ hd h := PX.ShellA.commute_of_EC hd (PX.ShellA.EC_A P X i t h)

/-! ## 2. The support invariant of a state with a register -/

/-- **The support facts of a state against a register**: the fields of GF SP2's `RunSC` and
`QUDRSupp.TabSupp`. -/
structure SuppF (X : State L) (F : PP.Reg) : Prop where
  s : I1MPass.SInv X
  x2 : I1MStep.X2 X F
  FA : I1VFrame.FA X
  herm : I1WHerm.HermSt X
  tab : I1TCover.TabCoh X F
  ts : QUDRSupp.TabSupp X

/-- **The formal pass keeps `SuppF`** (no split hypothesis). -/
theorem suppF_gpassF (P : Params) {Y : GState L} {F : PP.Reg} (h : SuppF Y.st F) :
    SuppF (I1JPass.gpassF P Y).st F := by
  have e : I1JPass.gpassF P Y =
      FC.cpassC P Y (I1WPass.rulePrim P Y.st) (I1JPass.IsLongF P Y.st) :=
    (FC.cpassC_rulePrim P Y _).symm
  rw [e]
  have hπ := primOK_rule P h.s.passSupp
  exact ⟨GF.SP2.sinv_cpassC P Y (I1WPass.rulePrim P Y.st) (I1JPass.IsLongF P Y.st) hπ h.s,
    GF.SP2.x2_cpassC P Y (I1WPass.rulePrim P Y.st) (I1JPass.IsLongF P Y.st) F h.x2,
    GF.SP2.FA_cpassC P Y (I1WPass.rulePrim P Y.st) (I1JPass.IsLongF P Y.st) h.FA,
    GF.SP2.herm_cpassC P Y (I1WPass.rulePrim P Y.st) (I1JPass.IsLongF P Y.st) h.herm
      (fun i => PX.WeakA.pinch_herm (h.herm.ord i)),
    FC.tabCoh_cpassC P (I1WPass.rulePrim P Y.st) (I1JPass.IsLongF P Y.st) h.tab,
    QUDRSupp.tabSupp_cpassC P Y (I1WPass.rulePrim P Y.st) (I1JPass.IsLongF P Y.st) h.ts⟩

/-- The metadata clauses of T5's `OpH` at one clock: (P2) nonempty origins, (A2), (G4). -/
structure OpM (W : WPar) (Z : GState L) (bs : List (Iv × Iv × Iv)) : Prop where
  orig : ∀ q, (Z.ori q).I.Nonempty
  A2 : ∀ τ : TIx L bs, asgSites Z (tB τ) ⊆ clip L (I1VCompose.tS τ)
  G4 : ∀ (τ : TIx L bs) (q : Z.st.pend.idx), AsgPend W.P Z (tC τ) q →
    Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L (tB τ)

/-- **`OpH` from the supports, the metadata clauses, (A0) and per-grade finiteness.** -/
theorem opH_of {W : WPar} {Z : GState L} {F : PP.Reg} {bs : List (Iv × Iv × Iv)}
    (hCB : ∀ q ∈ bs, q.1.Sub q.2.1) (hZ : SuppF Z.st F) (hM : OpM W Z bs)
    (hgf : I1QPass.PendGF Z.st) : I1TAdmOp.OpH W Z F bs where
  CB := hCB
  suppA := fun j ht => I1MPass.suppA_of hZ.s j ht
  suppT := hZ.x2
  suppP := fun q => I1MPass.suppP_of hZ.s q
  orig := hM.orig
  A2 := hM.A2
  G4 := hM.G4
  pendFin := fun _ => by
    have hfin : {q | (Z.st.pend.entry q).grade < W.P.b Z.st.k}.Finite := by
      have e : {q | (Z.st.pend.entry q).grade < W.P.b Z.st.k} =
          ⋃ p ∈ Finset.range (W.P.b Z.st.k), {q | (Z.st.pend.entry q).grade = p} := by
        ext q
        simp
      rw [e]
      exact Set.Finite.biUnion (Finset.finite_toSet _) fun p _ => hgf p
    exact hfin.subset fun q hq => hq.1.1

/-- **The strong step keeps `SuppF` and `PCoh`**, from `OpH` on the intermediate state, the register
clauses (`ClockH`, disjoint cells after the commits) and `PCoh` before the step (the argument of
`GF.SP2.runSC_succ` and `QUDRSupp.tabSupp_succ`, for any intermediate state). -/
theorem suppF_step {W : WPar} (D : Diag L) {Z : GState L} {F : PP.Reg} {c : PP.StepCfg}
    {bs : List (Iv × Iv × Iv)} (hZ : SuppF Z.st F) (hpc : PCoh Z.st F) (hC : I1TStep.ClockH F bs)
    (hd' : (commitBs c F bs).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hO : I1TAdmOp.OpH W Z F bs) :
    SuppF (I1OpStep.opStep W.P D c Z F bs).1.st (cc (commitBs c F bs)) ∧
      PCoh (I1OpStep.opStep W.P D c Z F bs).1.st (cc (commitBs c F bs)) := by
  have hcell := I1TAdm.cellS_of (L := L) (c := c) hC hd'
  have hloc := I1TAdmOp.birthLoc_of hC hZ.tab hO hcell
  have hsep := I1TAdmOp.birthSep_of hC hZ.tab hO (fun k => hZ.s.diag k) hcell
  have hPO : I1TAdm.PartOK Z.st F := fun c' => by
    rcases hb : Z.st.isPart c' with _ | _
    · obtain ⟨i, hi, -⟩ := hpc.free c' hb
      exact Or.inr ⟨i, hi⟩
    · obtain ⟨d, hd, he⟩ := hpc.stored c' hb
      exact Or.inl ⟨d, hd, he⟩
  have hco := I1TAdm.coarsen_of (Z := Z) (c := c) (bs := bs) hPO hd'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, GF.pcoh_opStep W.P D c Z F bs hd'⟩
  · exact I1MStep.sinv_step W.P D Z _ bs hZ.s hZ.herm hloc hsep hco
  · exact I1MStep.x2_opStep W.P D _ _ _ _ hZ.x2 hZ.tab hC hloc hsep hcell
  · exact I1VFrame.FA_opStep W.P D Z bs _ _ hZ.FA hloc
  · exact I1WHerm.herm_out _ hZ.herm
  · exact I1TStep.tabCoh_opStep D hZ.tab hC
  · exact QUDRSupp.tabSupp_step W.P D Z _ bs hZ.ts hloc hsep

/-! ## 3. The metadata clauses are carried by a renaming -/

theorem isTable_rIso {Y Y' : GState L} (e : RIso Y Y') (j : Y.st.aIdx) :
    (Y'.st.atom (e.ea j)).IsTable ↔ (Y.st.atom j).IsTable := by
  have h := (rAtomMeta e j).1
  show (∃ K ρ, (Y'.st.atom (e.ea j)).kind = .table K ρ) ↔ ∃ K ρ, (Y.st.atom j).kind = .table K ρ
  generalize (Y'.st.atom (e.ea j)).kind = k' at h ⊢
  generalize (Y.st.atom j).kind = k at h ⊢
  cases k <;> cases k' <;> simp_all [I1ZDefs.eraseρ]

/-- **The sites of the assigned bare and positive atoms are carried by a renaming.** -/
theorem asgSites_rIso {Y Y' : GState L} (e : RIso Y Y') (B : Iv) : asgSites Y' B = asgSites Y B := by
  ext y
  simp only [asgSites, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j', ⟨ha, hnt⟩, hy⟩
    obtain ⟨j, rfl⟩ := e.ea.surjective j'
    refine ⟨j, ⟨(asgAtom_rIso e B j).1 ha, fun ht => hnt ((isTable_rIso e j).2 ht)⟩, ?_⟩
    rw [← (rAtomMeta e j).2]
    exact hy
  · rintro ⟨j, ⟨ha, hnt⟩, hy⟩
    refine ⟨e.ea j, ⟨(asgAtom_rIso e B j).2 ha, fun ht => hnt ((isTable_rIso e j).1 ht)⟩, ?_⟩
    rw [(rAtomMeta e j).2]
    exact hy

/-- **The metadata clauses of `OpH` are carried by a renaming.** -/
theorem opM_rIso {W : WPar} {Z Z' : GState L} {bs : List (Iv × Iv × Iv)} (e : RIso Z Z')
    (h : OpM W Z bs) : OpM W Z' bs where
  orig q' := by
    obtain ⟨q, rfl⟩ := e.ep.surjective q'
    rw [rOri e q]
    exact h.orig q
  A2 τ := by
    rw [asgSites_rIso e]
    exact h.A2 τ
  G4 τ q' hq' := by
    obtain ⟨q, rfl⟩ := e.ep.surjective q'
    rw [(rPendBook e q).2]
    exact h.G4 τ q ((asgPend_rIso e rfl (tC τ) q).1 hq')

/-! ## 4. Along the formal run -/

/-- The stripped output of `FH.opData` at the cells of a register is the one of `stepData`. -/
theorem stripW_opData (P : Params) (D : Diag L) (Z : GState L) (bs : List (Iv × Iv × Iv))
    (R : PP.Reg) :
    FH.stripW (FH.opData P D Z bs (FH.Reg.cc R) R).out = FH.stripW (stepData P D Z R bs).out := rfl

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **The formal state of clock `j + 1`** is the strong step `I1OpStep.opStep` of the formal intermediate
state with the completed run's register (start at PX clock `1`, sorted history). -/
theorem fZ_succ_st (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (j : ℕ) :
    (QPLR.fZ W D Y0 F0 H (j + 1)).st =
      (I1OpStep.opStep W.P D (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
        (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
        (birthsAt H j)).1.st := by
  have hR := QPLR.wRunC_cc par W D ω o Y0 F0 H hk hs (j + 1)
  have e1 : QPLR.fZ W D Y0 F0 H (j + 1) =
      FH.stripW (FH.opData W.P D (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (FH.Hist.trips H j)
        (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
        (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)).toReg).out := rfl
  rw [e1, ← hR, FH.strip_opData W.P D _ _ _ _ (wRunC par W D ω o Y0 F0 H (j + 1)).F,
    stripW_opData]
  rfl

/-- The metadata clauses of `OpH` on the completed state after the pass of clock `j`. -/
theorem opM_wRunC (hA : GF.AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : GF.StartM W.P Y0 F0) (j : ℕ) :
    OpM W (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (birthsAt H j) := by
  have hH := (GF.adm_of_admC hA).1
  exact ⟨GF.orig_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j, GF.a2_of_admC hA j,
    GF.g4_wRunC (par := par) (D := D) (ω := ω) (o := o) hS hP hH hs j⟩

/-- **The support invariant at every clock of the formal run** `opRunF`, against the completed run's
register: an `AdmC` history (for (A2), (G4) through the completed run and the roster identity), `Sched`,
`Valid`, the metadata start `StartM` and the support start `StartS`. No split hypothesis. -/
theorem suppF_run (hA : GF.AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : GF.StartM W.P Y0 F0) (h0 : GF.StartS Y0) :
    ∀ j, SuppF (QPLR.fZ W D Y0 F0 H j).st (wRunC par W D ω o Y0 F0 H j).F ∧
      PCoh (QPLR.fZ W D Y0 F0 H j).st (wRunC par W D ω o Y0 F0 H j).F := by
  have hH := (GF.adm_of_admC hA).1
  intro j
  induction j with
  | zero =>
    have hc : (wRunC par W D ω o Y0 F0 H 0).F.cores = [] := by
      show (cc F0).cores = []
      rw [hs.reg]
      rfl
    refine ⟨⟨h0.s, fun j K ρ hk => absurd ⟨K, ρ, hk⟩ (h0.notab j), h0.FA, h0.herm, ⟨?_, ?_, ?_⟩,
      fun k hk => absurd hk (h0.notab k)⟩, hs.pcoh⟩
    · intro j K ρ hk
      exact absurd ⟨K, ρ, hk⟩ (h0.notab j)
    · intro Pc hPc
      rw [hc] at hPc
      exact absurd hPc List.not_mem_nil
    · intro j _ K hj
      obtain ⟨ρ, hρ⟩ := hj
      exact absurd ⟨K, ρ, hρ⟩ (h0.notab j)
  | succ j ih =>
    obtain ⟨e⟩ := (sameRoster_run (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0)
      (F0 := F0) (H := H) hs.k hH.1 hP hs.roster.st.pendGF j).2
    have hZ := suppF_gpassF W.P ih.1
    have hgfZ : I1QPass.PendGF (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st :=
      I1JIso.pendGF_gpassF hP _ (I1JRun.pendGF_runF hP D _ Y0 _ H hs.roster.st.pendGF j)
    have hO : I1TAdmOp.OpH W (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j))
        (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j) :=
      opH_of (GF.CB_of_admC hA j) hZ (opM_rIso e (opM_wRunC hA hS hP hs j)) hgfZ
    have hC : I1TStep.ClockH (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j) :=
      GF.SP2.clockH_wRunC hH hs j
    have hd' := GF.SP2.cells_succ (par := par) (D := D) (ω := ω) (o := o) hH hs j
    have hpc : PCoh (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st (wRunC par W D ω o Y0 F0 H j).F :=
      ⟨ih.2.stored, ih.2.free⟩
    have hst := suppF_step D hZ hpc hC hd' hO
    rw [fZ_succ_st (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0) (F0 := F0) (H := H)
      hs.k hH.1 j]
    exact hst

/-- **`aop`, `pop` on the formal state after the pass, at every clock.** -/
theorem aop_pop_formal (hA : GF.AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : GF.StartM W.P Y0 F0) (h0 : GF.StartS Y0) (k : ℕ) :
    (∀ j, MFI.SupportedOn (aSupp (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)) j)
        ((I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)).st.atom j).op) ∧
      ∀ q, MFI.SupportedOn (pSupp (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)) q)
        ((I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)).st.pend.entry q).op := by
  have hZ := suppF_gpassF W.P (suppF_run hA hS hP hs h0 k).1
  refine ⟨fun j => (QUDRSupp.atomSupp_of hZ.s hZ.ts j).mono Finset.subset_union_left, fun q => ?_⟩
  exact (hZ.s.pend q).1.mono fun y hy =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hy))

end Run

/-- **The fields `aop`, `pop` of `CClockF.st'` at a row witness**, at every clock, from `LegalRunHyp`. -/
theorem aop_pop_runT {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : QPRLT1.RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    (∀ i, MFI.SupportedOn (aSupp (I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
          (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)) i)
        ((I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
          (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)).st.atom i).op) ∧
      ∀ q, MFI.SupportedOn (pSupp (I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
          (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)) q)
        ((I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
          (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)).st.pend.entry q).op := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, hS, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  exact aop_pop_formal hA hS hP (GF.startM_fstartY hY 0 L (F.plus L))
    (GF.startS_fstartY hY 0 L (F.plus L)) k

end QULe
