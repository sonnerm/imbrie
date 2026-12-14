import imbrie.QUT1Ref
import imbrie.GFJI
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUDRSupp · M3: every atom is supported on its booking, at every clock of the completed run

Round QA against upstream, prefix `QUDR` (goal 13: lemmas M3 and M4 of the field `dr`). Log:
`QU_DR_log.md`.

`QUT1Ref.AtomSupp X` (every atom of `X` is supported on the physical sites of its booking) is the
only hypothesis of `QUT1Ref.Fr''_eq_Fe`, which identifies the row function `Fr''` on `Dr''` with the
one formula `Fe = E_ref(labL u_Q) − E_ref(labL v_Q)` (no choice of a principal). It is also the field
`supp` of `QURLNear.RelLocT1`. Upstream's support invariant `I1MPass.SInv` (carried along `wRunC` by
GF's SP2, `GF.runS_wRunC`) covers bare and positive atoms but says of a table only that it lies in
*some* cell. This file adds the missing clause for tables and carries it along the run.

* `TabSupp X`: every table is supported on the physical sites of its booking;
  `atomSupp_of : SInv X → TabSupp X → AtomSupp X`.
* the completed pass keeps `TabSupp` (`tabSupp_cpassC`: the pass adds positive atoms only and keeps
  the partition), for every primitive and refusal predicate;
* the birth step keeps `TabSupp` under T3's (BL), (BS) (`tabSupp_step`: an unassigned table is
  rebooked onto a coarser partition; a new table `T A_τ T*` lies in its new cell, the argument of
  `I1MStep.sinv_step`);
* along `wRunC` at an `AdmC` history (`tabSupp_wRunC`, **`atomSupp_wRunC`**, `atomSupp_wPassC`):
  GF SP2's hypotheses, the step conditions (BL), (BS) re-derived at each clock as in
  `GF.SP2.runSC_succ`;
* at the canonical start with the sample's own mask (**`atomSupp_canon`**): only the parameter
  hypotheses of GF's joint induction (`HypY`, `Sched`, `Valid`, `ϑ`, `ε ≥ 0`): `SplitDiagC` comes from
  `GF.gd_diag_fstartY`;
* for the family's run `runT` (**`atomSupp_runT`**) from `LegalRunHyp (F.P γ)` and a unit sample with
  its own mask; at a row witness (**`supp_rowWit`**);
* for the local run of a row at an input `x` of `Dr`, `unitBox_ofBox` and `LocalCanon`: the local mask
  `maskL e r` is the local sample's own mask, and the local history `decH r.1` is `AdmC` for the local
  run. Neither is a clause of `Dr''` (log §2: the collar site `lo e` is hard in `maskL` and
  unconstrained in the product domain; admissibility of the local history is a locality statement).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUDRSupp

open MBL ImbrieModel PX PX.PW PX.RS PX.FC PX.GF I1OpStep I1WRun QPRun QPT1Def QPT1Price QPRLT1
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## 1. Tables on their bookings -/

/-- **Every table is supported on the physical sites of its booking** (the clause of `AtomSupp` that
`I1MPass.SInv` does not carry: `SInv.table` gives *some* cell only). -/
def TabSupp (X : State L) : Prop :=
  ∀ j, (X.atom j).IsTable → MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op

/-- **`SInv` and `TabSupp` give `AtomSupp`**: bare atoms lie on their sites inside their booking,
positive atoms on their booking (`SInv`), tables on their booking (`TabSupp`). -/
theorem atomSupp_of {X : State L} (hs : I1MPass.SInv X) (ht : TabSupp X) : QUT1Ref.AtomSupp X := by
  intro j
  rcases hk : (X.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · exact (hs.bare j src hk).1.mono (hs.bare j src hk).2
  · exact (hs.pos j ⟨p, x, α, I0, hk⟩).1
  · exact ht j ⟨K, ρ, hk⟩

/-! ## 2. The completed pass and the birth step -/

/-- The pass state with any primitives and refusal predicate keeps `TabSupp`: old atoms and the
partition are unchanged, the new atoms are positive. -/
theorem tabSupp_wstateZ (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)
    (h : TabSupp X) : TabSupp (FC.wstateZ P X π lng) := by
  rintro (j | i) ht
  · exact h j ht
  · obtain ⟨K, ρ, hk⟩ := ht
    change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
    cases hk

/-- **The completed pass keeps `TabSupp`** (every primitive `π`, every refusal `lng`). -/
theorem tabSupp_cpassC (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) (h : TabSupp Y.st) : TabSupp (FC.cpassC P Y π lng).st :=
  tabSupp_wstateZ P Y.st π lng h

/-- **The birth step keeps `TabSupp`** under T3's (BL), (BS): an unassigned table keeps its operator
and is rebooked onto the coarser partition (its physical sites only grow); a new table `T A_τ T*`
is supported on its new cell `{c_τ}` (`I1VFrame.Atab_eq`, (BL), `I1MStep.conj_Tall_supp`). -/
theorem tabSupp_step (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : TabSupp Z.st)
    (hl : I1VFrame.BirthLoc P Z R' bs) (hs : I1VFrame.BirthSep P Z R' bs) :
    TabSupp (stepData P D Z R' bs).out.st := by
  rintro (j | τ) ht
  · exact (h j.1 ht).mono (Z.st.part.phys_subset_rebook _ _)
  · have hA : MFI.SupportedOn ((sPart L R').phys {sCell R' bs τ})
        ((stepData P D Z R' bs).Atab τ) := by
      rw [Partition.phys_singleton, I1VFrame.Atab_eq P D Z R' bs hs τ]
      exact (hl τ).2
    exact I1MStep.conj_Tall_supp P D Z R' bs hl {sCell R' bs τ} hA

/-! ## 3. Along the completed run at an admissible history -/

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- One clock: the step conditions (BL), (BS) at clock `j` are re-derived as in `GF.SP2.runSC_succ`
(from `AdmC` through `OpH`, (G1) and the new cells being the guards). -/
theorem tabSupp_succ (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) {j : ℕ} (hR : SP2.RunSC par W D ω o Y0 F0 H j)
    (hD : SP2.diagC par W D ω o Y0 F0 H j) (hT : TabSupp (wRunC par W D ω o Y0 F0 H j).Y.st) :
    TabSupp (wRunC par W D ω o Y0 F0 H (j + 1)).Y.st := by
  have hH := (adm_of_admC hA).1
  have hZ := SP2.pass_wRunC hH hs hR hD
  have hO := opH_wRunC hA hS hP hs j (SP2.suppC_of hZ)
  set x := wRunC par W D ω o Y0 F0 H j with hx
  have hC : I1TStep.ClockH x.F (I1OpRun.birthsAt H j) := SP2.clockH_wRunC hH hs j
  have hd' := SP2.cells_succ (par := par) (D := D) (ω := ω) (o := o) hH hs j
  have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hC hd'
  have hloc := I1TAdmOp.birthLoc_of hC hZ.tab hO hcell
  have hsep := I1TAdmOp.birthSep_of hC hZ.tab hO (fun k => hZ.s.diag k) hcell
  have hTp : TabSupp (wPassC par W x).st := tabSupp_cpassC _ _ _ _ hT
  exact tabSupp_step W.P D (wPassC par W x) _ (I1OpRun.birthsAt H j) hTp hloc hsep

/-- **`TabSupp` at every clock `≤ N`** (GF SP2's hypotheses; the start has no table). -/
theorem tabSupp_wRunC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (N : ℕ)
    (hD : ∀ j < N, SplitDiagC par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, TabSupp (wRunC par W D ω o Y0 F0 H j).Y.st := by
  have hR := SP2.runSC_upto hA hS hP hs h0.s h0.FA h0.herm h0.notab N hD
  intro j
  induction j with
  | zero =>
    intro _ k hk
    exact absurd hk (h0.notab k)
  | succ j ih =>
    intro hj
    exact tabSupp_succ hA hS hP hs (hR j (by omega)) (hD j (by omega)) (ih (by omega))

/-- **`AtomSupp` at every clock `≤ N` of `wRunC`** (before the pass), at an `AdmC` history, under GF
SP2's hypotheses. -/
theorem atomSupp_wRunC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (N : ℕ)
    (hD : ∀ j < N, SplitDiagC par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, QUT1Ref.AtomSupp (wRunC par W D ω o Y0 F0 H j).Y.st := fun j hj =>
  atomSupp_of (SP2.runSC_upto hA hS hP hs h0.s h0.FA h0.herm h0.notab N hD j hj).s
    (tabSupp_wRunC hA hS hP hs h0 N hD j hj)

/-- **`AtomSupp` after the completed pass** at every clock `≤ N`. -/
theorem atomSupp_wPassC (hA : AdmC par W D ω o Y0 F0 H) (hS : Sched W.P W.par) (hP : W.P.Valid)
    (hs : StartM W.P Y0 F0) (h0 : StartS Y0) (N : ℕ)
    (hD : ∀ j ≤ N, SplitDiagC par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, QUT1Ref.AtomSupp (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st := by
  intro j hj
  have hR := SP2.runSC_upto hA hS hP hs h0.s h0.FA h0.herm h0.notab N (fun i hi => hD i hi.le) j hj
  have hZ := SP2.pass_wRunC (adm_of_admC hA).1 hs hR (hD j hj)
  exact atomSupp_of hZ.s (tabSupp_cpassC _ _ _ _
    (tabSupp_wRunC hA hS hP hs h0 N (fun i hi => hD i hi.le) j hj))

end Run

/-! ## 4. At the canonical start: parameter hypotheses only -/

/-- **`AtomSupp` at every clock of `wRunC` from the canonical start at the sample's own mask**, before
and after the pass, for every `AdmC` history, under the parameter hypotheses of GF's joint induction
only (`SplitDiagC` from `GF.gd_diag_fstartY`, the start from `startM_fstartY`, `startS_fstartY`). -/
theorem atomSupp_canon {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {H : I1Hist.Hist} {rp : PP.RegParams} {n : Numerics} {C : ℝ} (plus : Config L)
    (hY : HypY W.P rp n C ω)
    (hA : AdmC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H)
    (hS : Sched W.P W.par) (hP : W.P.Valid) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (j : ℕ) :
    QUT1Ref.AtomSupp
        (wRunC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus) I1Geom.reg0 H j).Y.st ∧
      QUT1Ref.AtomSupp
        (wPassC par W (wRunC par W D ω o (fstartY W.P n (SB.mask n ω) ω o L plus)
          I1Geom.reg0 H j)).st := by
  have hD := gd_diag_fstartY plus hY hA hS hP hϑ hε
  have hs := startM_fstartY hY o L plus
  have h0 := startS_fstartY hY o L plus
  exact ⟨atomSupp_wRunC hA hS hP hs h0 j (fun i _ => hD i) j le_rfl,
    atomSupp_wPassC hA hS hP hs h0 j (fun i _ => hD i) j le_rfl⟩

/-! ## 5. The family's run, a row witness, the local run of a row -/

/-- The parameter hypotheses of the joint induction at the family's window `F.Pr γ ω`, from
`LegalRunHyp (F.P γ)` and a unit sample. -/
theorem hyp_pr {F : RuleFam} {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {ω : Disorder} (hu : AJGood.UnitBox ω) :
    HypY (F.Pr γ ω) F.par (F.n γ) Cc ω ∧ Sched (F.Pr γ ω) F.par ∧ (F.Pr γ ω).Valid ∧
      0 ≤ (F.Pr γ ω).ε :=
  ⟨hypY_withRq F.bp 0 (hL.hypY hu), PX.SJ.withRq_sched F.bp (F.P γ) ω 0 hL.sched,
    PX.SJ.withRq_valid F.bp (F.P γ) ω 0 hL.valid, hL.valid.ε_pos.le⟩

/-- **`AtomSupp` along the family's completed run `runT`** at a unit sample whose own mask is the run's
mask, for an `AdmC` history: every clock, before and after the pass. -/
theorem atomSupp_runT {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {ω : Disorder}
    {μ : ℤ → Bool} {H : I1Hist.Hist} (hu : AJGood.UnitBox ω) (hμ : SB.mask (F.n γ) ω = μ)
    (hA : AdmC par' (WT F par' γ ω) (F.D L) ω 0 (fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H) (j : ℕ) :
    QUT1Ref.AtomSupp (runT F par' γ L ω μ H j).Y.st ∧
      QUT1Ref.AtomSupp (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H j)).st := by
  subst hμ
  obtain ⟨hY, hS, hP, hε⟩ := hyp_pr hL hu
  exact atomSupp_canon (W := WT F par' γ ω) (F.plus L) hY hA hS hP rfl hε j

/-- **At a row witness, every state of the witness's run has `AtomSupp`** (every clock, before and
after the pass): `RowWit` carries the unit sample, the mask domain and `AdmC`. -/
theorem supp_rowWit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    QUT1Ref.AtomSupp (runT F par' γ L ω μ H k).Y.st ∧
      QUT1Ref.AtomSupp (wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)).st := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  exact atomSupp_runT hL hu hμ hA k

/-- A point of `Dr` gives a unit local sample (inside `box e` by `Dr`, `(0, 1, 0)` outside). -/
theorem unitBox_ofBox {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
    {r : RowKey} {x : coords e → ℝ}
    (hx : x ∈ Dr F par' γ L e r) : AJGood.UnitBox (ofBox e x) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · by_cases hz : z ∈ CD.box e
    · exact (hx.1 z hz).2.1
    · simp [ofBox, QPT2Cat.ofSample, transverse, hz]
  · by_cases hz : z ∈ CD.box e
    · exact (hx.1 z hz).1
    · simp [ofBox, QPT2Cat.ofSample, field, hz]
  · by_cases hz : z ∈ CD.box e
    · exact (hx.1 z hz).2.2
    · simp [ofBox, QPT2Cat.ofSample, bond, hz]

/-- **The local run of a row at `x` is a canonical admissible run**: its mask `maskL e r` is the local
sample's own mask, and its history `decH r.1` is `AdmC` for it. Not a clause of `Dr''` (log §2). -/
structure LocalCanon (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey) (x : coords e → ℝ) : Prop where
  mask : SB.mask (F.n γ) (ofBox e x) = maskL e r
  adm : AdmC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
    (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
    (decH r.1)

end QUDRSupp
