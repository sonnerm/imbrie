import imbrie.QUGSepT1
import imbrie.QUDRSupp
import imbrie.PPDefs
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun

/-! # QUGSepWit · the state fields of `GuardSep` on the witness's completed run (worker QUGSep)

Round QA against upstream; log `QU_GSEP_log.md`.

At an `AdmC` history from a support start (GF SP2's hypotheses), at every clock `k` of `wRunC`, on the
state `Z_k` after the completed pass:

* two metadata invariants, carried along the run (`posIn_wRunC`, `tabBook_wRunC`):
  `PosIn`: a positive atom's anchor and `I⁰` lie in its booking (created so by `promote`, and a booking
  only grows under `rebook`); `TabBook`: a table's core and booking lie in one stored cell of the
  register (created on its guard, `I1TAdm.cellS_of`; rebooked onto the stored cell containing the old one,
  `I1TAdm.commitBs_cells_sub`);
* **`asgSt_wPassC`**: the three state fields of `QPRLV2.GuardSep` on `Z_k` at the births of clock `k`:
  `asg` from (A2) (`GF.a2_of_admC`), (A2′) (the guard a union of cells), (G4) (`GF.g4_wRunC`), (P2), `PosIn`,
  `TabBook` and the pending clause `book ⊆ base` of `InterOK` (`QPLR.CClock.interC`); `aop` from
  `AtomSupp` (`QUDRSupp`); `pop` from T7's `SInv`;
* `osup`, `psup` of `Z_k` (`SInv`), hence the completed half of `QUGSep.StepRest` (`stepRestC_wPassC`).

The formal state `gpassF (opRunF k)` of the same clock is not treated here (its assignment reads the
formal run's own roster against guards computed on the completed run). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGSep

open MBL ImbrieModel PP PX PX.PW PX.RS PX.FC I1OpStep I1OpRun I1WRun

variable {L : ℕ}

/-! ## 1. Two metadata invariants -/

/-- **Positive atoms carry their anchor and `I⁰` inside their booking.** -/
def PosIn (X : State L) : Prop :=
  ∀ j p x α I0, (X.atom j).kind = .pos p x α I0 → insert x I0 ⊆ X.part.phys (X.atom j).book

/-- **A table's core and booking lie in one stored cell of the register.** -/
def TabBook (X : State L) (F : PP.Reg) : Prop :=
  ∀ j K ρ, (X.atom j).kind = .table K ρ →
    ∃ d ∈ F.cells, K ⊆ clip L d ∧ X.part.phys (X.atom j).book ⊆ clip L d

theorem posIn_wstateZ (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)
    (h : PosIn X) (hanc : ∀ i, (X.ord.entry i).anchor ∈ X.part.phys (X.ord.entry i).book) :
    PosIn (FC.wstateZ P X π lng) := by
  rintro (j | ⟨i, hi⟩) p x α I0 hk
  · exact h j p x α I0 hk
  · change AtomKind.pos (X.ord.entry i).grade (X.ord.entry i).anchor (X.ord.entry i).weight
      (X.part.phys (X.ord.entry i).book) = AtomKind.pos p x α I0 at hk
    injection hk with h1 h2 h3 h4
    subst h2 h4
    exact Finset.insert_subset (hanc i) subset_rfl

theorem tabBook_wstateZ (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)
    (F : PP.Reg) (h : TabBook X F) : TabBook (FC.wstateZ P X π lng) F := by
  rintro (j | i) K ρ hk
  · exact h j K ρ hk
  · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
    cases hk

theorem posIn_step (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : PosIn Z.st) : PosIn (stepData P D Z R' bs).out.st := by
  rintro (j | τ) p x α I0 hk
  · exact (h j.1 p x α I0 hk).trans (Z.st.part.phys_subset_rebook _ _)
  · change AtomKind.table _ _ = AtomKind.pos p x α I0 at hk
    cases hk

/-- **The step keeps `TabBook`** (new register `cc (commitBs c F bs)` with pairwise disjoint stored
cells, the births of the clock as in `ClockH`). -/
theorem tabBook_step (P : PX.Params) (D : Diag L) (Z : GState L) (F : PP.Reg) (c : PP.StepCfg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hR : I1TStep.ClockH F bs)
    (hd' : (commitBs c F bs).cells.Pairwise (fun c c' => ¬ c.Meets c')) (h : TabBook Z.st F) :
    TabBook (stepData P D Z (cc (commitBs c F bs)) bs).out.st (cc (commitBs c F bs)) := by
  rintro (j | τ) K ρ hk
  · obtain ⟨d, hd, hK, hb⟩ := h j.1 K ρ hk
    obtain ⟨d', hd'm, hsub⟩ := I1TAdm.commitBs_cells_sub c bs F d hd
    refine ⟨d', hd'm, hK.trans (clip_mono hsub), ?_⟩
    intro y hy
    rw [Partition.mem_phys] at hy
    have hy' := (Finset.mem_filter.1 hy).2
    obtain ⟨z, hz⟩ := hy'
    rw [Finset.mem_inter] at hz
    have hzd : z ∈ clip L d' := clip_mono hsub (hb hz.2)
    have e1 := partOf_stored L (commitBs c F bs).cells hd' d' hd'm z hzd
    have e2 : (sPart L (cc (commitBs c F bs))).cellOf z =
        (sPart L (cc (commitBs c F bs))).cellOf y :=
      (sPart L (cc (commitBs c F bs))).cellOf_eq hz.1
    have hy2 := (sPart L (cc (commitBs c F bs))).mem_cellOf y
    change y ∈ (partOf L (commitBs c F bs).cells).cell ((partOf L (commitBs c F bs).cells).cellOf y)
      at hy2
    change (partOf L (commitBs c F bs).cells).cellOf z = (partOf L (commitBs c F bs).cells).cellOf y
      at e2
    rw [← e2, e1] at hy2
    exact hy2
  · change AtomKind.table (clip L (tB τ)) _ = AtomKind.table K ρ at hk
    injection hk with h1 h2
    subst h1
    refine ⟨I1VCompose.tS τ, I1TAdm.guard_mem_commitBs c bs F (I1TAdm.guards_notSub hR) _
      (List.get_mem _ _), clip_mono (hR.BS _ (List.get_mem _ _)), ?_⟩
    change (sPart L (cc (commitBs c F bs))).phys {sCell (cc (commitBs c F bs)) bs τ} ⊆ _
    rw [Partition.phys_singleton, I1TAdm.cellS_of hR hd' τ]

/-! ## 2. Along the completed run -/

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {H : I1Hist.Hist}

theorem posIn_wPassC_of (x : WSt L) (h : PosIn x.Y.st)
    (hanc : ∀ i, (x.Y.st.ord.entry i).anchor ∈ x.Y.st.part.phys (x.Y.st.ord.entry i).book) :
    PosIn (wPassC par W x).st :=
  posIn_wstateZ W.P x.Y.st _ _ h hanc

theorem tabBook_wPassC_of (x : WSt L) (h : TabBook x.Y.st x.F) : TabBook (wPassC par W x).st x.F :=
  tabBook_wstateZ W.P x.Y.st _ _ x.F h

/-- **`PosIn` at every clock of `wRunC`**, before the pass, from `PosIn` at the start. -/
theorem posIn_wRunC (hP : W.P.Valid) (hH : I1Geom.Adm W.par H) (hs : GF.StartM W.P Y0 I1Geom.reg0)
    (h0 : PosIn Y0.st) : ∀ j, PosIn (wRunC par W D ω o Y0 I1Geom.reg0 H j).Y.st := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hM := GF.runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs j
    exact posIn_step W.P D _ _ _ (posIn_wPassC_of _ ih hM.roster.st.ordAnc)

/-- **`TabBook` at every clock of `wRunC`**, before the pass (the start has no table). -/
theorem tabBook_wRunC (hH : I1Geom.Adm W.par H) (hs : GF.StartM W.P Y0 I1Geom.reg0)
    (h0 : ∀ j, ¬ (Y0.st.atom j).IsTable) :
    ∀ j, TabBook (wRunC par W D ω o Y0 I1Geom.reg0 H j).Y.st (wRunC par W D ω o Y0 I1Geom.reg0 H j).F := by
  intro j
  induction j with
  | zero => exact fun k K ρ hk => absurd ⟨K, ρ, hk⟩ (h0 k)
  | succ j ih =>
    exact tabBook_step W.P D _ _ _ (birthsAt H j) (GF.SP2.clockH_wRunC hH hs j)
      (GF.SP2.cells_succ (par := par) (D := D) (ω := ω) (o := o) hH hs j)
      (tabBook_wPassC_of _ ih)

end Run

/-! ## 3. The state fields of `GuardSep` after the completed pass -/

/-- **`AsgIn` from the clause facts at one birth.** -/
theorem asgIn_of {P : Params} {Z : GState L} {F : PP.Reg} {C B S : Iv} (hCB : C.Sub B)
    (hBS : B.Sub S) (hA2 : asgSites Z B ⊆ clip L S) (hU : UnionOfCells F.cells S)
    (hbare : ∀ j src, (Z.st.atom j).kind = .bare src →
      bareSites src ⊆ Z.st.part.phys (Z.st.atom j).book)
    (hpos : PosIn Z.st) (htab : TabBook Z.st F)
    (hG4 : ∀ q, AsgPend P Z C q → Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L B)
    (hp2 : PW.P2 Z) (hbb : ∀ q, (Z.st.pend.entry q).book ⊆ (Z.st.pend.entry q).base) :
    QPGLoc.AsgIn P (clip L S) Z C B := by
  have hBc : clip L B ⊆ clip L S := clip_mono hBS
  have hCc : clip L C ⊆ clip L S := clip_mono (sub_trans' hCB hBS)
  refine ⟨fun j hj => ?_, fun q hq _ => ?_⟩
  · have hbook : ¬ (Z.st.atom j).IsTable → Z.st.part.phys (Z.st.atom j).book ⊆ clip L S := by
      intro hnt
      refine Finset.Subset.trans ?_ hA2
      intro y hy
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hnt⟩, hy⟩
    unfold I1RLDefs.aSupp
    rcases hk : (Z.st.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
    · have hnt : ¬ (Z.st.atom j).IsTable := by
        rintro ⟨K, ρ, hK⟩
        rw [hk] at hK
        cases hK
      refine Finset.union_subset (hbook hnt) ?_
      exact (hbare j src hk).trans (hbook hnt)
    · have hnt : ¬ (Z.st.atom j).IsTable := by
        rintro ⟨K, ρ, hK⟩
        rw [hk] at hK
        cases hK
      exact Finset.union_subset (hbook hnt) ((hpos j p x α I0 hk).trans (hbook hnt))
    · have hj' : (K ∩ clip L B).Nonempty := by
        unfold AsgAtom at hj
        rw [hk] at hj
        exact hj
      obtain ⟨d, hd, hKd, hbd⟩ := htab j K ρ hk
      obtain ⟨y, hy⟩ := hj'
      rw [Finset.mem_inter] at hy
      have hdS : d.Sub S := by
        refine hU d hd ?_
        have h1 := mem_clip.1 (hKd hy.1)
        have h2 := mem_clip.1 (hBc hy.2)
        exact ⟨by omega, by omega⟩
      exact Finset.union_subset (hbd.trans (clip_mono hdS)) (hKd.trans (clip_mono hdS))
  · have hIC : (Z.ori q).I ⊆ clip L C := hq.2.2
    refine ⟨?_, (hp2.ival q).2⟩
    unfold I1RLDefs.pSupp
    refine Finset.insert_subset (hCc (hIC (hp2.anchor q))) (Finset.union_subset
      (Finset.union_subset ?_ ((hG4 q hq).trans hBc)) (hIC.trans hCc))
    exact (Z.st.part.phys_mono (hbb q)).trans ((hG4 q hq).trans hBc)

/-! ## 4. Along the completed run: `AsgSt` and the completed half of `StepRest` -/

/-- **The completed half of `StepRest`**: record supports and the state fields of `GuardSep` on the
completed state. -/
structure StepRestC (P : Params) (Z : GState L) (bs : List (Iv × Iv × Iv)) : Prop where
  osup : ∀ i, MFI.SupportedOn (Z.st.part.phys (Z.st.ord.entry i).book) (Z.st.ord.entry i).op
  psup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op
  st : AsgSt P Z bs

theorem StepRest.of {P : Params} {Z Z' : GState L} {bs : List (Iv × Iv × Iv)} (h : StepRestC P Z bs)
    (h' : AsgSt P Z' bs) : StepRest P Z Z' bs :=
  ⟨h.osup, h.psup, h.st, h'⟩

section RunAsg
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {H : I1Hist.Hist}

/-- **The completed half of `StepRest` at clock `k` of `wRunC`** at an `AdmC` history from a support
start with `PosIn`, under GF SP2's `SplitDiagC`; the pending clause `book ⊆ base` (`InterOK`) as input. -/
theorem stepRestC_wPassC (hA : GF.AdmC par W D ω o Y0 I1Geom.reg0 H) (hS : Sched W.P W.par)
    (hP : W.P.Valid) (hs : GF.StartM W.P Y0 I1Geom.reg0) (h0 : GF.StartS Y0) (hpos : PosIn Y0.st)
    (hD : ∀ j, GF.SplitDiagC par W D ω o Y0 I1Geom.reg0 H j) (k : ℕ)
    (hbb : ∀ q, ((wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k)).st.pend.entry q).book ⊆
      ((wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k)).st.pend.entry q).base) :
    StepRestC W.P (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k)) (H.trips k) := by
  have hH := (GF.adm_of_admC hA).1
  have hR := GF.SP2.runSC_upto hA hS hP hs h0.s h0.FA h0.herm h0.notab k (fun i _ => hD i) k le_rfl
  have hZ := GF.SP2.pass_wRunC hH hs hR (hD k)
  have hM := GF.runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs k
  have hposZ : PosIn (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k)).st :=
    posIn_wPassC_of _ (posIn_wRunC hP hH hs hpos k) hM.roster.st.ordAnc
  have htabZ : TabBook (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k)).st
      (wRunC par W D ω o Y0 I1Geom.reg0 H k).F :=
    tabBook_wPassC_of _ (tabBook_wRunC hH hs h0.notab k)
  have hAS := QUDRSupp.atomSupp_wPassC hA hS hP hs h0 k (fun i _ => hD i) k le_rfl
  refine ⟨fun i => (hZ.s.ord i).1, fun q => (hZ.s.pend q).1, fun c hc hB => ?_, fun j => ?_,
    fun q => ?_⟩
  · obtain ⟨β, hβ, hk, rfl⟩ := mem_trips hc
    obtain ⟨i, hi⟩ := List.get_of_mem hc
    have hi' : (birthsAt H k).get i = (β.C, β.B, β.S) := hi
    let τ : TIx L (birthsAt H k) := ⟨i, by rw [hi']; exact hB⟩
    have hA2 := GF.a2_of_admC hA k τ
    have hG4 := GF.g4_wRunC (par := par) (D := D) (ω := ω) (o := o) hS hP hH hs k τ
    have eB : tB τ = β.B := by show ((birthsAt H k).get i).2.1 = β.B; rw [hi']
    have eC : tC τ = β.C := by show ((birthsAt H k).get i).1 = β.C; rw [hi']
    have eS : I1VCompose.tS τ = β.S := by show ((birthsAt H k).get i).2.2 = β.S; rw [hi']
    rw [eB, eS] at hA2
    rw [eC, eB] at hG4
    have hU : UnionOfCells (wRunC par W D ω o Y0 I1Geom.reg0 H k).F.cells β.S := by
      rw [hM.F, ← hk]
      exact (hH.2.2 β hβ).guard
    exact asgIn_of (hA.recs β hβ).CB (hA.recs β hβ).BS hA2 hU (fun j src h => (hZ.s.bare j src h).2)
      hposZ htabZ hG4 hM.rosterZ.p2 hbb
  · exact (hAS j).mono Finset.subset_union_left
  · exact (hZ.s.pend q).1.mono fun y hy =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hy))

end RunAsg

/-! ## 5. `PosIn` at the canonical start -/

/-- **The canonical start has `PosIn`**: a positive atom of the start is booked on the buffered visit
`I⁰ = buf(visit)` of the single-site partition, and its anchor is the left end of the visit. -/
theorem posIn_fstartY (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (L : ℕ) (plus : Config L) : PosIn (FC.fstartY P n μ ω o L plus).st := by
  rintro (b | i) p x α I0 hk
  · change AtomKind.bare b = _ at hk
    cases hk
  · change AtomKind.pos _ (I1ZDefs.rlo _ i.1.2) _ (SB.buf _) = AtomKind.pos p x α I0 at hk
    injection hk with h1 h2 h3 h4
    subst h2 h4
    change insert _ (SB.buf _) ⊆ (Partition.single L).phys (SB.buf _)
    rw [phys_single]
    refine Finset.insert_subset ?_ subset_rfl
    have hv : ((I1ZDefs.rlo _ i.1.2).val : ℤ) = (I1ZDefs.posRT _ i.1).visit.lo :=
      I1ZDefs.rlo_val _ i.1.2
    have key : I1ZDefs.rlo _ i.1.2 ∈ (SB.buf (I1ZDefs.posRT _ i.1).visit : Finset (Fin L)) := by
      rw [SB.buf, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold Prefix.InBuffer Birth.Geometry.Ival.hi
      constructor <;> omega
    exact key

end QUGSep
