import imbrie.QULeIso
import imbrie.QUGSepWit
import imbrie.PPDefs
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1QRel
import imbrie.I1QOver
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULeAsg · `asg` on the witness's FORMAL state, from the completed state (worker QULe)

Round of 2026-12-07 19:00, item 3 (root locality), row `QULe`; log `QU_LE_log.md`.

`QUGSep.AsgSt.asg` asks, at every birth `(C, B, S)` of the clock with `B` meeting `Λ`, `QPGLoc.AsgIn`: the
atoms assigned to `B` and the pending records assigned to `C` **with a nonzero operator** lie in `clip S`.
On the completed state it is proved (`QUGSep.stepRestC_runT`). It does NOT transfer as stated to the
formal state: a pending record whose completed operator vanishes is exempt there, while its formal copy
(another operator) need not vanish. The completed proof (`QUGSep.asgIn_of`) never reads the operator, so
it gives the **metadata form** `AsgInM` (no `op ≠ 0` guard), which reads only names, kinds, bookings,
cells, grades, origins and the clock, and these are carried by a renaming of rosters.

* `AsgInM`, `AsgInM.toAsgIn`;
* `asgAtom_rIso`, `asgPend_rIso`, **`asgInM_rIso`**: `AsgInM` is carried by `I1QRel.RIso`;
* `asgInM_of` (= `QUGSep.asgIn_of` with the stronger conclusion), `asgM_wPassC` (the completed state of
  clock `k` of `wRunC` at an `AdmC` history, GF SP2's hypotheses), `asgM_runT` (at a row witness, from
  `LegalRunHyp`, as `QUGSep.stepRestC_runT`);
* **`asg_formal_runT`**: the field `asg` of `CClockF.st'` at a row witness at every clock `k`, from
  `LegalRunHyp` and the pending clause `book ⊆ base` of the clock's `CClock.interC`, through the run-level
  roster identity `QULe.sameRoster_run` (start at PX clock `1`, history sorted by `AdmC`, `P` valid,
  per-grade finiteness at the canonical start). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULe

open ImbrieModel PP PX PX.PW PX.RS PX.FC
open I1RLDefs I1OpStep I1OpRun I1QRel I1QOver
open QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. The metadata form of `AsgIn` -/

/-- **`QPGLoc.AsgIn` without the guard `op ≠ 0`**: the atoms assigned to `B` and ALL pending records
assigned to `C` lie in `K`, with nonempty origin intervals. Metadata only. -/
structure AsgInM (P : Params) (K : Finset (Fin L)) (Z : GState L) (C B : Iv) : Prop where
  atom : ∀ j, AsgAtom Z B j → aSupp Z j ⊆ K
  pend : ∀ q, AsgPend P Z C q → pSupp Z q ⊆ K ∧ (Z.ori q).I.Nonempty

theorem AsgInM.toAsgIn {P : Params} {K : Finset (Fin L)} {Z : GState L} {C B : Iv}
    (h : AsgInM P K Z C B) : QPGLoc.AsgIn P K Z C B :=
  ⟨h.atom, fun q hq _ => h.pend q hq⟩

/-! ## 2. Carried by a renaming of rosters -/

theorem asgAtom_rIso {Y Y' : GState L} (e : RIso Y Y') (B : Iv) (j : Y.st.aIdx) :
    AsgAtom Y' B (e.ea j) ↔ AsgAtom Y B j := by
  obtain ⟨W', rfl⟩ := GOver.exists_eq e.part_eq
  obtain ⟨x, hea, -, -, -⟩ := RIso.exists_toO (W := GOver.of Y) (W' := W') e
  have h := I1QStep.asgAtom_iff x B j
  have h2 : AsgAtom W'.gs B (e.ea j) = AsgAtom W'.gs B (x.ea j) := by rw [hea]; try rfl
  exact (iff_of_eq h2).trans h

theorem asgPendO {Pt : Partition L} {W W' : GOver L Pt} (x : RIsoO W W') {P P' : Params}
    (hb : P'.b = P.b) (C : Iv) (q : W.gs.st.pend.idx) :
    AsgPend P' W'.gs C (x.ep q) ↔ AsgPend P W.gs C q := by
  unfold AsgPend GState.ori
  rw [x.pgr, hb, x.k, x.orig, x.glive, x.gI]

theorem asgPend_rIso {Y Y' : GState L} (e : RIso Y Y') {P P' : Params} (hb : P'.b = P.b)
    (C : Iv) (q : Y.st.pend.idx) : AsgPend P' Y' C (e.ep q) ↔ AsgPend P Y C q := by
  obtain ⟨W', rfl⟩ := GOver.exists_eq e.part_eq
  obtain ⟨x, -, -, hep, -⟩ := RIso.exists_toO (W := GOver.of Y) (W' := W') e
  have h := asgPendO x hb C q
  have h2 : AsgPend P' W'.gs C (e.ep q) = AsgPend P' W'.gs C (x.ep q) := by rw [hep]; try rfl
  exact (iff_of_eq h2).trans h

/-- **`AsgInM` is carried by a renaming of rosters.** -/
theorem asgInM_rIso {P : Params} {K : Finset (Fin L)} {Z Z' : GState L} (e : RIso Z Z') {C B : Iv}
    (h : AsgInM P K Z C B) : AsgInM P K Z' C B := by
  refine ⟨fun j' hj' => ?_, fun q' hq' => ?_⟩
  · obtain ⟨j, rfl⟩ := e.ea.surjective j'
    rw [rASupp e j]
    exact h.atom j ((asgAtom_rIso e B j).1 hj')
  · obtain ⟨q, rfl⟩ := e.ep.surjective q'
    rw [rPSupp e q, rOri e q]
    exact h.pend q ((asgPend_rIso e rfl C q).1 hq')

/-! ## 3. On the completed state (the proof of `QUGSep.asgIn_of`, conclusion `AsgInM`) -/

theorem asgInM_of {P : Params} {Z : GState L} {F : PP.Reg} {C B S : Iv} (hCB : C.Sub B)
    (hBS : B.Sub S) (hA2 : asgSites Z B ⊆ clip L S) (hU : UnionOfCells F.cells S)
    (hbare : ∀ j src, (Z.st.atom j).kind = .bare src →
      bareSites src ⊆ Z.st.part.phys (Z.st.atom j).book)
    (hpos : QUGSep.PosIn Z.st) (htab : QUGSep.TabBook Z.st F)
    (hG4 : ∀ q, AsgPend P Z C q → Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L B)
    (hp2 : PW.P2 Z) (hbb : ∀ q, (Z.st.pend.entry q).book ⊆ (Z.st.pend.entry q).base) :
    AsgInM P (clip L S) Z C B := by
  have hBc : clip L B ⊆ clip L S := clip_mono hBS
  have hCc : clip L C ⊆ clip L S := clip_mono (QUGSep.sub_trans' hCB hBS)
  refine ⟨fun j hj => ?_, fun q hq => ?_⟩
  · have hbook : ¬ (Z.st.atom j).IsTable → Z.st.part.phys (Z.st.atom j).book ⊆ clip L S := by
      intro hnt
      refine Finset.Subset.trans ?_ hA2
      intro y hy
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hnt⟩, hy⟩
    unfold aSupp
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
    unfold pSupp
    refine Finset.insert_subset (hCc (hIC (hp2.anchor q))) (Finset.union_subset
      (Finset.union_subset ?_ ((hG4 q hq).trans hBc)) (hIC.trans hCc))
    exact (Z.st.part.phys_mono (hbb q)).trans ((hG4 q hq).trans hBc)

section RunAsg
variable {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {H : I1Hist.Hist}

/-- **The metadata form of `asg` on the completed state of clock `k` of `wRunC`** at an `AdmC` history
from a support start with `PosIn`, under GF SP2's `SplitDiagC`; the pending clause `book ⊆ base` as
input (the argument of `QUGSep.stepRestC_wPassC`). -/
theorem asgM_wPassC (hA : GF.AdmC par W D ω o Y0 I1Geom.reg0 H) (hS : Sched W.P W.par)
    (hP : W.P.Valid) (hs : GF.StartM W.P Y0 I1Geom.reg0) (h0 : GF.StartS Y0)
    (hpos : QUGSep.PosIn Y0.st) (hD : ∀ j, GF.SplitDiagC par W D ω o Y0 I1Geom.reg0 H j) (k : ℕ)
    (hbb : ∀ q, ((wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k)).st.pend.entry q).book ⊆
      ((wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k)).st.pend.entry q).base) :
    ∀ c ∈ H.trips k, (clip L c.2.1).Nonempty →
      AsgInM W.P (clip L c.2.2) (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k)) c.1 c.2.1 := by
  have hH := (GF.adm_of_admC hA).1
  have hR := GF.SP2.runSC_upto hA hS hP hs h0.s h0.FA h0.herm h0.notab k (fun i _ => hD i) k le_rfl
  have hZ := GF.SP2.pass_wRunC hH hs hR (hD k)
  have hM := GF.runM_wRunC (par := par) (D := D) (ω := ω) (o := o) hP hH hs k
  have hposZ : QUGSep.PosIn (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k)).st :=
    QUGSep.posIn_wPassC_of _ (QUGSep.posIn_wRunC hP hH hs hpos k) hM.roster.st.ordAnc
  have htabZ : QUGSep.TabBook (wPassC par W (wRunC par W D ω o Y0 I1Geom.reg0 H k)).st
      (wRunC par W D ω o Y0 I1Geom.reg0 H k).F :=
    QUGSep.tabBook_wPassC_of _ (QUGSep.tabBook_wRunC hH hs h0.notab k)
  intro c hc hB
  obtain ⟨β, hβ, hk, rfl⟩ := QUGSep.mem_trips hc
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
  exact asgInM_of (hA.recs β hβ).CB (hA.recs β hβ).BS hA2 hU (fun j src h => (hZ.s.bare j src h).2)
    hposZ htabZ hG4 hM.rosterZ.p2 hbb

end RunAsg

/-! ## 4. At a row witness -/

/-- **The metadata form of `asg` on the witness's completed state**, at every clock, from
`LegalRunHyp` and the witness; the pending clause `book ⊆ base` of `CClock.interC` as input. -/
theorem asgM_runT {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ)
    (hbb : ∀ q, ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)).st.pend.entry q).book ⊆
      ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)).st.pend.entry q).base) :
    ∀ c ∈ H.trips k, (clip L c.2.1).Nonempty →
      AsgInM (F.Pr γ ω) (clip L c.2.2) (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k))
        c.1 c.2.1 := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, hS, hP, hε⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  exact asgM_wPassC hA hS hP (GF.startM_fstartY hY 0 L (F.plus L))
    (GF.startS_fstartY hY 0 L (F.plus L)) (QUGSep.posIn_fstartY _ _ _ _ _ _ _)
    (GF.gd_diag_fstartY (F.plus L) hY hA hS hP rfl hε) k hbb

/-- **The run-level roster identity at a row witness** (every clock, before and after the pass). -/
theorem sameRoster_wit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ) :
    SameRoster (runT F par' γ L ω μ H k).Y
        (QPLR.fZ (WT F par' γ ω) (F.D L) (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
          I1Geom.reg0 H k) ∧
      SameRoster (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k))
        (I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
          (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)) := by
  obtain ⟨hu, hA, hμ, -⟩ := hW
  obtain ⟨hY, -, hP, -⟩ := QUDRSupp.hyp_pr hL hu
  have hμ' : SB.mask (F.n γ) ω = μ := hμ
  subst hμ'
  have hs := GF.startM_fstartY hY 0 L (F.plus L)
  exact sameRoster_run hs.k (GF.adm_of_admC hA).1.1 hP hs.roster.st.pendGF k

/-- **The field `asg` of `CClockF.st'`** (the formal state of clock `k` of the witness's run), at every
clock, from `LegalRunHyp`, the witness and the pending clause `book ⊆ base` of the clock's
`CClock.interC`. -/
theorem asg_formal_runT {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (k : ℕ)
    (hbb : ∀ q, ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)).st.pend.entry q).book ⊆
      ((FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)).st.pend.entry q).base) :
    ∀ c ∈ H.trips k, (clip L c.2.1).Nonempty →
      QPGLoc.AsgIn (WT F par' γ ω).P (clip L c.2.2)
        (I1JPass.gpassF (WT F par' γ ω).P (QPLR.fZ (WT F par' γ ω) (F.D L)
          (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)) c.1 c.2.1 := by
  obtain ⟨e'⟩ := (sameRoster_wit hL hW k).2
  intro c hc hB
  exact (asgInM_rIso e' (asgM_runT hL hW k hbb c hc hB)).toAsgIn

end QULe
