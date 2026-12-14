import imbrie.QAGaugeBirthND
import imbrie.QFInrRegDef
import imbrie.QFEgLd

/-! # Geometry for the moved post-pass state

The local run at the moved sample has the correct roster for every
provider. All assignments, pending base inclusions and bare operators
transfer.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS
namespace QAGauge

section Transfer
variable {L : ℕ} {Z Z' : GState L} {F R : PP.Reg} {P : Params} {bs : List QUO2aRun.Trip}

def BareInside (Z : GState L) (bs : List QUO2aRun.Trip) : Prop :=
  ∀ (τ : I1OpStep.TIx L bs) (j : Z.st.aIdx), AsgAtom Z (I1OpStep.tB τ) j → (Z.st.atom j).IsBare →
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) (Z.st.atom j).op

theorem pendingInside_of_iso (e : I1QRel.RIso Z Z') (h : PendingInside P Z' bs) : PendingInside P Z bs := by
  intro τ q hq
  rw [← (I1RLDefs.rPendBook e q).2]
  exact h τ (e.ep q) ((QULe.asgPend_rIso e rfl _ _).2 hq)

theorem currentTables_of_iso (e : I1QRel.RIso Z Z') (h : CurrentTables Z' F) : CurrentTables Z F := by
  intro j K r hj
  have he := (I1RLDefs.rAtomMeta e j).1
  rw [hj] at he
  obtain ⟨r', hr'⟩ := QFEgLd.eraseρ_table he
  exact h (e.ea j) K r' hr'

theorem bareInside_of_iso (e : I1QRel.RIso Z Z') {ω : Disorder} {o : ℤ}
    (h : I1RLRun.BareOK ω o Z) (h' : I1RLRun.BareOK ω o Z')
    (ha : AssignedNear Z' bs) : BareInside Z bs := by
  rintro τ j hj ⟨src,hk⟩
  have he := (I1RLDefs.rAtomMeta e j).1
  rw [hk] at he
  have he' := QFEgLd.eraseρ_bare he
  rw [h j src hk, ← h' _ _ he']
  refine ha _ _ ((QULe.asgAtom_rIso e _ _).2 hj) ?_
  rintro ⟨K,r,ht⟩
  rw [he'] at ht
  cases ht

structure StepGeo (P : Params) (Z : GState L) (F : PP.Reg) (bs : List QUO2aRun.Trip) (R : PP.Reg) : Prop where
  reg : I1TStep.ClockH F bs
  gcell : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ Z.st.part.cell c
  refines : I1VCompose.Coarsen Z R
  cell : ∀ τ : I1OpStep.TIx L bs, (I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ) = clip L (I1VCompose.tS τ)
  tab : CurrentTables Z F
  pend : PendingInside P Z bs
  bare : BareInside Z bs

theorem stepGeo_of_iso (e : I1QRel.RIso Z Z') {ω : Disorder} {o : ℤ}
    (h : I1RLRun.BareOK ω o Z) (h' : I1RLRun.BareOK ω o Z')
    (ha : AssignedNear Z' bs) (hr : I1TStep.ClockH F bs)
    (hg : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ Z'.st.part.cell c)
    (hc : I1VCompose.Coarsen Z' R)
    (hs : ∀ τ : I1OpStep.TIx L bs, (I1OpStep.sPart L R).cell (I1OpStep.sCell R bs τ) = clip L (I1VCompose.tS τ))
    (ht : CurrentTables Z' F) (hp : PendingInside P Z' bs) : StepGeo P Z F bs R := by
  rw [e.part_eq] at hg
  unfold I1VCompose.Coarsen at hc
  rw [e.part_eq] at hc
  exact ⟨hr,hg,hc,hs,currentTables_of_iso e ht,pendingInside_of_iso e hp,bareInside_of_iso e h h' ha⟩

end Transfer

section Row
variable {ρ : QPFRow.FormalRow} {y : ρ.κ → ℝ} {k : ℕ}

theorem post_bare (ρ : QPFRow.FormalRow) (R : QUO2aRun.Prov ρ.L) (cn : QUO2aRun.TabMode) (y : ρ.κ → ℝ) (k : ℕ) :
    I1RLRun.BareOK (ρ.emb y) 0 (FC.wPassC ρ.par' (QPFRow.W ρ y) (QPFRow.runG ρ R cn y k)) :=
  QFEgLd.bareOK_cpassC _ _ _ _ (QFEgLd.bareOK_runG ρ R cn y k)

theorem row_stepGeo (hR : QFInrRegDef.RowRegII ρ y ρ.clock) (h : QRD7.LocRunHypG ρ y)
    (R : QUO2aRun.Prov ρ.L) (cn : QUO2aRun.TabMode) (hk : k < ρ.clock) :
    let a := QPFRow.runG ρ R cn y k
    let bs := I1OpRun.birthsAt ρ.hist k
    StepGeo (QPFRow.W ρ y).P (FC.wPassC ρ.par' (QPFRow.W ρ y) a) a.F bs (QUP3.regAt (QPFRow.W ρ y) bs a) := by
  let a := QPFRow.runG ρ R cn y k
  let bs := I1OpRun.birthsAt ρ.hist k
  let z := FC.wRunC ρ.par' (QPFRow.W ρ y) (ρ.F.D ρ.L) (ρ.emb y) 0 (QPFRow.start ρ y) I1Geom.reg0 ρ.hist k
  let Z := FC.wPassC ρ.par' (QPFRow.W ρ y) a
  let Z' := FC.wPassC ρ.par' (QPFRow.W ρ y) z
  obtain ⟨e1⟩ := QRS5Z.sameRoster_runR (par := ρ.par') (W := QPFRow.W ρ y) (D := ρ.F.D ρ.L)
    (ω := ρ.emb y) (o := 0) (Y0 := QPFRow.start ρ y) (F0 := I1Geom.reg0) (H := ρ.hist) (R := R) (cn := cn)
    hR.start.k hR.hs hR.valid hR.start.roster.st.pendGF k |>.2
  obtain ⟨e2⟩ := QULe.sameRoster_run (par := ρ.par') (W := QPFRow.W ρ y) (D := ρ.F.D ρ.L)
    (ω := ρ.emb y) (o := 0) (Y0 := QPFRow.start ρ y) (F0 := I1Geom.reg0) (H := ρ.hist)
    hR.start.k hR.hs hR.valid hR.start.roster.st.pendGF k |>.2
  let e : I1QRel.RIso Z Z' := e1.trans e2.symm
  have he : a.F = z.F ∧ a.Y.st.k = z.Y.st.k :=
    QUGCfRun.wRunR_FK ρ.par' (QPFRow.W ρ y) (ρ.emb y) 0 (QPFRow.start ρ y) I1Geom.reg0 ρ.hist R cn (ρ.F.D ρ.L) k
  have hg := h.2 k hk
  have hr := (QUGCdRun.h1_wRunC (par := ρ.par') (W := QPFRow.W ρ y) (D := ρ.F.D ρ.L) (ω := ρ.emb y) (o := 0)
    (F0 := I1Geom.reg0) (H := ρ.hist) h.1 rfl ρ.clock h.2 k hk.le).1.1
  have hb := post_bare ρ (QPFRow.ownG ρ y) (fun _ _ => false) y k
  rw [QPFRow.runG_own] at hb
  change StepGeo (QPFRow.W ρ y).P Z a.F bs (QUP3.regAt (QPFRow.W ρ y) bs a)
  unfold QUP3.regAt
  rw [he.1, he.2]
  refine stepGeo_of_iso e (post_bare ρ R cn y k) hb hg.opIn hg.reg hg.gcell (QPD7.pass_loc hr hg).2.1
    (I1TAdm.cellS_of hg.reg hg.cells) ?_ hg.G4
  have ht : I1TCover.TabCoh Z'.st z.F := FC.tabCoh_cpassC _ _ _ hr.tab
  exact fun j K r hK => (ht.reg j K r hK).2

end Row
end QAGauge
