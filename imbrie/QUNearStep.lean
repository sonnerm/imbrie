import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.I1RPPass
import imbrie.I1WRun
import imbrie.I1ZDefs
import imbrie.QUNearDef

/-! # QUNearStep · the same syntax through one strong step of the run copy, and along the run

Round of 2026-12-07 23:00, worker `QUNear` (`UP_BRIEF2.md`). Log: `QU_NEAR_log.md` (N8).

`QUNearDef.passIsoU` carries the correspondence of names (`I1RLDefs.LocIso univ`) through the completed
pass. Here it is carried through the step of the run copy and along the whole run:

* `eoU`, `oriI_epU`, `sRet_epU`, `rel_eq`: the release decision reads only metadata;
* **`stepIsoU`**: for the step data `QUO2aRun.stepDataT` of the same births and register at two
  intermediate states with the same names in the whole volume, with ANY two tuples of rotations and equal
  table modes, the outputs `QUO2aRun.outR` have the same names in the whole volume: unassigned atoms and
  new tables, carried ordinary records and released pending records, staying pending records, origins,
  with all their metadata. Zero items are items; no value is read;
* `stepIsoU_inl`, `stepIsoU_inr`, `stepIsoU_ord_inl`: how the correspondence acts (an unassigned atom
  goes to the partner of the atom, a new table to the table of the same birth, a carried ordinary record
  to the partner of the record);
* **`locRel_wStepR`**, **`locRel_wRunR`**: one clock and the whole provider run `QUO2aRun.wRunR`: two runs
  along the same history from corresponding starts, with any providers, any samples, any parameters with
  the same roster numbers, and equal table modes, have corresponding states at every clock (and equal
  registers), given at each clock the state invariants the pass correspondence reads (`NearOK`) and
  nonempty origin intervals after the pass ((P2)).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUNear

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1ZDefs I1RLDefs I1QNat I1RPPass I1OpStep

variable {L : ℕ}

section Step
variable {Z Z' : GState L} {P P' : Params}

/-- The ordinary records of two states with the same names in the whole volume. -/
def eoU (e : LocIso (UL L) Z Z') : Z.st.ord.idx ≃ Z'.st.ord.idx :=
  ((Equiv.subtypeUnivEquiv fun i => Finset.subset_univ (oSupp Z i)).symm.trans e.eo).trans
    (Equiv.subtypeUnivEquiv fun i => Finset.subset_univ (oSupp Z' i))

theorem orig_epU (e : LocIso (UL L) Z Z') (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) (q : Z.st.pend.idx) :
    Z'.orig (epU e hne hne' q) =
      (e.eg (PSub.orig (⟨q, Finset.subset_univ _, hne q⟩ : PSub (UL L) Z))).1 := by
  rw [e.ep_orig]
  rfl

theorem oriI_epU (e : LocIso (UL L) Z Z') (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) (q : Z.st.pend.idx) :
    (Z'.geo.origin (Z'.orig (epU e hne hne' q))).I = (Z.geo.origin (Z.orig q)).I := by
  rw [orig_epU e hne hne' q]
  exact e.eg_I (PSub.orig (⟨q, Finset.subset_univ _, hne q⟩ : PSub (UL L) Z))

/-- Retirement of an origin reads its liveness and its interval. -/
theorem sRet_eg (e : LocIso (UL L) Z Z') (bs : List QUO2aRun.Trip) (o : GSub (UL L) Z) :
    sRet Z' bs (e.eg o).1 = sRet Z bs o.1 := by
  unfold sRet
  exact decide_eq_decide.2 (by rw [e.eg_live o, e.eg_I o])

theorem sRet_epU (e : LocIso (UL L) Z Z') (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) (bs : List QUO2aRun.Trip) (q : Z.st.pend.idx) :
    sRet Z' bs (Z'.orig (epU e hne hne' q)) = sRet Z bs (Z.orig q) := by
  rw [orig_epU e hne hne' q]
  exact sRet_eg e bs (PSub.orig (⟨q, Finset.subset_univ _, hne q⟩ : PSub (UL L) Z))

/-- **The two step data release corresponding pending records together.** -/
theorem rel_eq (hm : SameMeta P P') (e : LocIso (UL L) Z Z') (hne : ∀ q, (Z.ori q).I.Nonempty)
    (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
    (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (q : Z.st.pend.idx) :
    (QUO2aRun.stepDataT P' Z' R' bs t').rel (epU e hne hne' q) =
      (QUO2aRun.stepDataT P Z R' bs t).rel q := by
  have hg : (Z'.st.pend.entry (epU e hne hne' q)).grade = (Z.st.pend.entry q).grade :=
    e.ep_grade ⟨q, Finset.subset_univ _, hne q⟩
  have hd : decide (P'.b Z'.st.k ≤ (Z'.st.pend.entry (epU e hne hne' q)).grade) =
      decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) :=
    decide_eq_decide.2 (by rw [hg, e.k_eq, hm.b])
  show (decide (P'.b Z'.st.k ≤ (Z'.st.pend.entry (epU e hne hne' q)).grade) &&
      sRet Z' bs (Z'.orig (epU e hne hne' q))) =
    (decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && sRet Z bs (Z.orig q))
  rw [hd, sRet_epU e hne hne' bs q]

variable (hm : SameMeta P P') (e : LocIso (UL L) Z Z') (hne : ∀ q, (Z.ori q).I.Nonempty)
  (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg) (bs : List QUO2aRun.Trip)
  (t t' : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)

/-- The atoms of the two outputs: unassigned atoms by `eaU`, the new tables birth by birth. -/
def eAtomS :
    (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.aIdx ≃
      (QUO2aRun.outR (QUO2aRun.stepDataT P' Z' R' bs t') cn).st.aIdx :=
  Equiv.sumCongr
    (Equiv.subtypeEquiv (eaU e) fun j =>
      ⟨fun h => (asgA_eq (P := P) (P' := P') e R' bs t t' j).trans h,
        fun h => (asgA_eq (P := P) (P' := P') e R' bs t t' j).symm.trans h⟩)
    (Equiv.refl (TIx L bs))

/-- The released pending records of the two steps. -/
def eRelS : (QUO2aRun.stepDataT P Z R' bs t).Rel ≃ (QUO2aRun.stepDataT P' Z' R' bs t').Rel :=
  Equiv.subtypeEquiv (epU e hne hne') fun q =>
    ⟨fun h => ⟨(asgQ_eq hm e hne hne' R' bs t t' q).trans h.1,
        (rel_eq hm e hne hne' R' bs t t' q).trans h.2⟩,
      fun h => ⟨(asgQ_eq hm e hne hne' R' bs t t' q).symm.trans h.1,
        (rel_eq hm e hne hne' R' bs t t' q).symm.trans h.2⟩⟩

/-- The ordinary records of the two outputs: carried records by `eoU`, released records by `eRelS`. -/
def eOrdS :
    (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.idx ≃
      (QUO2aRun.outR (QUO2aRun.stepDataT P' Z' R' bs t') cn).st.ord.idx :=
  Equiv.sumCongr (eoU e) (eRelS hm e hne hne' R' bs t t')

/-- The staying pending records of the two steps. -/
def eStayS : (QUO2aRun.stepDataT P Z R' bs t).Stay ≃ (QUO2aRun.stepDataT P' Z' R' bs t').Stay :=
  Equiv.subtypeEquiv (epU e hne hne') fun q =>
    ⟨fun h => ⟨(asgQ_eq hm e hne hne' R' bs t t' q).trans h.1,
        (rel_eq hm e hne hne' R' bs t t' q).trans h.2⟩,
      fun h => ⟨(asgQ_eq hm e hne hne' R' bs t t' q).symm.trans h.1,
        (rel_eq hm e hne hne' R' bs t t' q).symm.trans h.2⟩⟩

/-- A total equivalence between two families of subtypes that are everything. -/
def subU {α β : Type} {p : α → Prop} {q : β → Prop} (f : α ≃ β) (hp : ∀ a, p a) (hq : ∀ b, q b) :
    {a // p a} ≃ {b // q b} :=
  ((Equiv.subtypeUnivEquiv hp).trans f).trans (Equiv.subtypeUnivEquiv hq).symm

/-- The kind of a new table without its budget: its core (whatever the table mode). -/
theorem kind_outAtom_inr {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx) :
    eraseρ (QUO2aRun.outAtom g cn (Sum.inr τ)).kind = AtomKind.table (g.tCore τ) 0 := by
  simp only [QUO2aRun.outAtom]
  cases cn τ <;> rfl

private theorem book_outAtom_inr {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) (τ : g.tIdx) :
    g.part.phys (QUO2aRun.outAtom g cn (Sum.inr τ)).book = g.part.phys {g.tCell τ} := by
  simp only [QUO2aRun.outAtom]
  cases cn τ <;> rfl

/-- **One strong step of the run copy keeps the same syntax**, for any rotations on the two sides. -/
def stepIsoU :
    LocIso (UL L) (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)
      (QUO2aRun.outR (QUO2aRun.stepDataT P' Z' R' bs t') cn) where
  k_eq := by
    show Z'.st.k + 1 = Z.st.k + 1
    rw [e.k_eq]
  cells := fun _ _ _ => Iff.rfl
  plus := fun i hi => e.plus i hi
  ea := subU (eAtomS e R' bs t t' cn) (fun _ => Finset.subset_univ _) (fun _ => Finset.subset_univ _)
  ea_kind := by
    rintro ⟨j | τ, hx⟩
    · exact e.ea_kind ⟨j.1, Finset.subset_univ _⟩
    · exact (kind_outAtom_inr (QUO2aRun.stepDataT P' Z' R' bs t') cn τ).trans
        (kind_outAtom_inr (QUO2aRun.stepDataT P Z R' bs t) cn τ).symm
  ea_book := by
    rintro ⟨j | τ, hx⟩
    · exact congrArg (fun S => (sPart L R').phys ((sPart L R').meeting S))
        (e.ea_book ⟨j.1, Finset.subset_univ _⟩)
    · exact (book_outAtom_inr (QUO2aRun.stepDataT P' Z' R' bs t') cn τ).trans
        (book_outAtom_inr (QUO2aRun.stepDataT P Z R' bs t) cn τ).symm
  eo := subU (eOrdS hm e hne hne' R' bs t t' cn) (fun _ => Finset.subset_univ _)
    (fun _ => Finset.subset_univ _)
  eo_grade := by
    rintro ⟨i | q, hx⟩
    · exact e.eo_grade ⟨i, Finset.subset_univ _⟩
    · exact e.ep_grade ⟨q.1, Finset.subset_univ _, hne q.1⟩
  eo_anchor := by
    rintro ⟨i | q, hx⟩
    · exact e.eo_anchor ⟨i, Finset.subset_univ _⟩
    · exact e.ep_anchor ⟨q.1, Finset.subset_univ _, hne q.1⟩
  eo_weight := by
    rintro ⟨i | q, hx⟩
    · exact e.eo_weight ⟨i, Finset.subset_univ _⟩
    · exact e.ep_weight ⟨q.1, Finset.subset_univ _, hne q.1⟩
  eo_book := by
    rintro ⟨i | q, hx⟩
    · exact congrArg (fun S => (sPart L R').phys ((sPart L R').meeting S))
        (e.eo_book ⟨i, Finset.subset_univ _⟩)
    · exact congrArg (fun S => (sPart L R').phys ((sPart L R').meeting S))
        (e.ep_base ⟨q.1, Finset.subset_univ _, hne q.1⟩)
  ep := subU (eStayS hm e hne hne' R' bs t t') (fun s => ⟨Finset.subset_univ _, hne s.1⟩)
    (fun s => ⟨Finset.subset_univ _, hne' s.1⟩)
  ep_grade := fun s => e.ep_grade ⟨s.1.1, Finset.subset_univ _, hne s.1.1⟩
  ep_anchor := fun s => e.ep_anchor ⟨s.1.1, Finset.subset_univ _, hne s.1.1⟩
  ep_weight := fun s => e.ep_weight ⟨s.1.1, Finset.subset_univ _, hne s.1.1⟩
  ep_book := fun s => congrArg (fun S => (sPart L R').phys ((sPart L R').meeting S))
    (e.ep_book ⟨s.1.1, Finset.subset_univ _, hne s.1.1⟩)
  ep_base := fun s => congrArg (fun S => (sPart L R').phys ((sPart L R').meeting S))
    (e.ep_base ⟨s.1.1, Finset.subset_univ _, hne s.1.1⟩)
  eg := e.eg
  eg_I := e.eg_I
  eg_n := e.eg_n
  eg_live := fun o => by
    show (Z'.geo.live (e.eg o).1 && !sRet Z' bs (e.eg o).1) = (Z.geo.live o.1 && !sRet Z bs o.1)
    rw [e.eg_live o, sRet_eg e bs o]
  ep_orig := fun s =>
    Subtype.ext ((orig_epU e hne hne' s.1.1).symm)

theorem stepIsoU_inl (j : {j // (QUO2aRun.stepDataT P Z R' bs t).asgA j = none})
    (hx : aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn) (Sum.inl j) ⊆ UL L) :
    ∃ h, ((stepIsoU hm e hne hne' R' bs t t' cn).ea ⟨Sum.inl j, hx⟩).1 = Sum.inl ⟨eaU e j.1, h⟩ :=
  ⟨_, rfl⟩

theorem stepIsoU_inr (τ : TIx L bs)
    (hx : aSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn) (Sum.inr τ) ⊆ UL L) :
    ((stepIsoU hm e hne hne' R' bs t t' cn).ea ⟨Sum.inr τ, hx⟩).1 = Sum.inr τ := rfl

theorem stepIsoU_ord_inl (i : Z.st.ord.idx)
    (hx : oSupp (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn) (Sum.inl i) ⊆ UL L) :
    ((stepIsoU hm e hne hne' R' bs t t' cn).eo ⟨Sum.inl i, hx⟩).1 = Sum.inl (eoU e i) := rfl

end Step

/-! ## The run -/

section Run
open I1WRun I1OpRun

/-- **One clock of the provider run keeps the same syntax.** Two states of the run with corresponding
operator states and equal registers; any two providers, samples and split parameters, parameters with
the same roster numbers and register parameters, equal table modes at the births of the clock. -/
theorem locRel_wStepR (par par' : I1FRun.Params) {W W' : WPar} (hm : SameMeta W.P W'.P)
    (hpar : W'.par = W.par) (R R1 : QUO2aRun.Prov L) (cn : QUO2aRun.TabMode) (ω ω' : Disorder)
    (o o' : ℤ) (j : ℕ) (bs : List QUO2aRun.Trip) {x x' : WSt L} (hF : x'.F = x.F)
    (hY : NearOK W.P (UL L) (UL L) x.Y) (hY' : NearOK W'.P (UL L) (UL L) x'.Y)
    (hne : ∀ q, ((PX.FC.wPassC par W x).ori q).I.Nonempty)
    (hne' : ∀ q, ((PX.FC.wPassC par' W' x').ori q).I.Nonempty)
    (h : LocRel (UL L) x.Y x'.Y) :
    LocRel (UL L) (QUO2aRun.wStepR par W R cn ω o j bs x).Y
        (QUO2aRun.wStepR par' W' R1 cn ω' o' j bs x').Y ∧
      (QUO2aRun.wStepR par' W' R1 cn ω' o' j bs x').F = (QUO2aRun.wStepR par W R cn ω o j bs x).F := by
  obtain ⟨e⟩ := h
  have hk : x'.Y.st.k = x.Y.st.k := e.k_eq
  have hR : cc (commitBs (cfg W'.par x'.Y.st.k) x'.F bs) = cc (commitBs (cfg W.par x.Y.st.k) x.F bs) := by
    rw [hpar, hk, hF]
  refine ⟨?_, hR⟩
  have e1 := passIsoU hm hY hY' e (I1WTRun.compPrimT par W.P x.F x.gt x.Y.st)
    (I1WTRun.compPrimT par' W'.P x'.F x'.gt x'.Y.st)
  have e2 := stepIsoU hm e1 hne hne' (cc (commitBs (cfg W.par x.Y.st.k) x.F bs)) bs
    (fun i => R j (bs.get i) (PX.FC.wPassC par W x))
    (fun i => R1 j (bs.get i) (PX.FC.wPassC par' W' x')) (fun τ => cn j (bs.get τ.1))
  show LocRel (UL L)
    (QUO2aRun.outR (QUO2aRun.stepDataT W.P (PX.FC.wPassC par W x)
      (cc (commitBs (cfg W.par x.Y.st.k) x.F bs)) bs
      (fun i => R j (bs.get i) (PX.FC.wPassC par W x))) (fun τ => cn j (bs.get τ.1)))
    (QUO2aRun.outR (QUO2aRun.stepDataT W'.P (PX.FC.wPassC par' W' x')
      (cc (commitBs (cfg W'.par x'.Y.st.k) x'.F bs)) bs
      (fun i => R1 j (bs.get i) (PX.FC.wPassC par' W' x'))) (fun τ => cn j (bs.get τ.1)))
  rw [hR]
  exact ⟨e2⟩

/-- **The provider run keeps the same syntax at every clock**: two runs `QUO2aRun.wRunR` along the same
history from corresponding starts with the same register, with any providers, samples, split parameters,
parameters with the same roster numbers, and the same table modes, have corresponding operator states
and equal registers at every clock `≤ N`, given for the clocks `< N` the state invariants read by the
pass (`NearOK`) and nonempty origin intervals after the pass. -/
theorem locRel_wRunR (par par' : I1FRun.Params) {W W' : WPar} (hm : SameMeta W.P W'.P)
    (hpar : W'.par = W.par) (R R1 : QUO2aRun.Prov L) (cn : QUO2aRun.TabMode) (ω ω' : Disorder)
    (o o' : ℤ) {Y0 Y0' : GState L} (F0 : PP.Reg) (H : I1Hist.Hist) (N : ℕ)
    (h0 : LocRel (UL L) (wStart Y0 F0).Y (wStart Y0' F0).Y)
    (hY : ∀ j < N, NearOK W.P (UL L) (UL L) (QUO2aRun.wRunR par W R cn ω o Y0 F0 H j).Y)
    (hY' : ∀ j < N, NearOK W'.P (UL L) (UL L) (QUO2aRun.wRunR par' W' R1 cn ω' o' Y0' F0 H j).Y)
    (hne : ∀ j < N, ∀ q,
      ((PX.FC.wPassC par W (QUO2aRun.wRunR par W R cn ω o Y0 F0 H j)).ori q).I.Nonempty)
    (hne' : ∀ j < N, ∀ q,
      ((PX.FC.wPassC par' W' (QUO2aRun.wRunR par' W' R1 cn ω' o' Y0' F0 H j)).ori q).I.Nonempty) :
    ∀ j ≤ N, LocRel (UL L) (QUO2aRun.wRunR par W R cn ω o Y0 F0 H j).Y
        (QUO2aRun.wRunR par' W' R1 cn ω' o' Y0' F0 H j).Y ∧
      (QUO2aRun.wRunR par' W' R1 cn ω' o' Y0' F0 H j).F =
        (QUO2aRun.wRunR par W R cn ω o Y0 F0 H j).F := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨h0, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hj)
    exact locRel_wStepR par par' hm hpar R R1 cn ω ω' o o' j (birthsAt H j) h2
      (hY j (Nat.lt_of_succ_le hj)) (hY' j (Nat.lt_of_succ_le hj)) (hne j (Nat.lt_of_succ_le hj))
      (hne' j (Nat.lt_of_succ_le hj)) h1

end Run

end QUNear
