import imbrie.I1QRel

/-! # I1QOver · states on a fixed partition, and renamings field by field (stage Q-2, tool)

Round `i1c`, worker Z3. Log `I1Q_log.md` §Q-2.

A booking is a `Finset (Fin part.n)`: comparing the bookings of two states needs their partitions to
be the same term. Two related states have equal partitions (`I1QRel.RIso.part_eq`); this file makes
the partition a parameter so that the comparison is cast-free:

* `SOver L Pt`, `GOver L Pt`: a `State`, a `GState` on the partition `Pt` (all fields but `part`);
  `GOver.gs` the `GState`; every `GState` is `(GOver.of Y).gs` (`rfl`), and every `GState` whose
  partition is `Pt` is `W.gs` for some `W : GOver L Pt` (`GOver.exists_eq`);
* `RIsoO W W'`: a renaming field by field (the four equivalences; clock, flags, `plus`, registers
  equal; kinds (budgets erased) and bookings of atoms; grade, anchor, weight, booking (and base) of
  records; `I_o`, `n_o`, liveness of origins; the origin map);
* `RIsoO.toRIso`, `RIso.toO`: the two descriptions agree. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1QOver

open MBL Matrix PX PX.PW I1QRel

variable {L : ℕ}

/-- **A state on the partition `Pt`**: the fields of `State` other than `part`. -/
structure SOver (L : ℕ) (Pt : Partition L) where
  k : ℕ
  isPart : Fin Pt.n → Bool
  gate : Fin Pt.n → unitaryGroup (Config L) ℂ
  U : unitaryGroup (Config L) ℂ
  plus : Config L
  aIdx : Type
  aFin : Fintype aIdx
  atom : aIdx → Atom L Pt.n
  ord : Ledger L Pt.n
  pend : PLedger L Pt.n
  Npos : Fin L → ℕ → ℝ
  Nres : Fin L → ℕ → ℝ

attribute [instance] SOver.aFin

/-- The state. -/
abbrev SOver.st {Pt : Partition L} (V : SOver L Pt) : State L :=
  ⟨V.k, Pt, V.isPart, V.gate, V.U, V.plus, V.aIdx, V.aFin, V.atom, V.ord, V.pend, V.Npos, V.Nres⟩

/-- **A `GState` on the partition `Pt`.** -/
structure GOver (L : ℕ) (Pt : Partition L) where
  sv : SOver L Pt
  geo : Geo L
  orig : sv.pend.idx → geo.oIdx

/-- The `GState`. -/
abbrev GOver.gs {Pt : Partition L} (W : GOver L Pt) : GState L := ⟨W.sv.st, W.geo, W.orig⟩

/-- A `GState` on its own partition. -/
def GOver.of (Y : GState L) : GOver L Y.st.part :=
  ⟨⟨Y.st.k, Y.st.isPart, Y.st.gate, Y.st.U, Y.st.plus, Y.st.aIdx, Y.st.aFin, Y.st.atom, Y.st.ord,
    Y.st.pend, Y.st.Npos, Y.st.Nres⟩, Y.geo, Y.orig⟩

/-- Every `GState` with partition `Pt` is a `GOver L Pt`. -/
theorem GOver.exists_eq {Y : GState L} {Pt : Partition L} (h : Y.st.part = Pt) :
    ∃ W : GOver L Pt, W.gs = Y := by
  obtain ⟨⟨k, part, isPart, gate, U, plus, aIdx, aFin, atom, ord, pend, Npos, Nres⟩, geo, orig⟩ := Y
  dsimp only at h
  subst h
  exact ⟨⟨⟨k, isPart, gate, U, plus, aIdx, aFin, atom, ord, pend, Npos, Nres⟩, geo, orig⟩, rfl⟩

/-- **A renaming field by field** between two states on the same partition. -/
structure RIsoO {Pt : Partition L} (W W' : GOver L Pt) where
  ea : W.gs.st.aIdx ≃ W'.gs.st.aIdx
  eo : W.gs.st.ord.idx ≃ W'.gs.st.ord.idx
  ep : W.gs.st.pend.idx ≃ W'.gs.st.pend.idx
  eg : W.gs.geo.oIdx ≃ W'.gs.geo.oIdx
  k : W'.gs.st.k = W.gs.st.k
  isPart : W'.gs.st.isPart = W.gs.st.isPart
  plus : W'.gs.st.plus = W.gs.st.plus
  akind : ∀ j, I1ZDefs.eraseρ (W'.gs.st.atom (ea j)).kind = I1ZDefs.eraseρ (W.gs.st.atom j).kind
  abook : ∀ j, (W'.gs.st.atom (ea j)).book = (W.gs.st.atom j).book
  ogr : ∀ i, (W'.gs.st.ord.entry (eo i)).grade = (W.gs.st.ord.entry i).grade
  oan : ∀ i, (W'.gs.st.ord.entry (eo i)).anchor = (W.gs.st.ord.entry i).anchor
  owt : ∀ i, (W'.gs.st.ord.entry (eo i)).weight = (W.gs.st.ord.entry i).weight
  obk : ∀ i, (W'.gs.st.ord.entry (eo i)).book = (W.gs.st.ord.entry i).book
  pgr : ∀ q, (W'.gs.st.pend.entry (ep q)).grade = (W.gs.st.pend.entry q).grade
  pan : ∀ q, (W'.gs.st.pend.entry (ep q)).anchor = (W.gs.st.pend.entry q).anchor
  pwt : ∀ q, (W'.gs.st.pend.entry (ep q)).weight = (W.gs.st.pend.entry q).weight
  pbk : ∀ q, (W'.gs.st.pend.entry (ep q)).book = (W.gs.st.pend.entry q).book
  pbs : ∀ q, (W'.gs.st.pend.entry (ep q)).base = (W.gs.st.pend.entry q).base
  Npos : W'.gs.st.Npos = W.gs.st.Npos
  Nres : W'.gs.st.Nres = W.gs.st.Nres
  gI : ∀ r, (W'.gs.geo.origin (eg r)).I = (W.gs.geo.origin r).I
  gn : ∀ r, (W'.gs.geo.origin (eg r)).n = (W.gs.geo.origin r).n
  glive : ∀ r, W'.gs.geo.live (eg r) = W.gs.geo.live r
  orig : ∀ q, W'.gs.orig (ep q) = eg (W.gs.orig q)

/-- **A renaming field by field is a renaming of rosters.** -/
def RIsoO.toRIso {Pt : Partition L} {W W' : GOver L Pt} (e : RIsoO W W') : RIso W.gs W'.gs where
  ea := e.ea
  eo := e.eo
  ep := e.ep
  eg := e.eg
  view := by
    unfold I1QRel.reindex I1ZDefs.rosterView
    simp only [I1ZDefs.Roster.mk.injEq]
    refine ⟨e.k.symm, trivial, heq_of_eq e.isPart.symm, e.plus.symm, trivial,
      heq_of_eq (funext fun j => ?_), heq_of_eq (funext fun j => ?_), trivial,
      heq_of_eq (funext fun i => ?_), trivial, heq_of_eq (funext fun q => ?_), e.Npos.symm,
      e.Nres.symm, trivial, heq_of_eq (funext fun r => ?_), heq_of_eq (funext fun q => ?_)⟩
    · obtain ⟨j, rfl⟩ := e.ea.surjective j
      simp only [Equiv.symm_apply_apply]
      exact (e.akind j).symm
    · obtain ⟨j, rfl⟩ := e.ea.surjective j
      simp only [Equiv.symm_apply_apply]
      exact (e.abook j).symm
    · obtain ⟨i, rfl⟩ := e.eo.surjective i
      simp only [Equiv.symm_apply_apply]
      exact Prod.ext (e.ogr i).symm (Prod.ext (e.oan i).symm (Prod.ext (e.owt i).symm
        (e.obk i).symm))
    · obtain ⟨q, rfl⟩ := e.ep.surjective q
      simp only [Equiv.symm_apply_apply]
      exact Prod.ext (e.pgr q).symm (Prod.ext (e.pan q).symm (Prod.ext (e.pwt q).symm
        (Prod.ext (e.pbk q).symm (e.pbs q).symm)))
    · obtain ⟨r, rfl⟩ := e.eg.surjective r
      simp only [Equiv.symm_apply_apply]
      exact Prod.ext (e.gI r).symm (Prod.ext (e.gn r).symm (e.glive r).symm)
    · obtain ⟨q, rfl⟩ := e.ep.surjective q
      simp only [Equiv.symm_apply_apply]
      exact (e.orig q).symm

/-- **A renaming of rosters between two states on the same partition is a renaming field by
field, with the same four equivalences.** -/
theorem RIso.exists_toO {Pt : Partition L} {W W' : GOver L Pt} (e : RIso W.gs W'.gs) :
    ∃ x : RIsoO W W', x.ea = e.ea ∧ x.eo = e.eo ∧ x.ep = e.ep ∧ x.eg = e.eg := by
  have h := e.view
  unfold I1QRel.reindex I1ZDefs.rosterView at h
  simp only [I1ZDefs.Roster.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨hk, hisPart, hplus, hak, hab, hom, hpm, hNp, hNr, hgm, hor⟩ := h
  refine ⟨
    { ea := e.ea, eo := e.eo, ep := e.ep, eg := e.eg, k := hk.symm, isPart := hisPart.symm,
      plus := hplus.symm, akind := fun j => ?_, abook := fun j => ?_, ogr := fun i => ?_,
      oan := fun i => ?_, owt := fun i => ?_, obk := fun i => ?_, pgr := fun q => ?_,
      pan := fun q => ?_, pwt := fun q => ?_, pbk := fun q => ?_, pbs := fun q => ?_,
      Npos := hNp.symm, Nres := hNr.symm, gI := fun r => ?_, gn := fun r => ?_,
      glive := fun r => ?_, orig := fun q => ?_ }, rfl, rfl, rfl, rfl⟩
  · have := congrFun hak (e.ea j)
    simp only [Equiv.symm_apply_apply] at this
    exact this.symm
  · have := congrFun hab (e.ea j)
    simp only [Equiv.symm_apply_apply] at this
    exact this.symm
  · have := congrFun hom (e.eo i)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.1.symm
  · have := congrFun hom (e.eo i)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.2.1.symm
  · have := congrFun hom (e.eo i)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.2.2.1.symm
  · have := congrFun hom (e.eo i)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.2.2.2.symm
  · have := congrFun hpm (e.ep q)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.1.symm
  · have := congrFun hpm (e.ep q)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.2.1.symm
  · have := congrFun hpm (e.ep q)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.2.2.1.symm
  · have := congrFun hpm (e.ep q)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.2.2.2.1.symm
  · have := congrFun hpm (e.ep q)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.2.2.2.2.symm
  · have := congrFun hgm (e.eg r)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.1.symm
  · have := congrFun hgm (e.eg r)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.2.1.symm
  · have := congrFun hgm (e.eg r)
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq] at this
    exact this.2.2.symm
  · have := congrFun hor (e.ep q)
    simp only [Equiv.symm_apply_apply] at this
    exact this.symm

/-- **Two related states are, up to the identity of the second, two states on one partition
related field by field along the same equivalences.** -/
theorem RIso.exists_over {Y Y' : GState L} (e : RIso Y Y') :
    ∃ W' : GOver L Y.st.part, W'.gs = Y' ∧ ∃ x : RIsoO (GOver.of Y) W',
      HEq x.eo e.eo := by
  obtain ⟨W', rfl⟩ := GOver.exists_eq e.part_eq
  obtain ⟨x, -, hx, -, -⟩ := RIso.exists_toO (W := GOver.of Y) (W' := W') e
  exact ⟨W', rfl, x, heq_of_eq hx⟩

end I1QOver
