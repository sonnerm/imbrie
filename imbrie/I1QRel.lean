import imbrie.I1ZDefs

/-! # I1QRel · "the same roster up to renaming" (stage Q-1)

Round `i1c`, worker Z3. Log `I1Q_log.md` §Q-1.

`formal_run.md` §2.3 (l.165–171): the roster `𝔑_t(H, μ)` is the set of names with their metadata,
and Lemma R (i) (§3.2, l.341) says it is a function of `(H_{≤t}, μ)`. In Lean the roster of a state is
`I1ZDefs.rosterView` (index types of atoms, ordinary and pending records and origins, with grades,
anchors, weights, bookings, extents, kinds, registers, clock, cells, origin data and origin map). The
weak pass `gpassZ` builds its index types with two tests that read values (`I1Z_log.md` §6): the
admission test W7ᶜ and the vanishing test `R_g = 0` (which puts the words of `R_g` into the summand
`ZWord` instead of `RWord`). So two samples can at best have **isomorphic** rosters. This file
defines that relation:

* `reindex R ea eo ep eg`: the roster `R` with its four index types renamed along equivalences
  (every metadata field composed with the inverse renaming; the origin map conjugated);
* **`RIso Y Y'`**: a renaming of `Y` into `Y'`: four equivalences of index types such that the roster
  of `Y`, renamed, **is** the roster of `Y'` (an equality of `Roster`s: every field of `rosterView`,
  `k`, cells, flags, `plus`, `N⁺`, `N^R` included, is carried to itself);
* **`SameRoster Y Y'`** := `Nonempty (RIso Y Y')`: an equivalence relation (`sameRoster_equivalence`),
  implied by equality of rosters (`sameRoster_of_eq`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1QRel

open PX.PW I1ZDefs

variable {L : ℕ}

/-! ## Renaming a roster -/

/-- **The roster `R` renamed** along equivalences of its four index types: every metadata field is
read through the inverse renaming, the origin map is conjugated; the other fields are unchanged. -/
def reindex (R : Roster L) {A O Q G : Type} (ea : R.aIdx ≃ A) (eo : R.oIdx ≃ O)
    (ep : R.pIdx ≃ Q) (eg : R.gIdx ≃ G) : Roster L where
  k := R.k
  part := R.part
  isPart := R.isPart
  plus := R.plus
  aIdx := A
  akind := fun j => R.akind (ea.symm j)
  abook := fun j => R.abook (ea.symm j)
  oIdx := O
  ometa := fun i => R.ometa (eo.symm i)
  pIdx := Q
  pmeta := fun q => R.pmeta (ep.symm q)
  Npos := R.Npos
  Nres := R.Nres
  gIdx := G
  gmeta := fun r => R.gmeta (eg.symm r)
  orig := fun q => eg (R.orig (ep.symm q))

/-- Renaming back. -/
theorem reindex_symm {R R' : Roster L} (ea : R.aIdx ≃ R'.aIdx) (eo : R.oIdx ≃ R'.oIdx)
    (ep : R.pIdx ≃ R'.pIdx) (eg : R.gIdx ≃ R'.gIdx) (h : reindex R ea eo ep eg = R') :
    reindex R' ea.symm eo.symm ep.symm eg.symm = R := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg
  simp only [reindex, Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, h3, rfl, -, h6, h7, -, h9, -, h11, rfl, rfl, -, h15, h16⟩ := h
  simp only [heq_eq_eq] at h3 h6 h7 h9 h11 h15 h16
  subst h3
  rw [← h6, ← h7, ← h9, ← h11, ← h15, ← h16]
  simp [reindex]

/-- Renaming twice. -/
theorem reindex_comp {R R' R'' : Roster L} (ea : R.aIdx ≃ R'.aIdx) (eo : R.oIdx ≃ R'.oIdx)
    (ep : R.pIdx ≃ R'.pIdx) (eg : R.gIdx ≃ R'.gIdx) (ea' : R'.aIdx ≃ R''.aIdx)
    (eo' : R'.oIdx ≃ R''.oIdx) (ep' : R'.pIdx ≃ R''.pIdx) (eg' : R'.gIdx ≃ R''.gIdx)
    (h : reindex R ea eo ep eg = R') (h' : reindex R' ea' eo' ep' eg' = R'') :
    reindex R (ea.trans ea') (eo.trans eo') (ep.trans ep') (eg.trans eg') = R'' := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  rcases R'' with ⟨k'', part'', isPart'', plus'', A'', akind'', abook'', O'', ometa'', Q'', pmeta'',
    Npos'', Nres'', G'', gmeta'', orig''⟩
  dsimp only at ea eo ep eg ea' eo' ep' eg'
  simp only [reindex, Roster.mk.injEq] at h h'
  obtain ⟨rfl, rfl, h3, rfl, -, h6, h7, -, h9, -, h11, rfl, rfl, -, h15, h16⟩ := h
  simp only [heq_eq_eq] at h3 h6 h7 h9 h11 h15 h16
  subst h3
  obtain ⟨rfl, rfl, g3, rfl, -, g6, g7, -, g9, -, g11, rfl, rfl, -, g15, g16⟩ := h'
  simp only [heq_eq_eq] at g3 g6 g7 g9 g11 g15 g16
  subst g3
  rw [← g6, ← g7, ← g9, ← g11, ← g15, ← g16, ← h6, ← h7, ← h9, ← h11, ← h15, ← h16]
  rfl

/-- Equal rosters are related by the casts of their index types. -/
theorem reindex_cast {R R' : Roster L} (h : R = R') :
    reindex R (Equiv.cast (congrArg Roster.aIdx h)) (Equiv.cast (congrArg Roster.oIdx h))
      (Equiv.cast (congrArg Roster.pIdx h)) (Equiv.cast (congrArg Roster.gIdx h)) = R' := by
  subst h
  rfl

/-! ## The relation on states -/

/-- **A renaming of `Y` into `Y'`** (the same roster up to renaming): equivalences of the four index
types of the roster (atoms, ordinary records, pending records, origins) such that the roster of `Y`,
renamed along them, is the roster of `Y'`. -/
structure RIso (Y Y' : GState L) where
  ea : Y.st.aIdx ≃ Y'.st.aIdx
  eo : Y.st.ord.idx ≃ Y'.st.ord.idx
  ep : Y.st.pend.idx ≃ Y'.st.pend.idx
  eg : Y.geo.oIdx ≃ Y'.geo.oIdx
  view : reindex (rosterView Y) ea eo ep eg = rosterView Y'

/-- **The same roster up to renaming.** -/
def SameRoster (Y Y' : GState L) : Prop := Nonempty (RIso Y Y')

namespace RIso
variable {Y Y' Y'' : GState L}

/-- The identity renaming. -/
def refl (Y : GState L) : RIso Y Y :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _, rfl⟩

/-- The inverse renaming. -/
def symm (e : RIso Y Y') : RIso Y' Y :=
  ⟨e.ea.symm, e.eo.symm, e.ep.symm, e.eg.symm,
    reindex_symm (R := rosterView Y) (R' := rosterView Y') e.ea e.eo e.ep e.eg e.view⟩

/-- The composed renaming. -/
def trans (e : RIso Y Y') (e' : RIso Y' Y'') : RIso Y Y'' :=
  ⟨e.ea.trans e'.ea, e.eo.trans e'.eo, e.ep.trans e'.ep, e.eg.trans e'.eg,
    reindex_comp (R := rosterView Y) (R' := rosterView Y') (R'' := rosterView Y'') e.ea e.eo e.ep
      e.eg e'.ea e'.eo e'.ep e'.eg e.view e'.view⟩

/-- Equal rosters: the casts of the index types. -/
def ofEq (h : rosterView Y = rosterView Y') : RIso Y Y' :=
  ⟨Equiv.cast (congrArg Roster.aIdx h), Equiv.cast (congrArg Roster.oIdx h),
    Equiv.cast (congrArg Roster.pIdx h), Equiv.cast (congrArg Roster.gIdx h), reindex_cast h⟩

end RIso

/-- **`SameRoster` is an equivalence relation.** -/
theorem sameRoster_equivalence : Equivalence (@SameRoster L) :=
  ⟨fun Y => ⟨RIso.refl Y⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- **Equality of rosters implies the relation.** -/
theorem sameRoster_of_eq {Y Y' : GState L} (h : rosterView Y = rosterView Y') : SameRoster Y Y' :=
  ⟨RIso.ofEq h⟩

/-! ## The fields that do not depend on the cells: what sums and counts over names read -/

section Fields
variable {R R' : Roster L} (ea : R.aIdx ≃ R'.aIdx) (eo : R.oIdx ≃ R'.oIdx) (ep : R.pIdx ≃ R'.pIdx)
  (eg : R.gIdx ≃ R'.gIdx)

theorem reindex_ometa (h : reindex R ea eo ep eg = R') (i : R.oIdx) :
    (R'.ometa (eo i)).1 = (R.ometa i).1 ∧ (R'.ometa (eo i)).2.1 = (R.ometa i).2.1 ∧
      (R'.ometa (eo i)).2.2.1 = (R.ometa i).2.2.1 := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg i ⊢
  simp only [reindex, Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, -, rfl, -, -, -, -, h9, -⟩ := h
  simp only [heq_eq_eq] at h9
  rw [← h9]
  simp

theorem reindex_pmeta (h : reindex R ea eo ep eg = R') (q : R.pIdx) :
    (R'.pmeta (ep q)).1 = (R.pmeta q).1 ∧ (R'.pmeta (ep q)).2.1 = (R.pmeta q).2.1 ∧
      (R'.pmeta (ep q)).2.2.1 = (R.pmeta q).2.2.1 := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg q ⊢
  simp only [reindex, Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, -, rfl, -, -, -, -, -, -, h11, -⟩ := h
  simp only [heq_eq_eq] at h11
  rw [← h11]
  simp

theorem reindex_gmeta (h : reindex R ea eo ep eg = R') (r : R.gIdx) :
    R'.gmeta (eg r) = R.gmeta r ∧ ∀ q, R'.orig (ep q) = eg (R.orig q) := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg r ⊢
  simp only [reindex, Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, -, rfl, -, -, -, -, -, -, -, rfl, rfl, -, h15, h16⟩ := h
  simp only [heq_eq_eq] at h15 h16
  rw [← h15, ← h16]
  simp

end Fields

namespace RIso
variable {Y Y' : GState L}

/-- Grade, anchor and weight of an ordinary name are carried. -/
theorem ord_meta (e : RIso Y Y') (i : Y.st.ord.idx) :
    (Y'.st.ord.entry (e.eo i)).grade = (Y.st.ord.entry i).grade ∧
      (Y'.st.ord.entry (e.eo i)).anchor = (Y.st.ord.entry i).anchor ∧
      (Y'.st.ord.entry (e.eo i)).weight = (Y.st.ord.entry i).weight :=
  reindex_ometa (R := rosterView Y) (R' := rosterView Y') e.ea e.eo e.ep e.eg e.view i

/-- Grade, anchor and weight of a pending name are carried. -/
theorem pend_meta (e : RIso Y Y') (q : Y.st.pend.idx) :
    (Y'.st.pend.entry (e.ep q)).grade = (Y.st.pend.entry q).grade ∧
      (Y'.st.pend.entry (e.ep q)).anchor = (Y.st.pend.entry q).anchor ∧
      (Y'.st.pend.entry (e.ep q)).weight = (Y.st.pend.entry q).weight :=
  reindex_pmeta (R := rosterView Y) (R' := rosterView Y') e.ea e.eo e.ep e.eg e.view q

/-- The origin of a pending name, with its `(I_o, n_o)` and liveness, is carried. -/
theorem orig_meta (e : RIso Y Y') (q : Y.st.pend.idx) :
    Y'.orig (e.ep q) = e.eg (Y.orig q) ∧
      (Y'.geo.origin (Y'.orig (e.ep q))).I = (Y.geo.origin (Y.orig q)).I ∧
      (Y'.geo.origin (Y'.orig (e.ep q))).n = (Y.geo.origin (Y.orig q)).n ∧
      Y'.geo.live (Y'.orig (e.ep q)) = Y.geo.live (Y.orig q) := by
  have h := reindex_gmeta (R := rosterView Y) (R' := rosterView Y') e.ea e.eo e.ep e.eg e.view
    (Y.orig q)
  have h1 : Y'.orig (e.ep q) = e.eg (Y.orig q) := h.2 q
  have h2 := h.1
  simp only [rosterView, Prod.mk.injEq] at h2
  rw [h1]
  exact ⟨rfl, h2.1, h2.2.1, h2.2.2⟩

/-- The clock and the cells are equal. -/
theorem k_eq (e : RIso Y Y') : Y'.st.k = Y.st.k := (congrArg Roster.k e.view).symm
theorem part_eq (e : RIso Y Y') : Y'.st.part = Y.st.part := (congrArg Roster.part e.view).symm

end RIso

end I1QRel
