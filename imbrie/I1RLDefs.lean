import imbrie.I1QRel
import imbrie.I1ZDefs

/-! # I1RLDefs · "the same names inside `K`": the local relation of Lemma RL (stage RL-1)

Round `i1c`, worker Z5. Log `I1RL_log.md` §RL-1.

**Source.** `formal_run.md` (FR) §7.2, Lemma RL (l.865–871): "`o` is an object of `(H′, μ′)` with the same
metadata and the same box". `I1JLoc.rl_not_sameRoster` shows that this cannot be read through
`I1QRel.SameRoster`: a Lean booking is a set of **cell indices** of a global partition of `Λ = Fin L`, and a
merge outside the box renumbers the cells inside it. Here the metadata are read **as sets of sites**
(`Partition.phys`), and only for the names that lie in a set of sites `K`.

* **Supports** (the sites a name's metadata refer to): an atom, the sites of its booking and of its kind
  (`bareSites` of a bare term, anchor and `I⁰` of a positive atom, the core of a table); an ordinary record,
  its anchor and the sites of its booking; a pending record, its anchor, the sites of its booking and of its
  extent (`base`), and the interval `I_o` of its origin; an origin, its interval `I_o`.
* **`LocIso K Y Y'`**: the same clock; the same cells of `Λ` contained in `K` (as sets of sites) with the same
  flags; the same plus label on `K`; and four bijections between the names lying in `K` (atoms, ordinary
  records, pending records whose origin interval is a nonempty subset of `K`, origins with a nonempty interval in
  `K`), preserving the kind of an atom with the table budget erased (`I1ZDefs.eraseρ`, as in the roster), grade,
  anchor, weight, booking and extent **as sets of sites**, `(I_o, n_o, live)` of origins, and commuting with
  the origin map. The registers `N⁺`, `N^R` and the flag `nz` are not compared (`N^R(y, p)` sums over names
  that need not lie in `K`; `nz` is not a field of the roster, `I1ZDefs.rosterView`).
* `LocRel K Y Y' := Nonempty (LocIso K Y Y')`: reflexive (`LocIso.refl`), symmetric (`LocIso.symm`),
  transitive (`LocIso.trans`), monotone in `K` (`LocIso.mono`).
* **`locRel_of_sameRoster`**: `SameRoster Y Y'` (equal partitions, cell-indexed bookings) implies `LocRel K Y Y'`
  for **every** `K`. (The converse fails: `I1RLInst`.)
* `restrictEquiv`: the tool that restricts an equivalence of domains to sub-domains with corresponding
  predicates (used for `mono` and for the strong step, `I1RLStep`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RLDefs

open PX PX.PW I1ZDefs I1QRel

variable {L : ℕ}

/-! ## Supports -/

/-- The sites read by the kind of an atom: `bareSites` of a bare term, anchor and `I⁰` of a positive atom,
the core of a table. -/
def kindSupp : AtomKind L → Finset (Fin L)
  | .bare src => bareSites src
  | .pos _ x _ I0 => insert x I0
  | .table K _ => K

theorem kindSupp_eraseρ (k : AtomKind L) : kindSupp (eraseρ k) = kindSupp k := by
  cases k <;> rfl

/-- The support of an atom: the sites of its booking and of its kind. -/
def aSupp (Y : GState L) (j : Y.st.aIdx) : Finset (Fin L) :=
  Y.st.part.phys (Y.st.atom j).book ∪ kindSupp (Y.st.atom j).kind

/-- The support of an ordinary record: its anchor and the sites of its booking. -/
def oSupp (Y : GState L) (i : Y.st.ord.idx) : Finset (Fin L) :=
  insert (Y.st.ord.entry i).anchor (Y.st.part.phys (Y.st.ord.entry i).book)

/-- The support of a pending record: its anchor, the sites of its booking and extent, `I_o`. -/
def pSupp (Y : GState L) (q : Y.st.pend.idx) : Finset (Fin L) :=
  insert (Y.st.pend.entry q).anchor
    (Y.st.part.phys (Y.st.pend.entry q).book ∪ Y.st.part.phys (Y.st.pend.entry q).base ∪ (Y.ori q).I)

/-- Atoms lying in `K`. -/
abbrev ASub (K : Finset (Fin L)) (Y : GState L) : Type := {j : Y.st.aIdx // aSupp Y j ⊆ K}
/-- Ordinary records lying in `K`. -/
abbrev OSub (K : Finset (Fin L)) (Y : GState L) : Type := {i : Y.st.ord.idx // oSupp Y i ⊆ K}
/-- Pending records lying in `K` (their origin interval a nonempty subset of `K`). -/
abbrev PSub (K : Finset (Fin L)) (Y : GState L) : Type :=
  {q : Y.st.pend.idx // pSupp Y q ⊆ K ∧ (Y.ori q).I.Nonempty}
/-- Origins lying in `K` (a nonempty interval inside `K`). -/
abbrev GSub (K : Finset (Fin L)) (Y : GState L) : Type :=
  {o : Y.geo.oIdx // (Y.geo.origin o).I ⊆ K ∧ (Y.geo.origin o).I.Nonempty}

theorem ori_sub_pSupp (Y : GState L) (q : Y.st.pend.idx) : (Y.ori q).I ⊆ pSupp Y q :=
  Finset.subset_union_right.trans (Finset.subset_insert _ _)

theorem anchor_mem_pSupp (Y : GState L) (q : Y.st.pend.idx) : (Y.st.pend.entry q).anchor ∈ pSupp Y q :=
  Finset.mem_insert_self _ _

theorem book_sub_pSupp (Y : GState L) (q : Y.st.pend.idx) :
    Y.st.part.phys (Y.st.pend.entry q).book ⊆ pSupp Y q :=
  (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)

theorem base_sub_pSupp (Y : GState L) (q : Y.st.pend.idx) :
    Y.st.part.phys (Y.st.pend.entry q).base ⊆ pSupp Y q :=
  (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)

/-- The origin of a pending record lying in `K` lies in `K`. -/
def PSub.orig {K : Finset (Fin L)} {Y : GState L} (q : PSub K Y) : GSub K Y :=
  ⟨Y.orig q.1, (ori_sub_pSupp Y q.1).trans q.2.1, q.2.2⟩

/-- **The cells contained in `K` agree** (as sets of sites), with their flags. -/
def CellsAgree (K : Finset (Fin L)) (P1 : Partition L) (f1 : Fin P1.n → Bool) (P2 : Partition L)
    (f2 : Fin P2.n → Bool) : Prop :=
  ∀ S : Finset (Fin L), S ⊆ K → ∀ b : Bool,
    (∃ c, P1.cell c = S ∧ f1 c = b) ↔ (∃ c, P2.cell c = S ∧ f2 c = b)

/-! ## The relation -/

/-- **`Y` and `Y'` have the same names inside `K`.** -/
structure LocIso (K : Finset (Fin L)) (Y Y' : GState L) where
  k_eq : Y'.st.k = Y.st.k
  cells : CellsAgree K Y.st.part Y.st.isPart Y'.st.part Y'.st.isPart
  plus : ∀ i ∈ K, Y'.st.plus i = Y.st.plus i
  ea : ASub K Y ≃ ASub K Y'
  ea_kind : ∀ j, eraseρ (Y'.st.atom (ea j).1).kind = eraseρ (Y.st.atom j.1).kind
  ea_book : ∀ j, Y'.st.part.phys (Y'.st.atom (ea j).1).book = Y.st.part.phys (Y.st.atom j.1).book
  eo : OSub K Y ≃ OSub K Y'
  eo_grade : ∀ i, (Y'.st.ord.entry (eo i).1).grade = (Y.st.ord.entry i.1).grade
  eo_anchor : ∀ i, (Y'.st.ord.entry (eo i).1).anchor = (Y.st.ord.entry i.1).anchor
  eo_weight : ∀ i, (Y'.st.ord.entry (eo i).1).weight = (Y.st.ord.entry i.1).weight
  eo_book : ∀ i,
    Y'.st.part.phys (Y'.st.ord.entry (eo i).1).book = Y.st.part.phys (Y.st.ord.entry i.1).book
  ep : PSub K Y ≃ PSub K Y'
  ep_grade : ∀ q, (Y'.st.pend.entry (ep q).1).grade = (Y.st.pend.entry q.1).grade
  ep_anchor : ∀ q, (Y'.st.pend.entry (ep q).1).anchor = (Y.st.pend.entry q.1).anchor
  ep_weight : ∀ q, (Y'.st.pend.entry (ep q).1).weight = (Y.st.pend.entry q.1).weight
  ep_book : ∀ q,
    Y'.st.part.phys (Y'.st.pend.entry (ep q).1).book = Y.st.part.phys (Y.st.pend.entry q.1).book
  ep_base : ∀ q,
    Y'.st.part.phys (Y'.st.pend.entry (ep q).1).base = Y.st.part.phys (Y.st.pend.entry q.1).base
  eg : GSub K Y ≃ GSub K Y'
  eg_I : ∀ o, (Y'.geo.origin (eg o).1).I = (Y.geo.origin o.1).I
  eg_n : ∀ o, (Y'.geo.origin (eg o).1).n = (Y.geo.origin o.1).n
  eg_live : ∀ o, Y'.geo.live (eg o).1 = Y.geo.live o.1
  ep_orig : ∀ q, eg (PSub.orig q) = PSub.orig (ep q)

/-- **The local relation.** -/
def LocRel (K : Finset (Fin L)) (Y Y' : GState L) : Prop := Nonempty (LocIso K Y Y')

/-! ## Restricting an equivalence of domains -/

/-- An equivalence of domains `{j // D j} ≃ {j' // D' j'}` restricted to sub-domains `U ⊆ D`, `U' ⊆ D'` that
correspond under it. -/
def restrictEquiv {α α' : Type} {D : α → Prop} {D' : α' → Prop} (e0 : {j // D j} ≃ {j' // D' j'})
    {U : α → Prop} {U' : α' → Prop} (hU : ∀ j, U j → D j) (hU' : ∀ j', U' j' → D' j')
    (h : ∀ j : {j // D j}, U j.1 ↔ U' (e0 j).1) : {j // U j} ≃ {j' // U' j'} where
  toFun j := ⟨(e0 ⟨j.1, hU _ j.2⟩).1, (h _).1 j.2⟩
  invFun j' := ⟨(e0.symm ⟨j'.1, hU' _ j'.2⟩).1,
    (h _).2 (by rw [Equiv.apply_symm_apply]; exact j'.2)⟩
  left_inv j := by
    apply Subtype.ext
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv j' := by
    apply Subtype.ext
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]

theorem restrictEquiv_apply {α α' : Type} {D : α → Prop} {D' : α' → Prop}
    (e0 : {j // D j} ≃ {j' // D' j'}) {U : α → Prop} {U' : α' → Prop} (hU : ∀ j, U j → D j)
    (hU' : ∀ j', U' j' → D' j') (h : ∀ j : {j // D j}, U j.1 ↔ U' (e0 j).1) (j : {j // U j}) :
    (restrictEquiv e0 hU hU' h j).1 = (e0 ⟨j.1, hU _ j.2⟩).1 := rfl

namespace LocIso
variable {K : Finset (Fin L)} {Y Y' Y'' : GState L}

theorem aSupp_ea (e : LocIso K Y Y') (j : ASub K Y) : aSupp Y' (e.ea j).1 = aSupp Y j.1 := by
  unfold aSupp
  rw [e.ea_book, ← kindSupp_eraseρ, e.ea_kind, kindSupp_eraseρ]

theorem oSupp_eo (e : LocIso K Y Y') (i : OSub K Y) : oSupp Y' (e.eo i).1 = oSupp Y i.1 := by
  unfold oSupp
  rw [e.eo_book, e.eo_anchor]

theorem ori_ep (e : LocIso K Y Y') (q : PSub K Y) : (Y'.ori (e.ep q).1).I = (Y.ori q.1).I := by
  have h := congrArg (fun o : GSub K Y' => (Y'.geo.origin o.1).I) (e.ep_orig q)
  rw [e.eg_I] at h
  exact h.symm

theorem live_ep (e : LocIso K Y Y') (q : PSub K Y) :
    Y'.geo.live (Y'.orig (e.ep q).1) = Y.geo.live (Y.orig q.1) := by
  have h := congrArg (fun o : GSub K Y' => Y'.geo.live o.1) (e.ep_orig q)
  rw [e.eg_live] at h
  exact h.symm

theorem pSupp_ep (e : LocIso K Y Y') (q : PSub K Y) : pSupp Y' (e.ep q).1 = pSupp Y q.1 := by
  unfold pSupp
  rw [e.ep_anchor, e.ep_book, e.ep_base, e.ori_ep]

/-- **Reflexivity.** -/
def refl (K : Finset (Fin L)) (Y : GState L) : LocIso K Y Y where
  k_eq := rfl
  cells := fun _ _ _ => Iff.rfl
  plus := fun _ _ => rfl
  ea := Equiv.refl _
  ea_kind := fun _ => rfl
  ea_book := fun _ => rfl
  eo := Equiv.refl _
  eo_grade := fun _ => rfl
  eo_anchor := fun _ => rfl
  eo_weight := fun _ => rfl
  eo_book := fun _ => rfl
  ep := Equiv.refl _
  ep_grade := fun _ => rfl
  ep_anchor := fun _ => rfl
  ep_weight := fun _ => rfl
  ep_book := fun _ => rfl
  ep_base := fun _ => rfl
  eg := Equiv.refl _
  eg_I := fun _ => rfl
  eg_n := fun _ => rfl
  eg_live := fun _ => rfl
  ep_orig := fun _ => rfl

/-- **Symmetry.** -/
def symm (e : LocIso K Y Y') : LocIso K Y' Y where
  k_eq := e.k_eq.symm
  cells := fun S hS b => (e.cells S hS b).symm
  plus := fun i hi => (e.plus i hi).symm
  ea := e.ea.symm
  ea_kind := fun j => by
    have h := e.ea_kind (e.ea.symm j); rw [Equiv.apply_symm_apply] at h; exact h.symm
  ea_book := fun j => by
    have h := e.ea_book (e.ea.symm j); rw [Equiv.apply_symm_apply] at h; exact h.symm
  eo := e.eo.symm
  eo_grade := fun i => by
    have h := e.eo_grade (e.eo.symm i); rw [Equiv.apply_symm_apply] at h; exact h.symm
  eo_anchor := fun i => by
    have h := e.eo_anchor (e.eo.symm i); rw [Equiv.apply_symm_apply] at h; exact h.symm
  eo_weight := fun i => by
    have h := e.eo_weight (e.eo.symm i); rw [Equiv.apply_symm_apply] at h; exact h.symm
  eo_book := fun i => by
    have h := e.eo_book (e.eo.symm i); rw [Equiv.apply_symm_apply] at h; exact h.symm
  ep := e.ep.symm
  ep_grade := fun q => by
    have h := e.ep_grade (e.ep.symm q); rw [Equiv.apply_symm_apply] at h; exact h.symm
  ep_anchor := fun q => by
    have h := e.ep_anchor (e.ep.symm q); rw [Equiv.apply_symm_apply] at h; exact h.symm
  ep_weight := fun q => by
    have h := e.ep_weight (e.ep.symm q); rw [Equiv.apply_symm_apply] at h; exact h.symm
  ep_book := fun q => by
    have h := e.ep_book (e.ep.symm q); rw [Equiv.apply_symm_apply] at h; exact h.symm
  ep_base := fun q => by
    have h := e.ep_base (e.ep.symm q); rw [Equiv.apply_symm_apply] at h; exact h.symm
  eg := e.eg.symm
  eg_I := fun o => by
    have h := e.eg_I (e.eg.symm o); rw [Equiv.apply_symm_apply] at h; exact h.symm
  eg_n := fun o => by
    have h := e.eg_n (e.eg.symm o); rw [Equiv.apply_symm_apply] at h; exact h.symm
  eg_live := fun o => by
    have h := e.eg_live (e.eg.symm o); rw [Equiv.apply_symm_apply] at h; exact h.symm
  ep_orig := fun q => by
    have h := e.ep_orig (e.ep.symm q)
    rw [Equiv.apply_symm_apply] at h
    rw [← h, Equiv.symm_apply_apply]

/-- **Transitivity.** -/
def trans (e : LocIso K Y Y') (e' : LocIso K Y' Y'') : LocIso K Y Y'' where
  k_eq := e'.k_eq.trans e.k_eq
  cells := fun S hS b => (e.cells S hS b).trans (e'.cells S hS b)
  plus := fun i hi => (e'.plus i hi).trans (e.plus i hi)
  ea := e.ea.trans e'.ea
  ea_kind := fun j => (e'.ea_kind (e.ea j)).trans (e.ea_kind j)
  ea_book := fun j => (e'.ea_book (e.ea j)).trans (e.ea_book j)
  eo := e.eo.trans e'.eo
  eo_grade := fun i => (e'.eo_grade (e.eo i)).trans (e.eo_grade i)
  eo_anchor := fun i => (e'.eo_anchor (e.eo i)).trans (e.eo_anchor i)
  eo_weight := fun i => (e'.eo_weight (e.eo i)).trans (e.eo_weight i)
  eo_book := fun i => (e'.eo_book (e.eo i)).trans (e.eo_book i)
  ep := e.ep.trans e'.ep
  ep_grade := fun q => (e'.ep_grade (e.ep q)).trans (e.ep_grade q)
  ep_anchor := fun q => (e'.ep_anchor (e.ep q)).trans (e.ep_anchor q)
  ep_weight := fun q => (e'.ep_weight (e.ep q)).trans (e.ep_weight q)
  ep_book := fun q => (e'.ep_book (e.ep q)).trans (e.ep_book q)
  ep_base := fun q => (e'.ep_base (e.ep q)).trans (e.ep_base q)
  eg := e.eg.trans e'.eg
  eg_I := fun o => (e'.eg_I (e.eg o)).trans (e.eg_I o)
  eg_n := fun o => (e'.eg_n (e.eg o)).trans (e.eg_n o)
  eg_live := fun o => (e'.eg_live (e.eg o)).trans (e.eg_live o)
  ep_orig := fun q => by
    show e'.eg (e.eg (PSub.orig q)) = PSub.orig (e'.ep (e.ep q))
    rw [e.ep_orig, e'.ep_orig]

/-- **Monotonicity in `K`**: the names inside a smaller set. -/
def mono (e : LocIso K Y Y') {K' : Finset (Fin L)} (hK : K' ⊆ K) : LocIso K' Y Y' where
  k_eq := e.k_eq
  cells := fun S hS b => e.cells S (hS.trans hK) b
  plus := fun i hi => e.plus i (hK hi)
  ea := restrictEquiv e.ea (fun _ h => h.trans hK) (fun _ h => h.trans hK)
    (fun j => by rw [e.aSupp_ea])
  ea_kind := fun _ => e.ea_kind _
  ea_book := fun _ => e.ea_book _
  eo := restrictEquiv e.eo (fun _ h => h.trans hK) (fun _ h => h.trans hK)
    (fun i => by rw [e.oSupp_eo])
  eo_grade := fun _ => e.eo_grade _
  eo_anchor := fun _ => e.eo_anchor _
  eo_weight := fun _ => e.eo_weight _
  eo_book := fun _ => e.eo_book _
  ep := restrictEquiv e.ep (fun _ h => ⟨h.1.trans hK, h.2⟩) (fun _ h => ⟨h.1.trans hK, h.2⟩)
    (fun q => by rw [e.pSupp_ep, e.ori_ep])
  ep_grade := fun _ => e.ep_grade _
  ep_anchor := fun _ => e.ep_anchor _
  ep_weight := fun _ => e.ep_weight _
  ep_book := fun _ => e.ep_book _
  ep_base := fun _ => e.ep_base _
  eg := restrictEquiv e.eg (fun _ h => ⟨h.1.trans hK, h.2⟩) (fun _ h => ⟨h.1.trans hK, h.2⟩)
    (fun o => by rw [e.eg_I])
  eg_I := fun _ => e.eg_I _
  eg_n := fun _ => e.eg_n _
  eg_live := fun _ => e.eg_live _
  ep_orig := fun q => Subtype.ext (by
    have h := congrArg Subtype.val (e.ep_orig ⟨q.1, q.2.1.trans hK, q.2.2⟩)
    exact h)

end LocIso

/-! ## `SameRoster` implies the local relation for every `K` -/

section Roster
variable {R R' : Roster L} (ea : R.aIdx ≃ R'.aIdx) (eo : R.oIdx ≃ R'.oIdx) (ep : R.pIdx ≃ R'.pIdx)
  (eg : R.gIdx ≃ R'.gIdx)

theorem reindex_cells (h : reindex R ea eo ep eg = R') (K : Finset (Fin L)) :
    CellsAgree K R.part R.isPart R'.part R'.isPart := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg ⊢
  simp only [reindex, Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, h3, -⟩ := h
  simp only [heq_eq_eq] at h3
  subst h3
  exact fun _ _ _ => Iff.rfl

theorem reindex_atom (h : reindex R ea eo ep eg = R') (j : R.aIdx) :
    R'.akind (ea j) = R.akind j ∧ R'.part.phys (R'.abook (ea j)) = R.part.phys (R.abook j) := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg j ⊢
  simp only [reindex, Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, -, rfl, -, h6, h7, -⟩ := h
  simp only [heq_eq_eq] at h6 h7
  rw [← h6, ← h7]
  simp only [Equiv.symm_apply_apply, and_self]

theorem reindex_obook (h : reindex R ea eo ep eg = R') (i : R.oIdx) :
    R'.part.phys (R'.ometa (eo i)).2.2.2 = R.part.phys (R.ometa i).2.2.2 := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg i ⊢
  simp only [reindex, Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, -, rfl, -, -, -, -, h9, -⟩ := h
  simp only [heq_eq_eq] at h9
  rw [← h9]
  simp only [Equiv.symm_apply_apply]

theorem reindex_pbook (h : reindex R ea eo ep eg = R') (q : R.pIdx) :
    R'.part.phys (R'.pmeta (ep q)).2.2.2.1 = R.part.phys (R.pmeta q).2.2.2.1 ∧
      R'.part.phys (R'.pmeta (ep q)).2.2.2.2 = R.part.phys (R.pmeta q).2.2.2.2 := by
  rcases R with ⟨k, part, isPart, plus, A, akind, abook, O, ometa, Q, pmeta, Npos, Nres, G, gmeta,
    orig⟩
  rcases R' with ⟨k', part', isPart', plus', A', akind', abook', O', ometa', Q', pmeta', Npos', Nres',
    G', gmeta', orig'⟩
  dsimp only at ea eo ep eg q ⊢
  simp only [reindex, Roster.mk.injEq] at h
  obtain ⟨rfl, rfl, -, rfl, -, -, -, -, -, -, h11, -⟩ := h
  simp only [heq_eq_eq] at h11
  rw [← h11]
  simp only [Equiv.symm_apply_apply, and_self]

end Roster

section OfRIso
variable {Y Y' : GState L}

theorem rAtomMeta (e : RIso Y Y') (j : Y.st.aIdx) :
    eraseρ (Y'.st.atom (e.ea j)).kind = eraseρ (Y.st.atom j).kind ∧
      Y'.st.part.phys (Y'.st.atom (e.ea j)).book = Y.st.part.phys (Y.st.atom j).book :=
  reindex_atom (R := rosterView Y) (R' := rosterView Y') e.ea e.eo e.ep e.eg e.view j

theorem rOrdBook (e : RIso Y Y') (i : Y.st.ord.idx) :
    Y'.st.part.phys (Y'.st.ord.entry (e.eo i)).book = Y.st.part.phys (Y.st.ord.entry i).book :=
  reindex_obook (R := rosterView Y) (R' := rosterView Y') e.ea e.eo e.ep e.eg e.view i

theorem rPendBook (e : RIso Y Y') (q : Y.st.pend.idx) :
    Y'.st.part.phys (Y'.st.pend.entry (e.ep q)).book = Y.st.part.phys (Y.st.pend.entry q).book ∧
      Y'.st.part.phys (Y'.st.pend.entry (e.ep q)).base = Y.st.part.phys (Y.st.pend.entry q).base :=
  reindex_pbook (R := rosterView Y) (R' := rosterView Y') e.ea e.eo e.ep e.eg e.view q

theorem rOrigData (e : RIso Y Y') (o : Y.geo.oIdx) :
    (Y'.geo.origin (e.eg o)).I = (Y.geo.origin o).I ∧ (Y'.geo.origin (e.eg o)).n = (Y.geo.origin o).n ∧
      Y'.geo.live (e.eg o) = Y.geo.live o := by
  have h := (reindex_gmeta (R := rosterView Y) (R' := rosterView Y') e.ea e.eo e.ep e.eg e.view o).1
  simp only [rosterView, Prod.mk.injEq] at h
  exact h

theorem rASupp (e : RIso Y Y') (j : Y.st.aIdx) : aSupp Y' (e.ea j) = aSupp Y j := by
  unfold aSupp
  rw [(rAtomMeta e j).2, ← kindSupp_eraseρ, (rAtomMeta e j).1, kindSupp_eraseρ]

theorem rOSupp (e : RIso Y Y') (i : Y.st.ord.idx) : oSupp Y' (e.eo i) = oSupp Y i := by
  unfold oSupp
  rw [rOrdBook e, (e.ord_meta i).2.1]

theorem rOri (e : RIso Y Y') (q : Y.st.pend.idx) : (Y'.ori (e.ep q)).I = (Y.ori q).I :=
  (e.orig_meta q).2.1

theorem rPSupp (e : RIso Y Y') (q : Y.st.pend.idx) : pSupp Y' (e.ep q) = pSupp Y q := by
  unfold pSupp
  rw [(rPendBook e q).1, (rPendBook e q).2, (e.pend_meta q).2.1, rOri e]

/-- **A renaming of rosters gives the local relation on every `K`.** -/
def LocIso.ofRIso (e : RIso Y Y') (K : Finset (Fin L)) : LocIso K Y Y' where
  k_eq := e.k_eq
  cells := reindex_cells (R := rosterView Y) (R' := rosterView Y') e.ea e.eo e.ep e.eg e.view K
  plus := fun i _ => congrFun (congrArg Roster.plus e.view).symm i
  ea := Equiv.subtypeEquiv e.ea fun j => by rw [rASupp e]
  ea_kind := fun j => (rAtomMeta e j.1).1
  ea_book := fun j => (rAtomMeta e j.1).2
  eo := Equiv.subtypeEquiv e.eo fun i => by rw [rOSupp e]
  eo_grade := fun i => (e.ord_meta i.1).1
  eo_anchor := fun i => (e.ord_meta i.1).2.1
  eo_weight := fun i => (e.ord_meta i.1).2.2
  eo_book := fun i => rOrdBook e i.1
  ep := Equiv.subtypeEquiv e.ep fun q => by rw [rPSupp e, rOri e]
  ep_grade := fun q => (e.pend_meta q.1).1
  ep_anchor := fun q => (e.pend_meta q.1).2.1
  ep_weight := fun q => (e.pend_meta q.1).2.2
  ep_book := fun q => (rPendBook e q.1).1
  ep_base := fun q => (rPendBook e q.1).2
  eg := Equiv.subtypeEquiv e.eg fun o => by rw [(rOrigData e o).1]
  eg_I := fun o => (rOrigData e o.1).1
  eg_n := fun o => (rOrigData e o.1).2.1
  eg_live := fun o => (rOrigData e o.1).2.2
  ep_orig := fun q => Subtype.ext (e.orig_meta q.1).1.symm

/-- **`SameRoster` implies the local relation on every `K`** (RL-1). -/
theorem locRel_of_sameRoster {Y Y' : GState L} (h : SameRoster Y Y') (K : Finset (Fin L)) :
    LocRel K Y Y' :=
  h.elim fun e => ⟨LocIso.ofRIso e K⟩

end OfRIso

end I1RLDefs
