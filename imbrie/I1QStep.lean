import imbrie.I1QPass
import imbrie.I1QRel
import imbrie.I1QOver
import imbrie.I1QNat

/-! # I1QStep · one strong step at given commits preserves the relation (stage Q-3)

Round `i1c`, worker Z3. Log `I1Q_log.md` §Q-3.

The strong step of the formal run, `FH.opData P D Z bs x R'` (commits `bs`, cells `x` after the
commit, any diagonalisation rule `D`, any register `R'` stored and stripped), decides its index types
by tests of metadata only:

* assignment of an atom to a new table (`RS.AsgAtom`: a table's core meets `B`, or a booking cell of
  a bare/positive atom meets `B`): reads kinds (budgets erased: only the core) and bookings;
* assignment of a pending record (`RS.AsgPend`: grade `< b`, live origin, `I_o ⊆ C`), release (grade
  `≥ b` and origin retired), retirement (`FH.oRet`: live and `I_o ⊆ C`): read grades, origins and
  liveness;
* the table chosen for an assigned item is `Classical.choose` of the existence of a table whose
  test passes: the tests being equal as predicates (`propext`), the same table is chosen
  (`asgA_eq`, `asgQ_eq`).

Values enter only operators (rotations, tables, carried records) and the budgets `ρ_τ`, which the
roster erases. **`step_sameRoster`**: two related intermediate states, parameters with the same
schedule `a` (for `b_k`), the same commits and cells: the outputs (any `D`, `D'`, `R'`, `R''`) are
related. `pendGF_step`: the pending records stay finitely many per grade. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1QStep

open PX PX.PW PX.RS PX.FH I1QRel I1QOver I1QNat I1QPass

variable {L : ℕ}

section Tests
variable {Pt : Partition L} {W W' : GOver L Pt}

/-- **Assignment of an atom is carried.** -/
theorem asgAtom_iff (e : RIsoO W W') (B : PP.Iv) (j : W.gs.st.aIdx) :
    AsgAtom W'.gs B (e.ea j) ↔ AsgAtom W.gs B j := by
  have hk := e.akind j
  have hb := e.abook j
  unfold AsgAtom
  generalize W'.gs.st.atom (e.ea j) = d' at hk hb ⊢
  generalize W.gs.st.atom j = d at hk hb ⊢
  rcases d' with ⟨op', k', b'⟩
  rcases d with ⟨op, k, b⟩
  dsimp only at hk hb ⊢
  subst hb
  cases k <;> cases k' <;> simp_all [I1ZDefs.eraseρ]

/-- **Assignment of a pending record is carried.** -/
theorem asgPend_iff {P P' : Params} (e : RIsoO W W') (hm : SameMeta P P') (C : PP.Iv)
    (q : W.gs.st.pend.idx) : AsgPend P' W'.gs C (e.ep q) ↔ AsgPend P W.gs C q := by
  unfold AsgPend GState.ori
  rw [e.pgr, hm.b, e.k, e.orig, e.glive, e.gI]

/-- **Retirement is carried.** -/
theorem oRet_eq (e : RIsoO W W') (bs : List (PP.Iv × PP.Iv × PP.Iv)) (o : W.gs.geo.oIdx) :
    oRet W'.gs bs (e.eg o) = oRet W.gs bs o := by
  unfold oRet
  rw [e.glive, e.gI]

section Choice
variable {P P' : Params} (D : Diag L) (D' : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC)

private theorem asgA_def (P : Params) (D : Diag L) (Z : GState L)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC) (j : Z.st.aIdx) :
    (opStrong P D Z bs x).asgA j =
      if h : ∃ τ : OTIdx (L := L) bs, AsgAtom Z (oB τ) j then some (Classical.choose h) else none :=
  rfl

private theorem asgQ_def (P : Params) (D : Diag L) (Z : GState L)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC) (q : Z.st.pend.idx) :
    (opStrong P D Z bs x).asgQ q =
      if h : ∃ τ : OTIdx (L := L) bs, AsgPend P Z (oC τ) q then some (Classical.choose h) else none :=
  rfl

/-- **The same table is chosen for an atom.** -/
theorem asgA_eq (e : RIsoO W W') (j : W.gs.st.aIdx) :
    (opStrong P' D' W'.gs bs x).asgA (e.ea j) = (opStrong P D W.gs bs x).asgA j := by
  have hp : (fun τ : OTIdx (L := L) bs => AsgAtom W'.gs (oB τ) (e.ea j)) =
      (fun τ : OTIdx (L := L) bs => AsgAtom W.gs (oB τ) j) :=
    funext fun τ => propext (asgAtom_iff e _ j)
  rw [asgA_def, asgA_def]
  exact congrArg (fun p : OTIdx (L := L) bs → Prop =>
    if h : ∃ τ, p τ then some (Classical.choose h) else none) hp

/-- **The same table is chosen for a pending record.** -/
theorem asgQ_eq (e : RIsoO W W') (hm : SameMeta P P') (q : W.gs.st.pend.idx) :
    (opStrong P' D' W'.gs bs x).asgQ (e.ep q) = (opStrong P D W.gs bs x).asgQ q := by
  have hp : (fun τ : OTIdx (L := L) bs => AsgPend P' W'.gs (oC τ) (e.ep q)) =
      (fun τ : OTIdx (L := L) bs => AsgPend P W.gs (oC τ) q) :=
    funext fun τ => propext (asgPend_iff e hm _ q)
  rw [asgQ_def, asgQ_def]
  exact congrArg (fun p : OTIdx (L := L) bs → Prop =>
    if h : ∃ τ, p τ then some (Classical.choose h) else none) hp

/-- **Release is carried.** -/
theorem rel_eq (e : RIsoO W W') (hm : SameMeta P P') (R R' : PP.Reg) (q : W.gs.st.pend.idx) :
    (opData P' D' W'.gs bs x R').rel (e.ep q) = (opData P D W.gs bs x R).rel q := by
  show (decide (P'.b W'.gs.st.k ≤ (W'.gs.st.pend.entry (e.ep q)).grade) &&
      oRet W'.gs bs (W'.gs.orig (e.ep q))) =
    (decide (P.b W.gs.st.k ≤ (W.gs.st.pend.entry q).grade) && oRet W.gs bs (W.gs.orig q))
  rw [e.orig, oRet_eq e bs, hm.b, e.k, e.pgr]

end Choice

end Tests

/-! ## The renaming after the step -/

section Step
variable {Pt : Partition L} {P P' : Params} {W W' : GOver L Pt}
  (D D' : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC) (R R' : PP.Reg)

/-- The state after the strong step at the commits `bs` and the cells `x`, register stripped, on
the partition of `x`. -/
def stepO (P : Params) (D : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC) (R : PP.Reg)
    (W : GOver L Pt) : GOver L (oPart (L := L) x) :=
  GOver.of (stripW (opData P D W.gs bs x R).out)

private theorem stepO_isPart (P : Params) (D : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (x : CC) (R : PP.Reg) (W : GOver L Pt) :
    (stepO P D bs x R W).gs.st.isPart = flagOf L x.cells (oPart (L := L) x) := rfl

private theorem stepO_akind_inr (P : Params) (D : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (x : CC) (R : PP.Reg) (W : GOver L Pt) (τ : OTIdx (L := L) bs) :
    I1ZDefs.eraseρ ((stepO P D bs x R W).gs.st.atom (Sum.inr τ)).kind =
      .table (clip L (oB τ)) 0 := rfl

private theorem stepO_abook_inr (P : Params) (D : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (x : CC) (R : PP.Reg) (W : GOver L Pt) (τ : OTIdx (L := L) bs) :
    ((stepO P D bs x R W).gs.st.atom (Sum.inr τ)).book = {oCell bs x τ} := rfl

/-- The unassigned atoms, renamed. -/
def eAsgA (e : RIsoO W W') :
    {j // (opData P D W.gs bs x R).asgA j = none} ≃ {j // (opData P' D' W'.gs bs x R').asgA j = none} :=
  Equiv.subtypeEquiv e.ea fun j => by
    have h : (opData P' D' W'.gs bs x R').asgA (e.ea j) = (opData P D W.gs bs x R).asgA j :=
      asgA_eq D D' bs x e j
    exact ⟨fun h0 => h.trans h0, fun h0 => h.symm.trans h0⟩

/-- The released pending records, renamed. -/
def eRel (e : RIsoO W W') (hm : SameMeta P P') :
    (opData P D W.gs bs x R).Rel ≃ (opData P' D' W'.gs bs x R').Rel :=
  Equiv.subtypeEquiv e.ep fun q => by
    have hq : (opData P' D' W'.gs bs x R').asgQ (e.ep q) = (opData P D W.gs bs x R).asgQ q :=
      asgQ_eq D D' bs x e hm q
    have hr := rel_eq D D' bs x e hm R R' q
    exact ⟨fun h0 => ⟨hq.trans h0.1, hr.trans h0.2⟩, fun h0 => ⟨hq.symm.trans h0.1, hr.symm.trans h0.2⟩⟩

/-- The pending records that stay pending, renamed. -/
def eStay (e : RIsoO W W') (hm : SameMeta P P') :
    (opData P D W.gs bs x R).Stay ≃ (opData P' D' W'.gs bs x R').Stay :=
  Equiv.subtypeEquiv e.ep fun q => by
    have hq : (opData P' D' W'.gs bs x R').asgQ (e.ep q) = (opData P D W.gs bs x R).asgQ q :=
      asgQ_eq D D' bs x e hm q
    have hr := rel_eq D D' bs x e hm R R' q
    exact ⟨fun h0 => ⟨hq.trans h0.1, hr.trans h0.2⟩, fun h0 => ⟨hq.symm.trans h0.1, hr.symm.trans h0.2⟩⟩

/-- **The renaming after the step** (field by field). -/
def stepIsoO (e : RIsoO W W') (hm : SameMeta P P') :
    RIsoO (stepO P D bs x R W) (stepO P' D' bs x R' W') where
  ea := Equiv.sumCongr (eAsgA D D' bs x R R' e) (Equiv.refl _)
  eo := Equiv.sumCongr e.eo (eRel D D' bs x R R' e hm)
  ep := eStay D D' bs x R R' e hm
  eg := e.eg
  k := congrArg (· + 1) e.k
  isPart := (stepO_isPart P' D' bs x R' W').trans (stepO_isPart P D bs x R W).symm
  plus := e.plus
  akind := by
    rintro (j | τ)
    · exact e.akind j.1
    · exact (stepO_akind_inr P' D' bs x R' W' τ).trans (stepO_akind_inr P D bs x R W τ).symm
  abook := by
    rintro (j | τ)
    · exact congrArg (Pt.rebook (oPart (L := L) x)) (e.abook j.1)
    · exact (stepO_abook_inr P' D' bs x R' W' τ).trans (stepO_abook_inr P D bs x R W τ).symm
  ogr := by
    rintro (i | q)
    · exact e.ogr i
    · exact e.pgr q.1
  oan := by
    rintro (i | q)
    · exact e.oan i
    · exact e.pan q.1
  owt := by
    rintro (i | q)
    · exact e.owt i
    · exact e.pwt q.1
  obk := by
    rintro (i | q)
    · exact congrArg (Pt.rebook (oPart (L := L) x)) (e.obk i)
    · exact congrArg (Pt.rebook (oPart (L := L) x)) (e.pbs q.1)
  pgr q := e.pgr q.1
  pan q := e.pan q.1
  pwt q := e.pwt q.1
  pbk q := congrArg (Pt.rebook (oPart (L := L) x)) (e.pbk q.1)
  pbs q := congrArg (Pt.rebook (oPart (L := L) x)) (e.pbs q.1)
  Npos := e.Npos
  Nres := e.Nres
  gI r := e.gI r
  gn r := e.gn r
  glive r := congrArg₂ (fun a b => a && !b) (e.glive r) (oRet_eq e bs r)
  orig q := e.orig q.1

end Step

/-! ## Q-3, the headlines -/

/-- **Q-3. One strong step at given commits preserves the relation**: two related intermediate
states, parameters with the same roster numbers (only the schedule `a` is read, for `b_k`), the same
commits `bs` and cells `x`; any diagonalisation rules and stored registers. -/
theorem step_sameRoster {P P' : Params} {Z Z' : GState L} (e : RIso Z Z') (hm : SameMeta P P')
    (D D' : Diag L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC) (R R' : PP.Reg) :
    SameRoster (stripW (opData P D Z bs x R).out) (stripW (opData P' D' Z' bs x R').out) := by
  obtain ⟨W', rfl, y, -⟩ := RIso.exists_over e
  exact ⟨(stepIsoO D D' bs x R R' y hm).toRIso⟩

/-- **The pending records stay finitely many per grade** through the strong step. -/
theorem pendGF_step (P : Params) (D : Diag L) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv))
    (x : CC) (R : PP.Reg) (hgf : PendGF Z.st) : PendGF (stripW (opData P D Z bs x R).out).st := by
  intro p
  refine ((hgf p).preimage Subtype.val_injective.injOn).subset ?_
  intro q hq
  exact hq

end I1QStep
