import imbrie.I1RPPend
import imbrie.I1RLDefs
import imbrie.I1JPass
import imbrie.I1RLReg

/-! # I1RPPass · Lemma RL (i)–(iii) for one weak pass with selected principals near the box (stage P-2)

Round `i1c`, worker Z6. Log `I1RP_log.md` §P-2.

**Source.** `formal_run.md` §7.2, Lemma RL (l.865–871) clauses (i) "`o` is an object of `(H′, μ′)`", (ii) "with
the same metadata", (iii) "and the same box"; its (X1) rows for the pass (l.895–902). The Lean pass of the
formal run with (f3) is `I1JPass.gpassF P Y = cpass P Y (IsLongF P Y.st)`. `I1RLPassFar.passIso_far` had the case
where no selected record meets `K`; here the selected principals may lie anywhere.

**`passIsoC`** (any refusal predicates): let `K ⊆ K′`, `Y`, `Y′` two states with the same names inside `K′`
(`I1RLDefs.LocIso K′ Y Y′`), with `NearOK` on both sides:
* `SelFin`: the selected set is finite (it is on graded-finite states: `Weak.sel` is `∅` otherwise, a global test);
* `Book`: ordinary and positive bookings consecutive, anchors in their bookings ((J2), `PX.J2.ord`, `J2.pos`);
* **`PosClos K K′`: every positive atom meeting `K` has its support inside `K′`** (the reach of one pass: the
  connectors of a principal inside `K` and the two layers of its base);
* `Σ_q ⊆ B_q` for the pending records ((J0), `PX.J0.pend`);
parameters with the same roster numbers (`I1QNat.SameMeta`), and refusal predicates that agree on the selected
principals with booking inside `K` (`I1RPAcc.LocLng`). Then the two outputs have the same names inside `K`:
atoms (old atoms, **promotions**), ordinary records (unselected records, **ordinary words**), pending records
(old records, **residuals `R_g`**, **`q`-words**, **`R`-words and (ZN) words together**), origins (old origins,
**`o_g`**), with kind, grade, anchor, weight, booking and extent as sets of sites, `(I_o, n_o, live)` and the origin
map.

**`passIso_near`** (the formal run with (f3)): the same with no hypothesis on refusal answers (`I1RPAcc.locLng_F`:
(f3) reads only metadata inside `K′`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1RPPass

open PX PX.PW I1RLDefs I1JPass I1RPPend

variable {L : ℕ}

/-- **The hypotheses on one state** (P-2). -/
structure NearOK (P : Params) (K K' : Finset (Fin L)) (Y : GState L) : Prop where
  selFin : I1RPAcc.SelFin P Y
  book : I1RPShell.Book Y
  clos : I1RPShell.PosClos K K' Y
  bb : ∀ q, (Y.st.pend.entry q).book ⊆ (Y.st.pend.entry q).base

section Setting
variable {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}

/-! ## Atoms: promotions -/

theorem aSupp_prom (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) (i : {i // i ∈ short P Y.st lng}) :
    aSupp (cpass P Y lng) (.inr i) ⊆ K ↔ oSupp Y i.1 ⊆ K := by
  show Y.st.part.phys (Y.st.ord.entry i.1).book ∪
      insert (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Y.st.ord.entry i.1).book) ⊆ K ↔
    insert (Y.st.ord.entry i.1).anchor (Y.st.part.phys (Y.st.ord.entry i.1).book) ⊆ K
  rw [Finset.union_subset_iff]
  exact ⟨fun h => h.2, fun h => ⟨(Finset.subset_insert _ _).trans h, h⟩⟩

/-- Promotions inside `K`, as short records inside `K`. -/
def liftProm (P : Params) (lng : Y.st.ord.idx → Prop) :
    {i : {i // i ∈ short P Y.st lng} // aSupp (cpass P Y lng) (.inr i) ⊆ K} ≃
      {g : OSub K Y // g.1 ∈ short P Y.st lng} where
  toFun i := ⟨⟨i.1.1, (aSupp_prom P Y lng i.1).1 i.2⟩, i.1.2⟩
  invFun g := ⟨⟨g.1.1, g.2⟩, (aSupp_prom P Y lng ⟨g.1.1, g.2⟩).2 g.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unselected records inside `K`, as records inside `K`. -/
def liftUnsel (P : Params) :
    {i : {i // i ∉ Weak.sel P Y.st} // oSupp Y i.1 ⊆ K} ≃ {g : OSub K Y // g.1 ∉ Weak.sel P Y.st} where
  toFun i := ⟨⟨i.1.1, i.2⟩, i.1.2⟩
  invFun g := ⟨⟨g.1.1, g.2⟩, g.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (e : LocIso K' Y Y') (hm : I1QNat.SameMeta P P') (hKK : K ⊆ K') (hY : NearOK P K K' Y)
  (hY' : NearOK P' K K' Y') (hL : I1RPAcc.LocLng e P K lng lng')

theorem mono_eo_val (g : OSub K Y) :
    ((e.mono hKK).eo g).1 = (e.eo ⟨g.1, g.2.trans hKK⟩).1 := rfl

theorem book_K (g : OSub K Y) : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K :=
  (Finset.subset_insert _ _).trans g.2

/-- **The promotions inside `K` correspond.** -/
def ePromK : {i : {i // i ∈ short P Y.st lng} // aSupp (cpass P Y lng) (.inr i) ⊆ K} ≃
    {i : {i // i ∈ short P' Y'.st lng'} // aSupp (cpass P' Y' lng') (.inr i) ⊆ K} :=
  (liftProm P lng).trans ((Equiv.subtypeEquiv (e.mono hKK).eo fun g => by
      rw [mono_eo_val]
      exact (I1RPAcc.short_iff e hm hY.selFin hY'.selFin hL ⟨g.1, g.2.trans hKK⟩ (book_K g)).symm).trans
    (liftProm P' lng').symm)

/-- **The unselected records inside `K` correspond.** -/
def eUnselK : {i : {i // i ∉ Weak.sel P Y.st} // oSupp Y i.1 ⊆ K} ≃
    {i : {i // i ∉ Weak.sel P' Y'.st} // oSupp Y' i.1 ⊆ K} :=
  (liftUnsel P).trans ((Equiv.subtypeEquiv (e.mono hKK).eo fun g => by
      rw [mono_eo_val]
      exact not_congr (I1RPAcc.sel_iff e hm hY.selFin hY'.selFin ⟨g.1, g.2.trans hKK⟩).symm).trans
    (liftUnsel P').symm)

/-! ## The pass -/

/-- **Lemma RL (i)–(iii) for one weak pass, any refusal predicates agreeing inside `K`.** -/
def passIsoC : LocIso K (cpass P Y lng) (cpass P' Y' lng') where
  k_eq := e.k_eq
  cells := I1RLReg.cellsAgree_mono e.cells hKK
  plus := fun i hi => e.plus i (hKK hi)
  ea := I1RLStepAux.sumDom (p := fun j => aSupp (cpass P Y lng) j ⊆ K)
    (p' := fun j => aSupp (cpass P' Y' lng') j ⊆ K)
    (e.mono hKK).ea (ePromK e hm hKK hY hY' hL)
  ea_kind := by
    rintro ⟨j | i, hj⟩
    · exact (e.mono hKK).ea_kind ⟨j, hj⟩
    · have hg := (aSupp_prom P Y lng i).1 hj
      show I1ZDefs.eraseρ (Weak.promote Y'.st (e.eo ⟨i.1, hg.trans hKK⟩).1).kind =
        I1ZDefs.eraseρ (Weak.promote Y.st i.1).kind
      show AtomKind.pos _ _ _ _ = AtomKind.pos _ _ _ _
      rw [e.eo_grade, e.eo_anchor, e.eo_weight, e.eo_book]
  ea_book := by
    rintro ⟨j | i, hj⟩
    · exact (e.mono hKK).ea_book ⟨j, hj⟩
    · have hg := (aSupp_prom P Y lng i).1 hj
      exact e.eo_book ⟨i.1, hg.trans hKK⟩
  eo := I1RLStepAux.sumDom (p := fun i => oSupp (cpass P Y lng) i ⊆ K)
    (p' := fun i => oSupp (cpass P' Y' lng') i ⊆ K)
    (eUnselK e hm hKK hY hY') (I1RPWords.eOWK e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK)
  eo_grade := by
    rintro ⟨i | w, hi⟩
    · exact e.eo_grade ⟨i.1, hi.trans hKK⟩
    · exact (I1RPWords.eOWK_meta e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK ⟨w, hi⟩).1
  eo_anchor := by
    rintro ⟨i | w, hi⟩
    · exact e.eo_anchor ⟨i.1, hi.trans hKK⟩
    · exact (I1RPWords.eOWK_meta e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK ⟨w, hi⟩).2.1
  eo_weight := by
    rintro ⟨i | w, hi⟩
    · exact e.eo_weight ⟨i.1, hi.trans hKK⟩
    · exact (I1RPWords.eOWK_meta e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK ⟨w, hi⟩).2.2.1
  eo_book := by
    rintro ⟨i | w, hi⟩
    · exact e.eo_book ⟨i.1, hi.trans hKK⟩
    · exact (I1RPWords.eOWK_meta e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK ⟨w, hi⟩).2.2.2
  ep := ePK e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK hY.bb hY'.bb
  ep_grade := fun q => congrArg Prod.fst
    (ePK_meta e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK hY.bb hY'.bb q)
  ep_anchor := fun q => congrArg (fun t => t.2.1)
    (ePK_meta e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK hY.bb hY'.bb q)
  ep_weight := fun q => congrArg (fun t => t.2.2.1)
    (ePK_meta e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK hY.bb hY'.bb q)
  ep_book := fun q => congrArg (fun t => t.2.2.2.1)
    (ePK_meta e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK hY.bb hY'.bb q)
  ep_base := fun q => congrArg (fun t => t.2.2.2.2)
    (ePK_meta e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK hY.bb hY'.bb q)
  eg := egK e hm hY.selFin hY'.selFin hY.book hY'.book hY.clos hY'.clos hKK
  eg_I := fun o => (egK_meta e hm hY.selFin hY'.selFin hY.book hY'.book hY.clos hY'.clos hKK o).1
  eg_n := fun o => (egK_meta e hm hY.selFin hY'.selFin hY.book hY'.book hY.clos hY'.clos hKK o).2.1
  eg_live := fun o => (egK_meta e hm hY.selFin hY'.selFin hY.book hY'.book hY.clos hY'.clos hKK o).2.2
  ep_orig := fun q => ePK_orig e hm hY.selFin hY'.selFin hL hY.book hY'.book hY.clos hY'.clos hKK hY.bb hY'.bb q

end Setting

/-! ## The headlines -/

/-- **P-2: Lemma RL (i)–(iii) for one weak pass of the formal run with (f3), with selected principals near
`K`**: no hypothesis on refusal answers. -/
def passIso_near {K K' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params} (hm : I1QNat.SameMeta P P')
    (hKK : K ⊆ K') (hY : NearOK P K K' Y) (hY' : NearOK P' K K' Y') (e : LocIso K' Y Y') :
    LocIso K (gpassF P Y) (gpassF P' Y') :=
  passIsoC e hm hKK hY hY' (I1RPAcc.locLng_F e hm hY.book hY'.book hY.clos hY'.clos)

end I1RPPass
