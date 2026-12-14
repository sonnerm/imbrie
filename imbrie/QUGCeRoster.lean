import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone
import imbrie.QULfVal
import imbrie.QUGCeSpan

/-! # QUGCeRoster · (H2) and (H3) as invariants of the local runs, from per-clock register facts

Round of 2026-12-07 20:00, row `QUGCe`. Log: `imbrie/QU_GCE_log.md` §3.

Upstream's GF round carries a metadata invariant along `FC.wRunC` for EVERY rule `D`
(`GF.runM_wRunC`: PX clock, the register `I1Geom.fReg`, `PCoh`, GF's roster with (J2) bookings and (J3)
`|Σ| ≤ s p` for the ordinary records and the positive atoms), but from `I1Geom.Adm` of the history, which
the local history does not have (`QU_LF_log.md`, `QU_GCD_log.md` F1). The proof reads `Adm` only through
three per-clock register facts. Here:

* **`runM_of_reg`**: `GF.RunM` at every clock `≤ N` of any completed run (any rule), from GF's metadata
  start, `Valid`, a clock-sorted (A0) history and, per clock, (H3) in register form: the stored cells of
  `fReg` pairwise disjoint (`hfd`) and `I1TStep.ClockH` (`hck`; the clauses QUGCd's `ClockLoc.reg`,
  `ClockLoc.cells` name);
* `cells_sub_later` (a stored cell lies in a stored cell at every later clock), `eq_of_meets`,
  **`refines_final`** (`PCoh` at two clocks, disjoint final cells ⇒ the earlier partition refines the
  later one): the coarsening of `QUGCeSpan.ZoneIn2.refines`;
* `H2Rest` (what (H2) needs beyond GF: (J4) for positive atoms, bookings of the other atoms, bare atoms and
  tables on at most two cells, kinds inside the booking), `part_eq2` (the two runs have the same partition
  at every clock: the register does not read the rule), `ClockA0` (`ClockA` without `Book` and without the
  window clause `rq`, which follows from `part_eq2` by `QULfVal.rq_of_part`), `ZoneIn3`
  (per row: GF's start, `Valid`, (H3) per clock, `ClockA0`, `H2Rest` on both runs, guards in final cells,
  atom supports, (A0)); **`zoneIn2_of_zoneIn3`**, **`ringInertStmt_F3_reg`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS

namespace QUGCeRoster

open I1OpStep I1OpRun PX.FC PX.GF

variable {L : ℕ}

/-! ## 1. GF's metadata invariant from per-clock register facts -/

section Run
variable {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **`GF.RunM` up to clock `N` from per-clock register facts** (`GF.runM_wRunC` with `I1Geom.Adm`
replaced by what its proof reads: sortedness, (A0), disjoint stored cells of `fReg`, `ClockH`). -/
theorem runM_of_reg (hP : W.P.Valid) (hs : StartM W.P Y0 F0)
    (hsort : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hA0 : ∀ β ∈ H, β.C.Sub β.B ∧ β.B.Sub β.S)
    (N : ℕ) (hfd : ∀ j ≤ N, (I1Geom.fReg W.par H j).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hck : ∀ j < N, I1TStep.ClockH (I1Geom.fReg W.par H j) (birthsAt H j)) :
    ∀ j ≤ N, RunM par W D ω o Y0 F0 H j := by
  have hkF := fun j => kF_wRunC (par := par) (W := W) (D := D) (ω := ω) (o := o) hs.k hs.reg hsort j
  intro j
  induction j with
  | zero =>
    intro _
    have hR0 : Roster W.P (wRunC par W D ω o Y0 F0 H 0).Y :=
      ⟨hs.roster.st, ⟨hs.roster.p2.ival, hs.roster.p2.sub, hs.roster.p2.anchor⟩,
        ⟨hs.roster.p3.npos, hs.roster.p3.grade, hs.roster.p3.reach⟩⟩
    exact ⟨(hkF 0).1, (hkF 0).2, hs.pcoh, hR0, roster_wPassC par W _ hP hR0⟩
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    set x := wRunC par W D ω o Y0 F0 H j with hx
    have hd' : (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cells.Pairwise
        (fun c c' => ¬ c.Meets c') := by
      have e : (wRunC par W D ω o Y0 F0 H (j + 1)).F.cells =
          (commitBs (cfg W.par x.Y.st.k) x.F (birthsAt H j)).cells := rfl
      rw [← e, (hkF (j + 1)).2]
      exact hfd (j + 1) hj
    have hC : I1TStep.ClockH x.F (birthsAt H j) := by
      rw [ihj.F]; exact hck j (by omega)
    have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
      rcases hb : x.Y.st.isPart c with _ | _
      · obtain ⟨i, hi, -⟩ := ihj.pcoh.free c hb
        exact Or.inr ⟨i, hi⟩
      · obtain ⟨d, hd, he⟩ := ihj.pcoh.stored c hb
        exact Or.inl ⟨d, hd, he⟩
    have hco := I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k)
      (bs := birthsAt H j) hPO hd'
    have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hC hd'
    have hCS : ∀ τ : TIx L (birthsAt H j), clip L (tC τ) ⊆ clip L (I1VCompose.tS τ) := by
      intro τ
      obtain ⟨β, hβ, -, he⟩ := rec_of_tix (H := H) τ
      have h1 := (hA0 β hβ).1
      have h2 := (hA0 β hβ).2
      show clip L ((birthsAt H j).get τ.1).1 ⊆ clip L ((birthsAt H j).get τ.1).2.2
      rw [he]
      exact clip_mono (PP.A2.sub_trans h1 h2)
    have hR1 := roster_opStep W.P hP D (cfg W.par x.Y.st.k) (wPassC par W x) x.F (birthsAt H j)
      ihj.rosterZ hco hcell hCS
    have hpc := pcoh_opStep W.P D (cfg W.par x.Y.st.k) (wPassC par W x) x.F (birthsAt H j) hd'
    exact ⟨(hkF (j + 1)).1, (hkF (j + 1)).2, hpc, hR1, roster_wPassC par W _ hP hR1⟩

/-- **A stored cell lies in a stored cell at every later clock** (the register's cells only grow). -/
theorem cells_sub_later (j : ℕ) : ∀ k, j ≤ k → ∀ d ∈ (wRunC par W D ω o Y0 F0 H j).F.cells,
    ∃ d' ∈ (wRunC par W D ω o Y0 F0 H k).F.cells, d.Sub d' := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro d hd; exact ⟨d, hd, le_rfl, le_rfl⟩
  | succ k _ ih =>
    intro d hd
    obtain ⟨d1, hd1, hs1⟩ := ih d hd
    obtain ⟨d2, hd2, hs2⟩ := I1TAdm.commitBs_cells_sub
      (cfg W.par (wRunC par W D ω o Y0 F0 H k).Y.st.k) (birthsAt H k)
      (wRunC par W D ω o Y0 F0 H k).F d1 hd1
    exact ⟨d2, hd2, PP.A2.sub_trans hs1 hs2⟩

/-- **The two runs with the rules `D`, `D'` have the same partition at every clock** (after a step the
partition is that of the committed register, which reads only the clock and the births:
`QPLR.wRunC_cc`). -/
theorem part_eq2 (D' : Diag L) (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) :
    ∀ j, (wRunC par W D ω o Y0 F0 H j).Y.st.part = (wRunC par W D' ω o Y0 F0 H j).Y.st.part
  | 0 => rfl
  | j + 1 => by
    have e1 : (wRunC par W D ω o Y0 F0 H (j + 1)).Y.st.part =
        PX.FH.oPart (L := L) (FH.Reg.cc (wRunC par W D ω o Y0 F0 H (j + 1)).F) := rfl
    have e2 : (wRunC par W D' ω o Y0 F0 H (j + 1)).Y.st.part =
        PX.FH.oPart (L := L) (FH.Reg.cc (wRunC par W D' ω o Y0 F0 H (j + 1)).F) := rfl
    rw [e1, e2, QPLR.wRunC_cc par W D ω o Y0 F0 H hk hs (j + 1),
      QPLR.wRunC_cc par W D' ω o Y0 F0 H hk hs (j + 1)]

end Run

/-! ## 2. The earlier partition refines the later one -/

/-- Two stored cells of a list of pairwise non-meeting intervals that meet are equal. -/
theorem eq_of_meets {l : List PP.Iv} (hl : l.Pairwise (fun c c' => ¬ c.Meets c')) {a b : PP.Iv}
    (ha : a ∈ l) (hb : b ∈ l) (hm : a.Meets b) : a = b := by
  have : Std.Symm (fun c c' : PP.Iv => ¬ c.Meets c') := ⟨fun _ _ h hm' => h ⟨hm'.2, hm'.1⟩⟩
  by_contra hne
  exact hl.forall ha hb hne hm

/-- **Coarsening**: if the partitions of two states are coherent with their registers (`PCoh`), every
stored cell of the first register lies in a stored cell of the second, and the second's stored cells are
pairwise disjoint, then the first partition refines the second. -/
theorem refines_final {X X' : State L} {R R' : PP.Reg} (hP : PCoh X R) (hP' : PCoh X' R')
    (hd' : R'.cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hsub : ∀ d ∈ R.cells, ∃ d' ∈ R'.cells, d.Sub d') : X.part.Refines X'.part := by
  intro c
  rcases hb : X.isPart c with _ | _
  · obtain ⟨i, hi, -⟩ := hP.free c hb
    exact ⟨X'.part.cellOf i, by rw [hi]; exact Finset.singleton_subset_iff.2 (X'.part.mem_cellOf i)⟩
  · obtain ⟨d, hd, he⟩ := hP.stored c hb
    obtain ⟨d', hd'm, hsd⟩ := hsub d hd
    obtain ⟨i, hi⟩ := X.part.cell_nonempty c
    refine ⟨X'.part.cellOf i, ?_⟩
    have hid' : i ∈ clip L d' := clip_mono hsd (he ▸ hi)
    have hcell : X'.part.cell (X'.part.cellOf i) = clip L d' := by
      rcases hb' : X'.isPart (X'.part.cellOf i) with _ | _
      · obtain ⟨i', hi', hno⟩ := hP'.free _ hb'
        exfalso
        have hmem : i ∈ X'.part.cell (X'.part.cellOf i) := X'.part.mem_cellOf i
        rw [hi', Finset.mem_singleton] at hmem
        subst hmem
        exact hno d' hd'm hid'
      · obtain ⟨d'', hd'', he''⟩ := hP'.stored _ hb'
        have hid'' : i ∈ clip L d'' := he'' ▸ X'.part.mem_cellOf i
        have hm : d''.Meets d' := by
          rw [mem_clip] at hid' hid''
          exact ⟨by omega, by omega⟩
        rw [he'', eq_of_meets hd' hd'' hd'm hm]
    rw [hcell, he]
    exact clip_mono hsd

/-! ## 3. The reduction of `ZoneIn2` -/

section Assembly
open QPT1Price QPRLT1 QUGCbStmt QUGCeRun QUGCeZone QUGCeSpan

/-- **What (H2) needs beyond GF's roster**: (J4) for positive atoms, bookings of the atoms that are not
positive, bare atoms and tables on at most two cells, kinds inside the booking. -/
structure H2Rest (P : Params) (Y : GState L) : Prop where
  bk : ∀ a, ¬ (Y.st.atom a).IsPos → Y.st.part.IsBooking (Y.st.atom a).book
  posJ4 : ∀ a p x α I0, (Y.st.atom a).kind = .pos p x α I0 → p < P.a Y.st.k
  small : ∀ a, ¬ (Y.st.atom a).IsPos → (Y.st.atom a).book.card ≤ 2
  kind : ∀ a, I1RLDefs.kindSupp (Y.st.atom a).kind ⊆ Y.st.part.phys (Y.st.atom a).book

/-- `H2At` from GF's roster and `H2Rest`. -/
theorem h2At_of {P : Params} {Y : GState L} (hr : Roster P Y) (h : H2Rest P Y) : H2At P Y where
  bk := fun a => by
    by_cases hp : (Y.st.atom a).IsPos
    · obtain ⟨p, x, α, I0, hk⟩ := hp
      exact hr.st.posBk a p x α I0 hk
    · exact h.bk a hp
  posJ3 := hr.st.posJ3
  posJ4 := h.posJ4
  small := h.small
  kind := h.kind

/-- `I1RPShell.Book` from GF's roster. -/
theorem book_of {P : Params} {Y : GState L} (hr : Roster P Y) : I1RPShell.Book Y where
  ord := hr.st.ordBk
  anchor := hr.st.ordAnc
  pos := fun a hp => by
    obtain ⟨p, x, α, I0, hk⟩ := hp
    exact hr.st.posBk a p x α I0 hk

/-- **`QUGCeZone.ClockA` without the `Book` clauses** (they come from GF's roster) **and without the
window clause `rq`** (it comes from `part_eq2`). -/
structure ClockA0 (par : I1FRun.Params) (W : I1WRun.WPar) (D D' : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (K Km : ℕ → Finset (Fin L)) (j : ℕ) : Prop where
  lg : QLRun.LocEq (Km j) (wPassC par W (wRunC par W D ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunC par W D ω o Y0 F0 H j).Y)
  lg' : QLRun.LocEq (Km j) (wPassC par W (wRunC par W D' ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunC par W D' ω o Y0 F0 H j).Y)
  selFin : I1RPAcc.SelFin W.P (wRunC par W D ω o Y0 F0 H j).Y
  selFin' : I1RPAcc.SelFin W.P (wRunC par W D' ω o Y0 F0 H j).Y
  bb : ∀ q, ((wRunC par W D ω o Y0 F0 H j).Y.st.pend.entry q).book ⊆
    ((wRunC par W D ω o Y0 F0 H j).Y.st.pend.entry q).base
  bb' : ∀ q, ((wRunC par W D' ω o Y0 F0 H j).Y.st.pend.entry q).book ⊆
    ((wRunC par W D' ω o Y0 F0 H j).Y.st.pend.entry q).base
  osup : ∀ i, MFI.SupportedOn ((wRunC par W D ω o Y0 F0 H j).Y.st.part.phys
    ((wRunC par W D ω o Y0 F0 H j).Y.st.ord.entry i).book)
    ((wRunC par W D ω o Y0 F0 H j).Y.st.ord.entry i).op
  asup : ∀ a, MFI.SupportedOn ((wRunC par W D ω o Y0 F0 H j).Y.st.part.phys
    ((wRunC par W D ω o Y0 F0 H j).Y.st.atom a).book) ((wRunC par W D ω o Y0 F0 H j).Y.st.atom a).op
  asup' : ∀ a, MFI.SupportedOn ((wRunC par W D' ω o Y0 F0 H j).Y.st.part.phys
    ((wRunC par W D' ω o Y0 F0 H j).Y.st.atom a).book) ((wRunC par W D' ω o Y0 F0 H j).Y.st.atom a).op
  inter : I1RLRun.InterOK (wPassC par W (wRunC par W D ω o Y0 F0 H j))
  inter' : I1RLRun.InterOK (wPassC par W (wRunC par W D' ω o Y0 F0 H j))
  sosup : ∀ i, MFI.SupportedOn ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.ord.entry i).book)
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.ord.entry i).op
  spsup : ∀ q, MFI.SupportedOn ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).base)
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).op
  gs : QULb.GuardSepR W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (Km j)
  gs' : QULb.GuardSepR W.P (wPassC par W (wRunC par W D' ω o Y0 F0 H j)) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (Km j)

/-- `ClockA` from `ClockA0` and the bookings of both states. -/
theorem ClockA0.toA {par : I1FRun.Params} {W : I1WRun.WPar} {D D' : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {K Km : ℕ → Finset (Fin L)} {j : ℕ}
    (h : ClockA0 par W D D' ω o Y0 F0 H K Km j)
    (hb : I1RPShell.Book (wRunC par W D ω o Y0 F0 H j).Y)
    (hb' : I1RPShell.Book (wRunC par W D' ω o Y0 F0 H j).Y)
    (hp : (wRunC par W D ω o Y0 F0 H j).Y.st.part = (wRunC par W D' ω o Y0 F0 H j).Y.st.part) :
    ClockA par W D D' ω o Y0 F0 H K Km j :=
  ⟨h.lg, h.lg', h.selFin, h.selFin', hb, hb', h.bb, h.bb', h.osup, h.asup, h.asup',
    QULfVal.rq_of_part W.P hp, h.inter, h.inter', h.sosup, h.spsup, h.gs, h.gs'⟩

/-- **The per-row inputs with (H2), (H3) in register form.** GF's metadata start of the local start and
`Valid`; (H3) per clock: the stored cells of `fReg` pairwise disjoint up to the row's clock, `ClockH`
before it; `ClockA0` at every clock; `H2Rest` on both runs; every guard inside one cell of the final
partition; the atoms of both row states supported on their supports; (A0). -/
structure ZoneIn3 (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (D' : Diag L) : Prop where
  start : StartM (F.Pr γ (ofBox e x)) (startL F par' γ L e r x) I1Geom.reg0
  valid : (F.Pr γ (ofBox e x)).Valid
  hfd : ∀ j ≤ jOf F.par e, (I1Geom.fReg F.par (decH r.1) j).cells.Pairwise (fun c c' => ¬ c.Meets c')
  hck : ∀ j < jOf F.par e, I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) j) (birthsAt (decH r.1) j)
  clock : ∀ j < jOf F.par e, ClockA0 par' (QPT1Def.WT F par' γ (ofBox e x)) (F.D L) D' (ofBox e x) 0
    (startL F par' γ L e r x) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r x)
    (fun j => Kz F par' γ L e r x (j + 1)) j
  h2 : ∀ j ≤ jOf F.par e, H2Rest (F.Pr γ (ofBox e x)) (runLD F par' γ L e r (F.D L) x j).Y
  h2' : ∀ j ≤ jOf F.par e, H2Rest (F.Pr γ (ofBox e x)) (runLD F par' γ L e r D' x j).Y
  guards : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j,
    ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r x).cell f
  asupF : ∀ a, MFI.SupportedOn (I1RLDefs.aSupp (runLD F par' γ L e r (F.D L) x (jOf F.par e)).Y a)
    ((runLD F par' γ L e r (F.D L) x (jOf F.par e)).Y.st.atom a).op
  asupF' : ∀ a, MFI.SupportedOn (I1RLDefs.aSupp (runLD F par' γ L e r D' x (jOf F.par e)).Y a)
    ((runLD F par' γ L e r D' x (jOf F.par e)).Y.st.atom a).op
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- **`ZoneIn2` from `ZoneIn3`**: GF's invariant along both local runs (`runM_of_reg`) gives `PCoh`,
the bookings, (J2)–(J3) of the positive atoms and the final disjointness; `refines_final` gives the
coarsening. -/
theorem zoneIn2_of_zoneIn3 {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {x : coords e → ℝ} {D' : Diag L} (h : ZoneIn3 F par' γ L e r x D') :
    ZoneIn2 F par' γ L e r x D' := by
  have hM : ∀ D : Diag L, ∀ j ≤ jOf F.par e,
      RunM par' (QPT1Def.WT F par' γ (ofBox e x)) D (ofBox e x) 0 (startL F par' γ L e r x) I1Geom.reg0
        (decH r.1) j := fun D =>
    runM_of_reg h.valid h.start (decH_sorted r.1) h.hA (jOf F.par e) h.hfd h.hck
  have hF : ∀ D : Diag L, (runLD F par' γ L e r D x (jOf F.par e)).F.cells.Pairwise
      (fun c c' => ¬ c.Meets c') := fun D => by
    rw [runLD_eq, (hM D (jOf F.par e) le_rfl).F]
    exact h.hfd _ le_rfl
  have hpc : ∀ D : Diag L, ∀ j ≤ jOf F.par e,
      PCoh (runLD F par' γ L e r D x j).Y.st (runLD F par' γ L e r D x j).F := fun D j hj => by
    rw [runLD_eq]; exact (hM D j hj).pcoh
  have hrefD : ∀ D : Diag L, ∀ j ≤ jOf F.par e,
      (runLD F par' γ L e r D x j).Y.st.part.Refines
        (runLD F par' γ L e r D x (jOf F.par e)).Y.st.part := fun D j hj =>
    refines_final (hpc D j hj) (hpc D _ le_rfl) (hF D) (by
      rw [runLD_eq, runLD_eq]
      exact cells_sub_later j (jOf F.par e) hj)
  -- the final partitions of the two runs coincide as partitions of `Fin L` up to refinement both ways;
  -- we only need: the `D'` run's state partition refines the `F.D L` run's final partition
  have hrefX : ∀ j ≤ jOf F.par e,
      (runLD F par' γ L e r D' x j).Y.st.part.Refines (partF F par' γ L e r x) := fun j hj =>
    refines_final (hpc D' j hj) (hpc (F.D L) _ le_rfl) (hF (F.D L)) (by
      have e1 : (runLD F par' γ L e r D' x j).F = I1Geom.fReg F.par (decH r.1) j := by
        rw [runLD_eq]; exact (hM D' j hj).F
      have e2 : (runLD F par' γ L e r (F.D L) x (jOf F.par e)).F =
          I1Geom.fReg F.par (decH r.1) (jOf F.par e) := by
        rw [runLD_eq]; exact (hM (F.D L) _ le_rfl).F
      have e3 : (runLD F par' γ L e r (F.D L) x j).F = I1Geom.fReg F.par (decH r.1) j := by
        rw [runLD_eq]; exact (hM (F.D L) j hj).F
      rw [e1, e2, ← e3, ← e2]
      rw [runLD_eq, runLD_eq]
      exact cells_sub_later j (jOf F.par e) hj)
  refine ⟨fun j hj => ?_, fun j hj => ⟨hrefD (F.D L) j hj, hrefX j hj⟩, fun j hj => ?_, fun j hj => ?_,
    h.guards, hpc (F.D L) _ le_rfl, hF (F.D L), ?_, h.asupF, h.asupF', h.hA⟩
  · have hr := (hM (F.D L) j hj.le).roster
    have hr' := (hM D' j hj.le).roster
    exact (h.clock j hj).toA (book_of hr) (book_of hr')
      (part_eq2 D' h.start.k (decH_sorted r.1) j)
  · have hr := (hM (F.D L) j hj).roster
    rw [← runLD_eq] at hr
    exact h2At_of hr (h.h2 j hj)
  · have hr := (hM D' j hj).roster
    rw [← runLD_eq] at hr
    exact h2At_of hr (h.h2' j hj)
  · have hr := (hM (F.D L) _ le_rfl).roster
    exact hr.st.ordBk

/-- **`RingInertStmt` at `F3` from the inputs with (H2), (H3) in register form.** -/
theorem ringInertStmt_F3_reg (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (hz : ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty →
      ∀ x ∈ QPRLK.Dr'' (QXFinal3.F3 P q) par' γ L e n r, ∀ D' : Diag L,
        TestedAgree (QXFinal3.F3 P q) γ L e r.1 x ((QXFinal3.F3 P q).D L) D' →
        ZoneIn3 (QXFinal3.F3 P q) par' γ L e r.1 x D') :
    RingInertStmt (QXFinal3.F3 P q) par' γ :=
  ringInertStmt_F3_H2 P q par' γ fun L e n r hne x hx D' hag =>
    zoneIn2_of_zoneIn3 (hz L e n r hne x hx D' hag)

end Assembly

end QUGCeRoster
