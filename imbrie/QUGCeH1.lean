import imbrie.QUGCeJ4
import imbrie.QUGCdStmt
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUGCbStmt
import imbrie.QUGCeRun
import imbrie.QUGCeZone
import imbrie.QUGCeRoster
import imbrie.QLRun
import imbrie.I1RLRun
import imbrie.QULbSep

/-! # QUGCeH1 · the state half of QUGCd's (H1), consumed literally

Round of 2026-12-07 20:00, row `QUGCe`. Log: `imbrie/QU_GCE_log.md` §1 (F3), §3.

`QUGCdStmt.H1Stmt` (worker QUGCd) has two halves: `H1State` at every state (T7's `SInv`: records on their
bookings, pending records on their bases, bare and positive atoms on their bookings; and every table on its
booking) and `H1Step` at every step (T3's `BirthLoc`, `BirthSep`). The induction of `QUGCeRun` uses the
STATE half literally; for the step it uses QULb's `GuardSepR` at the value box instead of `H1Step`, which is
weaker exactly where QUGCd's F1/F3 put the risk (an item assigned to a ring birth across its guard).

* `H1StateStmt` (the state half), `h1State_of_H1` (`H1Stmt` gives it);
* `ClockA5` (= `QUGCeRoster.ClockA0` without the supports that `H1State` gives), `ZoneIn5` (= `ZoneIn4`
  with `ClockA5` and without the final atom supports);
* **`zoneIn4_of_zoneIn5`**, **`ringInertStmt_F3_H1`**: `RingInertStmt (F3 P q) par' γ` from
  `H1StateStmt` and `ZoneIn5` at every row, point of `Dr''` and rule `D'` agreeing on the tested births. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP

namespace QUGCeH1

open I1OpRun I1WRun PX.FC
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeRun QUGCeZone
  QUGCeRoster QUGCeJ4
open QLRun

variable {L : ℕ}

/-- **The state half of QUGCd's (H1)**: at every point of `Dr''` of a witnessed row, for every rule `D`,
`H1State` at every state of the local run up to the row's clock. -/
def H1StateStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty →
    ∀ x ∈ Dr'' F par' γ L e n r, ∀ D : Diag L, ∀ j ≤ jOf F.par e,
      QUGCdStmt.H1State F par' γ L e r.1 D x j

/-- `QUGCdStmt.H1Stmt` gives its state half. -/
theorem h1State_of_H1 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} (h : QUGCdStmt.H1Stmt F par' γ) :
    H1StateStmt F par' γ := fun L e n r hne x hx D j hj => (h L e n r hne x hx D).1 j hj

open I1RLRun QULb in
/-- **`ClockA0` without the record and atom supports of the states** (they come from `H1State`). -/
structure ClockA5 (par : I1FRun.Params) (W : WPar) (D D' : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (K Km : ℕ → Finset (Fin L)) (j : ℕ) : Prop where
  lg : LocEq (Km j) (wPassC par W (wRunC par W D ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunC par W D ω o Y0 F0 H j).Y)
  lg' : LocEq (Km j) (wPassC par W (wRunC par W D' ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunC par W D' ω o Y0 F0 H j).Y)
  selFin : I1RPAcc.SelFin W.P (wRunC par W D ω o Y0 F0 H j).Y
  selFin' : I1RPAcc.SelFin W.P (wRunC par W D' ω o Y0 F0 H j).Y
  bb : ∀ q, ((wRunC par W D ω o Y0 F0 H j).Y.st.pend.entry q).book ⊆
    ((wRunC par W D ω o Y0 F0 H j).Y.st.pend.entry q).base
  bb' : ∀ q, ((wRunC par W D' ω o Y0 F0 H j).Y.st.pend.entry q).book ⊆
    ((wRunC par W D' ω o Y0 F0 H j).Y.st.pend.entry q).base
  inter : InterOK (wPassC par W (wRunC par W D ω o Y0 F0 H j))
  inter' : InterOK (wPassC par W (wRunC par W D' ω o Y0 F0 H j))
  sosup : ∀ i, MFI.SupportedOn ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.ord.entry i).book)
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.ord.entry i).op
  spsup : ∀ q, MFI.SupportedOn ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).base)
    ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).op
  gs : GuardSepR W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (Km j)
  gs' : GuardSepR W.P (wPassC par W (wRunC par W D' ω o Y0 F0 H j)) (H.trips j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (Km j)

/-- **`ZoneIn4` without the supports that `H1State` gives.** -/
structure ZoneIn5 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (D' : Diag L) : Prop where
  start : PX.GF.StartM (F.Pr γ (ofBox e x)) (startL F par' γ L e r x) I1Geom.reg0
  valid : (F.Pr γ (ofBox e x)).Valid
  j4start : PosLt (startL F par' γ L e r x) ((F.Pr γ (ofBox e x)).a (startL F par' γ L e r x).st.k)
  hfd : ∀ j ≤ jOf F.par e, (I1Geom.fReg F.par (decH r.1) j).cells.Pairwise (fun c c' => ¬ c.Meets c')
  hck : ∀ j < jOf F.par e, I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) j) (birthsAt (decH r.1) j)
  clock : ∀ j < jOf F.par e, ClockA5 par' (WT F par' γ (ofBox e x)) (F.D L) D' (ofBox e x) 0
    (startL F par' γ L e r x) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r x)
    (fun j => Kz F par' γ L e r x (j + 1)) j
  h2 : ∀ j ≤ jOf F.par e, H2Rest4 (runLD F par' γ L e r (F.D L) x j).Y
  h2' : ∀ j ≤ jOf F.par e, H2Rest4 (runLD F par' γ L e r D' x j).Y
  guards : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j,
    ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r x).cell f
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- **`ZoneIn4` from `ZoneIn5` and the state half of (H1) for the two rules.** -/
theorem zoneIn4_of_zoneIn5 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {x : coords e → ℝ} {D' : Diag L}
    (h1 : ∀ j ≤ jOf F.par e, QUGCdStmt.H1State F par' γ L e r (F.D L) x j)
    (h1' : ∀ j ≤ jOf F.par e, QUGCdStmt.H1State F par' γ L e r D' x j)
    (h : ZoneIn5 F par' γ L e r x D') : ZoneIn4 F par' γ L e r x D' where
  start := h.start
  valid := h.valid
  j4start := h.j4start
  hfd := h.hfd
  hck := h.hck
  clock := fun j hj =>
    { lg := (h.clock j hj).lg
      lg' := (h.clock j hj).lg'
      selFin := (h.clock j hj).selFin
      selFin' := (h.clock j hj).selFin'
      bb := (h.clock j hj).bb
      bb' := (h.clock j hj).bb'
      osup := fun i => ((h1 j hj.le).sinv.ord i).1
      asup := QUDRSupp.atomSupp_of (h1 j hj.le).sinv (h1 j hj.le).tab
      asup' := QUDRSupp.atomSupp_of (h1' j hj.le).sinv (h1' j hj.le).tab
      inter := (h.clock j hj).inter
      inter' := (h.clock j hj).inter'
      sosup := (h.clock j hj).sosup
      spsup := (h.clock j hj).spsup
      gs := (h.clock j hj).gs
      gs' := (h.clock j hj).gs' }
  h2 := h.h2
  h2' := h.h2'
  guards := h.guards
  asupF := fun a => QLPass.supp_mono
    (QUDRSupp.atomSupp_of (h1 _ le_rfl).sinv (h1 _ le_rfl).tab a) Finset.subset_union_left
  asupF' := fun a => QLPass.supp_mono
    (QUDRSupp.atomSupp_of (h1' _ le_rfl).sinv (h1' _ le_rfl).tab a) Finset.subset_union_left
  hA := h.hA

/-- **`RingInertStmt` at `F3` from the state half of QUGCd's (H1) and `ZoneIn5`.** -/
theorem ringInertStmt_F3_H1 (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (hH1 : H1StateStmt (QXFinal3.F3 P q) par' γ)
    (hz : ∀ L e n (r : RowKey''), (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty →
      ∀ x ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r, ∀ D' : Diag L,
        TestedAgree (QXFinal3.F3 P q) γ L e r.1 x ((QXFinal3.F3 P q).D L) D' →
        ZoneIn5 (QXFinal3.F3 P q) par' γ L e r.1 x D') :
    RingInertStmt (QXFinal3.F3 P q) par' γ :=
  ringInertStmt_F3_J4 P q par' γ fun L e n r hne x hx D' hag =>
    zoneIn4_of_zoneIn5 (hH1 L e n r hne x hx _) (hH1 L e n r hne x hx D')
      (hz L e n r hne x hx D' hag)

end QUGCeH1
