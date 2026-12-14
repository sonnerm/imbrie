import imbrie.QUGCeRoster
import imbrie.I1OpStep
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
import imbrie.I1RLDefs

/-! # QUGCeJ4 · (J4) for positive atoms is an invariant of every completed run

Round of 2026-12-07 20:00, row `QUGCe`. Log: `imbrie/QU_GCE_log.md` §3.

(J4) for positive atoms (`p < a_k` at a state of PX clock `k`) is carried by the completed pass and the
strong step for EVERY rule, every primitive and every refusal: the pass keeps the old atoms and promotes
only selected records, whose grade is `< b_k = a_{k+1}` (`Weak.selSet`); the step keeps the unassigned
atoms with their kind and creates only tables (`GF.s1_pos`), and raises the clock by one.

* `posJ4_cpassC` (after the pass: `p < b_k`), `posJ4_opStep` (after the step: `p < a_{k+1}`),
  **`posJ4_wRunC`** (at every clock of every completed run, from the start, `a` nondecreasing);
* `H2Rest4` (= `QUGCeRoster.H2Rest` without (J4)), `ZoneIn4` (= `ZoneIn3` with `H2Rest4` and (J4) of the
  local start), **`zoneIn3_of_zoneIn4`**, **`ringInertStmt_F3_J4`** (the `F3` schedule `aT` is
  nondecreasing, `QPConstEx.aT_ratio_nat`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL ImbrieModel PX PX.PW PX.RS PX.RP

namespace QUGCeJ4

open I1OpStep I1OpRun I1WRun PX.FC

variable {L : ℕ}

/-- (J4) for positive atoms at a state, against a bound `m`. -/
def PosLt (Y : GState L) (m : ℕ) : Prop :=
  ∀ a p x α I0, (Y.st.atom a).kind = .pos p x α I0 → p < m

/-- **After the pass**: every positive atom has grade `< b_k`. -/
theorem posJ4_cpassC (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (h : PosLt Y (P.a Y.st.k)) (hab : P.a Y.st.k ≤ P.b Y.st.k) :
    PosLt (FC.cpassC P Y π lng) (P.b Y.st.k) := by
  rintro (j | i) p x α I0 hk
  · exact lt_of_lt_of_le (h j p x α I0 hk) hab
  · have hk' : AtomKind.pos (Y.st.ord.entry i.1).grade (Y.st.ord.entry i.1).anchor
        (Y.st.ord.entry i.1).weight (Y.st.part.phys (Y.st.ord.entry i.1).book) =
        .pos p x α I0 := hk
    simp only [AtomKind.pos.injEq] at hk'
    obtain ⟨rfl, -, -, -⟩ := hk'
    have hsel : i.1 ∈ Weak.sel P Y.st := (Finset.mem_filter.1 i.2).1
    unfold Weak.sel at hsel
    split_ifs at hsel with hf
    · exact ((hf.mem_toFinset).1 hsel).2
    · simp at hsel

/-- **After the step**: the positive atoms are the old ones, with their kinds. -/
theorem posJ4_opStep (P : Params) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) {m : ℕ} (h : PosLt Z m) : PosLt (opStep P D c Z F bs).1 m := by
  intro j p x α I0 hj
  obtain ⟨j0, hk, -⟩ := PX.GF.s1_pos P D Z (cc (commitBs c F bs)) bs j hj
  exact h j0 p x α I0 hk

/-- **(J4) for positive atoms at every clock of a completed run** (any rule, primitives, refusal), from
the start and a nondecreasing schedule. -/
theorem posJ4_wRunC (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (hmono : ∀ k, W.P.a k ≤ W.P.a (k + 1))
    (h0 : PosLt Y0 (W.P.a Y0.st.k)) :
    ∀ j, PosLt (wRunC par W D ω o Y0 F0 H j).Y (W.P.a (wRunC par W D ω o Y0 F0 H j).Y.st.k) := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    set x := wRunC par W D ω o Y0 F0 H j with hx
    have hpass : PosLt (wPassC par W x) (W.P.b x.Y.st.k) :=
      posJ4_cpassC W.P x.Y _ _ ih (hmono _)
    have hk : (wRunC par W D ω o Y0 F0 H (j + 1)).Y.st.k = x.Y.st.k + 1 := rfl
    rw [hk]
    exact posJ4_opStep W.P D (cfg W.par x.Y.st.k) (wPassC par W x) x.F (birthsAt H j) hpass

/-! ## The inputs without (J4) -/

section Assembly
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeRun QUGCeZone
  QUGCeRoster
open I1RLDefs

/-- **`QUGCeRoster.H2Rest` without (J4)**: bookings of the atoms that are not positive, those atoms on at
most two cells, kinds inside the booking. -/
structure H2Rest4 (Y : GState L) : Prop where
  bk : ∀ a, ¬ (Y.st.atom a).IsPos → Y.st.part.IsBooking (Y.st.atom a).book
  small : ∀ a, ¬ (Y.st.atom a).IsPos → (Y.st.atom a).book.card ≤ 2
  kind : ∀ a, kindSupp (Y.st.atom a).kind ⊆ Y.st.part.phys (Y.st.atom a).book

/-- **`ZoneIn3` with (J4) carried from the local start.** -/
structure ZoneIn4 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (D' : Diag L) : Prop where
  start : PX.GF.StartM (F.Pr γ (ofBox e x)) (startL F par' γ L e r x) I1Geom.reg0
  valid : (F.Pr γ (ofBox e x)).Valid
  j4start : PosLt (startL F par' γ L e r x) ((F.Pr γ (ofBox e x)).a (startL F par' γ L e r x).st.k)
  hfd : ∀ j ≤ jOf F.par e, (I1Geom.fReg F.par (decH r.1) j).cells.Pairwise (fun c c' => ¬ c.Meets c')
  hck : ∀ j < jOf F.par e, I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) j) (birthsAt (decH r.1) j)
  clock : ∀ j < jOf F.par e, ClockA0 par' (WT F par' γ (ofBox e x)) (F.D L) D' (ofBox e x) 0
    (startL F par' γ L e r x) I1Geom.reg0 (decH r.1) (Kz F par' γ L e r x)
    (fun j => Kz F par' γ L e r x (j + 1)) j
  h2 : ∀ j ≤ jOf F.par e, H2Rest4 (runLD F par' γ L e r (F.D L) x j).Y
  h2' : ∀ j ≤ jOf F.par e, H2Rest4 (runLD F par' γ L e r D' x j).Y
  guards : ∀ j < jOf F.par e, ∀ c ∈ (decH r.1).trips j,
    ∃ f, clip L c.2.2 ⊆ (partF F par' γ L e r x).cell f
  asupF : ∀ a, MFI.SupportedOn (aSupp (runLD F par' γ L e r (F.D L) x (jOf F.par e)).Y a)
    ((runLD F par' γ L e r (F.D L) x (jOf F.par e)).Y.st.atom a).op
  asupF' : ∀ a, MFI.SupportedOn (aSupp (runLD F par' γ L e r D' x (jOf F.par e)).Y a)
    ((runLD F par' γ L e r D' x (jOf F.par e)).Y.st.atom a).op
  hA : ∀ β ∈ decH r.1, β.C.Sub β.B ∧ β.B.Sub β.S

/-- **`ZoneIn3` from `ZoneIn4`** (a nondecreasing schedule). -/
theorem zoneIn3_of_zoneIn4 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey}
    {x : coords e → ℝ} {D' : Diag L} (hmono : ∀ k, (F.Pr γ (ofBox e x)).a k ≤ (F.Pr γ (ofBox e x)).a (k + 1))
    (h : ZoneIn4 F par' γ L e r x D') : ZoneIn3 F par' γ L e r x D' where
  start := h.start
  valid := h.valid
  hfd := h.hfd
  hck := h.hck
  clock := h.clock
  h2 := fun j hj =>
    ⟨(h.h2 j hj).bk,
      fun a p y α I0 hk => posJ4_wRunC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
        (startL F par' γ L e r x) I1Geom.reg0 (decH r.1) hmono h.j4start j a p y α I0 hk,
      (h.h2 j hj).small, (h.h2 j hj).kind⟩
  h2' := fun j hj =>
    ⟨(h.h2' j hj).bk,
      fun a p y α I0 hk => posJ4_wRunC par' (WT F par' γ (ofBox e x)) D' (ofBox e x) 0
        (startL F par' γ L e r x) I1Geom.reg0 (decH r.1) hmono h.j4start j a p y α I0 hk,
      (h.h2' j hj).small, (h.h2' j hj).kind⟩
  guards := h.guards
  asupF := h.asupF
  asupF' := h.asupF'
  hA := h.hA

/-- **`RingInertStmt` at `F3` from `ZoneIn4`** ((J3) from GF's roster, (J4) carried, coarsening and
`PCoh` from the register, the count and the zone, the induction). -/
theorem ringInertStmt_F3_J4 (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ)
    (hz : ∀ L e n (r : RowKey''), (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty →
      ∀ x ∈ Dr'' (QXFinal3.F3 P q) par' γ L e n r, ∀ D' : Diag L,
        TestedAgree (QXFinal3.F3 P q) γ L e r.1 x ((QXFinal3.F3 P q).D L) D' →
        ZoneIn4 (QXFinal3.F3 P q) par' γ L e r.1 x D') :
    RingInertStmt (QXFinal3.F3 P q) par' γ :=
  ringInertStmt_F3_reg P q par' γ fun L e n r hne x hx D' hag =>
    zoneIn3_of_zoneIn4 (fun k => by
      have h := (QPConstEx.aT_ratio_nat k).1
      show QPConstEx.aT k ≤ QPConstEx.aT (k + 1)
      omega) (hz L e n r hne x hx D' hag)

end Assembly

end QUGCeJ4
