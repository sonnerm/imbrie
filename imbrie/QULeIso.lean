import imbrie.QULocInv
import imbrie.QPLRRun
import imbrie.I1WPass
import imbrie.I1QRel
import imbrie.QULocNF
import imbrie.I1JRun

/-! # QULeIso · the completed run and its formal run have the same roster at every clock (worker QULe)

Round of 2026-12-07 19:00, item 3 (root locality), row `QULe`; log `QU_LE_log.md`.

`QULocPass.passIso` relates two completed passes on ONE state, with any primitives, inside every `K`
(`LocIso K`), which is not a relation along a run: after one step the two runs have different states, and
`LocIso` does not compare the registers `N⁺`, `N^R`. Here the relation is upstream's global one,
`I1QRel.SameRoster` (a renaming of the four index types carrying every field of `rosterView`: clock, cells,
flags, `plus`, kinds with budgets erased, bookings as cell sets, grades, anchors, weights, bases, `N⁺`, `N^R`,
origins with `I_o`, `n_o`, liveness, the origin map), and it is carried along the run.

* `rosterN`, `rosterView_cpassC`, **`sameRoster_cpassC`**: the roster of a completed pass
  `FC.cpassC P Y π lng`, renamed along `QULocNF`'s normal forms, is one primitive-free roster `rosterN`
  (names and metadata from the normal forms; `N⁺` does not read `π`; `N^R` is a sum over the pending
  records, read through the normal form once the sums converge: `nres_cpassC`, per-grade finiteness after
  the pass `pendGF_cpassC_any`). Hence two completed passes on one state are renamings of each other, for
  every pair of primitives, when `P` is valid and the pending records of `Y` are finitely many per grade.
  (Every step reads ONE primitive: the two passes are never compared directly, as `QU_LOC_log.md` §1
  advises for the kernel.)
* `sameRoster_wPassC`: the completed pass and the formal pass `gpassF` of the same state.
* **`sameRoster_run`**: along `wRunC` and `opRunF` (`QPLR.fZ`) from the same start, at every clock, before
  and after the pass: `SameRoster (wRunC j).Y (fZ j)` and `SameRoster (wPassC (wRunC j)) (gpassF (fZ j))`.
  Hypotheses: the start at PX clock `1` and a clock-sorted history (the cells committed by the two steps are
  the same: `QPLR.wRunC_cc`; without sortedness `fRegFrom` commits the births in list order, not clock by
  clock), `P` valid and the start's pending records finitely many per grade (for `N^R` and upstream's
  `I1JIso.gpassF_sameRoster`). No admissibility, no gate, no split agreement: the step is upstream's
  `I1QStep.step_sameRoster` with the same commits and cells on both sides. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULe

open ImbrieModel PX PX.PW
open I1WPass (Prim)
open I1QRel QULocNF

variable {L : ℕ}

/-! ## 1. Two completed passes on one state -/

section Same
variable (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop)

theorem bookA_atomE (π : Prim Y.st) (x : (FC.cpassC P Y π lng).st.aIdx) :
    ((FC.cpassC P Y π lng).st.atom x).book = aBookN P Y.st lng (atomE P Y lng π x) := by
  rcases x with j | i <;> rfl

theorem bookO_ordE (π : Prim Y.st) (x : (FC.cpassC P Y π lng).st.ord.idx) :
    ((FC.cpassC P Y π lng).st.ord.entry x).book = oBookN P Y.st lng (ordE P Y lng π x) := by
  rcases x with i | ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hm, hr⟩⟩, hk⟩
  · rfl
  · cases κ
    · rfl
    · rfl
    · rfl
    · exact absurd hk Bool.false_ne_true
    · exact absurd hk Bool.false_ne_true

/-- `resW` of a pending name, read through its normal form. -/
def resWN (y : Fin L) (p : ℕ) (n : PIdxN P Y.st lng) : ℝ :=
  if pAnchorN P Y.st lng n = y ∧ pGradeN P Y.st lng n = p then pWeightN P Y.st lng n else 0

theorem resW_pendE (π : Prim Y.st) (y : Fin L) (p : ℕ) (x : (FC.cpassC P Y π lng).st.pend.idx) :
    ((FC.cpassC P Y π lng).st.pend.entry x).resW y p = resWN P Y lng y p (pendE P Y lng π x) := by
  unfold PRecord.resW resWN
  rw [grade_pendE, anchor_pendE, weight_pendE]

/-- The sum of `resW` over the pending records of a pass does not read the primitives. -/
theorem tsum_resW (π : Prim Y.st) (y : Fin L) (p : ℕ) :
    ∑' x, ((FC.cpassC P Y π lng).st.pend.entry x).resW y p = ∑' n, resWN P Y lng y p n := by
  rw [← (pendE P Y lng π).tsum_eq]
  exact tsum_congr fun x => resW_pendE P Y lng π y p x

/-- **Per-grade finiteness after the pass, for every primitive** (from the rule's, `I1JIso.pendGF_pass`,
through the normal form). -/
theorem pendGF_cpassC_any (hP : P.Valid) (hgf : I1QPass.PendGF Y.st) (π : Prim Y.st) :
    I1QPass.PendGF (FC.cpassC P Y π lng).st := by
  have h0 : I1QPass.PendGF (FC.cpassC P Y (I1WPass.rulePrim P Y.st) lng).st := by
    rw [FC.cpassC_rulePrim]
    exact I1JIso.pendGF_pass hP Y.st lng hgf
  intro p
  let e := (pendE P Y lng π).trans (pendE P Y lng (I1WPass.rulePrim P Y.st)).symm
  refine ((h0 p).preimage e.injective.injOn).subset ?_
  intro x hx
  have hx' : ((FC.cpassC P Y π lng).st.pend.entry x).grade = p := hx
  show ((FC.cpassC P Y (I1WPass.rulePrim P Y.st) lng).st.pend.entry (e x)).grade = p
  have he : pendE P Y lng (I1WPass.rulePrim P Y.st) (e x) = pendE P Y lng π x := by
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [grade_pendE, he, ← grade_pendE]
  exact hx'

/-- `N^R` after the pass, plus the old records' share, is `N^R` before plus the share of all records
after (when that series converges). -/
theorem nres_add (π : Prim Y.st) (y : Fin L) (p : ℕ)
    (hS : Summable fun x : (FC.pendWZ P Y.st π lng).idx => ((FC.pendWZ P Y.st π lng).entry x).resW y p) :
    (FC.cpassC P Y π lng).st.Nres y p + ∑' q, (Y.st.pend.entry q).resW y p =
      Y.st.Nres y p + ∑' x : (FC.pendWZ P Y.st π lng).idx, ((FC.pendWZ P Y.st π lng).entry x).resW y p := by
  have hA : Summable fun a : (FC.pendW' P Y.st π lng).idx =>
      ((FC.pendWZ P Y.st π lng).entry (Sum.inl a)).resW y p :=
    hS.comp_injective Sum.inl_injective
  have hZ : Summable fun z : FC.ZWord P Y.st π lng =>
      ((FC.pendWZ P Y.st π lng).entry (Sum.inr z)).resW y p :=
    hS.comp_injective Sum.inr_injective
  have h1 : ∑' x : (FC.pendWZ P Y.st π lng).idx, ((FC.pendWZ P Y.st π lng).entry x).resW y p =
      ∑' a : (FC.pendW' P Y.st π lng).idx, ((FC.pendWZ P Y.st π lng).entry (Sum.inl a)).resW y p +
      ∑' z : FC.ZWord P Y.st π lng, ((FC.pendWZ P Y.st π lng).entry (Sum.inr z)).resW y p :=
    Summable.tsum_sum (f := fun x : (FC.pendWZ P Y.st π lng).idx =>
      ((FC.pendWZ P Y.st π lng).entry x).resW y p) hA hZ
  have h2 : ∑' a : (FC.pendW' P Y.st π lng).idx, ((FC.pendWZ P Y.st π lng).entry (Sum.inl a)).resW y p =
      ∑' q : Y.st.pend.idx, (Y.st.pend.entry q).resW y p +
      ∑' n : FC.NewIdx P Y.st π lng, (FC.newEntry P Y.st π lng n).resW y p :=
    Summable.tsum_sum (f := fun a : (FC.pendW' P Y.st π lng).idx =>
      ((FC.pendWZ P Y.st π lng).entry (Sum.inl a)).resW y p)
      (hA.comp_injective Sum.inl_injective) (hA.comp_injective Sum.inr_injective)
  have h3 : ∑' z : FC.ZWord P Y.st π lng, ((FC.pendWZ P Y.st π lng).entry (Sum.inr z)).resW y p =
      ∑' z : FC.ZWord P Y.st π lng, (FC.zRec P Y.st π lng z).resW y p := rfl
  rw [h1, h2, h3]
  show (Y.st.Nres y p + ∑' n : FC.NewIdx P Y.st π lng, (FC.newEntry P Y.st π lng n).resW y p) +
      ∑' z : FC.ZWord P Y.st π lng, (FC.zRec P Y.st π lng z).resW y p +
      ∑' q, (Y.st.pend.entry q).resW y p =
    Y.st.Nres y p + (∑' q, (Y.st.pend.entry q).resW y p +
      ∑' n : FC.NewIdx P Y.st π lng, (FC.newEntry P Y.st π lng n).resW y p +
      ∑' z : FC.ZWord P Y.st π lng, (FC.zRec P Y.st π lng z).resW y p)
  ring

/-- **`N^R` after the pass, read through the normal form** (per-grade finiteness of the state). -/
theorem nres_cpassC (hP : P.Valid) (hgf : I1QPass.PendGF Y.st) (π : Prim Y.st) :
    (FC.cpassC P Y π lng).st.Nres = fun y p =>
      Y.st.Nres y p + (∑' n, resWN P Y lng y p n - ∑' q, (Y.st.pend.entry q).resW y p) := by
  funext y p
  have hS : Summable fun x : (FC.pendWZ P Y.st π lng).idx =>
      ((FC.pendWZ P Y.st π lng).entry x).resW y p :=
    PX.PW.resW_summable_of_pendGF (Q := FC.pendWZ P Y.st π lng)
      (pendGF_cpassC_any P Y lng hP hgf π) y p
  have h1 := nres_add P Y lng π y p hS
  have t1 := tsum_resW P Y lng π y p
  change ∑' x : (FC.pendWZ P Y.st π lng).idx, ((FC.pendWZ P Y.st π lng).entry x).resW y p = _ at t1
  rw [t1] at h1
  show (FC.cpassC P Y π lng).st.Nres y p =
    Y.st.Nres y p + (∑' n, resWN P Y lng y p n - ∑' q, (Y.st.pend.entry q).resW y p)
  linarith

/-- **The roster of every completed pass of `Y`, in normal form** (no primitive): the normal forms of
`QULocNF` with their metadata; `N⁺` and `N^R` as primitive-free expressions. -/
def rosterN : I1ZDefs.Roster L where
  k := Y.st.k
  part := Y.st.part
  isPart := Y.st.isPart
  plus := Y.st.plus
  aIdx := AIdxN P Y.st lng
  akind := aKindN P Y.st lng
  abook := aBookN P Y.st lng
  oIdx := OIdxN P Y.st lng
  ometa := fun n => (oGradeN P Y.st lng n, oAnchorN P Y.st lng n, oWeightN P Y.st lng n,
    oBookN P Y.st lng n)
  pIdx := PIdxN P Y.st lng
  pmeta := fun n => (pGradeN P Y.st lng n, pAnchorN P Y.st lng n, pWeightN P Y.st lng n,
    pBookN P Y.st lng n, pBaseN P Y.st lng n)
  Npos := FC.Npos P Y.st (I1WPass.rulePrim P Y.st) lng
  Nres := fun y p => Y.st.Nres y p + (∑' n, resWN P Y lng y p n - ∑' q, (Y.st.pend.entry q).resW y p)
  gIdx := GIdxN P Y
  gmeta := fun r => (gIN P Y r, gNN P Y r, gLiveN P Y r)
  orig := pOrigN P Y lng

/-- **The roster of one completed pass, renamed along its normal forms, is `rosterN`** (one primitive at a
time: no comparison of two passes). -/
theorem rosterView_cpassC (hP : P.Valid) (hgf : I1QPass.PendGF Y.st) (π : Prim Y.st) :
    reindex (I1ZDefs.rosterView (FC.cpassC P Y π lng)) (atomE P Y lng π) (ordE P Y lng π)
      (pendE P Y lng π) (geoE P Y lng π) = rosterN P Y lng := by
  have hN := nres_cpassC P Y lng hP hgf π
  unfold I1QRel.reindex I1ZDefs.rosterView rosterN
  simp only [I1ZDefs.Roster.mk.injEq]
  refine ⟨rfl, rfl, HEq.rfl, rfl, trivial, heq_of_eq (funext fun n => ?_), heq_of_eq (funext fun n => ?_),
    trivial, heq_of_eq (funext fun n => ?_), trivial, heq_of_eq (funext fun n => ?_), rfl, hN, trivial,
    heq_of_eq (funext fun r => ?_), heq_of_eq (funext fun q => ?_)⟩
  · rw [kind_atomE, Equiv.apply_symm_apply]
  · rw [bookA_atomE, Equiv.apply_symm_apply]
  · rw [grade_ordE, anchor_ordE, weight_ordE, bookO_ordE, Equiv.apply_symm_apply]
    rfl
  · rw [grade_pendE, anchor_pendE, weight_pendE, QULocInv.bookC_pendE, QULocInv.baseC_pendE,
      Equiv.apply_symm_apply]
    rfl
  · rw [I_geoE, n_geoE, live_geoE, Equiv.apply_symm_apply]
  · rw [orig_pendE, Equiv.apply_symm_apply]

/-- **Two completed passes on one state have the same roster** (any primitives; `P` valid, the state's
pending records finitely many per grade). The global form of `QULocPass.passIso`; both passes are
compared with `rosterN`, never with each other. -/
theorem sameRoster_cpassC (hP : P.Valid) (hgf : I1QPass.PendGF Y.st) (π π' : Prim Y.st) :
    SameRoster (FC.cpassC P Y π lng) (FC.cpassC P Y π' lng) :=
  ⟨⟨(atomE P Y lng π).trans (atomE P Y lng π').symm, (ordE P Y lng π).trans (ordE P Y lng π').symm,
    (pendE P Y lng π).trans (pendE P Y lng π').symm, (geoE P Y lng π).trans (geoE P Y lng π').symm,
    reindex_comp (R := I1ZDefs.rosterView (FC.cpassC P Y π lng)) (R' := rosterN P Y lng)
      (R'' := I1ZDefs.rosterView (FC.cpassC P Y π' lng))
      (atomE P Y lng π) (ordE P Y lng π) (pendE P Y lng π) (geoE P Y lng π)
      (atomE P Y lng π').symm (ordE P Y lng π').symm (pendE P Y lng π').symm (geoE P Y lng π').symm
      (rosterView_cpassC P Y lng hP hgf π)
      (reindex_symm (R := I1ZDefs.rosterView (FC.cpassC P Y π' lng)) (R' := rosterN P Y lng)
        (atomE P Y lng π') (ordE P Y lng π') (pendE P Y lng π') (geoE P Y lng π')
        (rosterView_cpassC P Y lng hP hgf π'))⟩⟩

end Same

/-- **The completed pass and the formal pass of one state have the same roster.** -/
theorem sameRoster_wPassC (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L)
    (hP : W.P.Valid) (hgf : I1QPass.PendGF x.Y.st) :
    SameRoster (FC.wPassC par W x) (I1JPass.gpassF W.P x.Y) := by
  have e2 : I1JPass.gpassF W.P x.Y =
      FC.cpassC W.P x.Y (I1WPass.rulePrim W.P x.Y.st) (I1JPass.IsLongF W.P x.Y.st) := by
    rw [FC.cpassC_rulePrim]
    rfl
  rw [e2]
  exact sameRoster_cpassC W.P x.Y _ hP hgf _ _

/-! ## 2. Along the run -/

/-- Per-grade finiteness is carried back along a renaming. -/
theorem pendGF_of_rIso {Y Y' : GState L} (e : RIso Y Y') (h : I1QPass.PendGF Y'.st) :
    I1QPass.PendGF Y.st := by
  intro p
  refine ((h p).preimage e.ep.injective.injOn).subset ?_
  intro q hq
  have hq' : (Y.st.pend.entry q).grade = p := hq
  show (Y'.st.pend.entry (e.ep q)).grade = p
  rw [(e.pend_meta q).1]
  exact hq'

/-- Stripping the register's waiting objects does not change the roster. -/
theorem sameRoster_of_stripW {Y Y' : GState L} (h : SameRoster (FH.stripW Y) Y') : SameRoster Y Y' :=
  sameRoster_equivalence.trans (sameRoster_of_eq (I1ZDefs.rosterView_stripW Y).symm) h

section Run
variable {par : I1FRun.Params} {W : I1WRun.WPar} {D : RS.Diag L} {ω : Disorder} {o : ℤ}
  {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist}

/-- The pass of one clock: from the relation before the pass to the relation after it. -/
theorem sameRoster_mid_of (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (j : ℕ)
    (h : SameRoster (FC.wRunC par W D ω o Y0 F0 H j).Y (QPLR.fZ W D Y0 F0 H j)) :
    SameRoster (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H j))
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) := by
  obtain ⟨e⟩ := h
  have hZ : I1QPass.PendGF (QPLR.fZ W D Y0 F0 H j).st :=
    I1JRun.pendGF_runF hP D _ Y0 _ H hgf j
  have hC := pendGF_of_rIso e hZ
  exact sameRoster_equivalence.trans (sameRoster_wPassC par W _ hP hC)
    (I1JIso.gpassF_sameRoster e (I1QNat.SameMeta.refl W.P) hP hC)

/-- The step of one clock: the same commits and the same cells on both sides (`QPLR.wRunC_cc`). -/
theorem sameRoster_succ_of (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (j : ℕ)
    (h : SameRoster (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H j))
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j))) :
    SameRoster (FC.wRunC par W D ω o Y0 F0 H (j + 1)).Y (QPLR.fZ W D Y0 F0 H (j + 1)) := by
  obtain ⟨e⟩ := h
  have hR := QPLR.wRunC_cc par W D ω o Y0 F0 H hk hs (j + 1)
  have h1 := I1QStep.step_sameRoster e (I1QNat.SameMeta.refl W.P) D D (FH.Hist.trips H j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
    (FC.wRunC par W D ω o Y0 F0 H (j + 1)).F
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)).toReg
  have eL : FH.stripW (FC.wRunC par W D ω o Y0 F0 H (j + 1)).Y =
      FH.stripW (FH.opData W.P D (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H j))
        (FH.Hist.trips H j) (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
        (FC.wRunC par W D ω o Y0 F0 H (j + 1)).F).out := by
    rw [← hR]
    rfl
  rw [← eL] at h1
  exact sameRoster_of_stripW h1

/-- **The run-level roster identity** between the completed run `wRunC` and its formal run `opRunF`
(`QPLR.fZ`), at every clock, before and after the pass: the start at PX clock `1`, a clock-sorted
history, `P` valid, the start's pending records finitely many per grade. -/
theorem sameRoster_run (hk : Y0.st.k = 1) (hs : H.Pairwise (fun β β' => β.k ≤ β'.k))
    (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (j : ℕ) :
    SameRoster (FC.wRunC par W D ω o Y0 F0 H j).Y (QPLR.fZ W D Y0 F0 H j) ∧
      SameRoster (FC.wPassC par W (FC.wRunC par W D ω o Y0 F0 H j))
        (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) := by
  induction j with
  | zero =>
    have h0 : SameRoster (FC.wRunC par W D ω o Y0 F0 H 0).Y (QPLR.fZ W D Y0 F0 H 0) :=
      sameRoster_of_eq rfl
    exact ⟨h0, sameRoster_mid_of hP hgf 0 h0⟩
  | succ j ih =>
    have h1 := sameRoster_succ_of hk hs j ih.2
    exact ⟨h1, sameRoster_mid_of hP hgf (j + 1) h1⟩

end Run

end QULe
