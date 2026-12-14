import imbrie.QCDom
import imbrie.QPRun
import imbrie.QPRaise
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.QCIso
import imbrie.I1RLDefs
import imbrie.QLRun

/-! # QUDom · `QCDom.WitAgree` from a local agreement of states (block D1), and the window over `D*` (D3)

Round of 2026-12-08, worker `QUCore`, blocks D1 and D3 (`UP_BRIEF2.md`). Log: `QU_FINQ_log.md` §5–§7.

`QCDom.WitAgree` asks, at every witness `ω` of a row and every clock `k < jOf`: a stage `j` of the canonical
run with the tested births of clock `k` in its log, equal PX clocks, and `QCIso.PendAgree` between
`passZ F γ ω L j` and the own local state `zOwn` at the coordinates of `ω`.

**Truth of `PendAgree` as typed (same OPERATOR).** Root locality's relation `QLRun.LocEq A Z Z'` is a
bijection of the items LYING IN `A` with equal metadata AND equal operators (`I1RPVal.ValAgree`), so for the
pending records of `Z'` lying in `A` the clause "same operator" is exactly what root locality asserts.
`PendAgree` however quantifies over every nonzero pending record of grade `< b_K` whose extent MEETS a tested
guard; nothing in `LocEq` speaks about a record that does not lie in the agreement box. So `PendAgree` holds
at a witness iff, besides the agreement, those records lie in the agreement box (`LowPendIn` below). That is
a reach statement for LOW pending records; the general reach of pending records is false (QULr), the low
ones are the residuals of selected records, old records and their `Q`-words (the words of a pass on a
selected record have grade `≥ a_K + a′_K ≥ b_K`), so it is plausible, but there is no diameter bound for
pending records on the tree (`QLPass.AllDiam` is about atoms).

* **`pendAgree_of_locEq`**: `LocEq A Z Z'` and `LowPendIn P Z' bs A` give `QCIso.PendAgree P Z Z' bs`
  (operator from `ValAgree.pend`, grade, extent and origin interval from the fields of `LocIso`).
* `LowPendIn P Z' bs A`: every nonzero pending record of `Z'` of grade `< b_K` whose extent meets the guard
  of a birth of `bs` lies in `A` (`pSupp ⊆ A`) with a nonempty origin interval.
* `zOwn_eq`: `QCDom.zOwn` is the completed pass of `FC.wRunC` at the local sample (`runR_own`): the object of
  root locality's two-run theorems (`QULb.TwoRunsR.midLoc`).
* `WitData A`, **`witAgree_of_data`**: `WitAgree` from, per witness and clock: a stage `j` with the tested
  births in its log (`hsub`), `LocEq (A ω k) (passZ F γ ω L j) (zOwn …)` and `LowPendIn`. The clock equality
  is `LocIso.k_eq`.
* **`locEq_canon_own`**: the agreement `passZ ~ zOwn` on `A` from the two links of the chain, by
  `QPLR.locEq_trans`: (i) `passZ F γ ω L j ~` the witness's completed pass state at clock `k`
  (`CanonLink`: GF's pass identity along the witness history), (ii) the witness's completed pass state `~`
  the local one (root locality: `QULb.TwoRunsR.midLoc` at the box families).
* D3: **`meas_window_dStar`**: the window over `D*` is measurable when the window over `Dr''` is
  (`QPMRStar.meas_qStar` at `qStar`) and the isolation set `isoSet` is (`IsoMeas`, named).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPRaise QPT1Def

namespace QUDom
open QPT1Price QPRLT1 QPRLK QUO2aRun QCIso I1RLDefs QLRun

/-! ## 1. `PendAgree` from a local agreement -/

section Agree
variable {L : ℕ}

/-- **The low pending records near the births `bs` lie in `A`**: every nonzero pending record of `Z'` of
grade `< b_K` whose extent meets the guard of a birth of `bs` has its support in `A` and a nonempty origin
interval. -/
def LowPendIn (P : PX.Params) (Z' : GState L) (bs : List Trip) (A : Finset (Fin L)) : Prop :=
  ∀ b ∈ bs, ∀ q' : Z'.st.pend.idx, (Z'.st.pend.entry q').grade < P.b Z'.st.k →
    (Z'.st.pend.entry q').op ≠ 0 →
    (Z'.st.part.phys (Z'.st.pend.entry q').base ∩ clip L b.2.2).Nonempty →
    pSupp Z' q' ⊆ A ∧ (Z'.ori q').I.Nonempty

/-- **`QCIso.PendAgree` from root locality's relation on a box containing the low pending records near the
births.** -/
theorem pendAgree_of_locEq {P : PX.Params} {Z Z' : GState L} {bs : List Trip} {A : Finset (Fin L)}
    (h : LocEq A Z Z') (hin : LowPendIn P Z' bs A) : PendAgree P Z Z' bs := by
  obtain ⟨e, hv⟩ := h
  intro b hb q' hg h0 hm
  obtain ⟨hs, hne⟩ := hin b hb q' hg h0 hm
  obtain ⟨Q, hQ⟩ : ∃ Q : PSub A Z, e.ep Q = ⟨q', hs, hne⟩ :=
    ⟨e.ep.symm ⟨q', hs, hne⟩, Equiv.apply_symm_apply _ _⟩
  have h1 := hv.pend Q
  have h2 := e.ep_grade Q
  have h3 := e.ep_base Q
  have h4 := e.eg_I (PSub.orig Q)
  rw [e.ep_orig Q] at h4
  rw [hQ] at h1 h2 h3 h4
  exact ⟨Q.1, h1.symm, h2.symm, h3.symm, h4.symm⟩

end Agree

/-! ## 2. `WitAgree` from per-witness data -/

section Wit
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')

/-- **`QCDom.zOwn` is the completed pass of the local completed run** (`FC.wRunC` at the local sample, mask
`maskL`, history `decH`): the local side of root locality's two-run theorems. -/
theorem zOwn_eq (x : coords e → ℝ) (k : ℕ) :
    QCDom.zOwn F par' γ L e r x k =
      FC.wPassC par' (WT F par' γ (ofBox e x))
        (FC.wRunC par' (WT F par' γ (ofBox e x)) (F.D L) (ofBox e x) 0
          (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1.1) k) := by
  show FC.wPassC par' (WT F par' γ (ofBox e x))
    (runR F par' γ L e r.1 (ownAt F γ L e x) (fun _ _ => false) x k) = _
  rw [runR_own]
  rfl

/-- **The witness-side data on agreement boxes `A ω k`**: per witness and clock, a stage `j` of the
canonical run with the tested births of clock `k` among the births of its log, root locality's relation
between `passZ F γ ω L j` and the own local state on `A ω k`, and the low pending records near the tested
guards inside `A ω k`. -/
structure WitData (A : Disorder → ℕ → Finset (Fin L)) : Prop where
  data : ∀ ω ∈ rowBase'' F par' γ L e n r, ∀ k, k < jOf F.par e → ∃ j,
    (∀ b ∈ QCDom.testedAt F γ L e r k, b ∈ births (F.logAt γ ω L (j + 1))) ∧
    LocEq (A ω k) (passZ F γ ω L j)
      (QCDom.zOwn F par' γ L e r (QPT2Moment.sample (coords e) ω) k) ∧
    LowPendIn (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
      (QCDom.zOwn F par' γ L e r (QPT2Moment.sample (coords e) ω) k)
      (QCDom.testedAt F γ L e r k) (A ω k)

variable {F par' γ L e n r}

/-- **`QCDom.WitAgree` from the witness-side data** (the clock equality is `LocIso.k_eq`). -/
theorem witAgree_of_data {A : Disorder → ℕ → Finset (Fin L)} (h : WitData F par' γ L e n r A) :
    QCDom.WitAgree F par' γ L e n r := by
  refine ⟨fun ω hω k hk => ?_⟩
  obtain ⟨j, hsub, hloc, hin⟩ := h.data ω hω k hk
  refine ⟨j, hsub, ?_, pendAgree_of_locEq hloc hin⟩
  obtain ⟨e', -⟩ := hloc
  exact e'.k_eq

/-- **The agreement `passZ ~ zOwn` on a box from the two links of the chain**: (i) the canonical pass
state against the witness's completed pass state at clock `k` (`hcanon`), (ii) the witness's completed pass
state against the local one (`hloc`: root locality, `QULb.TwoRunsR.midLoc`). -/
theorem locEq_canon_own {A : Finset (Fin L)} {ω : Disorder} {μ : ℤ → Bool} {H : I1Hist.Hist}
    {j k : ℕ}
    (hcanon : LocEq A (passZ F γ ω L j)
      (FC.wPassC par' (WT F par' γ ω) (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0
        (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k)))
    (hloc : LocEq A
      (FC.wPassC par' (WT F par' γ ω) (FC.wRunC par' (WT F par' γ ω) (F.D L) ω 0
        (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) I1Geom.reg0 H k))
      (FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
        (FC.wRunC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω))) (F.D L)
          (ofBox e (QPT2Moment.sample (coords e) ω)) 0
          (FC.fstartY (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))) (F.n γ) (maskL e r.1)
            (ofBox e (QPT2Moment.sample (coords e) ω)) 0 L (F.plus L))
          I1Geom.reg0 (decH r.1.1) k))) :
    LocEq A (passZ F γ ω L j)
      (QCDom.zOwn F par' γ L e r (QPT2Moment.sample (coords e) ω) k) := by
  rw [zOwn_eq]
  exact QPLR.locEq_trans hcanon hloc

end Wit

/-! ## 3. The window over `D*` (block D3): reduction to the isolation set -/

section Meas
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'')

/-- **The isolation set**: the inputs whose own local run has isolation at the tested births of every clock
before the row's (no membership in `Dr''` asked). -/
def isoSet : Set (coords e → ℝ) :=
  {x | ∀ k, k < jOf F.par e →
    IsoAt (F.Pr γ (ofBox e x)) (QCDom.zOwn F par' γ L e r x k) (QCDom.testedAt F γ L e r k)}

/-- **NAMED. The isolation set is measurable.** (Route: a chart of `x ↦ zOwn … x k`, `QUMRun.GChart`; the
condition is then countably many equations `op_q(x) = 0` on reference indices, `QCIsoSk`.) -/
def IsoMeas : Prop := MeasurableSet (isoSet F par' γ L e r)

variable {F par' γ L e n r}

/-- **The window over `D*` is measurable** when the window over `Dr''` and the isolation set are. -/
theorem meas_window_dStar
    (hD : MeasurableSet {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n})
    (hI : IsoMeas F par' γ L e r) :
    MeasurableSet {x | x ∈ QCDom.DStar F par' γ L e n r ∧
      |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} := by
  have he : {x | x ∈ QCDom.DStar F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} =
      {x | x ∈ Dr'' F par' γ L e n r ∧ |Fr'' F par' γ L e n r x - 0| ≤ tI F γ n} ∩
        isoSet F par' γ L e r := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  rw [he]
  exact hD.inter hI

end Meas

end QUDom
