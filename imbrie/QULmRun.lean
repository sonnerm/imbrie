import imbrie.QULmL0
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3
import imbrie.QULbF3

/-! # QULmRun · the positive-volume Type I residuals on QULb's route, their consumers, the assembly

Round of 2026-12-07 20:00 (extra worker), item 3. Log: `QU_LM_log.md`.

QULc (`QULcL0`): the clock-0 clause of `iv` is false at `L = 0`, so `QULb.T1RunsWR`, `T1LocWR`,
`Remaining3LSR` (and everything converting into them) are false. Here every Type I clause is asked
under `0 < L` (order: `RowWit … → 0 < L → …`), and the consumers are re-proved:

* `T1RunsWRp` (QULb's `T1RunsWR`, every clause under `0 < L`), `T1RunsWRp.two`
  (the two completed runs of a witness as `QULb.TwoRunsR`, `L > 0`);
* `PrinRestp` (`QPLR.PrinRest`, the witness clauses under `0 < L`) and **`PrinRestp.toPrinRest`**:
  `PrinRest` is TRUE at `L = 0` (no ordinary record), so nothing is lost;
* `GateRestp` (`QPLR.GateRest` under `0 < L`; at `L = 0` `GateRest` can fail: `QULmL0`);
* `LocTransferp`, `prinLocT1''_of_locp` (`prin` at `L = 0`: no principal), `BirthLocT1p`,
  **`gateLocT1_ofp`** (`gate` at `L = 0`: both birth matrices `0`, `QULmL0.gateLam_L0`);
* `T1LocWRp`, `prin_F3p`, `gate_F3p` (exactly the types of `Remaining3.prin`, `.gate`);
* **`Remaining3LSRp`** (= `QULb.Remaining3LSR` with `t1locW : T1LocWRp`),
  `Remaining3LSRp.toRemaining3`, **`qaStatement_of_remaining3LSRp`**;
* `T1RunsWRp.ofStart`: the clock-0 clause of `iv` from QULc's start values (`QULcH0.iv0_T1`) when
  `K L e j 0` lies in `resBox e`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RS QPRun

namespace QULm

open QLRun QPT1Def QPT1Price QPRLT1

/-! ## 1. The witness clauses on positive volume -/

/-- **`QULb.T1RunsWR` with every clause under `0 < L`** (bodies verbatim). -/
structure T1RunsWRp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    QULb.CRunCFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (K L e j) (Km L e j) (j + 1)
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    QULb.CRunCGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) (j + 1)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k ≤ j + 1,
    LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  margin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    QUGSep.Margin (K L e j (k + 1)) (Km L e j k) (QUGSep.gk F.par k)

/-- **`QPLR.PrinRest` with its witness clauses under `0 < L`** (`sub` is a box condition, kept). -/
structure PrinRestp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)) : Prop where
  sub : ∀ L e j, ∀ x ∈ Kb L e j, ((x : ℕ) : ℤ) ∈ resBox e
  prinW : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      insert ((runT F par' γ L ω μ H j).Y.st.ord.entry i).anchor
          ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book)
          ⊆ Kb L e j ∧
        (∀ a ∈ PN.near (runT F par' γ L ω μ H j).Y.st i,
          (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.atom a).book ∪
            I1RLDefs.kindSupp ((runT F par' γ L ω μ H j).Y.st.atom a).kind ⊆ Kb L e j) ∧
        (∀ a ∈ PN.near (runT F par' γ L ω μ H j).Y.st i,
          MFI.SupportedOn
            ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.atom a).book ∪
              I1RLDefs.kindSupp ((runT F par' γ L ω μ H j).Y.st.atom a).kind)
            ((runT F par' γ L ω μ H j).Y.st.atom a).op)
  nearL : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∀ i', (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
          ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.ord.entry
            i').book =
        (runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book →
      ∀ a ∈ PN.near (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st i',
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.part.phys
            ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.atom a).book ∪
          I1RLDefs.kindSupp ((runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st.atom
            a).kind ⊆ Kb L e j
  selFin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    (Weak.selSet (F.Pr γ (QPLR.wL e ω))
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st).Finite
  ctx : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      PP.preimage (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k) =
        PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k)

/-- **`QPLR.GateRest` under `0 < L`** (at `L = 0` it asks `(clip 0 β.B).Nonempty`, false at every
recorded birth with box in `resBox e`: `QULmL0.not_gateRest_of_birth_L0`). -/
structure GateRestp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  loc : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
        (clip L β.B).Nonempty ∧ clip L β.S ⊆ Km L e j β.k

/-- **The positive-volume Type I residual on QULb's route.** -/
def T1LocWRp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsWRp F par' γ K Km ∧ PrinRestp F par' γ (fun L e j => K L e j j) ∧ GateRestp F par' γ Km

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
  {K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} {Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)}

/-! ## 2. Nothing proved before is lost -/

/-- **`PrinRest` is TRUE at `L = 0`**: `PrinRestp` gives the full `QPLR.PrinRest` (at `L = 0` every
witness clause quantifies over an ordinary record, and `selFin` is a subset of an empty type). -/
theorem PrinRestp.toPrinRest (h : PrinRestp F par' γ Kb) : QPLR.PrinRest F par' γ Kb := by
  refine ⟨h.sub, ?_, ?_, ?_, ?_⟩
  · intro L e n r ω H μ j hW i hi
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact (QULcL0.ord_empty_L0 _).elim i
    · exact h.prinW L e n r ω H μ j hW hL i hi
  · intro L e n r ω H μ j hW i hi
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact (QULcL0.ord_empty_L0 _).elim i
    · exact h.nearL L e n r ω H μ j hW hL i hi
  · intro L e r ω H μ j hW
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact Set.finite_empty.subset (fun i _ => (QULcL0.ord_empty_L0 _).elim i)
    · exact h.selFin L e r ω H μ j hW hL
  · intro L e n r ω H μ j hW i hi
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact (QULcL0.ord_empty_L0 _).elim i
    · exact h.ctx L e n r ω H μ j hW hL i hi

/-! ## 3. The two completed runs of a witness on positive volume -/

/-- **`T1RunsWRp` at a witness with `L > 0` is `QULb.TwoRunsR`** (QULb's conversions
`cRunCGR_wit`, `crunCR_wit`, `crunCR_loc`, `CRunR.ofC`, applied at one witness). -/
theorem T1RunsWRp.two {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (h : T1RunsWRp F par' γ K Km)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) (hL : 0 < L) :
    QULb.TwoRunsR par' (WT F par' γ ω) (WT F par' γ (QPLR.wL e ω)) (F.D L) ω (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) H (decH r.1)
      (K L e j) (Km L e j) (j + 1) :=
  ⟨QULb.CRunR.ofC rfl (QPLR.wit_hist hW).1 (QPLR.wit_hist hW).2
      (QULb.crunCR_wit hW (QULb.cRunCGR_wit hLg hW (h.w L e r ω H μ j hW hL))
        (h.margin L e r ω H μ j hW hL)),
    QULb.CRunR.ofC rfl (decH_sorted r.1) (QUGSep.hAL_wit hW)
      (QULb.crunCR_loc hW (h.l L e r ω H μ j hW hL) (h.margin L e r ω H μ j hW hL)),
    h.iv L e r ω H μ j hW hL, h.mid L e r ω H μ j hW hL⟩

/-- **The clock-0 clause of `iv` from QULc's start values** (`QULcH0.iv0_T1`): `T1RunsWRp` from the
same fields with `iv` asked only at clocks `≥ 1`, when the boxes `K L e j 0` lie in `resBox e`. -/
theorem T1RunsWRp.ofStart
    (w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
      QULb.CRunCFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
        (K L e j) (Km L e j) (j + 1))
    (l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
      QULb.CRunCGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
        (K L e j) (Km L e j) (j + 1))
    (sub0 : ∀ L e j, ∀ x ∈ K L e j 0, ((x : ℕ) : ℤ) ∈ resBox e)
    (iv1 : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k ≤ j + 1, 0 < k →
      LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
        (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
          (decH r.1) k))
    (mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      LocEq (Km L e j k)
        (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
        (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
          (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)))
    (margin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
      QUGSep.Margin (K L e j (k + 1)) (Km L e j k) (QUGSep.gk F.par k)) :
    T1RunsWRp F par' γ K Km := by
  refine ⟨w, l, fun L e r ω H μ j hW hL k hk => ?_, mid, margin⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact QULcH0.iv0_T1 hW hL (sub0 L e j)
  · exact iv1 L e r ω H μ j hW hL k hk hk0

/-! ## 4. `prin` from the positive-volume residual -/

/-- **`QPLR.LocTransfer` with `locW`, `locL`, `iv` under `0 < L`** (the margin part is the full
`QPLR.PrinRest`, which `PrinRestp.toPrinRest` provides). -/
structure LocTransferp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)) : Prop extends QPLR.PrinRest F par' γ Kb where
  locW : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    LocEq (Kb L e j) (runT F par' γ L ω μ H j).Y
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H j)
  locL : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    LocEq (Kb L e j) (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) j)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    LocEq (Kb L e j) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H j)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) j)

/-- Clause (iv) between the two completed runs at a witness with `L > 0` (`QPLR.loc_runs`). -/
theorem loc_runsp (T : LocTransferp F par' γ Kb) {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) (hL : 0 < L) :
    LocEq (Kb L e j) (runT F par' γ L ω μ H j).Y
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y :=
  QPLR.locEq_trans (T.locW L e r ω H μ j hW hL)
    (QPLR.locEq_trans (T.iv L e r ω H μ j hW hL) (T.locL L e r ω H μ j hW hL).symm)

/-- **`PrinLocT1''` from `LocTransferp`**: at `L = 0` there is no principal; for `L > 0` the proofs
of `QPLR.ex_of_loc`, `QPLR.val_of_loc` with `loc_runsp`. -/
theorem prinLocT1''_of_locp (T : LocTransferp F par' γ Kb) (hsch : ∀ m, (F.P γ).a m = F.par.a m) :
    QPRLK.PrinLocT1'' F par' γ := by
  refine ⟨?_, ?_⟩
  · intro L e n r ω H μ j hW i hi
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact (QULcL0.ord_empty_L0 _).elim i
    have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    have eL' : (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y.st =
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st := by rw [hJ]
    obtain ⟨E, -⟩ := loc_runsp T hW hL
    obtain ⟨i', hs', hg', hbox, hbk⟩ := QPEXB.prin_core E rfl eL' (F.Pr γ ω)
      (F.Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))) F.bp 0 (runT F par' γ L ω μ H j).F
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F rfl
      (QPEXB.Pr_b F γ ω _) (QPEXB.Pr_reach F γ ω _) i (T.prinW L e n r ω H μ j hW i hi).1 hi.1
      (T.selFin L e r ω H μ j hW) (T.ctx L e n r ω H μ j hW i hi)
    exact ⟨i', ⟨hs', hg'.trans hi.2.1, (congrArg (·.lo) hbox).trans hi.2.2.1,
      (congrArg (·.hi) hbox).trans hi.2.2.2⟩, hbk⟩
  · intro L e n r ω H μ j hW i hi u v _ hu hv i' _ hbk
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact (QULcL0.ord_empty_L0 _).elim i
    have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    have eL' : (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y.st =
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st := by rw [hJ]
    obtain ⟨E, hE⟩ := loc_runsp T hW hL
    obtain ⟨hiK, hcl, hsup⟩ := T.prinW L e n r ω H μ j hW i hi
    have hcl' := T.nearL L e n r ω H μ j hW i hi i' hbk
    have key : ∀ (w : Config L) (Z : Finset ℤ), labSet e w = Z →
        PN.enear (runT F par' γ L ω μ H j).Y.st i w =
          PN.enear (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st i'
            (labL Z) := by
      intro w Z hZ
      subst hZ
      exact QPEXB.enear_core E hE rfl eL' i i' hiK hbk hcl hcl' hsup w _ (QPEXB.lab_agree w (T.sub L e j))
    unfold dL
    rw [key u _ hu, key v _ hv]

/-- **`LocTransferp` from `T1RunsWRp` and `PrinRestp`** at the box `K L e j j`. -/
theorem locTransfer_ofp {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (h : T1RunsWRp F par' γ K Km)
    (R : PrinRestp F par' γ (fun L e j => K L e j j)) :
    LocTransferp F par' γ (fun L e j => K L e j j) :=
  { R.toPrinRest with
    locW := fun _ _ _ _ _ _ j hW hL =>
      QULb.locCR _ _ _ _ _ _ _ _ (h.two hLg hW hL).c j (Nat.le_succ j)
    locL := fun _ _ _ _ _ _ j hW hL =>
      QULb.locCR _ _ _ _ _ _ _ _ (h.two hLg hW hL).c' j (Nat.le_succ j)
    iv := fun L e r ω H μ j hW hL => h.iv L e r ω H μ j hW hL j (Nat.le_succ j) }

/-! ## 5. `gate` from the positive-volume residual -/

/-- **`QPGLoc.BirthLocT1` under `0 < L`.** -/
structure BirthLocT1p (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  loc : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
    (j : ℕ), RowWit F par' γ L e r ω H μ j → 0 < L → ∀ β ∈ (H.restrict (Qiv e)).before (j + 1),
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e →
      QPGLoc.BirthLoc (WT F par' γ ω).P (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω))).P
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H β.k))
        (FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
          (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) β.k)) β.C β.B

/-- **`GateLocT1` from `BirthLocT1p`**: at `L = 0` both birth matrices are `0`
(`QULmL0.gateLam_L0`); for `L > 0` `QPGLoc.lam_eq_of_birthLoc`. -/
theorem gateLocT1_ofp (h : BirthLocT1p F par' γ) : QPRLVGate.GateLocT1 F par' γ := by
  refine ⟨fun L e r ω H μ j hW β hβ hbox => ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact gateLam_L0 F par' γ e r ω H μ β
  · exact QPGLoc.lam_eq_of_birthLoc (by rfl) (h.loc L e r ω H μ j hW hL β hβ hbox) _ _

/-- **`BirthLocT1p` from `T1RunsWRp` and `GateRestp`** (`QULb.birthLocT1_ofR` at one witness). -/
theorem birthLocT1_ofp {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hLg : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (h : T1RunsWRp F par' γ K Km)
    (G : GateRestp F par' γ Km) : BirthLocT1p F par' γ := by
  refine ⟨fun L e r ω H μ j hW hL β hβ hbox => ?_⟩
  obtain ⟨hB, hS⟩ := G.loc L e r ω H μ j hW hL β hβ hbox
  have hk : β.k < j + 1 := by simpa using (List.mem_filter.1 hβ).2
  exact (h.two hLg hW hL).birthLoc β.k hk (c := (β.C, β.B, β.S))
    (QPLR.trips_of_mem (QPRLVGate.mem_of_before_restrict hβ))
    (QPLR.trips_of_mem (QPLR.mem_decH_of_before hW.2.2.2.2.2.1 hβ)) hB hS

/-! ## 6. At `F3`: the fields `prin`, `gate` and the assembly -/

section Fin
open QXFinal3

/-- **The field `Remaining3.prin` from `T1LocWRp`.** -/
theorem prin_F3p (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1LocWRp (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLK.PrinLocT1'' (F3 P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, hp, -⟩ := h γ hγ
  exact prinLocT1''_of_locp (locTransfer_ofp (QXFinal.legal_X P.densityBound hγ) hr hp) (fun _ => rfl)

/-- **The field `Remaining3.gate` from `T1LocWRp`.** -/
theorem gate_F3p (P : DisorderLaw) (q : Par)
    (h : ∀ γ, (F3 P q).InRange γ → T1LocWRp (F3 P q) q.par1 γ) :
    ∀ γ, (F3 P q).InRange γ → QPRLVGate.GateLocT1 (F3 P q) q.par1 γ := by
  intro γ hγ
  obtain ⟨K, Km, hr, -, hg⟩ := h γ hγ
  exact gateLocT1_ofp (birthLocT1_ofp (QXFinal.legal_X P.densityBound hγ) hr hg)

/-- **`QULb.Remaining3LSR` with `t1locW : T1LocWRp`** (Type II unchanged: its clauses quantify over an
ordinary record, none at `L = 0`). -/
structure Remaining3LSRp (P : DisorderLaw) (q : Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  t2locG : ∀ γ, (F3 P q).InRange γ → QULb.T2LocGR (T3 P q) (F3 P q) γ
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  t1locW : ∀ γ, (F3 P q).InRange γ → T1LocWRp (F3 P q) q.par1 γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1

/-- **`Remaining3` from `Remaining3LSRp`.** -/
theorem Remaining3LSRp.toRemaining3 {P : DisorderLaw} {q : Par} (h : Remaining3LSRp P q) :
    Remaining3 P q :=
  ⟨h.S_pos, h.bx,
    QULb.t2_rl_F3R P q (fun γ hγ => by
      obtain ⟨K, Km, hr, hw, ht⟩ := h.t2locG γ hγ
      exact ⟨K, Km, hr.toT2RunsR (QXFinal.legal_X P.densityBound hγ), hw, ht⟩),
    h.iso, prin_F3p P q h.t1locW, gate_F3p P q h.t1locW, h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LSRp`.** -/
theorem qaStatement_of_remaining3LSRp (P : DisorderLaw) {q : Par} (h : Remaining3LSRp P q) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P h.toRemaining3

end Fin

end QULm
