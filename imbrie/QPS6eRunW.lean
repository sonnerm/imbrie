import imbrie.QPFRowRing

/-! # QPS6eRunW · well-formedness (`PX.WellFormed`) and a skeleton zero-filter

Port 1 of the four run-level invariants (log `QP_S6ERUN_log.md`).

**There is no `PX.WellFormed` along `frun`.** Along the CLASS run no lemma proves `PX.WellFormed` (the class
history is a restriction, not admissible; `QULgFull.wf_ZF`-type statements are for the FULL run only), and the
class route (`QULt.diamC_F3`, `QULe.sameRoster_run`, `QULt.minv_runC`, `kind_runC`) never reads it: it reads the
roster, `LR.MInv`, `KindInv`, `PendGF` at the start, validity of `P`, a clock-sorted history. Those are the
invariants ported in `QPS6eRunZ`, `QPS6eRunM`, `QPS6eRunD`.

So the only meaningful port of "well-formedness" is the one a Lemma G consumer would use at a state
(`QPLR.lg_of_wf` reads `PX.WellFormed W.P ω o x.Y.st`). Result, in two parts:

* **`wellFormedNR_setPend`: all clauses of `WellFormed` EXCEPT the replay identity (J9) carry over** to
  `setPend Z A` whenever every `A q` is `0` or the old operator (Hermitian, supported anywhere, commutes,
  norm `≤ M`, summable, ...: `WellFormedNR`).
* **`replay_obstruction`: the replay identity (J9) does NOT carry over**: if `Z` and `setPend Z A` are both
  well-formed, then `∑' q, op_q = ∑' q, A q` (`work` reads no pending operator); in particular zeroing ONE
  nonzero pending operator (`replay_obstruction_single`) always breaks it. So `PX.WellFormed` is not an
  invariant of the filtered run, and Lemma G (`lg_of_wf`) cannot be applied at the filtered pass state
  `zS` through it. This is a statement about the clause, proved; the unfiltered class run has no
  `WellFormed` to lose. -/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW QPFRowRing

namespace QPS6eRun

variable {L : ℕ}

/-- **`WellFormed` without the replay identity** (every clause of Definition 2.2 except `(J9).replay`). -/
structure WellFormedNR (P : Params) (ω : Disorder) (o : ℤ) (X : State L) : Prop where
  j0 : J0 ω o X
  j1 : J1 X
  j2 : J2 X
  j3 : J3 P X
  j4 : J4 P X
  j5 : J5 X
  j6 : J6 P X
  j7 : J7 P X
  j8 : J8 P X
  diag : ∀ j, (X.atom j).op.IsDiag
  sum_ord : Summable fun i => ‖(X.ord.entry i).op‖
  sum_pend : Summable fun q => ‖(X.pend.entry q).op‖
  j10 : J10 P X

theorem WellFormedNR.of_wf {P : Params} {ω : Disorder} {o : ℤ} {X : State L} (h : WellFormed P ω o X) :
    WellFormedNR P ω o X :=
  ⟨h.j0, h.j1, h.j2, h.j3, h.j4, h.j5, h.j6, h.j7, h.j8, h.j9.diag, h.j9.sum_ord, h.j9.sum_pend, h.j10⟩

section Clauses
variable {P : Params} {ω : Disorder} {o : ℤ} (Z : GState L) (A : Z.st.pend.idx → Op L)
  (hA : ∀ q, A q = 0 ∨ A q = (Z.st.pend.entry q).op)
include hA

/-- **Every clause except the replay identity survives a skeleton zero-filter.** -/
theorem wellFormedNR_setPend (h : WellFormedNR P ω o Z.st) : WellFormedNR P ω o (setPend Z A).st := by
  have hn : ∀ q, ‖A q‖ ≤ ‖(Z.st.pend.entry q).op‖ := fun q => by
    rcases hA q with h0 | h0
    · rw [h0, norm_zero]; exact norm_nonneg _
    · rw [h0]
  refine ⟨⟨h.j0.ord, fun q => ?_, h.j0.atom_herm, h.j0.bare, h.j0.pos⟩, ⟨h.j1.gate, h.j1.single⟩,
    ⟨h.j2.ord, fun q => ?_, h.j2.pos⟩, ⟨h.j3.ord, h.j3.pos⟩, ⟨h.j4.ord, h.j4.pos⟩,
    ⟨h.j5.ord, fun j src q hk hnot => ?_⟩, ⟨h.j6.ord, fun q => ?_, h.j6.pos, h.j6.table⟩, h.j7,
    ⟨h.j8.table, h.j8.budget⟩, h.diag, h.sum_ord, ?_, ⟨h.j10.ord, h.j10.Npos, h.j10.Nres⟩⟩
  · have h1 := h.j0.pend q
    rcases hA q with h0 | h0
    · refine ⟨?_, h1.2.1, h1.2.2.1, h1.2.2.2⟩
      show (A q).IsHermitian
      rw [h0]; exact Matrix.isHermitian_zero
    · exact ⟨show (A q).IsHermitian by rw [h0]; exact h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩
  · have h1 := h.j2.pend q
    refine ⟨?_, h1.2.1, h1.2.2.1, h1.2.2.2⟩
    show MFI.SupportedOn _ (A q)
    rcases hA q with h0 | h0
    · rw [h0]; exact IntervalAverage.supportedOn_zero _
    · rw [h0]; exact h1.1
  · show Commute (Z.st.atom j).op (A q)
    rcases hA q with h0 | h0
    · rw [h0]; exact Commute.zero_right _
    · rw [h0]; exact h.j5.pend j src q hk hnot
  · exact (hn q).trans (h.j6.pend q)
  · exact Summable.of_nonneg_of_le (fun q => norm_nonneg _) hn h.sum_pend

end Clauses

section Replay
variable {P : Params} {ω : Disorder} {o : ℤ} (Z : GState L) (A : Z.st.pend.idx → Op L)

/-- **The replay identity is NOT preserved: the pending sums must agree.** `State.work` reads the partition,
gates, `U`, `plus`: nothing the filter changes. -/
theorem replay_obstruction (h : WellFormed P ω o Z.st) (h' : WellFormed P ω o (setPend Z A).st) :
    ∑' q, (Z.st.pend.entry q).op = ∑' q, A q := by
  have e1 := h.j9.replay
  have e2 := h'.j9.replay
  have hw : (setPend Z A).st.work (boxHam P.γ ω o L) = Z.st.work (boxHam P.γ ω o L) := rfl
  have hD : (setPend Z A).st.D = Z.st.D := rfl
  have ho : ∑' i, ((setPend Z A).st.ord.entry i).op = ∑' i, (Z.st.ord.entry i).op := rfl
  rw [hw, hD, ho] at e2
  exact add_left_cancel (e1.symm.trans e2)

/-- **Zeroing a single pending operator breaks `WellFormed`** unless it was already `0`. -/
theorem replay_obstruction_single (h : WellFormed P ω o Z.st) (q0 : Z.st.pend.idx)
    (h' : WellFormed P ω o (setPend Z (fun q => if q = q0 then 0 else (Z.st.pend.entry q).op)).st) :
    (Z.st.pend.entry q0).op = 0 := by
  have e := replay_obstruction (P := P) (ω := ω) (o := o) Z _ h h'
  have hs : Summable fun q => (Z.st.pend.entry q).op := (h.j9.sum_pend).of_norm
  have h1 := hs.tsum_eq_add_tsum_ite q0
  have h2 : (∑' q, if q = q0 then (0 : Op L) else (Z.st.pend.entry q).op) =
      ∑' q, (Z.st.pend.entry q).op - (Z.st.pend.entry q0).op := by
    rw [h1]; abel
  rw [h2] at e
  exact sub_eq_self.1 e.symm

end Replay

end QPS6eRun
