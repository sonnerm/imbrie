import imbrie.QPS6eIv
import imbrie.QULeIso
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QPFRowRing
import imbrie.I1QRel

/-! # QPS6eRunZ · skeleton zero-filters, and the roster identity along the filtered run

Port 1 of the four run-level invariants of `QULt.diamC_F3`'s route to the filtered class run (log
`QP_S6ERUN_log.md`).

* `ZeroFilter fl`: every clock's filter is `setPend Z (A k Z)` with each `A k Z q` either the old operator or
  `0` (a skeleton zero-filter). `zeroBad` is one (`zeroFilter_zeroBad`), so is the identity (`zeroFilter_id`).
* the roster does not read pending operators: `sameRoster_setPend`;
* **`sameRoster_runF`**: the port of `QULe.sameRoster_run` to `QPS6eIv.runF`: the roster identity of the
  filtered completed run and the UNFILTERED formal run `QPLR.fZ`, at every clock, before and after the pass,
  and (new) at the filtered pass state `zS`. Same hypotheses as the original. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.FH I1WRun QUO2aRun QPFRowRing I1QRel PX.FC

namespace QPS6eRun

variable {L : ℕ}

/-! ## 1. Skeleton zero-filters -/

/-- **A skeleton zero-filter**: at every clock the filter only replaces some pending operators by `0`
(`setPend`: grade, base, anchor, weight, origin, atoms, ordinary ledger, partition, clock, register
unchanged). -/
def ZeroFilter (fl : ℕ → GState L → GState L) : Prop :=
  ∀ k (Z : GState L), ∃ A : Z.st.pend.idx → Op L,
    (∀ q, A q = 0 ∨ A q = (Z.st.pend.entry q).op) ∧ fl k Z = setPend Z A

theorem zeroFilter_id : ZeroFilter (L := L) (fun _ => id) :=
  fun _ Z => ⟨fun q => (Z.st.pend.entry q).op, fun _ => Or.inr rfl, (setPend_self Z).symm⟩

theorem zeroFilter_zeroBad (P : PX.Params) (tst : ℕ → List Trip) :
    ZeroFilter (L := L) (fun k => zeroBad P (tst k)) := by
  intro k Z
  refine ⟨fun q => if QPFRowPend.Bad P Z (tst k) q then 0 else (Z.st.pend.entry q).op, fun q => ?_, rfl⟩
  by_cases h : QPFRowPend.Bad P Z (tst k) q
  · exact Or.inl (by simp only [h, ↓reduceIte])
  · exact Or.inr (by simp only [h, ↓reduceIte])

/-- The filter keeps the clock. -/
theorem ZeroFilter.clock {fl : ℕ → GState L → GState L} (h : ZeroFilter fl) (k : ℕ) (Z : GState L) :
    (fl k Z).st.k = Z.st.k := by
  obtain ⟨A, -, hA⟩ := h k Z
  rw [hA]
  rfl

/-- The filter is `setPend` with some operator assignment. -/
theorem ZeroFilter.exists {fl : ℕ → GState L → GState L} (h : ZeroFilter fl) (k : ℕ) (Z : GState L) :
    ∃ A : Z.st.pend.idx → Op L, fl k Z = setPend Z A :=
  let ⟨A, _, hA⟩ := h k Z; ⟨A, hA⟩

/-! ## 2. The roster does not read the operators -/

theorem rosterView_setPend (Z : GState L) (A : Z.st.pend.idx → Op L) :
    I1ZDefs.rosterView (setPend Z A) = I1ZDefs.rosterView Z := rfl

theorem sameRoster_setPend (Z : GState L) (A : Z.st.pend.idx → Op L) :
    SameRoster (setPend Z A) Z :=
  sameRoster_of_eq (rosterView_setPend Z A)

theorem ZeroFilter.sameRoster {fl : ℕ → GState L → GState L} (h : ZeroFilter fl) (k : ℕ) (Z : GState L) :
    SameRoster (fl k Z) Z := by
  obtain ⟨A, hA⟩ := h.exists k Z
  rw [hA]
  exact sameRoster_setPend Z A

/-! ## 3. Roster identity along the filtered run (port of `QULe.sameRoster_run`) -/

section Run
variable {par : I1FRun.Params} {W : WPar} {D : RS.Diag L} {ω : Disorder} {o : ℤ}
  {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} {fl : ℕ → GState L → GState L}

/-- **`QULe.sameRoster_mid_of`, filtered**: the pass of one clock, from the relation before the pass to the
relation after it; and the filtered pass state `zS` has the same roster as the formal pass state. -/
theorem sameRoster_mid_ofF (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (j : ℕ)
    (h : SameRoster (QPS6eIv.runF par W D ω o Y0 F0 H fl j).Y (QPLR.fZ W D Y0 F0 H j)) :
    SameRoster (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j))
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) := by
  obtain ⟨e⟩ := h
  have hZ : I1QPass.PendGF (QPLR.fZ W D Y0 F0 H j).st :=
    I1JRun.pendGF_runF hP D _ Y0 _ H hgf j
  have hC := QULe.pendGF_of_rIso e hZ
  exact sameRoster_equivalence.trans (QULe.sameRoster_wPassC par W _ hP hC)
    (I1JIso.gpassF_sameRoster e (I1QNat.SameMeta.refl W.P) hP hC)

/-- **`QULe.sameRoster_succ_of`, filtered**: one step on the filtered pass state: the same commits and the
same cells on both sides (`QPS6eIv.runF_cc`; the filter keeps the clock); the roster of the filtered pass
state is that of the pass state (`sameRoster_setPend`), and `step_sameRoster` reads no operator. -/
theorem sameRoster_succ_ofF (hfl : ZeroFilter fl) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (j : ℕ)
    (h : SameRoster (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j))
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j))) :
    SameRoster (QPS6eIv.runF par W D ω o Y0 F0 H fl (j + 1)).Y (QPLR.fZ W D Y0 F0 H (j + 1)) := by
  have h' : SameRoster (QPS6eIv.zS par W D ω o Y0 F0 H fl j) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) :=
    sameRoster_equivalence.trans (hfl.sameRoster j _) h
  obtain ⟨e⟩ := h'
  have hR := QPS6eIv.runF_cc par W D ω o Y0 F0 H hfl.clock hk hs (j + 1)
  have h1 := I1QStep.step_sameRoster e (I1QNat.SameMeta.refl W.P) D D (FH.Hist.trips H j)
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
    (QPS6eIv.runF par W D ω o Y0 F0 H fl (j + 1)).F
    (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)).toReg
  have eL : FH.stripW (QPS6eIv.runF par W D ω o Y0 F0 H fl (j + 1)).Y =
      FH.stripW (FH.opData W.P D (QPS6eIv.zS par W D ω o Y0 F0 H fl j)
        (FH.Hist.trips H j) (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
        (QPS6eIv.runF par W D ω o Y0 F0 H fl (j + 1)).F).out := by
    rw [← hR]
    rw [QPS6eIv.runF_succ]
    rfl
  rw [← eL] at h1
  exact QULe.sameRoster_of_stripW h1

/-- **The run-level roster identity of the filtered run** (port of `QULe.sameRoster_run`): between the
filtered completed run `runF` and the UNFILTERED formal run `QPLR.fZ`, at every clock, before and after the
pass; hypotheses as the original plus a skeleton zero-filter. -/
theorem sameRoster_runF (hfl : ZeroFilter fl) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (j : ℕ) :
    SameRoster (QPS6eIv.runF par W D ω o Y0 F0 H fl j).Y (QPLR.fZ W D Y0 F0 H j) ∧
      SameRoster (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j))
        (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) := by
  induction j with
  | zero =>
    have h0 : SameRoster (QPS6eIv.runF par W D ω o Y0 F0 H fl 0).Y (QPLR.fZ W D Y0 F0 H 0) :=
      sameRoster_of_eq rfl
    exact ⟨h0, sameRoster_mid_ofF hP hgf 0 h0⟩
  | succ j ih =>
    have h1 := sameRoster_succ_ofF hfl hk hs j ih.2
    exact ⟨h1, sameRoster_mid_ofF hP hgf (j + 1) h1⟩

/-- The filtered pass state `zS` has the roster of the formal pass state. -/
theorem sameRoster_zS (hfl : ZeroFilter fl) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (j : ℕ) :
    SameRoster (QPS6eIv.zS par W D ω o Y0 F0 H fl j) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) :=
  sameRoster_equivalence.trans (hfl.sameRoster j _) (sameRoster_runF hfl hk hs hP hgf j).2

end Run

end QPS6eRun
