import imbrie.QULcL0
import imbrie.QULdT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULmL0 · `L = 0` and ghost births: what the consumers ask there (worker QULm)

Round of 2026-12-07 20:00 (extra worker), item 3. Log: `QU_LM_log.md`.

QULc (`QULcL0`) showed that the clock-0 clause of `T1Runs.iv` is false at `L = 0`, so every Type I
locality structure that asks `iv` at `L = 0` is false. The repair (`QULmRun`, `QULmD`) asks every
Type I clause under `0 < L`. This file proves that the CONSUMERS lose nothing at `L = 0`:

* `prin` (`QPRLK.PrinLocT1''`): every clause quantifies over an ordinary record of a state at `L`,
  and at `L = 0` there is none (`QULcL0.ord_empty_L0`);
* `gate` (`QPRLVGate.GateLocT1.lam`): at `L = 0` the pending stock is empty (`pend_empty_L0`, anchors
  in `Fin 0`) and no atom is assigned (`clip 0 B = ∅`), so the birth matrix is `0` on BOTH runs
  (`birthOp_L0`) and the clause holds at every row witness and every birth (`gateLam_L0`).

It also records which residual clauses are not true at `L = 0`:

* `QPLR.GateRest` (and QULd's `GateRestD.bvol`) asks `(clip 0 β.B).Nonempty`, which is false
  (`clip_L0`): the clause at `L = 0` fails as soon as one row witness at `L = 0` has a recorded birth
  whose box lies in `resBox e` (`not_gateRest_of_birth_L0`, `not_gateRestD_of_birth_L0`). At `L = 0`
  the box of a birth is the ONE site `max (S.lo − r) 0` outside the empty volume (`boxS_L0`), and
  (A3) reads the transverse field there, so (A3) does not exclude such births.

Ghost births at any `L` (`clip L B = ∅`): no atom is assigned (`not_asgAtom_ghost`), and no pending
record whose origin interval is nonempty (`not_asgPend_ghost`), so under (P2)'s nonemptiness of
origins the birth matrix is `0` (`birthOp_ghost`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULm

open ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Def QPT1Price QPRLT1

/-! ## 1. Birth matrices at `L = 0` and at ghost births -/

/-- **At `L = 0` the pending stock is empty** (anchors live in `Fin 0`). -/
theorem pend_empty_L0 (X : State 0) : IsEmpty X.pend.idx :=
  ⟨fun q => (X.pend.entry q).anchor.elim0⟩

/-- **At `L = 0` no clip is nonempty.** -/
theorem clip_L0 (I : PP.Iv) : ¬ (clip 0 I).Nonempty := fun ⟨x, _⟩ => x.elim0

/-- **A ghost birth (`clip L B = ∅`) is assigned no atom.** -/
theorem not_asgAtom_ghost {L : ℕ} (Z : GState L) {B : PP.Iv} (hB : ¬ (clip L B).Nonempty)
    (j : Z.st.aIdx) : ¬ AsgAtom Z B j := by
  unfold AsgAtom
  split
  · rintro ⟨x, hx⟩
    exact hB ⟨x, (Finset.mem_inter.1 hx).2⟩
  · rintro ⟨c, -, x, hx⟩
    exact hB ⟨x, (Finset.mem_inter.1 hx).2⟩

/-- **A ghost birth is assigned no pending record with a nonempty origin interval.** -/
theorem not_asgPend_ghost {L : ℕ} (P : Params) (Z : GState L) {C B : PP.Iv}
    (hB : ¬ (clip L B).Nonempty) (hCB : C.Sub B) (q : Z.st.pend.idx) (hq : (Z.ori q).I.Nonempty) :
    ¬ AsgPend P Z C q := by
  rintro ⟨-, -, hI⟩
  obtain ⟨x, hx⟩ := hq
  exact hB ⟨x, clip_mono hCB (hI hx)⟩

/-- **The birth matrix of a ghost birth is `0`** when every pending record has a nonempty origin
interval (the nonemptiness half of (P2), `PW.P2.ival`). -/
theorem birthOp_ghost {L : ℕ} (P : Params) (Z : GState L) {C B : PP.Iv} (hB : ¬ (clip L B).Nonempty)
    (hCB : C.Sub B) (hne : ∀ q, (Z.ori q).I.Nonempty) : PX.RS.birthOp P Z C B = 0 := by
  have h1 : (Finset.univ.filter fun j => AsgAtom Z B j) = ∅ :=
    Finset.filter_eq_empty_iff.2 (fun j _ => not_asgAtom_ghost Z hB j)
  have h2 : (fun q => if AsgPend P Z C q then (Z.st.pend.entry q).op else 0) = fun _ => 0 := by
    funext q
    simp only [not_asgPend_ghost P Z hB hCB q (hne q), ↓reduceIte]
  unfold PX.RS.birthOp
  rw [h1, Finset.sum_empty, h2, tsum_zero, add_zero]

/-- **At `L = 0` the birth matrix is `0`**, for every state, parameter record and candidate. -/
theorem birthOp_L0 (P : Params) (Z : GState 0) (C B : PP.Iv) : PX.RS.birthOp P Z C B = 0 := by
  have := pend_empty_L0 Z.st
  have h1 : (Finset.univ.filter fun j => AsgAtom Z B j) = ∅ :=
    Finset.filter_eq_empty_iff.2 (fun j _ => not_asgAtom_ghost Z (clip_L0 B) j)
  unfold PX.RS.birthOp
  rw [h1, Finset.sum_empty, tsum_empty, add_zero]

/-! ## 2. The consumers at `L = 0` -/

/-- **The clause `lam` of `QPRLVGate.GateLocT1` holds at `L = 0`**, at every row key, sample,
history, mask and birth (both birth matrices are `0`). -/
theorem gateLam_L0 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (β : PX.FH.BirthRec) :
    I1WRun.lam (PX.RS.birthOp (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω))).P
        (FC.wPassC par' (WT F par' γ (ofBox e (QPT2Moment.sample (coords e) ω)))
          (runL F par' γ 0 e r (QPT2Moment.sample (coords e) ω) β.k)) β.C β.B)
        (clip 0 β.B) (clip 0 β.S) =
      I1WRun.lam (PX.RS.birthOp (WT F par' γ ω).P
        (FC.wPassC par' (WT F par' γ ω) (runT F par' γ 0 ω μ H β.k)) β.C β.B)
        (clip 0 β.B) (clip 0 β.S) := by
  rw [birthOp_L0, birthOp_L0]

/-- **At `L = 0` no state has a principal** (`IsPrin` names an ordinary record): the clauses of
`QPRLK.PrinLocT1''` at `L = 0` are empty. -/
theorem no_prin_L0 {F : RuleFam} {γ : ℝ} {ω : Disorder} {e : CD.Key} {n : ℕ} (X : State 0)
    (R : PP.Reg) (i : X.ord.idx) : ¬ IsPrin F γ ω e n X R i :=
  (QULcL0.ord_empty_L0 X).elim i

/-! ## 3. The residual clauses that fail at `L = 0` -/

/-- **`QPLR.GateRest` fails at `L = 0`** as soon as one row witness at `L = 0` has a recorded birth of
its restricted history whose box lies in `resBox e`: the clause asks `(clip 0 β.B).Nonempty`. For
every family `Km`. -/
theorem not_gateRest_of_birth_L0 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    {Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} {e : CD.Key} {r : RowKey} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ 0 e r ω H μ j)
    {β : PX.FH.BirthRec} (hβ : β ∈ (H.restrict (Qiv e)).before (j + 1))
    (hbox : (I1WRun.boxS F.bp (F.Pr γ ω) 0 0 (β.k + 1) β.S).sites ⊆ resBox e) :
    ¬ QPLR.GateRest F par' γ Km :=
  fun G => clip_L0 _ (G.loc 0 e r ω H μ j hW β hβ hbox).1

/-- **QULd's `GateRestD.bvol` fails at `L = 0`** under the same condition. -/
theorem not_gateRestD_of_birth_L0 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ 0 e r ω H μ j) {β : PX.FH.BirthRec}
    (hβ : β ∈ (H.restrict (Qiv e)).before (j + 1))
    (hbox : (I1WRun.boxS F.bp (F.Pr γ ω) 0 0 (β.k + 1) β.S).sites ⊆ resBox e) :
    ¬ QULd.GateRestD F par' γ :=
  fun G => clip_L0 _ (G.bvol 0 e r ω H μ j hW β hβ hbox)

/-- **At `L = 0` the box of a birth is ONE site outside the (empty) volume**, `max (S.lo − r) 0`
with `r` the padding of the clock: `Ival.clip` returns a one-site interval when the interval misses
the volume. So (A3) (`FH.hardRule`, the same box) reads a transverse field there and does not exclude
births at `L = 0`. -/
theorem boxS_L0 (bp : BoxPar) (P : Params) (k : ℕ) (S : PP.Iv) :
    I1WRun.boxS bp P 0 0 k S =
      ⟨max (S.lo - ((bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) : ℕ) : ℤ)) 0, 0⟩ := by
  simp only [I1WRun.boxS, boxOf, absIv, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.ofEnds,
    Birth.Geometry.Ival.pad, Birth.Geometry.Ival.hi, Birth.Geometry.Ival.mk.injEq]
  constructor
  · omega
  · omega

end QULm
