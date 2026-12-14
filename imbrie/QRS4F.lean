import imbrie.QUP4Stmt
import imbrie.QUNvRun
import imbrie.QUO2bEnd
import imbrie.I1OpStep
import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.QPDRA2Ext
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvItem
import imbrie.QUNvNF
import imbrie.QUNvRes
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QUP4Mat

/-! # QRS4F · S4, free rows: the frozen bound P4 on the frame route, reduced to named leaves

Log: `imbrie/QR_S4F_log.md`; work order: `imbrie/QRS4F_workorder.md`.

**Target.** `QUO2a.FrozenFreeStmt F par' γ (QUO2b.routeA F par' γ) βf` (the field `frozen_free` of
`QRRA.FrozenRouteAC` / `FrozenRouteACg`), at `βf = QUP4.βP4 = 3/10`.

**Shape (on top of `QUP4`).** `QUP4.frozenFree_of_inert` + `QUP4.allFrozen_of_refExcess` reduce the target to
* ring inertness at `y` (`QUP4.RingInertEndStmt`, S5: from `ProvIn` of QUP4's pair, `QRS5Z.ringInertEnd_qStarR`),
* the excess of the all-frozen run `QUP4.RefExcessStmt βf`: the reference `D` of the all-frozen row state moves,
  between `x` and `y` on one `h_d`-line, by `t · Zop d` (`t = y_k − x_k`) up to `βf/2 · |t|` in operator norm.

**What this file adds.** The excess is proved by a genuinely TWO-POINT per-item induction (`ddec91c4`): the two
all-frozen runs at `x` and at `y` (same frozen frames `endFr x`, same table modes, two samples) are a
`QUNv.TwoRun` (`psiTwo`), and `QUNv.TwoRun.run_inv` carries, clock by clock, a correspondence of their items with
the invariant **`ExcBud t d A Eo Ep`**:
* atoms: `‖a'_{e j} − a_j − c_j t Zop d‖ ≤ ηa_j` with `Σ_j c_j = 1` and `Σ_j ηa_j ≤ A |t|` (the affine part of the
  free field is carried EXACTLY, as a shift; only the excess is budgeted);
* ordinary and pending records: `‖r' − r‖ ≤ |t| · E(weight, grade, anchor)` for metadata envelopes `Eo`, `Ep`
  (the anchor carries the distance to the pivot: the budget is local, hence volume-uniform).
No point of the segment between `x` and `y` is used: every bound is a statement about the two runs.

* `ref_of_excBud` (**final read, proved**): `ExcBud t d A … e` at the row's clock gives
  `‖D' − D − t Zop d‖ ≤ A |t|`.
* `ExcStepLemma` (**generic leaf, Sonnet**): the strong step with EQUAL rotations carries `ExcBud`
  (`A ↦ A + Ip`, `Ip` the envelope sum of the pending records assigned at the clock).
* `excBud_run` (**proved**): the clock induction from the start, the pass transfer and the step transfer.
* the per-pair leaves: `ExcStart`, `ExcPass` (Opus: the moduli of one pass at frozen frames, two-point),
  `ExcAsg`, `ExcStepFacts` (Sonnet: from `free_not_in_block`, `endFr_comm_zop`, Hermiticity), `PlanArith`,
  bundled as `ExcIn`; `ExcRowStmt` (the row form, same quantifier pattern as `RefExcessStmt`).
* `refExcess_of_row` (**proved**): `ExcStepLemma → ExcRowStmt βf → QUP4.RefExcessStmt βf`.
* **`frozenFree_S4F`** (generic family), **`frozenFree_F3_S4F`**, **`frozenFree_F3g_S4F`**: the target.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QRS4F

open MBL Matrix ImbrieModel PX PX.PW I1RLDefs I1QNat I1OpStep QUNear QUNv QPRun QPT1Def QPT1Price QPRLT1 QPRLK QPDRA
  QPDRA2 QUO2aRun QUO2a QUP4Mat

variable {L : ℕ}

/-! ## 1. The invariant -/

/-- **A metadata envelope** of records: `E weight grade anchor`. -/
abbrev Env (L : ℕ) : Type := ℝ → ℕ → Fin L → ℝ

/-- **The shifted, local two-sample budget of a correspondence** (at slope `t` along the field of the free site
`d`): the atoms move by `c_j t Zop d` (with `Σ c_j = 1`) plus excesses of total at most `A |t|`; the ordinary and
pending records move by at most `|t|` times their envelopes. -/
structure ExcBud (t : ℝ) (d : Fin L) (A : ℝ) (Eo Ep : Env L) {Y Y' : GState L}
    (e : LocIso (UL L) Y Y') : Prop where
  atom : ∃ (c ηa : Y.st.aIdx → ℝ), ∑ j, c j = 1 ∧
    (∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op - ((c j * t : ℝ) : ℂ) • Zop d‖ ≤ ηa j) ∧
    ∑ j, ηa j ≤ A * |t|
  ord : ∀ i, ‖(Y'.st.ord.entry (eoU e i)).op - (Y.st.ord.entry i).op‖ ≤
    |t| * Eo (Y.st.ord.entry i).weight (Y.st.ord.entry i).grade (Y.st.ord.entry i).anchor
  pend : ∀ q : PSub (UL L) Y, ‖(Y'.st.pend.entry (e.ep q).1).op - (Y.st.pend.entry q.1).op‖ ≤
    |t| * Ep (Y.st.pend.entry q.1).weight (Y.st.pend.entry q.1).grade (Y.st.pend.entry q.1).anchor

/-- **The final read (proved)**: within the budget, the reference moves by `t Zop d` up to `A |t|`. -/
theorem ref_of_excBud {t : ℝ} {d : Fin L} {A : ℝ} {Eo Ep : Env L} {Y Y' : GState L}
    {e : LocIso (UL L) Y Y'} (h : ExcBud t d A Eo Ep e) :
    ‖Y'.st.D - Y.st.D - (t : ℂ) • Zop d‖ ≤ A * |t| := by
  obtain ⟨c, ηa, hc, hA, hsum⟩ := h.atom
  have h1 := QUNv.D_near_total e (sa := fun j => ((c j * t : ℝ) : ℂ) • Zop d) hA
  have hs : ∑ j, ((c j * t : ℝ) : ℂ) • Zop d = (t : ℂ) • Zop d := by
    rw [← Finset.sum_smul]
    congr 1
    have : ∑ j, ((c j * t : ℝ) : ℂ) = (((∑ j, c j) * t : ℝ) : ℂ) := by
      push_cast
      rw [Finset.sum_mul]
    rw [this, hc, one_mul]
  rw [hs] at h1
  exact h1.trans hsum

/-! ## 2. The step: a generic leaf (equal rotations) -/

/-- **LEAF (generic; Sonnet). The strong step with EQUAL rotation tuples carries the budget.** The product frame
commutes with `Zop d`, `d` lies in no canonically written block, the canonical births have Hermitian slices,
the pending records assigned at the clock are covered by sets `S τ` of envelope sum `≤ Ip`, and the envelopes
grow (`Eo ≤ Eo'`; `Ep ≤ Eo'` for the released pending records; `Ep ≤ Ep'`). Then
`ExcBud t d A Eo Ep e → ExcBud t d (A + Ip) Eo' Ep' (stepIsoU …)`. (Model: `QUNv.step_item`, `QUNv.bud_step`;
tables: `QUP4Mat.canonTab_excess`, `conj` by a unitary commuting with `Zop d`.) -/
def ExcStepLemma : Prop :=
  ∀ {L : ℕ} {Z Z' : GState L} {P P' : Params} (hm : SameMeta P P') (e : LocIso (UL L) Z Z')
    (hne : ∀ q, (Z.ori q).I.Nonempty) (hne' : ∀ q, (Z'.ori q).I.Nonempty) (R' : PP.Reg)
    (bs : List QUO2aRun.Trip) (tr : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)
    (t : ℝ) (d : Fin L) (A Ip : ℝ) (Eo Ep Eo' Ep' : Env L),
    Commute ((QUO2aRun.stepDataT P Z R' bs tr).Tall : Op L) (Zop d) →
    (∀ τ : TIx L bs, cn τ = true → d ∉ (QUO2aRun.stepDataT P Z R' bs tr).tCore τ) →
    (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ)
      ((QUO2aRun.stepDataT P Z R' bs tr).Atab τ) c).IsHermitian) →
    (∀ τ : TIx L bs, cn τ = true → ∀ c, (BHFibers.slice
      ((QUO2aRun.stepDataT P Z R' bs tr).tCore τ)
      ((QUO2aRun.stepDataT P' Z' R' bs tr).Atab τ) c).IsHermitian) →
    (∀ w g a, 0 ≤ Ep w g a) →
    (∃ S : TIx L bs → Finset Z.st.pend.idx,
      (∀ τ q, (QUO2aRun.stepDataT P Z R' bs tr).asgQ q = some τ → q ∈ S τ) ∧
      ∑ τ, ∑ q ∈ S τ, Ep (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade (Z.st.pend.entry q).anchor
        ≤ Ip) →
    (∀ w g a, Eo w g a ≤ Eo' w g a) → (∀ w g a, Ep w g a ≤ Eo' w g a) →
    (∀ w g a, Ep w g a ≤ Ep' w g a) →
    ExcBud t d A Eo Ep e → ExcBud t d (A + Ip) Eo' Ep' (stepIsoU hm e hne hne' R' bs tr tr cn)

/-! ## 3. The clock induction on two provider runs -/

/-- **The budget plan of a pair**: totals before the pass (`A`), after it (`AP`), the assigned-pending
increments `Ip`, and the envelopes before and after the pass. -/
structure Plan (L : ℕ) where
  A : ℕ → ℝ
  AP : ℕ → ℝ
  Ip : ℕ → ℝ
  Eo : ℕ → Env L
  Ep : ℕ → Env L
  EoP : ℕ → Env L
  EpP : ℕ → Env L

/-- **The arithmetic of a plan** up to clock `N` (chosen with the pass, Opus): the recursion
`A (j+1) = AP j + Ip j`, monotone envelopes across the step, nonnegative pending envelopes, and the closure
`A N ≤ βf / 2`. -/
structure PlanArith (pl : Plan L) (N : ℕ) (βf : ℝ) : Prop where
  close : pl.A N ≤ βf / 2
  recA : ∀ j, j < N → pl.A (j + 1) = pl.AP j + pl.Ip j
  epNN : ∀ j, j < N → ∀ w g a, 0 ≤ pl.EpP j w g a
  oo : ∀ j, j < N → ∀ w g a, pl.EoP j w g a ≤ pl.Eo (j + 1) w g a
  po : ∀ j, j < N → ∀ w g a, pl.EpP j w g a ≤ pl.Eo (j + 1) w g a
  pp : ∀ j, j < N → ∀ w g a, pl.EpP j w g a ≤ pl.Ep (j + 1) w g a

namespace TwoRunX
variable {T : TwoRun L}

/-- **The step facts of a clock** (both runs with the SAME rotation tuple `tA j`). -/
structure StepFacts (T : TwoRun L) (d : Fin L) (j : ℕ) : Prop where
  rot : T.tB j = T.tA j
  comm : Commute ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).Tall : Op L) (Zop d)
  core : ∀ τ : TIx L (T.bs j), T.cnj j τ = true →
    d ∉ (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ
  herm : ∀ τ : TIx L (T.bs j), T.cnj j τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ)
    ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).Atab τ) c).IsHermitian
  herm' : ∀ τ : TIx L (T.bs j), T.cnj j τ = true → ∀ c, (BHFibers.slice
    ((QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).tCore τ)
    ((QUO2aRun.stepDataT T.W'.P (T.zB j) (T.reg j) (T.bs j) (T.tA j)).Atab τ) c).IsHermitian

/-- **The assigned pending records of a clock and their envelope sum** (`≤ Ip j`). -/
def AsgSum (T : TwoRun L) (pl : Plan L) (j : ℕ) : Prop :=
  ∃ S : TIx L (T.bs j) → Finset (T.zA j).st.pend.idx,
    (∀ τ q, (QUO2aRun.stepDataT T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j)).asgQ q = some τ → q ∈ S τ) ∧
    ∑ τ, ∑ q ∈ S τ, pl.EpP j ((T.zA j).st.pend.entry q).weight ((T.zA j).st.pend.entry q).grade
      ((T.zA j).st.pend.entry q).anchor ≤ pl.Ip j

/-- Two runs that read the same frozen frames have equal rotation tuples. -/
theorem tB_eq_of_frz (T : TwoRun L) (p : QUO2aRun.Bix → unitaryGroup (Config L) ℂ)
    (hR : T.R = frzProv p) (hR1 : T.R1 = frzProv p) (j : ℕ) : T.tB j = T.tA j := by
  funext i
  simp only [TwoRun.tA, TwoRun.tB, hR, hR1, frzProv]

/-- **The clock induction of the budget (proved)**: from the start, the pass transfer at every clock, the step
facts, the assigned sums, the plan's arithmetic and the generic step leaf, the two runs correspond within
`ExcBud t d (A j)` at every clock `j ≤ N`. -/
theorem excBud_run (hS : ExcStepLemma) {N : ℕ} (ok : T.OK N) (t : ℝ) (d : Fin L) (pl : Plan L) {βf : ℝ}
    (har : PlanArith pl N βf)
    (e0 : LocIso (UL L) (T.rA 0).Y (T.rB 0).Y) (h0 : ExcBud t d (pl.A 0) (pl.Eo 0) (pl.Ep 0) e0)
    (hpass : ∀ j (hj : j < N) (e : LocIso (UL L) (T.rA j).Y (T.rB j).Y),
      ExcBud t d (pl.A j) (pl.Eo j) (pl.Ep j) e →
      ExcBud t d (pl.AP j) (pl.EoP j) (pl.EpP j) (passIsoN (TwoRun.ctx ok j hj e) (T.πA j) (T.πB j)))
    (hfacts : ∀ j, j < N → StepFacts T d j) (hasg : ∀ j, j < N → AsgSum T pl j) :
    ∀ j, j ≤ N → ∃ e : LocIso (UL L) (T.rA j).Y (T.rB j).Y, ExcBud t d (pl.A j) (pl.Eo j) (pl.Ep j) e := by
  intro j hj
  obtain ⟨e, he, -⟩ := TwoRun.run_inv ok (fun j _ _ e => ExcBud t d (pl.A j) (pl.Eo j) (pl.Ep j) e)
    (fun j _ _ e => ExcBud t d (pl.AP j) (pl.EoP j) (pl.EpP j) e) e0 h0 hpass
    (fun j hj e1 he1 => by
      have hf := hfacts j hj
      have key : ∀ tb : Fin (T.bs j).length → unitaryGroup (Config L) ℂ, tb = T.tA j →
          ExcBud t d (pl.A (j + 1)) (pl.Eo (j + 1)) (pl.Ep (j + 1))
            (stepIsoU T.hm e1 (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) tb (T.cnj j)) := by
        rintro _ rfl
        have h := hS T.hm e1 (ok.nePA j hj) (ok.nePB j hj) (T.reg j) (T.bs j) (T.tA j) (T.cnj j) t d
          (pl.AP j) (pl.Ip j) (pl.EoP j) (pl.EpP j) (pl.Eo (j + 1)) (pl.Ep (j + 1)) hf.comm hf.core hf.herm
          hf.herm' (har.epNN j hj) (hasg j hj) (har.oo j hj) (har.po j hj) (har.pp j hj) he1
        rw [← har.recA j hj] at h
        exact h
      exact key _ hf.rot) j hj
  exact ⟨e, he⟩

end TwoRunX

/-! ## 4. The two all-frozen runs of a pair -/

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)

/-- **The two all-frozen runs of QUP4 at `x` and at `y`** (every birth frozen at `endFr x`, route B's table
modes) as a `QUNv.TwoRun`. -/
def psiTwo (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (x y : coords e → ℝ) : TwoRun L where
  par := par'
  par' := par'
  W := WT F par' γ (ofBox e x)
  W' := WT F par' γ (ofBox e y)
  R := frzProv (QUP4.endFr F par' γ pv L e n r x)
  R1 := frzProv (QUP4.endFr F par' γ pv L e n r x)
  cn := modeOf (Tst F γ L e r.1)
  ω := ofBox e x
  ω' := ofBox e y
  o := 0
  o' := 0
  Y0 := FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L)
  Y0' := FC.fstartY (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L)
  F0 := I1Geom.reg0
  H := decH r.1.1
  hm := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  hpar := rfl

/-- **Equal rotation tuples**: both runs read the frozen frames, which do not depend on the state. -/
theorem psiTwo_rot (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (x y : coords e → ℝ) (j : ℕ) :
    (psiTwo F par' γ pv L e n r x y).tB j = (psiTwo F par' γ pv L e n r x y).tA j :=
  TwoRunX.tB_eq_of_frz _ (QUP4.endFr F par' γ pv L e n r x) rfl rfl j

/-- **LEAF (start).** The two canonical starts correspond within the plan's start budget. -/
def ExcStart (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (d : Fin L) (k : coords e) (x y : coords e → ℝ)
    (pl : Plan L) : Prop :=
  ∃ e0 : LocIso (UL L) ((psiTwo F par' γ pv L e n r x y).rA 0).Y ((psiTwo F par' γ pv L e n r x y).rB 0).Y,
    ExcBud (y k - x k) d (pl.A 0) (pl.Eo 0) (pl.Ep 0) e0

/-- **LEAF (the pass at frozen frames, two-point; Opus).** At every clock before the row's, the completed pass
carries the plan's budget before the pass to its budget after the pass. -/
def ExcPass (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (d : Fin L) (k : coords e) (x y : coords e → ℝ)
    (pl : Plan L) (ok : (psiTwo F par' γ pv L e n r x y).OK (jOf F.par e)) : Prop :=
  ∀ j (hj : j < jOf F.par e)
    (e1 : LocIso (UL L) ((psiTwo F par' γ pv L e n r x y).rA j).Y ((psiTwo F par' γ pv L e n r x y).rB j).Y),
    ExcBud (y k - x k) d (pl.A j) (pl.Eo j) (pl.Ep j) e1 →
    ExcBud (y k - x k) d (pl.AP j) (pl.EoP j) (pl.EpP j)
      (passIsoN (TwoRun.ctx ok j hj e1) ((psiTwo F par' γ pv L e n r x y).πA j)
        ((psiTwo F par' γ pv L e n r x y).πB j))

/-- **The leaves of one pair** `x, y` (pivot `d`, field coordinate `k`): the run invariants `OK`, a plan with its
arithmetic at `βf`, the start, the pass transfer, the step facts and the assigned sums. -/
def ExcIn (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (d : Fin L) (k : coords e) (βf : ℝ)
    (x y : coords e → ℝ) : Prop :=
  ∃ (ok : (psiTwo F par' γ pv L e n r x y).OK (jOf F.par e)) (pl : Plan L),
    PlanArith pl (jOf F.par e) βf ∧ ExcStart F par' γ pv L e n r d k x y pl ∧
    ExcPass F par' γ pv L e n r d k x y pl ok ∧
    (∀ j, j < jOf F.par e → TwoRunX.StepFacts (psiTwo F par' γ pv L e n r x y) d j) ∧
    (∀ j, j < jOf F.par e → TwoRunX.AsgSum (psiTwo F par' γ pv L e n r x y) pl j)

/-- **The row form** (the quantifier pattern of `QUP4.RefExcessStmt`): at a changed free site chosen per row,
the leaves of every line-connected pair of `Dr''`. -/
def ExcRowStmt (βf : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d ∧
      ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e,
        ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
          Rel (Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} x y →
          ExcIn F par' γ pv L e n r d (QUT1Zero.kOf e d hd) βf x y

/-- **The excess of one pair from its leaves (proved).** -/
theorem refExcess_pair (hS : ExcStepLemma) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {d : Fin L}
    {k : coords e} {βf : ℝ} {x y : coords e → ℝ} (h : ExcIn F par' γ pv L e n r d k βf x y) :
    ‖QUP4.refJ F par' γ pv n r x y (jOf F.par e) - QUP4.refJ F par' γ pv n r x x (jOf F.par e) -
        ((y k - x k : ℝ) : ℂ) • Zop d‖ ≤ βf / 2 * |y k - x k| := by
  obtain ⟨ok, pl, har, ⟨e0, h0⟩, hp, hf, ha⟩ := h
  obtain ⟨e1, he1⟩ := TwoRunX.excBud_run hS ok (y k - x k) d pl har e0 h0 hp hf ha (jOf F.par e) le_rfl
  have h1 := ref_of_excBud he1
  exact h1.trans (mul_le_mul_of_nonneg_right har.close (abs_nonneg _))

/-- **`QUP4.RefExcessStmt` from the row form (proved).** -/
theorem refExcess_of_row (hS : ExcStepLemma) {βf : ℝ} (h : ExcRowStmt F par' γ pv βf) :
    QUP4.RefExcessStmt F par' γ pv βf := by
  intro L e n r hr h0 hex
  obtain ⟨d, hd, hdb, hb⟩ := h L e n r hr h0 hex
  exact ⟨d, hd, hdb, fun x hx y hy hrel => refExcess_pair F par' γ pv hS (hb x hx y hy hrel)⟩

/-! ### The row leaves, split by owner -/

/-- **LEAF (Sonnet; shared with S2's `OKF`). The run invariants of the two all-frozen runs** at every pair of
`Dr''` of a witnessed later-clock row. -/
def OKRow : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      (psiTwo F par' γ pv L e n r x y).OK (jOf F.par e)

/-- **LEAF (Sonnet). The step facts of the two all-frozen runs** at every changed free site and every clock
before the row's (from `QUP4.free_not_in_block`, `QUP4.endFr_comm_zop` with `QUP4.ProvCtrl pv`,
`QUP4Mat.gates_comm_zop`, Hermiticity of provider runs `QRRA.hermSt_wRunR_any`). -/
def StepFactsRow : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d →
    ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ j, j < jOf F.par e →
      TwoRunX.StepFacts (psiTwo F par' γ pv L e n r x y) d j

/-- **LEAF (Opus: the analytic core). The budget of one row**: at a changed free site chosen per row, for every
line-connected pair of `Dr''` and every proof of the run invariants, a plan with its arithmetic at `βf`, the
start, the pass transfer at every clock, and the envelope sums of the assigned pending records. -/
def ExcCoreRow (βf : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d ∧
      ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e,
        ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
          Rel (Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} x y →
          ∀ ok : (psiTwo F par' γ pv L e n r x y).OK (jOf F.par e), ∃ pl : Plan L,
            PlanArith pl (jOf F.par e) βf ∧ ExcStart F par' γ pv L e n r d (QUT1Zero.kOf e d hd) x y pl ∧
            ExcPass F par' γ pv L e n r d (QUT1Zero.kOf e d hd) x y pl ok ∧
            ∀ j, j < jOf F.par e → TwoRunX.AsgSum (psiTwo F par' γ pv L e n r x y) pl j

/-- **The row form from the split leaves (proved).** -/
theorem excRow_of_split {βf : ℝ} (hok : OKRow F par' γ pv) (hf : StepFactsRow F par' γ pv)
    (hc : ExcCoreRow F par' γ pv βf) : ExcRowStmt F par' γ pv βf := by
  intro L e n r hr h0 hex
  obtain ⟨d, hd, hdb, hb⟩ := hc L e n r hr h0 hex
  refine ⟨d, hd, hdb, fun x hx y hy hrel => ?_⟩
  have ok := hok L e n r hr h0 x hx y hy
  obtain ⟨pl, har, hst, hp, ha⟩ := hb x hx y hy hrel ok
  exact ⟨ok, pl, har, hst, hp, hf L e n r hr h0 d hd x hx y hy, ha⟩

/-! ### The pair form (feeds both routes: `FrozenFreeStmt` on `DRSrc`, `hfro` of `QCRad.freeRowRad_of_phi`
on `RowsSrc`) -/

/-- **The frozen free bound at ONE pair (proved)**: from ring inertness at the pair (route B's run of base `x` at
`y` equals the all-frozen run) and the leaves of the pair. No third point and no domain enter. -/
theorem frozen_pair (hS : ExcStepLemma) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {d : Fin L}
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) {βf : ℝ} {x y : coords e → ℝ}
    (hi : PhiRt F par' γ (routeB F γ pv) L e r y (piRt F par' γ (routeB F γ pv) L e n r x x) =
      QUP4.Psi F par' γ pv L e n r x y)
    (hE : ExcIn F par' γ pv L e n r d (QUT1Zero.kOf e d hd) βf x y) :
    |(PhiRt F par' γ (routeB F γ pv) L e r y (piRt F par' γ (routeB F γ pv) L e n r x x) -
          QUPreAe.aOf r.1 d * y (QUT1Zero.kOf e d hd)) -
        (PhiRt F par' γ (routeB F γ pv) L e r x (piRt F par' γ (routeB F γ pv) L e n r x x) -
          QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd))| ≤
      βf * |y (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd)| := by
  rw [hi, ← QUP4.psi_self F par' γ pv L e n r x]
  set k := QUT1Zero.kOf e d hd
  have hE' := refExcess_pair F par' γ pv hS hE
  have hR := eref_read (QUP4.runPsi F par' γ pv L e n r x x (jOf F.par e)).Y.st
    (QUP4.runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.1) (labL r.1.2.2.2) d (y k - x k)
  rw [QUP4.psi_eq_eref, QUP4.psi_eq_eref]
  have e1 : (Weak.eref (QUP4.runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.1) -
        Weak.eref (QUP4.runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.2) -
          QUPreAe.aOf r.1 d * y k) -
      (Weak.eref (QUP4.runPsi F par' γ pv L e n r x x (jOf F.par e)).Y.st (labL r.1.2.2.1) -
        Weak.eref (QUP4.runPsi F par' γ pv L e n r x x (jOf F.par e)).Y.st (labL r.1.2.2.2) -
          QUPreAe.aOf r.1 d * x k) =
      ((Weak.eref (QUP4.runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.1) -
        Weak.eref (QUP4.runPsi F par' γ pv L e n r x y (jOf F.par e)).Y.st (labL r.1.2.2.2)) -
          (spinSign ((labL r.1.2.2.1 : Config L) d) - spinSign ((labL r.1.2.2.2 : Config L) d)) *
            (y k - x k)) -
      (Weak.eref (QUP4.runPsi F par' γ pv L e n r x x (jOf F.par e)).Y.st (labL r.1.2.2.1) -
        Weak.eref (QUP4.runPsi F par' γ pv L e n r x x (jOf F.par e)).Y.st (labL r.1.2.2.2)) := by
    simp only [QUPreAe.aOf]
    ring
  rw [e1]
  refine hR.trans ?_
  have : 2 * (βf / 2 * |y k - x k|) = βf * |y k - x k| := by ring
  rw [← this]
  exact mul_le_mul_of_nonneg_left hE' (by norm_num)

end Row

/-! ## 4b. The pass: bookkeeping from QUNv's moduli (a generic leaf) -/

/-- **LEAF (generic; Sonnet). The pass carries the budget given QUNv's moduli** (bookkeeping only): if the
shifts of QUNv's bounds are `c_j t Zop d` with `Σ c_j = 1`, the output atoms' bounds sum to `≤ AP |t|`, and the
output records' bounds are within `|t|` times the envelopes of the output's metadata, then the pass
correspondence `passIsoN` is within `ExcBud t d AP EoP EpP`. (`QUNv.pass_item`; `QULocNF.atomE` sends the
output atoms to `old ⊕ promoted`, the promoted atoms have shift `0`, so the shifts still sum to `t Zop d`.) -/
def ExcPassHyp : Prop :=
  ∀ {L : ℕ} {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st)
    (π' : I1WPass.Prim Y'.st) (B : Bds P Y) (t : ℝ) (d : Fin L) (AP : ℝ) (EoP EpP : Env L)
    (cc : Y.st.aIdx → ℝ),
    Hyp c π π' B → ∑ j, cc j = 1 → (∀ j, B.sa j = ((cc j * t : ℝ) : ℂ) • Zop d) →
    ∑ x, B.bA x ≤ AP * |t| →
    (∀ x : (PX.FC.cpassC P Y π (lF P Y)).st.ord.idx,
      B.bO (QULocNF.ordE P Y (lF P Y) π x) ≤
        |t| * EoP ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry x).weight
          ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry x).grade
          ((PX.FC.cpassC P Y π (lF P Y)).st.ord.entry x).anchor) →
    (∀ x : (PX.FC.cpassC P Y π (lF P Y)).st.pend.idx,
      B.bP (QULocNF.pendE P Y (lF P Y) π x) ≤
        |t| * EpP ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry x).weight
          ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry x).grade
          ((PX.FC.cpassC P Y π (lF P Y)).st.pend.entry x).anchor) →
    ExcBud t d AP EoP EpP (passIsoN c π π')

/-! ## 5. The target -/

/-- **P4, free rows, on the frame route (generic family).** From ring inertness at `y` (S5) for the aligned
provider, the generic step leaf and the row form of the two-sample budget. -/
theorem frozenFree_S4F {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {βf : ℝ}
    (hi : QUP4.RingInertEndStmt F par' γ (QUO2b.pvA F par' γ)) (hS : ExcStepLemma)
    (hx : ExcRowStmt F par' γ (QUO2b.pvA F par' γ) βf) :
    FrozenFreeStmt F par' γ (QUO2b.routeA F par' γ) βf :=
  QUP4.frozenFree_of_inert F par' γ _ hi
    (QUP4.allFrozen_of_refExcess F par' γ _ (refExcess_of_row F par' γ _ hS hx))

/-- **At `F3 P qStar`, rate `βP4 = 3/10`**: exactly the type of `QRRA.FrozenRouteAC.frozen_free` at `βf = βP4`. -/
theorem frozenFree_F3_S4F {P : DisorderLaw} {γ : ℝ}
    (hi : QUP4.RingInertEndStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.pvA (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ))
    (hS : ExcStepLemma)
    (hx : ExcRowStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.pvA (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ) QUP4.βP4) :
    FrozenFreeStmt (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeA (QXFinal3.F3 P QUConst.qStar) QUConst.qStar.par1 γ) QUP4.βP4 :=
  frozenFree_S4F hi hS hx

/-- **The generic sibling at `F3g Crec P qStar`** (the field of `QRRA.FrozenRouteACg`). -/
theorem frozenFree_F3g_S4F (Crec : QRPC.ConstRec) {P : DisorderLaw} {γ : ℝ}
    (hi : QUP4.RingInertEndStmt (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.pvA (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ))
    (hS : ExcStepLemma)
    (hx : ExcRowStmt (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.pvA (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) QUP4.βP4) :
    FrozenFreeStmt (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeA (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) QUP4.βP4 :=
  frozenFree_S4F hi hS hx

end QRS4F
