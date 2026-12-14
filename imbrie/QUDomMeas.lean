import imbrie.QUDom
import imbrie.QUMRunChart
import imbrie.QCIsoSk
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.QCIso
import imbrie.QUGaugeBorel

/-! # QUDomMeas · the isolation set is Borel on a chart; `IsoMeas` from the chart hypotheses (block D3)

Round of 2026-12-08, worker `QUCore`, block D3 (`UP_BRIEF2.md`). Log: `QU_FINQ_log.md` §7.

`QCDom`'s hypothesis `meas` (the window over `D*` is measurable) was reduced in `QUDom.meas_window_dStar` to
`QUDom.IsoMeas` (the isolation set is measurable), the window over `Dr''` being measurable at `qStar`
(`QPMRStar.meas_qStar`). Here `IsoMeas` is proved from the chart statements of `QUMRun`:

* `measurableSet_eq_zero`: for an entrywise measurable family of operators, `{x | K x = 0}` is measurable.
* `isoAt_iff_chart`: on a chart (`QUMRun.GChart`: one reference state, skeleton isomorphisms `iso x`), the
  isolation `QCIso.IsoAt` at `x` says: for every birth `b` of the list and every REFERENCE pending index
  `q₀` that is bad for `b` (grade `< b_K`, extent meeting `clip L S`, and NOT (live origin with
  `I_o ⊆ clip L C`); all read on the reference by `GIso.pgrade`, `hk`, `QCIsoSk.extent_iso`, `plive`, `pI`),
  the operator `op_{iso x q₀}(x)` vanishes.
* **`measurableSet_isoAt`**: on a chart, `{x | IsoAt (P x) (Z x) bs}` is measurable (countably many
  equations `op = 0`; `P x` may depend on `x` as long as its schedule `b` does not).
* **`isoMeas_of_chartHyp`**: `QUDom.IsoMeas F par' γ L e r` from `QUMRun.StartHyp F γ L` and
  `QUMRun.ClockHyp F par' γ L` (through `QUMRun.pw_run` at the local sample `ofBox e`, the mask `maskL` and
  the history `decH`, and `Pw.measurableSet`). `QUMRun.clockHyp_of` gives `ClockHyp` from `PrimHyp`, the rule
  `D_full` and a Borel gate function; `StartHyp` and `PrimHyp` are the chart statements that remain.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QUDom
open QPT1Price QPRLT1 QPRLK QUO2aRun QCIso QUGaugeBorel

variable {L : ℕ}

section Chart
variable {Ω : Type} [MeasurableSpace Ω]

/-- For an entrywise measurable family of operators, the zero set is measurable. -/
theorem measurableSet_eq_zero {K : Ω → Op L} (h : EMeas K) : MeasurableSet {x | K x = 0} := by
  have e : {x | K x = 0} = ⋂ u : Config L, ⋂ v : Config L, {x | K x u v = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hx u v
      rw [hx]
      rfl
    · intro hx
      ext u v
      exact hx u v
  rw [e]
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
    (h u v) (measurableSet_singleton 0)

/-- **A reference pending index that is bad for the birth `b`**: grade below the floor, extent meeting
the guard, and not (live origin with `I_o ⊆ clip L C`). Skeleton data of the reference state. -/
def BadAt (ref : GState L) (b0 : ℕ → ℕ) (b : Trip) (q : ref.st.pend.idx) : Prop :=
  (ref.st.pend.entry q).grade < b0 ref.st.k ∧
    (ref.st.part.phys (ref.st.pend.entry q).base ∩ clip L b.2.2).Nonempty ∧
    ¬ (ref.geo.live (ref.orig q) = true ∧ (ref.geo.origin (ref.orig q)).I ⊆ clip L b.1)

/-- **Isolation on a chart**: `IsoAt` at `x` iff the operator of every bad reference index vanishes at
`x`. -/
theorem isoAt_iff_chart {Z : Ω → GState L} (ch : QUMRun.GChart Z) (Px : Ω → PX.Params)
    (b0 : ℕ → ℕ) (hb : ∀ x k, (Px x).b k = b0 k) (bs : List Trip) (x : Ω) :
    IsoAt (Px x) (Z x) bs ↔
      ∀ b ∈ bs, ∀ q₀ : ch.ref.st.pend.idx, BadAt ch.ref b0 b q₀ →
        ((Z x).st.pend.entry ((ch.iso x).ep q₀)).op = 0 := by
  have hg := fun q₀ => (ch.iso x).pgrade q₀
  have hk : (Z x).st.k = ch.ref.st.k := (ch.iso x).hk
  have hext := fun q₀ => QCIsoSk.extent_iso (ch.iso x) q₀
  have hl := fun q₀ => (ch.iso x).plive q₀
  have hI := fun q₀ => (ch.iso x).pI q₀
  constructor
  · intro h b hbm q₀ ⟨h1, h2, h3⟩
    by_contra h0
    have hgr : ((Z x).st.pend.entry ((ch.iso x).ep q₀)).grade < (Px x).b (Z x).st.k := by
      rw [hg q₀, hb, hk]
      exact h1
    have hm : ((Z x).st.part.phys ((Z x).st.pend.entry ((ch.iso x).ep q₀)).base ∩
        clip L b.2.2).Nonempty := by
      rw [hext q₀]
      exact h2
    obtain ⟨hlv, hsub⟩ := h b hbm ((ch.iso x).ep q₀) hgr h0 hm
    refine h3 ⟨?_, ?_⟩
    · rw [← hl q₀]
      exact hlv
    · rw [← hI q₀]
      exact hsub
  · intro h b hbm q hgr h0 hm
    obtain ⟨q₀, rfl⟩ := (ch.iso x).ep.surjective q
    have h1 : (ch.ref.st.pend.entry q₀).grade < b0 ch.ref.st.k := by
      rw [← hg q₀, ← hk, ← hb x]
      exact hgr
    have h2 : (ch.ref.st.part.phys (ch.ref.st.pend.entry q₀).base ∩ clip L b.2.2).Nonempty := by
      rw [← hext q₀]
      exact hm
    by_contra hcon
    have h3 : ¬ (ch.ref.geo.live (ch.ref.orig q₀) = true ∧
        (ch.ref.geo.origin (ch.ref.orig q₀)).I ⊆ clip L b.1) := by
      rintro ⟨hlv, hsub⟩
      refine hcon ⟨?_, ?_⟩
      · rw [hl q₀]
        exact hlv
      · show ((Z x).geo.origin ((Z x).orig ((ch.iso x).ep q₀))).I ⊆ clip L b.1
        rw [hI q₀]
        exact hsub
    exact h0 (h b hbm q₀ ⟨h1, h2, h3⟩)

/-- **On a chart the isolation set is measurable.** -/
theorem measurableSet_isoAt {Z : Ω → GState L} (ch : QUMRun.GChart Z) (Px : Ω → PX.Params)
    (b0 : ℕ → ℕ) (hb : ∀ x k, (Px x).b k = b0 k) (bs : List Trip) :
    MeasurableSet {x | IsoAt (Px x) (Z x) bs} := by
  have := ch.cP
  have e : {x | IsoAt (Px x) (Z x) bs} =
      ⋂ b ∈ {b | b ∈ bs}, ⋂ q₀ : ch.ref.st.pend.idx,
        {x | BadAt ch.ref b0 b q₀ → ((Z x).st.pend.entry ((ch.iso x).ep q₀)).op = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact isoAt_iff_chart ch Px b0 hb bs x
  rw [e]
  refine MeasurableSet.biInter (List.finite_toSet bs).countable fun b _ =>
    MeasurableSet.iInter fun q₀ => ?_
  by_cases hbad : BadAt ch.ref b0 b q₀
  · have e2 : {x | BadAt ch.ref b0 b q₀ → ((Z x).st.pend.entry ((ch.iso x).ep q₀)).op = 0} =
        {x | ((Z x).st.pend.entry ((ch.iso x).ep q₀)).op = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, hbad, true_imp_iff]
    rw [e2]
    exact measurableSet_eq_zero (ch.pend q₀)
  · have e2 : {x | BadAt ch.ref b0 b q₀ → ((Z x).st.pend.entry ((ch.iso x).ep q₀)).op = 0} =
        Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, hbad, false_imp_iff, Set.mem_univ]
    rw [e2]
    exact MeasurableSet.univ

end Chart

/-! ## `IsoMeas` from the chart hypotheses of the run -/

section Row
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey''}

/-- **`QUDom.IsoMeas` from `QUMRun.StartHyp` and `QUMRun.ClockHyp`.** -/
theorem isoMeas_of_chartHyp (hS : QUMRun.StartHyp F γ L) (hC : QUMRun.ClockHyp F par' γ L) :
    IsoMeas F par' γ L e r := by
  have hset : isoSet F par' γ L e r = ⋂ k : ℕ, ⋂ _ : k < jOf F.par e,
      {x | IsoAt (F.Pr γ (ofBox e x))
        (FC.wPassC par' (WT F par' γ (ofBox e x))
          (runT F par' γ L (ofBox e x) (maskL e r.1) (decH r.1.1) k))
        (QCDom.testedAt F γ L e r k)} := by
    ext x
    simp only [isoSet, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun k => forall_congr' fun _ => ?_
    rw [zOwn_eq]
    rfl
  unfold IsoMeas
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  have hpw := (QUMRun.pw_run hS hC (QUMRun.dmeas_ofBox e) (maskL e r.1) (decH r.1.1) k).2
  refine hpw.measurableSet fun s _ hc => ?_
  obtain ⟨ch⟩ := hc
  exact measurableSet_isoAt ch (fun x : s => F.Pr γ (ofBox e x.1)) (F.P γ).b (fun _ _ => rfl)
    (QCDom.testedAt F γ L e r k)

end Row

end QUDom
