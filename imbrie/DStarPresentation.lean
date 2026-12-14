import imbrie.I1QRel
import imbrie.I1RLDefs
import imbrie.QCIso
import imbrie.QPMR2
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QUDomMeas
import imbrie.QUO2aRun

/-! Candidate on imbrie at bca3c185633f83d040ebf8753a50fa3fcc3b1e9b.
    Source: the Astra run's QLIOM handoff for Dan and Matt (2026-12-09), not Lean-verified there. Compiled
    strictly on 2026-12-08 PT with one change: `letI` became `let _` in `measurable_isoAt_pres` (style linter).
    Consumer: `QFTyITop` (`isoMeas` at `F3g`).
    The restriction to a fixed row leaves the decoded history and mask constant on its
    entire local sample space. MEASRUN presents its completed pass at each clock. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open ImbrieModel PX PX.PW QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUO2aRun QCIso I1QRel

namespace DStarPresentation

variable {L : ℕ}

/-- A roster renaming preserves the physical extent of a pending record. -/
theorem physBase_eq {Y Z : GState L} (σ : RIso Y Z) (q : Y.st.pend.idx) :
    Z.st.part.phys (Z.st.pend.entry (σ.ep q)).base =
      Y.st.part.phys (Y.st.pend.entry q).base :=
  (I1RLDefs.rPendBook σ q).2

/-- The obstruction's metadata transport across a presentation. -/
theorem badAt_iff {Y Z : GState L} (σ : RIso Y Z) (b0 : ℕ → ℕ)
    (b : Trip) (q : Y.st.pend.idx) :
    QUDom.BadAt Z b0 b (σ.ep q) ↔ QUDom.BadAt Y b0 b q := by
  simp only [QUDom.BadAt, (σ.pend_meta q).1, σ.k_eq, physBase_eq σ q,
    (σ.orig_meta q).2.2.2, (σ.orig_meta q).2.1]

theorem isoAt_iff_zero (P : PX.Params) (Z : GState L) (bs : List Trip) :
    IsoAt P Z bs ↔ ∀ b ∈ bs, ∀ q : Z.st.pend.idx,
      QUDom.BadAt Z P.b b q → (Z.st.pend.entry q).op = 0 := by
  constructor
  · intro hi b hb q hbad
    by_contra hn
    exact hbad.2.2 (hi b hb q hbad.1 hn hbad.2.1)
  · intro h b hb q hgr hn hext
    by_contra hfail
    exact hn (h b hb q ⟨hgr, hext, hfail⟩)

/-- On each piece, the only sample-dependent test left for a bad index is whether its
    entrywise measurable operator vanishes. -/
theorem measurable_isoAt_pres {Ω : Type} [MeasurableSpace Ω]
    (T : Set Ω) (Z : Ω → GState L) (p : QPMR.Pres T Z)
    (P : Ω → PX.Params) (b0 : ℕ → ℕ) (hb0 : ∀ x, (P x).b = b0) (bs : List Trip) :
    MeasurableSet {x : T | IsoAt (P x.1) (Z x.1) bs} := by
  let _ : Countable p.Y₀.st.pend.idx := p.cP
  have hset : {x : T | IsoAt (P x.1) (Z x.1) bs} =
      ⋂ b ∈ {b | b ∈ bs}, ⋂ q : p.Y₀.st.pend.idx,
        {x : T | QUDom.BadAt p.Y₀ b0 b q →
          ((Z x.1).st.pend.entry ((p.e x).ep q)).op = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [isoAt_iff_zero]
    constructor
    · intro hi b hb q hbad
      apply hi b hb ((p.e x).ep q)
      rw [hb0 x.1]
      exact (badAt_iff (p.e x) b0 b q).2 hbad
    · intro hi b hb q' hbad
      obtain ⟨q, rfl⟩ := (p.e x).ep.surjective q'
      rw [hb0 x.1] at hbad
      exact hi b hb q ((badAt_iff (p.e x) b0 b q).1 hbad)
  rw [hset]
  refine MeasurableSet.biInter (List.finite_toSet bs).countable fun b _ =>
    MeasurableSet.iInter fun q => ?_
  by_cases hbad : QUDom.BadAt p.Y₀ b0 b q
  · simpa only [hbad, true_imp_iff] using QUDom.measurableSet_eq_zero (p.pend q)
  · have he : {x : T | QUDom.BadAt p.Y₀ b0 b q →
          ((Z x.1).st.pend.entry ((p.e x).ep q)).op = 0} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, hbad, false_imp_iff, Set.mem_univ]
    rw [he]
    exact MeasurableSet.univ

/-- Isolation for the fixed local row is Borel for any Borel rule and parameters. -/
theorem isoMeas (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ)
    (e : CD.Key) (r : RowKey'') (hPar : QPMR.ParBorel par')
    (hDB : QPMR.DBorel (F.D L)) : QUDom.IsoMeas F par' γ L e r := by
  let h := QPMRFinal.pieces F par' γ
  have hset : QUDom.isoSet F par' γ L e r = ⋂ k : ℕ, ⋂ _ : k < jOf F.par e,
      {x | IsoAt (F.Pr γ (ofBox e x))
        (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r.1 x k))
        (QCDom.testedAt F γ L e r k)} := by
    ext x
    simp only [QUDom.isoSet, Set.mem_ofPred_eq, Set.mem_iInter]
    refine forall_congr' fun k => forall_congr' fun _ => ?_
    rw [QUDom.zOwn_eq]
    rfl
  unfold QUDom.IsoMeas
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  have hp := QPMR.passL_pm F par' γ e r.1 h.tsum h.pv hPar hDB (h.birthOp L)
    (h.step L) (h.cpass L) (h.primD L e) (h.primA L e) (h.gate L e) (h.start L e r.1) k
  refine QPMR2.measurableSet_of_piecewise hp fun T _ ⟨p⟩ => ?_
  exact measurable_isoAt_pres T _ p (fun x => F.Pr γ (ofBox e x)) (F.P γ).b
    (fun _ => rfl) (QCDom.testedAt F γ L e r k)

end DStarPresentation
