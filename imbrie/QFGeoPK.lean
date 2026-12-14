import imbrie.I1OpStep
import imbrie.QFGeoS2TDef
import imbrie.QPS2Inv
import imbrie.QPS2JSector

/-! # QFGeoPK · S2 port, scalar layer (series form)

QA workflow, geo, round 2, worker `geo-r2-pk`. Log: `imbrie/QF_GEO_PK_log.md`. New file; no existing file edited.

Proved here (rule (T) of `QFGeoS2TDef`):
* `asg_series_le`: the series of the assigned pending coefficients, bounded through `TransferT`
  (`QPS2K.step_bounds` at the series coefficient `stAT` is in `QFGeoPKStep`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QFGeoPK

open MBL Matrix PX PX.PW I1OpStep QPS2

variable {L : ℕ}

/-! ## 3. Series coefficients: the assigned pending series, bounded through `TransferT` -/

section Series
variable {Z : GState L} {P : Params} {bs : List QUO2aRun.Trip} (R' : PP.Reg)
  (t : Fin bs.length → unitaryGroup (Config L) ℂ)

/-- The series of the assigned pending coefficients is summable at every table and the sum over the tables
is at most `θA * (V * ε ^ (u * Pf b))`. -/
theorem asg_series_le {V ε u θA θO : ℝ} {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ}
    {b : QUO2aRun.Bix} (hV : 0 ≤ V) (up : Z.st.pend.idx → ℝ) (hpn : ∀ q, 0 ≤ up q)
    (hpe : ∀ q, up q ≤ env V ε u (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade (Pf b)
      (φ b (Z.st.pend.entry q).anchor))
    (hT : V = 0 ∨ QFGeoS2TDef.TransferT (Z := Z) (P := P) (bs := bs) R' t ε u Pf φ b θA θO) :
    (∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then up q else 0) ∧
    ∑ τ : TIx L bs, ∑' q,
      (if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then up q else 0) ≤
        θA * (V * ε ^ (u * (Pf b : ℝ))) := by
  let G : Z.st.pend.idx → ℝ := fun q => ∑ τ : TIx L bs,
    if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then up q else 0
  have hfn : ∀ τ : TIx L bs, ∀ q,
      0 ≤ (if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then up q else 0) := by
    intro τ q
    split_ifs
    · exact hpn q
    · exact le_rfl
  have hGnn : ∀ q, 0 ≤ G q := fun q => Finset.sum_nonneg fun τ _ => hfn τ q
  let p : Z.st.pend.idx → Prop := fun q => (QUO2aRun.stepDataT P Z R' bs t).asgQ q ≠ none
  let _inst : DecidablePred p := Classical.decPred p
  have hGq : ∀ q, G q = if p q then up q else 0 := by
    intro q
    by_cases h : (QUO2aRun.stepDataT P Z R' bs t).asgQ q = none
    · refine (Finset.sum_eq_zero fun τ _ => QUNear.ite_neg' ?_).trans (QUNear.ite_neg' (not_not.mpr h)).symm
      intro hτ
      simp [h] at hτ
    · obtain ⟨τ0, hτ0⟩ := Option.ne_none_iff_exists'.mp h
      refine (Finset.sum_eq_single τ0 ?_ ?_).trans ?_
      · intro τ _ hne
        refine QUNear.ite_neg' ?_
        intro hτ
        exact hne (Option.some.inj (hτ0.symm.trans hτ)).symm
      · intro hn; exact absurd (Finset.mem_univ _) hn
      · exact (QUNear.ite_pos' hτ0).trans (QUNear.ite_pos' h).symm
  have hGs : ∀ s : Finset Z.st.pend.idx, ∑ q ∈ s, G q = ∑ q ∈ s.filter p, up q := by
    intro s
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ => hGq q
  have hbound : ∀ s : Finset Z.st.pend.idx, ∑ q ∈ s, G q ≤ θA * (V * ε ^ (u * (Pf b : ℝ))) := by
    intro s
    rw [hGs s]
    rcases hT with hz | hT
    · subst hz
      simp only [zero_mul, mul_zero]
      apply Finset.sum_nonpos
      intro q _
      simpa [env] using hpe q
    · exact transfer_of_env (s.filter p) up (fun q => (Z.st.pend.entry q).weight)
        (fun q => (Z.st.pend.entry q).grade) (fun q => φ b (Z.st.pend.entry q).anchor)
        hV (fun q _ => hpe q) (hT.assigned (s.filter p) fun q hq => (Finset.mem_filter.mp hq).2)
  have hsumG : Summable G := summable_of_sum_le (fun q => hGnn q) hbound
  have hsumτ : ∀ τ : TIx L bs, Summable fun q =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then up q else 0 := by
    intro τ
    refine Summable.of_nonneg_of_le (fun q => hfn τ q) (fun q => ?_) hsumG
    exact Finset.single_le_sum (f := fun τ : TIx L bs =>
      if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then up q else 0)
      (fun τ _ => hfn τ q) (Finset.mem_univ τ)
  refine ⟨hsumτ, ?_⟩
  have := (Summable.tsum_finsetSum (s := (Finset.univ : Finset (TIx L bs))) (fun τ _ => hsumτ τ))
  rw [← this]
  exact Real.tsum_le_of_sum_le (fun q => hGnn q) hbound

end Series

end QFGeoPK
