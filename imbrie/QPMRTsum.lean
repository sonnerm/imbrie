import imbrie.QPMR

set_option autoImplicit false

namespace QPMRTsum

open scoped ENNReal

section gen

variable {Ω : Type} [MeasurableSpace Ω] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem summSet {ι : Type} [Countable ι] (g : ι → Ω → E) (hg : ∀ i, Measurable (g i)) :
    MeasurableSet {ω | Summable fun i => g i ω} := by
  have h : {ω | Summable fun i => g i ω} = {ω | ∑' i, (‖g i ω‖₊ : ℝ≥0∞) ≠ ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    simp only [coe_nnnorm]
    exact (summable_norm_iff).symm
  rw [h]
  have hm : Measurable fun ω => ∑' i, (‖g i ω‖₊ : ℝ≥0∞) :=
    Measurable.tsum fun i => (hg i).nnnorm.coe_nnreal_ennreal
  exact (hm (measurableSet_singleton ⊤)).compl

theorem tsumNat (g : ℕ → Ω → E) (hg : ∀ i, Measurable (g i)) :
    Measurable fun ω => ∑' i, g i ω := by
  have hS := summSet g hg
  refine measurable_of_tendsto_metrizable
    (f := fun N : ℕ => Set.indicator {ω | Summable fun i => g i ω}
      fun ω => ∑ n ∈ Finset.range N, g n ω) (fun N => ?_) ?_
  · exact (Finset.measurable_sum _ fun n _ => hg n).indicator hS
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases h : Summable fun i => g i ω
    · have : ω ∈ {ω | Summable fun i => g i ω} := h
      simp only [Set.indicator_of_mem this]
      exact h.hasSum.tendsto_sum_nat
    · have : ω ∉ {ω | Summable fun i => g i ω} := h
      simp only [Set.indicator_of_notMem this, tsum_eq_zero_of_not_summable h]
      exact tendsto_const_nhds

theorem tsumGen {ι : Type} [Countable ι] (g : ι → Ω → E) (hg : ∀ i, Measurable (g i)) :
    Measurable fun ω => ∑' i, g i ω := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  classical
  have h1 : (fun ω => ∑' i, g i ω) =
      fun ω => ∑' n : ℕ, Function.extend e (fun i => g i ω) (fun _ => (0 : E)) n := by
    funext ω
    exact (tsum_extend_zero he (fun i => g i ω)).symm
  rw [h1]
  refine tsumNat _ fun n => ?_
  by_cases hn : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := hn
    have : (fun ω => Function.extend e (fun i => g i ω) (fun _ => (0 : E)) (e i)) = g i := by
      funext ω; exact he.extend_apply _ _ _
    simp only [this]
    exact hg i
  · have : (fun ω => Function.extend e (fun i => g i ω) (fun _ => (0 : E)) n) = fun _ => 0 := by
      funext ω; exact Function.extend_apply' _ _ _ hn
    simp only [this]
    exact measurable_const

end gen

theorem matSumm {ι n m : Type} (g : ι → Matrix n m ℂ) :
    Summable g ↔ ∀ a b, Summable fun i => g i a b :=
  show Summable (fun i => (g i : n → m → ℂ)) ↔ _ from
    Pi.summable.trans (forall_congr' fun _ => Pi.summable)

theorem matTsum {ι n m : Type} (g : ι → Matrix n m ℂ) (h : Summable g) (a : n) (b : m) :
    (∑' i, g i) a b = ∑' i, g i a b :=
  by
  have h1 : Summable (fun i => (g i : n → m → ℂ)) := h
  have h2 : (∑' i, (g i : n → m → ℂ)) a = ∑' i, (g i a : m → ℂ) := Pi.tsum_apply h1
  have h3 : (∑' i, (g i a : m → ℂ)) b = ∑' i, g i a b := Pi.tsum_apply (Pi.summable.1 h1 a)
  exact (congrFun h2 b).trans h3

theorem tsum : QPMR.TsumStmt := by
  classical
  refine ⟨?_, ?_⟩
  · intro Ω _ ι _ n m _ _ f hf a b
    have hS : MeasurableSet {ω | Summable fun i => f i ω} := by
      have : {ω | Summable fun i => f i ω} =
          ⋂ (a : n) (b : m), {ω | Summable fun i => f i ω a b} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact matSumm _
      rw [this]
      exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
        summSet (fun i ω => f i ω a b) fun i => hf i a b
    have key : (fun ω => (∑' i, f i ω) a b) =
        Set.indicator {ω | Summable fun i => f i ω} fun ω => ∑' i, f i ω a b := by
      funext ω
      by_cases h : Summable fun i => f i ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | Summable fun i => f i ω} from h)]
        exact matTsum _ h a b
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | Summable fun i => f i ω} from h)]
        rw [tsum_eq_zero_of_not_summable h]
        rfl
    show Measurable fun ω => (∑' i, f i ω) a b
    rw [key]
    exact (tsumGen (fun i ω => f i ω a b) fun i => hf i a b).indicator hS
  · intro Ω _ ι _ f hf
    exact tsumGen f hf

end QPMRTsum
