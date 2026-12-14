import imbrie.DisjointBoxes
import imbrie.UniformLaw
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Probability of a fixed two-coloured family of certificate events

Each event is a measurable test of all three channels on [left,left+span].
The indices are distinct event keys. Several leaves can charge the same key.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ImbrieModel.CertificateProbability

abbrev Block (span : ℕ) := Fin 3 × Fin (span + 1) → ℝ

def block (left : ℤ) (span : ℕ) (ω : Disorder) : Block span :=
  fun (c,j) => (![field ω, transverse ω, bond ω] c) (left + j.val)

private theorem measurable_block (l : ℤ) (n : ℕ) : Measurable (block l n) := by
  apply Measurable.of_eval
  rintro ⟨c,j⟩
  fin_cases c <;> simp [block, field, transverse, bond] <;> fun_prop

variable {ι : Type*} [DecidableEq ι]

/-- The full closed intervals of one colour are pairwise disjoint. -/
def Separated (s : Finset ι) (left : ι → ℤ) (span : ι → ℕ) : Prop :=
  (s : Set ι).Pairwise fun i j =>
    Disjoint (Finset.Icc (left i) (left i + span i)) (Finset.Icc (left j) (left j + span j))

private theorem colour_price (P : DisorderLaw) (s : Finset ι) (left : ι → ℤ) (span : ι → ℕ)
    (test : (i : ι) → Set (Block (span i))) (hm : ∀ i, MeasurableSet (test i))
    (sep : Separated s left span) :
    law P (⋂ i ∈ s, block (left i) (span i) ⁻¹' test i) =
      ∏ i ∈ s, law P (block (left i) (span i) ⁻¹' test i) := by
  classical
  let E i := block (left i) (span i) ⁻¹' test i
  have mE i : MeasurableSet (E i) := (hm i).preimage (measurable_block ..)
  let coord (i : s) (q : Fin 3 × Fin (span i + 1)) : Fin 3 × ℤ := (q.1, left i + q.2.val)
  have mem (i : s) (j : Fin (span i + 1)) :
      left i + j.val ∈ Finset.Icc (left i) (left i + span i) := by
    have := j.isLt
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have inj : Function.Injective (fun z : (i : s) × (Fin 3 × Fin (span i + 1)) => coord z.1 z.2) := by
    rintro ⟨i,c,j⟩ ⟨k,d,l⟩ eq
    have e : left i + j.val = left k + l.val := congrArg Prod.snd eq
    have ik : i = k := by
      by_contra ne
      exact Finset.disjoint_left.mp (sep i.property k.property (Subtype.val_injective.ne ne))
        (mem i j) (e ▸ mem k l)
    subst k
    have cd : c = d := congrArg Prod.fst eq
    have jl : j = l := Fin.ext (by omega)
    subst d
    subst l
    rfl
  let μ := Measure.infinitePi fun q : Fin 3 × ℤ => P.marginal (q.2,q.1)
  have flat : μ (⋂ i : s, unfoldChannels ⁻¹' E i) = ∏ i : s, μ (unfoldChannels ⁻¹' E i) := by
    apply (independent_chunks P (fun i : s => span i) coord inj).meas_iInter
    intro i
    refine ⟨test i, hm i, ?_⟩
    ext w
    have read : block (left i) (span i) (unfoldChannels w) = fun q => w (coord i q) := by
      funext ⟨c,j⟩
      fin_cases c <;> rfl
    exact congrArg (· ∈ test i) read.symm |> Iff.of_eq
  have pres := measurePreserving_unfoldChannels P
  change law P (⋂ i ∈ s, E i) = ∏ i ∈ s, law P (E i)
  rw [show (⋂ i ∈ s, E i) = ⋂ i : s, E i by ext; simp]
  rw [← pres.measure_preimage (MeasurableSet.iInter (fun i : s => mE i)).nullMeasurableSet]
  simp only [preimage_iInter]
  calc
    _ = ∏ i : s, μ (unfoldChannels ⁻¹' E i) := flat
    _ = ∏ i : s, law P (E i) :=
      Finset.prod_congr rfl fun i _ => pres.measure_preimage (mE i).nullMeasurableSet
    _ = _ := Finset.prod_coe_sort s (fun i => law P (E i))

private theorem indicator_cs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ (s ∩ t) ≤ μ s ^ (1/2 : ℝ) * μ t ^ (1/2 : ℝ) := by
  classical
  let I (u : Set Ω) := u.indicator (1 : Ω → ℝ≥0∞)
  have square (u : Set Ω) (x : Ω) : I u x ^ (2 : ℝ) = I u x := by
    by_cases h : x ∈ u <;> simp [I, h]
  have inter (x : Ω) : (I s * I t) x = I (s ∩ t) x := by
    by_cases h : x ∈ s <;> by_cases k : x ∈ t <;> simp [I, h, k]
  have conj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ conj
    ((measurable_one.indicator hs).aemeasurable (μ := μ) : AEMeasurable (I s) μ)
    ((measurable_one.indicator ht).aemeasurable (μ := μ) : AEMeasurable (I t) μ)
  simpa only [inter, square, I, lintegral_indicator_one hs, lintegral_indicator_one ht,
    lintegral_indicator_one (hs.inter ht)] using cs

theorem probability_le (P : DisorderLaw) (red blue : Finset ι)
    (left : ι → ℤ) (span : ι → ℕ) (test : (i : ι) → Set (Block (span i)))
    (hm : ∀ i, MeasurableSet (test i)) (partition : Disjoint red blue)
    (hr : Separated red left span) (hb : Separated blue left span) :
    law P (⋂ i ∈ red ∪ blue, block (left i) (span i) ⁻¹' test i) ≤
      ∏ i ∈ red ∪ blue, law P (block (left i) (span i) ⁻¹' test i) ^ (1/2 : ℝ) := by
  let E i := block (left i) (span i) ⁻¹' test i
  have meas (s : Finset ι) : MeasurableSet (⋂ i ∈ s, E i) :=
    s.measurableSet_biInter fun i _ => (hm i).preimage (measurable_block ..)
  have eq : (⋂ i ∈ red ∪ blue, E i) = (⋂ i ∈ red, E i) ∩ (⋂ i ∈ blue, E i) := by
    ext x
    simp only [mem_iInter, Finset.mem_union, mem_inter_iff]
    grind
  change law P (⋂ i ∈ red ∪ blue, E i) ≤ ∏ i ∈ red ∪ blue, law P (E i) ^ (1/2 : ℝ)
  rw [eq, Finset.prod_union partition]
  have cs := indicator_cs (law P) (meas red) (meas blue)
  simpa only [E, colour_price P red left span test hm hr, colour_price P blue left span test hm hb,
    ENNReal.prod_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] using cs

/-- Two events on [0,1] and [1,2] both use the field at 1. -/
theorem witness :
    let left (i : Bool) : ℤ := if i then 1 else 0
    let test := fun (_ : Bool) => {z : Block 1 | z (0,0) + z (0,1) ≤ 0}
    let E i := block (left i) 1 ⁻¹' test i
    law uniformLaw (E false ∩ E true) ≤
      law uniformLaw (E false) ^ (1/2 : ℝ) * law uniformLaw (E true) ^ (1/2 : ℝ) := by
  dsimp only
  have h := probability_le uniformLaw {false} {true} (fun i : Bool => if i then 1 else 0)
    (fun _ => 1) (fun _ => {z : Block 1 | z (0,0) + z (0,1) ≤ 0})
    (fun _ => measurableSet_le (by fun_prop) measurable_const)
    (by simp) (by simp [Separated]) (by simp [Separated])
  have both (A : Bool → Set Disorder) : (⋂ i, A i) = A false ∩ A true := by
    ext x
    simp [Bool.forall_bool]
  simpa [both, Set.inter_comm, mul_comm] using h

end ImbrieModel.CertificateProbability
