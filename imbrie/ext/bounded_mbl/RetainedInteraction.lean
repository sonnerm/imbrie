import imbrie.ext.bounded_mbl.NonresonantStep

/-! # Transport of the interactions retained at a failed test -/

open MBL Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL.Interaction

universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

theorem bounded_select {V : Interaction L ι} (p : ι → Prop) [DecidablePred p] {μ b : ℝ}
    (hV : V.Bounded μ b) : (V.select p).Bounded μ b := by
  intro i
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (hV i)
  by_cases on : p x <;> by_cases hi : i ∈ V.region x <;> simp [select,weight,on,hi]
  positivity

theorem select_complement (V : Interaction L ι) (p : ι → Prop) [DecidablePred p] :
    V.total = (V.select p).total+(V.select fun x => ¬ p x).total := by
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases on : p x <;> simp [select,on]

/-- Rotating the retained perturbation changes it by order `q*b`. The
correction includes all commutators with the selected generator. -/
theorem retained_correction_of_nonempty (A : Interaction L ι) (K : Interaction L κ)
    (ia : A.Intervals) (ik : K.Intervals) (ne : (∀ x, (A.region x).Nonempty) ∨ (∀ x, (K.region x).Nonempty))
    {μ ν a b : ℝ} (hν : 0 ≤ ν) (h : ν < μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A.Bounded μ a) (hK : K.Bounded μ b) (small : 4*Real.exp 1*a/(μ-ν) < 1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    ∃ T : Interaction L (Finset (Fin L)), exp A.total*K.total*exp (-A.total) = K.total+T.total ∧
      T.Intervals ∧ T.Bounded ν (b*q/(1-q)) := by
  let P (n : ℕ) := scaled ((n+1).factorial : ℝ)⁻¹ (nested A K (n+1))
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_conjugation A K)
  have base : (nested A K 0).total = K.total := by simpa using (ad_pow_total A K 0).symm
  simp only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,base] at hs
  have ser : HasSum (fun n => (P n).total) (exp A.total*K.total*exp (-A.total)-K.total) :=
    hs.congr_fun fun n => by simp [P,scaled_total]
  have mass (i : Fin L) (n : ℕ) : siteMass (P n) ν i = siteMass (nested A K (1+n)) ν i/(1+n).factorial := by
    calc
      _ = siteMass (nested A K (n+1)) ν i/(n+1).factorial := by
        rw [div_eq_inv_mul]; exact scaled_mass (by positivity) _ _ _
      _ = _ := congrArg (fun t => siteMass (nested A K t) ν i/t.factorial) (Nat.add_comm n 1)
  have nempty (n : ℕ) : ∀ x, ((nested A K (n+1)).region x).Nonempty := by
    rcases ne with gen | kept
    · exact fun x => (gen x.1).mono Finset.subset_union_left
    · have aux (m : ℕ) : ∀ x, ((nested A K m).region x).Nonempty := by
        induction m with
        | zero => exact kept
        | succ m ih => exact fun x => (ih x.2).mono Finset.subset_union_right
      exact aux _
  obtain ⟨T,eq,hT,reg,terms⟩ := resum (b := b*(4*Real.exp 1*a/(μ-ν))/(1-4*Real.exp 1*a/(μ-ν))) P hν ser
    (fun n x he => ((nempty n x).ne_empty he).elim)
    (fun i => by simp_rw [mass]; simpa only [siteMass,pow_one] using conjugation_tail_le A K hν h ha hb hA hK small 1 i)
  exact ⟨T,by rw [eq]; abel,resum_intervals P (fun n => intervals_scaled (nested_intervals ia ik (n+1)) _) T reg terms,hT⟩

theorem retained_correction (A : Interaction L ι) (K : Interaction L κ)
    (ia : A.Intervals) (ik : K.Intervals) (ne : ∀ x, (K.region x).Nonempty)
    {μ ν a b : ℝ} (hν : 0 ≤ ν) (h : ν < μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : A.Bounded μ a) (hK : K.Bounded μ b) (small : 4*Real.exp 1*a/(μ-ν) < 1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    ∃ T : Interaction L (Finset (Fin L)), exp A.total*K.total*exp (-A.total) = K.total+T.total ∧
      T.Intervals ∧ T.Bounded ν (b*q/(1-q)) :=
  retained_correction_of_nonempty A K ia ik (Or.inr ne) hν h ha hb hA hK small

/-- Assemble two independently obtained error decompositions without changing
their support labels. -/
theorem bounded_append {V : Interaction L ι} {E : Interaction L κ} {μ b c : ℝ}
    (hv : V.Bounded μ b) (he : E.Bounded μ c) : (V.append E).Bounded μ (b+c) := by
  intro i
  exact (append_mass V E μ i).le.trans (add_le_add (hv i) (he i))

omit [Fintype ι] [Fintype κ] in
theorem intervals_append {V : Interaction L ι} {E : Interaction L κ}
    (hv : V.Intervals) (he : E.Intervals) : (V.append E).Intervals := by
  rintro (x|x)
  · exact hv x
  · exact he x

end BoundedMBL.Interaction
