import imbrie.ext.bounded_rg.WitnessLaw
import imbrie.ext.bounded_rg.WitnessPacking

/-! Simultaneous local marks from a finite menu of witness radii. -/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedRG.HullMoment

/-- A marked site may choose its witness from the sample. Only deterministic
selections on disjoint intervals require a joint probability estimate. -/
theorem local_witness_law {Ω ρ : Type*} [MeasurableSpace Ω] [Fintype ρ] [Nonempty ρ]
    (μ : Measure Ω) (S : Finset ℕ) (A : Set Ω) (events : ℕ → ρ → Set Ω)
    (radius : ρ → ℕ) (p : ρ → ℝ≥0∞) (θ : ℝ≥0∞) (hθ0 : θ≠0) (hθ1 : θ≤1)
    (marked : ∀ ω∈A, ∀ i∈S, ∃ r, ω∈events i r)
    (price : ∀ (T : Finset ℕ), T⊆S → ∀ r : ℕ → ρ,
      separatedWitnesses T (fun i => radius (r i)) →
      μ {ω | ∀ i∈T, ω∈events i (r i)} ≤ ∏ i∈T,p (r i)) :
    μ A ≤ (θ*(1+∑ r, p r/θ^(4*radius r+1)))^S.card := by
  classical
  let len (a : ρ) := 4*radius a+1
  let code (T : Finset ℕ) (r : ℕ → ρ) (i : S) := if i.val∈T then some (r i.val) else none
  let E (f : S → Option ρ) := {ω | ∀ i a, f i=some a → ω∈events i.val a}
  let ok (f : S → Option ρ) := ∃ (T : Finset ℕ) (r : ℕ → ρ), T⊆S ∧
    separatedWitnesses T (fun i => radius (r i)) ∧ S.card≤∑ i∈T,len (r i) ∧ f=code T r
  have val {α : Type} (a : α) (w : ρ → α) (T : Finset ℕ) (r : ℕ → ρ) (i : S) :
      (code T r i).elim a w = if i.val∈T then w (r i.val) else a := by
    by_cases hi : i.val∈T <;> simp [code,hi]
  have cover (ω : Ω) (hω : ω∈A) : ∃ f, ok f ∧ ω∈E f := by
    let r (i : ℕ) := if h : i∈S then Classical.choose (marked ω hω i h) else Classical.ofNonempty
    obtain ⟨T,sub,dis,paid⟩ := pack_witnesses S (fun i => radius (r i))
    refine ⟨code T r,⟨T,r,sub,dis,paid,rfl⟩,?_⟩
    intro i a eq
    by_cases hi : i.val∈T
    · have e : r i.val=a := by simpa [code,hi] using eq
      rw [←e]
      simpa [r,i.property] using Classical.choose_spec (marked ω hω i.val i.property)
    · simp [code,hi] at eq
  have size (f : S → Option ρ) (hf : ok f) : Fintype.card S ≤ ∑ i,(f i).elim 0 len := by
    obtain ⟨T,r,sub,_,paid,rfl⟩ := hf
    simp_rw [val 0 len T r]
    rw [Fintype.card_coe,Finset.sum_coe_sort (f:=fun i => if i∈T then len (r i) else 0),
      Finset.sum_ite_mem,Finset.inter_eq_right.mpr sub]
    exact paid
  have prob (f : S → Option ρ) (hf : ok f) : μ (E f) ≤ ∏ i,(f i).elim 1 p := by
    obtain ⟨T,r,sub,dis,_,rfl⟩ := hf
    simp_rw [val 1 p T r]
    rw [Finset.prod_coe_sort (f:=fun i => if i∈T then p (r i) else 1),
      Finset.prod_ite_mem,Finset.inter_eq_right.mpr sub]
    apply (measure_mono ?_).trans (price T sub r dis)
    intro ω hω i hi
    exact hω ⟨i,sub hi⟩ (r i) (by simp [code,hi])
  simpa [len] using WitnessLaw.packing_bound μ A E ok len p θ hθ0 hθ1 cover size prob

end BoundedRG.HullMoment
