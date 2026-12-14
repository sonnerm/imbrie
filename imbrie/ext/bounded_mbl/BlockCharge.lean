import imbrie.ext.bounded_mbl.FreshHopSweep
import imbrie.ext.bounded_mbl.FieldTranslation

/-! # Field resampling by conserved magnetization inside a region -/

open MBL Matrix MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Field coordinates of a region in the physical box starting at o. -/
def regionFields (o : ℕ) (S : Finset (Fin L)) : Finset ℕ :=
  S.map ⟨fun i => o+i.val,fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩

theorem mem_regionFields (o : ℕ) (S : Finset (Fin L)) (i : Fin L) :
    o+i.val ∈ regionFields o S ↔ i ∈ S := by
  change _ ∈ S.map _ ↔ _
  exact Finset.mem_map' _

/-- Eigenvalue of the sum of the on-site Z operators in S on a configuration. -/
def blockCharge (S : Finset (Fin L)) (s : Config L) : ℝ :=
  ∑ i ∈ S,(Anderson.zsign (s i)).re

theorem boxHam_shiftFields (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (h : ℝ) (ω : Disorder) :
    boxHam J Δ (shiftFields (regionFields o S) h ω) o L =
      boxHam J Δ ω o L+diagonal (fun s => ((h*blockCharge S s:ℝ):ℂ)) := by
  rw [add_comm,← sub_eq_iff_eq_add]
  unfold boxHam chainHam
  rw [← Finset.sum_sub_distrib]
  have term (i : Fin L) :
      ((shiftFields (regionFields o S) h ω (o+i.val) : ℂ) • siteOp i (pauli 2) -
        (ω (o+i.val):ℂ) • siteOp i (pauli 2)) =
      if i ∈ S then (h:ℂ) • siteOp i (pauli 2) else 0 := by
    by_cases hi : i ∈ S <;> simp [shiftFields,mem_regionFields,hi,add_smul]
  simp only [add_sub_add_right_eq_sub,term,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  ext s t
  by_cases eq : s=t
  · subst t
    have sign (a : Fin 2) : ((Anderson.zsign a).re:ℂ)=Anderson.zsign a := by fin_cases a <;> simp [Anderson.zsign]
    simp [Matrix.sum_apply,Anderson.siteOp_pauli_two,blockCharge,Finset.mul_sum,sign]
  · simp [Matrix.sum_apply,Anderson.siteOp_pauli_two,diagonal_apply_ne _ eq]

theorem sweepGap_block_shift (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ)
    (o n : ℕ) (S : Finset (Fin L)) (inv : ∀ j < n,Function.Involutive (p j))
    (preserved : ∀ j < n,∀ s,blockCharge S (p j s)=blockCharge S s)
    (s t : Config L) (ω : Disorder) (h : ℝ) :
    sweepGap p g J Δ o n s t (shiftFields (regionFields o S) h ω)=
      sweepGap p g J Δ o n s t ω+(blockCharge S s-blockCharge S t)*h := by
  unfold sweepGap
  rw [boxHam_shiftFields,hopSweep_diagonal_add p g _ (boxHam_isHermitian ..) n inv _
    (fun j hj u => by rw [preserved j hj u])]
  simp only [Matrix.add_apply,diagonal_apply_eq,Complex.add_re,Complex.ofReal_re]
  ring

/-- Earlier rotations may flip both endpoints of the tested transition.
Net charge transfer across the region still gives a linear window bound. -/
theorem law_blockCharge_sweep_gap (p : ℕ → Config L → Config L) (g : ℕ → ℝ) (J Δ : ℝ)
    (o n : ℕ) (S : Finset (Fin L)) (inv : ∀ j < n,Function.Involutive (p j))
    (preserved : ∀ j < n,∀ s,blockCharge S (p j s)=blockCharge S s)
    (s t : Config L) (neq : blockCharge S s ≠ blockCharge S t) (c ε : ℝ) (he : 0 ≤ ε) :
    law {ω | |sweepGap p g J Δ o n s t ω-c| ≤ ε} ≤
      ENNReal.ofReal (S.card*ε/|blockCharge S s-blockCharge S t|) := by
  have mf : Measurable (sweepGap p g J Δ o n s t) :=
    (Complex.measurable_re.comp (measurable_sweep_entry p g J Δ o n s s)).sub
      (Complex.measurable_re.comp (measurable_sweep_entry p g J Δ o n t t))
  simpa only [regionFields,Finset.card_map] using law_window_of_block_secant (regionFields o S) _
    mf (sub_ne_zero.mpr neq) (sweepGap_block_shift p g J Δ o n S inv preserved s t) c ε he

theorem charge_swap_sub (S : Finset (Fin L)) (a b : Fin L) (s : Config L) :
    blockCharge S (s ∘ Equiv.swap a b)-blockCharge S s =
      (if a ∈ S then (Anderson.zsign (s b)).re-(Anderson.zsign (s a)).re else 0)+
      (if b ∈ S then (Anderson.zsign (s a)).re-(Anderson.zsign (s b)).re else 0) := by
  by_cases eq : a=b
  · subst b; simp
  let z (i : Fin L) := (Anderson.zsign (s i)).re
  have diff (i : Fin L) : z (Equiv.swap a b i)-z i =
      (if i=a then z b-z a else 0)+(if i=b then z a-z b else 0) := by
    by_cases ia : i=a
    · subst i; simp [eq]
    by_cases ib : i=b
    · subst i; simp [Ne.symm eq]
    simp [ia,ib,Equiv.swap_apply_of_ne_of_ne ia ib]
  change (∑ i ∈ S,z (Equiv.swap a b i))-(∑ i ∈ S,z i)=_
  rw [← Finset.sum_sub_distrib]
  simp_rw [diff]
  simp [Finset.sum_add_distrib,z]

theorem crossing_charge_abs (S : Finset (Fin L)) (u v : Fin L)
    (hu : u ∈ S) (hv : v ∉ S) (s : Config L) (active : s u ≠ s v) :
    |blockCharge S s - blockCharge S (s ∘ Equiv.swap u v)| = 2 := by
  rw [abs_sub_comm,charge_swap_sub]
  simp only [hu,hv,ite_true,ite_false,add_zero]
  generalize s u=x at active ⊢
  generalize s v=y at active ⊢
  fin_cases x <;> fin_cases y <;> norm_num [Anderson.zsign] at *

theorem blockCharge_swap_preserved (S : Finset (Fin L)) (a b : Fin L)
    (same : a ∈ S ↔ b ∈ S) (s : Config L) : blockCharge S (s ∘ Equiv.swap a b)=blockCharge S s := by
  apply sub_eq_zero.mp
  rw [charge_swap_sub]
  by_cases ha : a ∈ S
  · simp [ha,same.mp ha]
  · have hb : b ∉ S := fun h => ha (same.mpr h)
    simp [ha,hb]

/-- Across a cut whose sides have only been rotated internally, any single
active exchange has window probability at most |S| ε/2. This also covers
arbitrary repeated rotations within each side. -/
theorem law_crossing_bond_gap (a b : ℕ → Fin L) (g : ℕ → ℝ) (J Δ : ℝ) (o n : ℕ)
    (S : Finset (Fin L)) (internal : ∀ j < n,a j ∈ S ↔ b j ∈ S)
    (u v : Fin L) (hu : u ∈ S) (hv : v ∉ S) (s : Config L) (active : s u ≠ s v)
    (c ε : ℝ) (he : 0 ≤ ε) :
    let p (j : ℕ) (t : Config L) := t ∘ Equiv.swap (a j) (b j)
    law {ω | |sweepGap p g J Δ o n s (s ∘ Equiv.swap u v) ω-c| ≤ ε} ≤ ENNReal.ofReal (S.card*ε/2) := by
  intro p
  have inv (j : ℕ) (_ : j < n) : Function.Involutive (p j) := by intro t; funext i; simp [p]
  have rate : |blockCharge S s-blockCharge S (s ∘ Equiv.swap u v)|=2 :=
    crossing_charge_abs S u v hu hv s active
  have ne : blockCharge S s ≠ blockCharge S (s ∘ Equiv.swap u v) := by
    intro eq; simp [eq] at rate
  simpa only [rate] using law_blockCharge_sweep_gap p g J Δ o n S inv
    (fun j hj => blockCharge_swap_preserved S _ _ (internal j hj)) s _ ne c ε he

end BoundedMBL
