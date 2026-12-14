import imbrie.PrefixInventoryStep
import imbrie.PrefixDisorderLocality
import imbrie.ConnectorGradedProfileTail

/-! Through-site inventories for the actual prefix, with explicit volume-independent constants. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Prefix.Inventory
open Birth.Stage (Cutoff Numerics hardMask)
open Birth.Geometry (Ival)
variable {L N : ℕ}

theorem default_conditions {n : Numerics} {v : ℝ} (a : n.Admissible v) (ω : Disorder)
    (h : ∀ z, |transverse ω z| ≤ 1) :
    Conditions Cutoff.witness n (hardMask n.τ0 ω) ω 1 where
  positiveThreshold := a.ε.1.trans_le a.ε.2.2
  positiveEpsilon := a.ε.1
  hard z := by simp [hardMask]
  amplitude := h
  nonneg := zero_le_one
  profile u := by
    change |Real.smoothTransition _| ≤ _
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    apply Real.smoothTransition.le_one

private theorem initial_inventory {χ n mask ω C} (h : Conditions χ n mask ω C) (N L : ℕ) (γ : ℝ) (o : ℤ) :
    bank (initial N mask γ ω o L) (δstar n) (|γ|/δstar n) := by
  intro d z
  change inv ((leaves γ ω o L).filter _) d z ≤ _
  apply (inv_filter ..).trans
  by_cases hd : d = 1
  · subst d
    have a (i : Fin L) : amp (leaf γ ω o i) ≤ |γ| := by
      apply amp_le
      intro s
      change |γ*transverse ω (o+i.val)| ≤ _
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (h.amplitude (o+i.val)) (abs_nonneg γ)
    rw [pow_one,show δstar n * (|γ| / δstar n) = |γ| by field_simp [h.positive.ne'],inv_tally]
    simp only [tally,leaves,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    by_cases hz : ∃ i : Fin L, (i.val : ℤ) = z
    · obtain ⟨i,rfl⟩ := hz
      rw [Finset.sum_eq_single i]
      · simpa [atSite,leaf,Ival.point,Ival.Mem,Ival.hi] using a i
      · intro j _ hj
        have out : ¬ (Ival.point j.val).Mem i.val := by
          intro ⟨a,b⟩
          apply hj
          apply Fin.ext
          simp only [Ival.point,Ival.hi,Nat.cast_zero,add_zero] at a b
          omega
        change (if 1 = 1 ∧ (Ival.point j.val).Mem i.val then _ else 0) = 0
        simp [out]
      · simp
    · have zero (i : Fin L) : atSite 1 z (leaf γ ω o i) = 0 := by
        have ne : (i.val:ℤ) ≠ z := fun e => hz ⟨i,e⟩
        have out : ¬ (Ival.point i.val).Mem z := by simp [Ival.point,Ival.Mem,Ival.hi]; omega
        change (if 1 = 1 ∧ (Ival.point i.val).Mem z then _ else 0) = 0
        simp [out]
      simp [zero]
  · rw [inv_vanish]
    · positivity [h.positive]
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact Ne.symm hd

/-- The constant multiplying the coupling in the exponential-in-degree bound at step k. -/
def base (C : ℝ) (k : ℕ) (γ δ : ℝ) := (growth C)^k * (|γ| / δ)

theorem run_inventory {χ n mask ω C} (h : Conditions χ n mask ω C)
    (N : ℕ) (γ : ℝ) (o : ℤ) (L k : ℕ) :
    bank (run χ n N mask γ ω o L k) (δstar n) (base C k γ (δstar n)) := by
  induction k with
  | zero => simpa [base,run] using initial_inventory h N L γ o
  | succ k ih =>
    obtain ⟨D,V⟩ := run_geometry χ n N mask γ ω o L k
    have b0 : 0 ≤ base C k γ (δstar n) := by unfold base growth; positivity [h.positive]
    simpa only [run,base,pow_succ',mul_assoc] using advance_inventory h o _ (k+1) b0 ih D V

theorem run_inputs {χ n mask ω C} (h : Conditions χ n mask ω C) (N : ℕ) (γ : ℝ)
    (o : ℤ) (L k : ℕ) :
    let s := run χ n N mask γ ω o L k
    InputBound (generators χ n ω o (k+1) s) (offSeeds s (k+1)) (ordinarySeeds s (k+1)) (k+1) C
      (δstar n) (base C k γ (δstar n)) := by
  have g := run_geometry χ n N mask γ ω o L k
  exact input_bound h o _ _ (run_inventory h N γ o L k) g.1 g.2

/-- T may extend arbitrarily far past the storage horizon N. -/
theorem run_fresh_inventory {χ n mask ω C} (h : Conditions χ n mask ω C) (N : ℕ) (γ : ℝ)
    (o : ℤ) (L k T d : ℕ) (i : ℤ) :
    let s := run χ n N mask γ ω o L k
    let words := correction (generators χ n ω o (k+1) s) (offSeeds s (k+1)) (ordinarySeeds s (k+1))
    inv (finiteWords T words) d i ≤
      Real.exp (rate C d)*(4*δstar n*(base C k γ (δstar n))^d) :=
  fresh_inventory (run_inputs h N γ o L k) h.nonneg h.positive.le (by unfold base growth; positivity [h.positive]) T d i

/-- Sum over all fresh depths at a fixed degree; depths at least d have no such record. -/
theorem run_all_fresh {χ n mask ω C} (h : Conditions χ n mask ω C) (N : ℕ) (γ : ℝ)
    (o : ℤ) (L k d : ℕ) (i : ℤ) :
    let s := run χ n N mask γ ω o L k
    let words := correction (generators χ n ω o (k+1) s) (offSeeds s (k+1)) (ordinarySeeds s (k+1))
    (∑' p, inv (words p) d i) ≤ δstar n*(base C (k+1) γ (δstar n))^d := by
  intro s words
  have stop (p : ℕ) (hp : p ∉ Finset.range d) : inv (words p) d i = 0 := by
    apply inv_vanish
    intro x hx
    have e := correction_floor _ _ _ 1 p (fun g _ => g.positive) x hx
    simp only [Finset.mem_range,not_lt] at hp
    omega
  rw [tsum_eq_sum stop,← inv_finiteWords]
  by_cases hd : d = 0
  · subst d
    simp [finiteWords,inv,h.positive.le]
  · have D : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    have E : Real.exp (rate C d) ≤ (Real.exp (12*C))^d := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      unfold rate
      nlinarith [mul_nonneg (sub_nonneg.mpr D) h.nonneg]
    have four : (4:ℝ) ≤ 8^d := by
      apply le_trans (show (4:ℝ) ≤ 8 by norm_num)
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 8 by norm_num) (Nat.one_le_iff_ne_zero.mpr hd)
    apply (run_fresh_inventory h N γ o L k d d i).trans
    have b0 : 0 ≤ base C k γ (δstar n) := by unfold base growth; positivity [h.positive]
    calc _ ≤ (Real.exp (12*C))^d * (8^d * δstar n * (base C k γ (δstar n))^d) := by gcongr <;> positivity [h.positive]
         _ = _ := by simp only [base,growth,pow_succ' _ k,mul_pow]; ring

theorem generator_norm_inventory {χ n mask ω C} (h : Conditions χ n mask ω C) (N : ℕ)
    (o : ℤ) (L k : ℕ) (i : ℤ) :
    let s := run χ n N mask 1 ω o L k
    let gs := generators χ n ω o (k+1) s
    tally (gs.filter (fun g => decide (g.degree = k+1 ∧ g.visit.Mem i))) (fun g => ‖g.value‖) ≤
      (C*((growth C)^k)^(k+1)) / (δstar n)^(k+1) := by
  intro s gs
  have hnorm (g : Generator L) : ‖g.value‖ ≤ amp g :=
    GraphRotation.ConnectorGraded.TailBound.op_norm_le _ _ (abs_row_le_amp g)
  apply (tally_le _ fun g _ => hnorm g).trans
  change inv gs (k+1) i ≤ _
  apply ((run_inputs h N 1 o L k).genInv i).trans_eq
  simp [base,mul_pow,div_eq_mul_inv,mul_assoc]

end ImbrieModel.Prefix.Inventory
