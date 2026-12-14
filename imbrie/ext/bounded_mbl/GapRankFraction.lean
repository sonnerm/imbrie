import imbrie.ext.bounded_mbl.BareRankMoment
import imbrie.ext.bounded_mbl.GapRankExtension
import imbrie.ext.bounded_mbl.GapRankGreedy

/-! # Integrating bare affine gaps under a lower rank bound on every subset -/

open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace BoundedMBL.BareJointGaps
open GapRankExtension

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- Every subset must contain proportion b of independent rows. The
selection can depend arbitrarily on the subset. -/
def RankFraction (A : Matrix ι τ ℝ) (b : ℝ) :=
  ∀ S : Finset ι, ∃ I ⊆ S, rowsOnto A I ∧ b*(S.card:ℝ)≤(I.card:ℝ)

private theorem product_witness (A : Matrix ι τ ℝ) {b t : ℝ}
    (density : RankFraction A b) (hb : 0≤b) (ht : 0<t)
    (f : ι → ℝ) (hf : ∀ i, 0≤f i) :
    ∃ B : Finset ι, rowsOnto A B ∧ (∏ i, (f i)^(b*t)) ≤ ∏ i∈B, (f i)^t := by
  classical
  let P := Finset.univ.filter fun i => 1≤f i
  have ge i (hi : i∈P) : 1≤f i := (Finset.mem_filter.mp hi).2
  have empty : rowsOnto A ∅ := fun _ => ⟨0,funext fun i => (Finset.notMem_empty _ i.property).elim⟩
  obtain ⟨B,sub,onto,heavy⟩ := exists_heavy_independent (rowsOnto A) empty (b:=b) (fun S I inc live => by
    obtain ⟨K,kS,ki,kn⟩ := density S
    obtain ⟨U,us,iu,ui,ku⟩ := rowsOnto_extension A inc kS live ki
    exact ⟨U,us,iu,ui,kn.trans (Nat.cast_le.mpr ku)⟩)
    P (fun i => Real.log (f i)) (fun i hi => Real.log_nonneg (ge i hi))
  refine ⟨B,onto,?_⟩
  have identity (T : Finset ι) (inc : T ⊆ P) (s : ℝ) :
      (∏ i∈T, (f i)^s)=Real.exp (s*∑ i∈T, Real.log (f i)) := by
    rw [Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one (ge i (inc hi))),mul_comm]
  calc
    _ ≤ ∏ i, if i∈P then (f i)^(b*t) else 1 := by
      apply Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hf i) _)
      intro i _
      split_ifs with hit
      · rfl
      · have lt : f i≤1 := by
          by_contra! h
          exact hit (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.le⟩)
        exact Real.rpow_le_one (hf i) lt (mul_nonneg hb ht.le)
    _ = Real.exp ((b*t)*∑ i∈P, Real.log (f i)) := by
      rw [← Finset.prod_filter]
      simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using identity P Finset.Subset.rfl (b*t)
    _ ≤ Real.exp (t*∑ i∈B, Real.log (f i)) := Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left heavy ht.le])
    _ = _ := (identity B sub t).symm

/-- Uniform over all Ising shifts and over the number and size of the
integer coefficients. Positive slack is encoded by t<1; the moment
exponent is b*t. The exponential cost counts subsets, never orderings. -/
theorem rank_fraction_moment (A : Matrix ι τ ℤ) (c : ι → ℝ) {b t : ℝ}
    (density : RankFraction (fun i j => (A i j:ℝ)) b) (hb : 0≤b) (ht : 0<t) (small : t<1) :
    (∫⁻ x : τ → ℝ, ∏ i, ENNReal.ofReal (((2*|c i+∑ j, (A i j:ℝ)*x j|)⁻¹)^(b*t))
       ∂Measure.pi (fun _ => WeakLink.unif)) ≤
      (2*max 1 (ENNReal.ofReal (((1/2:ℝ)^t)/(1-t))))^Fintype.card ι := by
  classical
  let M : Matrix ι τ ℝ := fun i j => (A i j:ℝ)
  let f (x : τ → ℝ) (i : ι) := (2*|c i+∑ j, (A i j:ℝ)*x j|)⁻¹
  have f0 x i : 0≤f x i := by dsimp [f]; positivity
  let prod (B : Finset ι) (x : τ → ℝ) := ∏ i∈B, ENNReal.ofReal ((f x i)^t)
  have mp B : Measurable (prod B) := by
    apply Finset.measurable_prod
    intro i _
    dsimp only [f]
    fun_prop (disch := measurability)
  let tests := Finset.univ.filter (rowsOnto M)
  let C := ENNReal.ofReal (((1/2:ℝ)^t)/(1-t))
  have one B (onto : rowsOnto M B) :
      (∫⁻ x, prod B x ∂Measure.pi (fun _ => WeakLink.unif)) ≤ C^B.card := by
    have est := joint_moment (fun (i : B) j => A i.val j) (fun i : B => c i.val) onto ht small
    have eq (x : τ → ℝ) : prod B x = ∏ i : B, ENNReal.ofReal ((f x i.val)^t) :=
      (Finset.prod_coe_sort B (fun i => ENNReal.ofReal ((f x i)^t))).symm
    simp_rw [eq]
    simpa only [Fintype.card_coe] using est
  change (∫⁻ x, ∏ i, ENNReal.ofReal ((f x i)^(b*t)) ∂_) ≤ _
  refine (lintegral_mono (g:=fun x => ∑ B∈tests, prod B x) fun x => ?_).trans ?_
  · obtain ⟨B,onto,le⟩ := product_witness M density hb ht (f x) (f0 x)
    have cmp := ENNReal.ofReal_le_ofReal le
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (f0 x i) _),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (f0 x i) _)] at cmp
    exact cmp.trans (Finset.single_le_sum (f:=fun B => prod B x) (fun _ _ => zero_le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,onto⟩))
  · rw [lintegral_finsetSum tests (fun B _ => mp B)]
    have size : tests.card ≤ 2^Fintype.card ι := (Finset.card_le_univ tests).trans_eq Fintype.card_finset
    calc
      _ ≤ ∑ _B∈tests, (max 1 C)^Fintype.card ι := by
        apply Finset.sum_le_sum
        intro B hB
        exact ((one B (Finset.mem_filter.mp hB).2).trans (pow_le_pow_left' (le_max_right 1 C) _)).trans
          (pow_le_pow_right' (le_max_left 1 C) (Finset.card_le_univ B))
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_pow]
        apply mul_le_mul_left
        exact_mod_cast size

/-- The same exponential bound for the actual interacting bare energies,
with all shifts fixed before seeing the disorder. -/
theorem physical_rank_fraction {L : ℕ} (Δ : ℝ) (o : ℕ) (s u : ι → MBL.Config L)
    (c : ι → ℝ) {b t : ℝ}
    (density : RankFraction (fun i j => (bareGapRows s u i j:ℝ)) b)
    (hb : 0≤b) (ht : 0<t) (small : t<1) :
    (∫⁻ ω, ∏ i, ENNReal.ofReal ((|bareEnergy Δ ω o L (s i)-bareEnergy Δ ω o L (u i)-c i|⁻¹)^(b*t)) ∂law) ≤
      (2*max 1 (ENNReal.ofReal (((1/2:ℝ)^t)/(1-t))))^Fintype.card ι := by
  let A := bareGapRows s u
  let d i := (bareEnergy Δ 0 o L (s i)-bareEnergy Δ 0 o L (u i)-c i)/2
  let g (x : Fin L → ℝ) (i : ι) := d i+∑ j, (A i j:ℝ)*x j
  let F (x : Fin L → ℝ) := ∏ i, ENNReal.ofReal (((2*|g x i|)⁻¹)^(b*t))
  let X (ω : Disorder) (j : Fin L) := ω (o+j.val)
  have mg (i : ι) : Measurable fun x => g x i := measurable_const.add
    (Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j))
  have mf : Measurable F := Finset.measurable_prod _ fun i _ =>
    ((((mg i).abs.const_mul 2).inv).pow_const _).ennreal_ofReal
  have mp : MeasurePreserving X law (Measure.pi fun _ => WeakLink.unif) :=
    ⟨measurable_pi_iff.mpr (fun j => measurable_pi_apply (o+j.val)),box_fields_law o L⟩
  have gap ω i : bareEnergy Δ ω o L (s i)-bareEnergy Δ ω o L (u i)-c i=2*g (X ω) i := by
    rw [bareEnergy_gap_affine]
    dsimp only [g,d,A,X,bareGapRows]
    ring
  simp_rw [gap,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact (mp.lintegral_comp mf).le.trans (rank_fraction_moment A d density hb ht small)

end BoundedMBL.BareJointGaps
