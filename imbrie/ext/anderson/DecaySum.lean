import imbrie.ext.anderson.SpinDecay
import imbrie.ext.anderson.MeanAmplitude
import imbrie.ext.anderson.CrossSum

/-! Dynamical localization makes the expected value of the deterministic majorant
`crossSum` decay exponentially in the radius, which closes the exact criterion. -/

open MBL MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Anderson

/-- `crossSum` with an arbitrary kernel in place of the absolute amplitudes, so that
the same expression can be evaluated on the expected amplitudes. -/
def crossKernel {L : ℕ} (F : Fin L → Fin L → ℝ) (i : Fin L) (r : ℕ) : ℝ :=
  4 * (∑ j : Fin L, if i.val + r < j.val then
        ∑ l ∈ Finset.Iic i, ∑ x ∈ Finset.Ici j, F x l else 0) +
  4 * (∑ j : Fin L, if j.val + r < i.val then
        ∑ k ∈ Finset.Iic j, ∑ x ∈ Finset.Ici i, F k x else 0)

theorem crossKernel_nonneg {L : ℕ} (F : Fin L → Fin L → ℝ) (hF : ∀ x l, 0 ≤ F x l)
    (i : Fin L) (r : ℕ) : 0 ≤ crossKernel F i r := by
  have h₁ : 0 ≤ ∑ j : Fin L, if i.val + r < j.val then
      ∑ l ∈ Finset.Iic i, ∑ x ∈ Finset.Ici j, F x l else 0 := by
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun x _ => hF x l
    · exact le_rfl
  have h₂ : 0 ≤ ∑ j : Fin L, if j.val + r < i.val then
      ∑ k ∈ Finset.Iic j, ∑ x ∈ Finset.Ici i, F k x else 0 := by
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun x _ => hF k x
    · exact le_rfl
  unfold crossKernel
  linarith

theorem measurable_crossKernel {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (f : Fin L → Fin L → Ω → ℝ) (hf : ∀ x l, Measurable (f x l)) (i : Fin L) (r : ℕ) :
    Measurable (fun ω => crossKernel (fun x l => f x l ω) i r) := by
  have h₁ (j : Fin L) : Measurable (fun ω => if i.val + r < j.val then
      ∑ l ∈ Finset.Iic i, ∑ x ∈ Finset.Ici j, f x l ω else 0) := by
    split_ifs
    · exact Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun x _ => hf x l
    · exact measurable_const
  have h₂ (j : Fin L) : Measurable (fun ω => if j.val + r < i.val then
      ∑ k ∈ Finset.Iic j, ∑ x ∈ Finset.Ici i, f k x ω else 0) := by
    split_ifs
    · exact Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun x _ => hf k x
    · exact measurable_const
  unfold crossKernel
  exact ((Finset.measurable_fun_sum univ fun j _ => h₁ j).const_mul 4).add
    ((Finset.measurable_fun_sum univ fun j _ => h₂ j).const_mul 4)

/-- The kernel expression commutes with the expectation. -/
theorem integral_crossKernel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {L : ℕ}
    (f : Fin L → Fin L → Ω → ℝ) (hf : ∀ x l, Integrable (f x l) μ) (i : Fin L) (r : ℕ) :
    Integrable (fun ω => crossKernel (fun x l => f x l ω) i r) μ ∧
      ∫ ω, crossKernel (fun x l => f x l ω) i r ∂μ =
        crossKernel (fun x l => ∫ ω, f x l ω ∂μ) i r := by
  have hi₁ (j : Fin L) : Integrable (fun ω => if i.val + r < j.val then
      ∑ l ∈ Finset.Iic i, ∑ x ∈ Finset.Ici j, f x l ω else 0) μ := by
    split_ifs
    · exact integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun x _ => hf x l
    · exact integrable_zero _ _ _
  have hi₂ (j : Fin L) : Integrable (fun ω => if j.val + r < i.val then
      ∑ k ∈ Finset.Iic j, ∑ x ∈ Finset.Ici i, f k x ω else 0) μ := by
    split_ifs
    · exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun x _ => hf k x
    · exact integrable_zero _ _ _
  have hs₁ := integrable_finsetSum univ fun j _ => hi₁ j
  have hs₂ := integrable_finsetSum univ fun j _ => hi₂ j
  have e₁ (j : Fin L) : (∫ ω, (if i.val + r < j.val then
      ∑ l ∈ Finset.Iic i, ∑ x ∈ Finset.Ici j, f x l ω else 0) ∂μ) =
      if i.val + r < j.val then
        ∑ l ∈ Finset.Iic i, ∑ x ∈ Finset.Ici j, ∫ ω, f x l ω ∂μ else 0 := by
    split_ifs
    · rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun x _ => hf x l]
      exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun x _ => hf x l
    · simp
  have e₂ (j : Fin L) : (∫ ω, (if j.val + r < i.val then
      ∑ k ∈ Finset.Iic j, ∑ x ∈ Finset.Ici i, f k x ω else 0) ∂μ) =
      if j.val + r < i.val then
        ∑ k ∈ Finset.Iic j, ∑ x ∈ Finset.Ici i, ∫ ω, f k x ω ∂μ else 0 := by
    split_ifs
    · rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun x _ => hf k x]
      exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun x _ => hf k x
    · simp
  refine ⟨(hs₁.const_mul 4).add (hs₂.const_mul 4), ?_⟩
  unfold crossKernel
  rw [integral_add (hs₁.const_mul 4) (hs₂.const_mul 4), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ => hi₁ j, integral_finsetSum _ fun j _ => hi₂ j]
  simp only [e₁, e₂]

theorem geometric_tail {L : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (s : Finset (Fin L)) (d : Fin L → ℕ) (r : ℕ) (hd : Set.InjOn d s)
    (hr : ∀ x ∈ s, r ≤ d x) : (∑ x ∈ s, q ^ d x) ≤ q^r * (1-q)⁻¹ := by
  classical
  have hd' : Set.InjOn (fun x => d x - r) s := by
    intro x hx y hy h
    have := hr x hx
    have := hr y hy
    apply hd hx hy
    dsimp only at h
    omega
  calc
    (∑ x ∈ s, q ^ d x) = ∑ x ∈ s, q^r * q ^ (d x - r) :=
      Finset.sum_congr rfl fun x hx => by
        rw [← pow_add]
        congr 1
        have := hr x hx
        omega
    _ = q^r * ∑ x ∈ s, q ^ (d x - r) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq r)
      rw [← Finset.sum_image (f := fun n => q^n) hd', ← tsum_geometric_of_lt_one hq hq']
      exact (summable_geometric_of_lt_one hq hq').sum_le_tsum _ fun _ _ => pow_nonneg hq _

/-- Rectangular sums in both orientations control the spin tail once their
bounds can be summed over the possible exterior sites. -/
theorem crossKernel_le_of_gap_bound {L : ℕ} (M : Fin L → Fin L → ℝ) (U : ℕ → ℝ)
    (direct : GapSumBound M U) (rev : GapSumBound (fun l x => M x l) U)
    (i : Fin L) (r : ℕ) {W : ℝ}
    (tailSum : ∀ (s : Finset (Fin L)) (d : Fin L → ℕ), Set.InjOn d s →
      (∀ x ∈ s, r ≤ d x) → (∑ x ∈ s, U (d x)) ≤ W) :
    crossKernel M i r ≤ 8 * W := by
  classical
  have h₁ : (∑ j : Fin L, if i.val + r < j.val then
        ∑ l ∈ Finset.Iic i, ∑ x ∈ Finset.Ici j, M x l else 0) ≤
      W := by
    calc
      _ ≤ ∑ j : Fin L, if i.val + r < j.val then
            U (j.val - i.val) else 0 := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · exact rev (Iic i) (Ici j) i.val j.val
            (j.val - i.val) (by omega) (fun _ hy => Fin.le_def.mp (mem_Iic.mp hy))
            (fun _ hz => Fin.le_def.mp (mem_Ici.mp hz))
        · exact le_rfl
      _ = ∑ j ∈ univ.filter (fun j : Fin L => i.val + r < j.val), U (j.val - i.val) := by rw [Finset.sum_filter]
      _ ≤ _ := by
        apply tailSum
        · intro a ha b hb h
          have ha' := (mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' := (mem_filter.mp (Finset.mem_coe.mp hb)).2
          dsimp only at h
          apply Fin.ext
          omega
        · intro a ha
          have := (mem_filter.mp ha).2
          omega
  have h₂ : (∑ j : Fin L, if j.val + r < i.val then
        ∑ k ∈ Finset.Iic j, ∑ x ∈ Finset.Ici i, M k x else 0) ≤
      W := by
    calc
      _ ≤ ∑ j : Fin L, if j.val + r < i.val then
            U (i.val - j.val) else 0 := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · exact direct (Iic j) (Ici i) j.val i.val
            (i.val - j.val) (by omega) (fun _ hy => Fin.le_def.mp (mem_Iic.mp hy))
            (fun _ hz => Fin.le_def.mp (mem_Ici.mp hz))
        · exact le_rfl
      _ = ∑ j ∈ univ.filter (fun j : Fin L => j.val + r < i.val), U (i.val - j.val) := by rw [Finset.sum_filter]
      _ ≤ _ := by
        apply tailSum
        · intro a ha b hb h
          have ha' := (mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' := (mem_filter.mp (Finset.mem_coe.mp hb)).2
          dsimp only at h
          apply Fin.ext
          omega
        · intro a ha
          have := (mem_filter.mp ha).2
          omega
  unfold crossKernel
  linarith

/-- A kernel decaying geometrically in the distance between its arguments has a
cross sum decaying geometrically in the radius, with a constant independent of the
length and of the site. -/
theorem crossKernel_le {L : ℕ} (M : Fin L → Fin L → ℝ) {B ρ : ℝ} (hB : 0 ≤ B)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hM : ∀ x l, M x l ≤ B * ρ^Nat.dist x.val l.val)
    (i : Fin L) (r : ℕ) : crossKernel M i r ≤ 8 * B * ((1-ρ)⁻¹)^3 * ρ^r := by
  let U (d : ℕ) := B * ρ^d * ((1-ρ)⁻¹)^2
  have rev (l x : Fin L) : M x l ≤ B * ρ^Nat.dist l.val x.val := by
    rw [Nat.dist_comm]
    exact hM x l
  have h := crossKernel_le_of_gap_bound M U (sum_across_gap M hB hρ hρ' hM)
    (sum_across_gap _ hB hρ hρ' rev) i r (W := B * ((1-ρ)⁻¹)^2 * (ρ^r * (1-ρ)⁻¹)) (by
      intro s d hd hr
      have := geometric_tail hρ hρ' s d r hd hr
      calc
        _ = (B * ((1-ρ)⁻¹)^2) * ∑ x ∈ s, ρ^(d x) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by dsimp [U]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg hB (sq_nonneg _)))
  exact h.trans_eq (by ring)

/-- A rate `ρ` bounded away from zero whose fourth power dominates `q`. -/
private theorem exists_rate {q : ℝ} (hq' : q < 1) : ∃ ρ : ℝ, 1/2 ≤ ρ ∧ ρ < 1 ∧ q ≤ ρ^4 := by
  let m := max q (1/2)
  have hm0 : 0 ≤ m := le_trans (by norm_num) (le_max_right q (1/2))
  have hm1 : m < 1 := max_lt hq' (by norm_num)
  have hρ0 : 0 ≤ Real.sqrt (Real.sqrt m) := Real.sqrt_nonneg _
  have h4 : Real.sqrt (Real.sqrt m) ^ 4 = m := by
    calc
      Real.sqrt (Real.sqrt m) ^ 4 = (Real.sqrt (Real.sqrt m) ^ 2) ^ 2 := by ring
      _ = Real.sqrt m ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg m)]
      _ = m := Real.sq_sqrt hm0
  refine ⟨Real.sqrt (Real.sqrt m), ?_, ?_, ?_⟩
  · by_contra h
    have hlt := pow_lt_pow_left₀ (not_le.mp h) hρ0 (n := 4) (by norm_num)
    have hhalf : (1/2 : ℝ) ≤ m := le_max_right _ _
    rw [h4] at hlt
    norm_num at hlt
    linarith
  · by_contra h
    have h1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt m) ^ 4 := one_le_pow₀ (not_lt.mp h)
    rw [h4] at h1
    linarith
  · rw [h4]
    exact le_max_left _ _

theorem measurable_abs_labeledBasis {L : ℕ} (x i : Fin L) :
    Measurable (fun ω : Disorder => |labeledBasis (fun j : Fin L => ω j.val) x i|) := by
  let v : Disorder → Fin L → ℝ := fun ω j => ω j.val
  have hv : Measurable v := measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
  let p := fun ω => weightsOfBasis (eigenbasis (v ω))
  have hm (k y : Fin L) : Measurable (fun ω => (p ω).weight k y) :=
    (measurable_eigenbasis_weight k y).comp hv
  have hr : Measurable (fun ω => (p ω).weight ((p ω).labeling i) x) := by
    have hf (k : Fin L) : Measurable (fun ω => if (p ω).labeling i = k then
        (p ω).weight k x else 0) := (hm k x).ite
          (measurableSet_eq_fun (measurable_orbitalLabel p hm i) measurable_const) measurable_const
    simpa using Finset.measurable_fun_sum univ (fun k _ => hf k)
  have he : (fun ω : Disorder => |labeledBasis (fun j : Fin L => ω j.val) x i|) =
      fun ω => Real.sqrt ((p ω).weight ((p ω).labeling i) x) := by
    funext ω
    have hs : |labeledBasis (v ω) x i| ^ 2 = (p ω).weight ((p ω).labeling i) x := sq_abs _
    rw [← hs, Real.sqrt_sq (abs_nonneg _)]
  rw [he]
  exact hr.sqrt

/-- The spin-tail majorant depends measurably on the whole potential. -/
theorem measurable_crossSum (L : ℕ) (i : Fin L) (r : ℕ) :
    Measurable (fun ω : Disorder => crossSum (labeledBasis (fun j : Fin L => ω j.val)) i r) :=
  measurable_crossKernel _ (fun x l => measurable_abs_labeledBasis x l) i r

theorem abs_labeledBasis_le_one {L : ℕ} (v : Fin L → ℝ) (x i : Fin L) :
    |labeledBasis v x i| ≤ 1 := by
  have h := (weightsOfBasis (eigenbasis v)).weight_le_one
    ((weightsOfBasis (eigenbasis v)).labeling i) x
  have hs : |labeledBasis v x i| ^ 2 = (weightsOfBasis (eigenbasis v)).weight
      ((weightsOfBasis (eigenbasis v)).labeling i) x := sq_abs _
  rw [← hs] at h
  nlinarith [abs_nonneg (labeledBasis v x i)]

/-- The square-root bound of `mean_abs_labeledBasis`, rewritten as a
geometric bound in the distance between the site and the orbital label. -/
theorem mean_abs_geometric {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {L : ℕ} (v : Ω → Fin L → ℝ) (hv : Measurable v)
    {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 1/2 ≤ ρ) (hρ' : ρ < 1)
    (hD : ∀ x y : Fin L, (∫ ω, (weightsOfBasis (eigenbasis (v ω))).overlap x y ∂μ)
      ≤ A * (ρ^4)^Nat.dist x.val y.val) (x i : Fin L) :
    (∫ ω, |labeledBasis (v ω) x i| ∂μ) ≤
      4 * Real.sqrt A * (1-ρ^4)⁻¹ * ρ^Nat.dist x.val i.val := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hq1 : ρ^4 < 1 := pow_lt_one₀ hρ0 hρ' (by norm_num)
  have hG : 0 ≤ (1-ρ^4)⁻¹ := inv_nonneg.mpr (by linarith)
  refine (mean_abs_labeledBasis μ v hv
    hA (pow_nonneg hρ0 4) hq1 hD i x).trans ?_
  rw [Nat.dist_comm x.val i.val]
  generalize Nat.dist i.val x.val = d
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg A)) hG)
    (pow_nonneg hρ0 d), ?_⟩
  have hd : 2*d ≤ 4*(d/2) + 2 := by omega
  have h1 : ρ^(4*(d/2)+2) ≤ ρ^(2*d) := pow_le_pow_of_le_one hρ0 hρ'.le hd
  have h2 : (ρ^4)^(d/2) ≤ 4 * ρ^(2*d) := by
    have e : ρ^(4*(d/2)+2) = (ρ^4)^(d/2) * ρ^2 := by rw [pow_add, pow_mul]
    have hsq : 1/4 ≤ ρ^2 := by nlinarith
    have hp : 0 ≤ (ρ^4)^(d/2) := pow_nonneg (pow_nonneg hρ0 4) _
    have h3 : (ρ^4)^(d/2) ≤ 4 * ((ρ^4)^(d/2) * ρ^2) := by
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hsq)]
    rw [e] at h1
    linarith
  calc
    4 * A * (ρ^4)^(d/2) * ((1-ρ^4)⁻¹)^2 ≤ 4 * A * (4 * ρ^(2*d)) * ((1-ρ^4)⁻¹)^2 := by
      gcongr
    _ = (4 * Real.sqrt A * (1-ρ^4)⁻¹ * ρ^d)^2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA, ← pow_mul, mul_comm d 2]
      ring

/-- Deterministic spin majorant in a single box. Only the overlap prefactor
may vary with the box. The geometric rate and the transfer constant depend on q alone. -/
theorem crossSum_of_overlap_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ C ∧ ∀ {L : ℕ} (v : Fin L → ℝ) {A : ℝ}, 0 ≤ A →
      (∀ x y, (weightsOfBasis (eigenbasis v)).overlap x y ≤ A * q^Nat.dist x.val y.val) →
      ∀ i r, crossSum (labeledBasis v) i r ≤ C * Real.sqrt A * ρ^r := by
  obtain ⟨ρ, hρ, hρ', hqρ⟩ := exists_rate hq'
  have hρ0 : 0 < ρ := by linarith
  have h4 : ρ^4 < 1 := pow_lt_one₀ hρ0.le hρ' (by norm_num)
  have hg : 0 ≤ (1-ρ^4)⁻¹ := inv_nonneg.mpr (by linarith)
  have hg' : 0 ≤ (1-ρ)⁻¹ := inv_nonneg.mpr (by linarith)
  refine ⟨ρ, 32 * (1-ρ^4)⁻¹ * ((1-ρ)⁻¹)^3, hρ0, hρ', by positivity, ?_⟩
  intro L v A hA hD i r
  have hD' (x y : Fin L) : (weightsOfBasis (eigenbasis v)).overlap x y ≤
      A * (ρ^4)^Nat.dist x.val y.val :=
    (hD x y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqρ _) hA)
  have hM := mean_abs_geometric (Measure.dirac ()) (fun _ => v) measurable_const
    hA hρ hρ' (by simpa using hD')
  simp at hM
  exact (crossKernel_le (fun x l => |labeledBasis v x l|) (B := 4 * Real.sqrt A * (1-ρ^4)⁻¹) (by positivity)
    hρ0.le hρ' hM i r).trans_eq (by ring)

/-- Exponential decay of the mean overlap of the one-particle orbitals (the second-moment
eigenfunction correlator), together with the deterministic domination of every spin tail
by `crossSum`, yields the exact LIOM predicate. -/
theorem localized_of_overlap_decay (μ : Measure Disorder) [IsProbabilityMeasure μ]
    {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (hD : ∀ L (x y : Fin L),
      (∫ ω, (weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).overlap x y
        ∂μ) ≤ A * q^Nat.dist x.val y.val)
    (htail : ∀ (L : ℕ) (ω : Disorder) (i : Fin L) (a : Fin 3) (r : ℕ),
      tail (spinDressing L ω) i a r ≤
        crossSum (labeledBasis (fun j : Fin L => ω j.val)) i r) :
    IsLIOMLocalized μ spinFamily := by
  obtain ⟨ρ, hρ, hρ', hqρ⟩ := exists_rate hq'
  have hρ0 : 0 < ρ := by linarith
  have hD' : ∀ L (x y : Fin L),
      (∫ ω, (weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).overlap x y
        ∂μ) ≤ A * (ρ^4)^Nat.dist x.val y.val := fun L x y =>
    (hD L x y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqρ _) hA)
  have hM := fun L => mean_abs_geometric μ (fun ω j => ω j.val)
    (measurable_pi_iff.mpr fun j => measurable_pi_apply j.val) hA hρ hρ' (hD' L)
  have hG4 : 0 ≤ (1-ρ^4)⁻¹ :=
    inv_nonneg.mpr (by have := pow_lt_one₀ hρ0.le hρ' (n := 4) (by norm_num); linarith)
  have hB : 0 ≤ 4 * Real.sqrt A * (1-ρ^4)⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg A)) hG4
  have hG : 0 ≤ (1-ρ)⁻¹ := inv_nonneg.mpr (by linarith)
  let f (L : ℕ) (x l : Fin L) (ω : Disorder) : ℝ := |labeledBasis (fun j : Fin L => ω j.val) x l|
  have hfi (L : ℕ) (x l : Fin L) : Integrable (f L x l) μ := by
    apply (integrable_const (1 : ℝ)).mono' (measurable_abs_labeledBasis x l).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_labeledBasis_le_one _ x l
  refine localized_of_mean_spin_decay μ
    (A := 8 * (4 * Real.sqrt A * (1-ρ^4)⁻¹) * ((1-ρ)⁻¹)^3) (γ := -Real.log ρ)
    (mul_nonneg (mul_nonneg (by norm_num) hB) (pow_nonneg hG 3))
    (by have := Real.log_neg hρ0 hρ'; linarith)
    (fun L i p ω => ENNReal.ofReal (crossSum (labeledBasis (fun j : Fin L => ω j.val)) i p.2))
    ?_ ?_ ?_
  · intro L i p
    exact ENNReal.measurable_ofReal.comp
      (measurable_crossKernel (f L) (fun x l => measurable_abs_labeledBasis x l) i p.2)
  · intro L i p ω
    exact ENNReal.ofReal_le_ofReal (htail L ω i p.1 p.2)
  · intro L i p
    obtain ⟨hint, heq⟩ := integral_crossKernel μ (f L) (hfi L) i p.2
    change (∫⁻ ω, ENNReal.ofReal (crossKernel (fun x l => f L x l ω) i p.2) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ω =>
      crossKernel_nonneg _ (fun _ _ => abs_nonneg _) i p.2)]
    apply ENNReal.ofReal_le_ofReal
    rw [heq]
    have hexp : Real.exp (-(-Real.log ρ) * (p.2 : ℝ)) = ρ^p.2 := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ0]
    rw [hexp]
    exact crossKernel_le _ hB hρ0.le hρ' (fun x l => hM L x l) i p.2

/-- Specialization to independent identically distributed site potentials. -/
theorem anderson_localized_of_overlap_decay (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (hD : ∀ L (x y : Fin L),
      (∫ ω, (weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).overlap x y
        ∂(disorderLaw ν)) ≤ A * q^Nat.dist x.val y.val)
    (htail : ∀ (L : ℕ) (ω : Disorder) (i : Fin L) (a : Fin 3) (r : ℕ),
      tail (spinDressing L ω) i a r ≤
        crossSum (labeledBasis (fun j : Fin L => ω j.val)) i r) :
    IsLIOMLocalized (disorderLaw ν) spinFamily :=
  localized_of_overlap_decay (disorderLaw ν) hA hq hq' hD htail

/-- The mean overlap is bounded by the mean time supremum of the transition amplitude. -/
theorem overlap_decay_of_dynamical (ν : Measure ℝ) [IsProbabilityMeasure ν] {A q : ℝ}
    (dyn : ∀ L (x y : Fin L),
      (∫ ω, timeSup (fun i : Fin L => ω i.val) x y ∂(disorderLaw ν)) ≤
        A * q^Nat.dist x.val y.val) (L : ℕ) (x y : Fin L) :
    (∫ ω, (weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).overlap x y
      ∂(disorderLaw ν)) ≤ A * q^Nat.dist x.val y.val := by
  let pot (ω : Disorder) (j : Fin L) := ω j.val
  have hm : Measurable pot := measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val)
  have hs : Integrable (fun ω => timeSup (pot ω) x y) (disorderLaw ν) := by
    apply (integrable_const (1 : ℝ)).mono' (((measurable_timeSup x y).comp hm).aestronglyMeasurable)
    filter_upwards with ω
    have hn := ((weightsOfBasis (eigenbasis (pot ω))).overlap_nonneg x y).trans
      (overlap_le_timeSup (pot ω) x y)
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hn] using
      timeSup_le_one (pot ω) x y
  have ho : Integrable (fun ω => (weightsOfBasis (eigenbasis (pot ω))).overlap x y)
      (disorderLaw ν) := by
    apply integrable_finsetSum
    intro k _
    have hk (z : Fin L) : Measurable (fun ω => (weightsOfBasis (eigenbasis (pot ω))).weight k z) :=
      (measurable_eigenbasis_weight k z).comp hm
    apply (integrable_const (1 : ℝ)).mono' ((hk x).mul (hk y)).aestronglyMeasurable
    filter_upwards with ω
    have h1 := (weightsOfBasis (eigenbasis (pot ω))).nonneg k x
    have h2 := (weightsOfBasis (eigenbasis (pot ω))).nonneg k y
    have h3 := (weightsOfBasis (eigenbasis (pot ω))).weight_le_one k x
    have h4 := (weightsOfBasis (eigenbasis (pot ω))).weight_le_one k y
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg h1 h2)]
    nlinarith
  exact (integral_mono ho hs (fun ω => overlap_le_timeSup (pot ω) x y)).trans (dyn L x y)

/-- Dynamical localization of the one-particle chain, together with the deterministic
domination of every spin tail by `crossSum`, yields the exact LIOM predicate. -/
theorem anderson_localized_of_tail_le_crossSum (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq' : q < 1)
    (dyn : ∀ L (x y : Fin L),
      (∫ ω, timeSup (fun i : Fin L => ω i.val) x y ∂(disorderLaw ν)) ≤
        A * q^Nat.dist x.val y.val)
    (htail : ∀ (L : ℕ) (ω : Disorder) (i : Fin L) (a : Fin 3) (r : ℕ),
      tail (spinDressing L ω) i a r ≤
        crossSum (labeledBasis (fun j : Fin L => ω j.val)) i r) :
    IsLIOMLocalized (disorderLaw ν) spinFamily :=
  anderson_localized_of_overlap_decay ν hA hq hq' (overlap_decay_of_dynamical ν dyn) htail

end Anderson