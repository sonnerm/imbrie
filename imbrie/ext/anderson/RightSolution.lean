import imbrie.ext.anderson.Chain
import imbrie.ext.anderson.OrbitalCuts

/-!
Properties of the right Dirichlet solution `theta` of the one-particle eigenvalue equation:
every eigenvector is a multiple of it, it depends only on the potential to the right, it
satisfies the three-term recursion, it controls orbital overlaps, and it is measurable.
-/

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section
namespace Anderson

/-! ### The recursion `sol` -/

theorem sol_zero (c : ℕ → ℝ) : sol c 0 = 1 := by
  simp only [sol]

theorem sol_one (c : ℕ → ℝ) : sol c 1 = c 0 := by
  simp only [sol]

theorem sol_add_two (c : ℕ → ℝ) (n : ℕ) :
    sol c (n + 2) = c (n + 1) * sol c (n + 1) - sol c n := by
  simp only [sol]

/-- `sol c n` only uses the coefficients `c m` with `m < n`. -/
theorem sol_congr {c c' : ℕ → ℝ} : ∀ n : ℕ, (∀ m < n, c m = c' m) → sol c n = sol c' n
  | 0, _ => by rw [sol_zero, sol_zero]
  | 1, h => by rw [sol_one, sol_one, h 0 (by omega)]
  | (n + 2), h => by
    rw [sol_add_two, sol_add_two, sol_congr (n + 1) (fun m hm => h m (by omega)),
      sol_congr n (fun m hm => h m (by omega)), h (n + 1) (by omega)]

theorem measurable_sol {α : Type*} [MeasurableSpace α] {c : ℕ → α → ℝ}
    (hc : ∀ n, Measurable (c n)) : ∀ m : ℕ, Measurable (fun p : α => sol (fun n => c n p) m)
  | 0 => by
    simp only [sol_zero]
    exact measurable_const
  | 1 => by
    simp only [sol_one]
    exact hc 0
  | (m + 2) => by
    simp only [sol_add_two]
    exact ((hc (m + 1)).mul (measurable_sol hc (m + 1))).sub (measurable_sol hc m)

/-! ### Rows of the one-particle matrix -/

private theorem oneParticle_adj {L : ℕ} (v : Fin L → ℝ) {i j : Fin L}
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) : oneParticle v i j = 1 := by
  have hij : i ≠ j := by
    intro he
    have := congrArg Fin.val he
    omega
  have hd : Nat.dist i.val j.val = 1 := by
    simp only [Nat.dist]
    omega
  simp [oneParticle, hij, hd]

private theorem oneParticle_far {L : ℕ} (v : Fin L → ℝ) {i j : Fin L}
    (h₁ : i ≠ j) (h₂ : i.val + 1 ≠ j.val) (h₃ : j.val + 1 ≠ i.val) : oneParticle v i j = 0 := by
  have hd : Nat.dist i.val j.val ≠ 1 := by
    simp only [Nat.dist]
    omega
  simp [oneParticle, h₁, hd]

private theorem oneParticle_self {L : ℕ} (v : Fin L → ℝ) (i : Fin L) :
    oneParticle v i i = v i := by
  simp [oneParticle]

/-- The last row of the eigenvalue equation. -/
private theorem mulVec_last {L : ℕ} (v : Fin L → ℝ) (f : Fin L → ℝ) (j k : Fin L)
    (hjk : j.val + 1 = k.val) (hk : k.val + 1 = L) :
    (oneParticle v *ᵥ f) k = f j + v k * f k := by
  change (∑ x, oneParticle v k x * f x) = _
  have hjk' : j ≠ k := by
    intro he
    have := congrArg Fin.val he
    omega
  rw [Finset.sum_eq_add j k hjk', oneParticle_adj v (Or.inr hjk), oneParticle_self, one_mul]
  · intro x _ hx
    have hx1 : x.val ≠ j.val := fun he => hx.1 (Fin.ext he)
    have hx2 : x.val ≠ k.val := fun he => hx.2 (Fin.ext he)
    have := x.isLt
    rw [oneParticle_far v (fun he => hx.2 he.symm) (by omega) (by omega), zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ j) hn
  · intro hn
    exact absurd (Finset.mem_univ k) hn

/-- An interior row of the eigenvalue equation. -/
private theorem mulVec_interior {L : ℕ} (v : Fin L → ℝ) (f : Fin L → ℝ) (j k m : Fin L)
    (hjk : j.val + 1 = k.val) (hkm : k.val + 1 = m.val) :
    (oneParticle v *ᵥ f) k = f j + v k * f k + f m := by
  change (∑ x, oneParticle v k x * f x) = _
  have hjm : j ≠ m := by
    intro he
    have := congrArg Fin.val he
    omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Finset.sum_eq_add j m hjm,
    oneParticle_adj v (Or.inr hjk), oneParticle_adj v (Or.inl hkm), oneParticle_self, one_mul,
    one_mul]
  · ring
  · intro x hxk hx
    have hx0 : x.val ≠ k.val := fun he => (Finset.mem_erase.mp hxk).1 (Fin.ext he)
    have hx1 : x.val ≠ j.val := fun he => hx.1 (Fin.ext he)
    have hx2 : x.val ≠ m.val := fun he => hx.2 (Fin.ext he)
    rw [oneParticle_far v (fun he => hx0 (congrArg Fin.val he).symm) (by omega) (by omega),
      zero_mul]
  · intro hn
    refine absurd (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩) hn
    intro he
    have := congrArg Fin.val he
    omega
  · intro hn
    refine absurd (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ m⟩) hn
    intro he
    have := congrArg Fin.val he
    omega

private theorem eigenvector_eq_sol {L : ℕ} (ω : ℕ → ℝ) {f : Fin L → ℝ} {E : ℝ}
    (h : oneParticle (fun i : Fin L => ω i.val) *ᵥ f = E • f) (l : Fin L) (hl : l.val + 1 = L) :
    ∀ (n : ℕ) (j : Fin L), L - 1 - j.val = n →
      f j = f l * sol (fun n => E - ω (L - 1 - n)) n
  | 0, j, hj => by
    have hjl : j = l := Fin.ext (by have := j.isLt; omega)
    rw [hjl, sol_zero, mul_one]
  | 1, j, hj => by
    have hrow : f j + ω l.val * f l = E * f l := by
      have h1 := congrFun h l
      rw [mulVec_last _ f j l (by omega) hl] at h1
      exact h1
    have hidx : L - 1 - 0 = l.val := by omega
    rw [sol_one]
    simp only [hidx]
    linear_combination hrow
  | (n + 2), j, hj => by
    have hjL := j.isLt
    have ih1 := eigenvector_eq_sol ω h l hl (n + 1) ⟨j.val + 1, by omega⟩
      (by simp only; omega)
    have ih0 := eigenvector_eq_sol ω h l hl n ⟨j.val + 2, by omega⟩ (by simp only; omega)
    have hrow : f j + ω (j.val + 1) * f ⟨j.val + 1, by omega⟩ + f ⟨j.val + 2, by omega⟩ =
        E * f ⟨j.val + 1, by omega⟩ := by
      have h1 := congrFun h ⟨j.val + 1, by omega⟩
      rw [mulVec_interior _ f j ⟨j.val + 1, by omega⟩ ⟨j.val + 2, by omega⟩ rfl rfl] at h1
      exact h1
    have hidx : L - 1 - (n + 1) = j.val + 1 := by omega
    rw [sol_add_two]
    simp only [hidx]
    rw [ih1, ih0] at hrow
    linear_combination hrow

/-! ### The five statements -/

/-- D1. Every eigenvector is a multiple of the right solution. -/
theorem eigenvector_eq_theta {L : ℕ} (ω : ℕ → ℝ) {f : Fin L → ℝ} {E : ℝ}
    (h : oneParticle (fun i : Fin L => ω i.val) *ᵥ f = E • f) (hL : 0 < L) (j : Fin L) :
    f j = f ⟨L - 1, by omega⟩ * theta L ω E j.val := by
  have hj := j.isLt
  simp only [theta, hj, ↓reduceIte]
  exact eigenvector_eq_sol ω h ⟨L - 1, by omega⟩ (by simp only; omega) _ j rfl

/-- D2. `θ_j` does not depend on the potential at the sites `≤ j`. -/
theorem theta_update {L : ℕ} (ω : ℕ → ℝ) (E : ℝ) {n j : ℕ} (hn : n ≤ j) (v : ℝ) :
    theta L (Function.update ω n v) E j = theta L ω E j := by
  unfold theta
  by_cases hj : j < L
  · simp only [hj, ↓reduceIte]
    apply sol_congr
    intro m hm
    change E - Function.update ω n v (L - 1 - m) = E - ω (L - 1 - m)
    rw [Function.update_of_ne (by omega)]
  · simp only [hj, ↓reduceIte]

/-- D3. The recursion, read from right to left. -/
theorem theta_step {L : ℕ} (ω : ℕ → ℝ) (E : ℝ) {a : ℕ} (h : a + 1 < L) :
    theta L ω E a = (E - ω (a + 1)) * theta L ω E (a + 1) - theta L ω E (a + 2) := by
  have ha : a < L := by omega
  unfold theta
  simp only [ha, h, ↓reduceIte]
  by_cases h2 : a + 2 < L
  · simp only [h2, ↓reduceIte]
    have e1 : L - 1 - a = (L - 1 - (a + 2)) + 2 := by omega
    have e2 : L - 1 - (a + 1) = (L - 1 - (a + 2)) + 1 := by omega
    have e3 : L - 1 - ((L - 1 - (a + 2)) + 1) = a + 1 := by omega
    rw [e1, e2, sol_add_two]
    simp only [e3]
  · simp only [h2, ↓reduceIte, sub_zero]
    have e1 : L - 1 - a = 1 := by omega
    have e2 : L - 1 - (a + 1) = 0 := by omega
    have e3 : L - 1 - 0 = a + 1 := by omega
    rw [e1, e2, sol_one, sol_zero]
    simp only [e3, mul_one]

/-- D4. Overlap of the k-th orbital at two sites, in terms of the right solution
at the k-th eigenvalue. -/
theorem weight_mul_weight_le {L : ℕ} (ω : ℕ → ℝ) (k x y : Fin L) (hxy : x ≤ y) :
    ENNReal.ofReal
        ((weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).weight k x *
         (weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).weight k y) ≤
      ENNReal.ofReal ((weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).weight k x) *
        thetaRatio L ω
          ((oneParticle_isHermitian (fun i : Fin L => ω i.val)).eigenvalues k) x.val y.val := by
  have _ := hxy
  have hL : 0 < L := by
    have := k.isLt
    omega
  obtain ⟨ψ, hψ, hw⟩ : ∃ ψ : Fin L → ℝ,
      oneParticle (fun i : Fin L => ω i.val) *ᵥ ψ =
        (oneParticle_isHermitian (fun i : Fin L => ω i.val)).eigenvalues k • ψ ∧
      ∀ z, (weightsOfBasis (eigenbasis (fun i : Fin L => ω i.val))).weight k z = ψ z ^ 2 :=
    ⟨fun z => (eigenbasis (fun i : Fin L => ω i.val)).val z k,
      (oneParticle_isHermitian (fun i : Fin L => ω i.val)).mulVec_eigenvectorBasis k,
      fun z => rfl⟩
  have h1 (z : Fin L) : ψ z ^ 2 ≤ 1 := by
    rw [← hw z]
    exact OrbitalMass.weight_le_one _ k z
  obtain ⟨c, hD⟩ : ∃ c : ℝ, ∀ z : Fin L, ψ z = c * theta L ω
      ((oneParticle_isHermitian (fun i : Fin L => ω i.val)).eigenvalues k) z.val :=
    ⟨_, fun z => eigenvector_eq_theta ω hψ hL z⟩
  rw [hw x, hw y, thetaRatio]
  generalize (oneParticle_isHermitian (fun i : Fin L => ω i.val)).eigenvalues k = E at hD ⊢
  by_cases hx : ψ x = 0
  · simp [hx]
  have hθx : theta L ω E x.val ≠ 0 := by
    intro h0
    exact hx (by rw [hD x, h0, mul_zero])
  have hpos : 0 < √|theta L ω E x.val| := Real.sqrt_pos.mpr (abs_pos.mpr hθx)
  have habs (z : Fin L) : |ψ z| ≤ 1 := by
    have := h1 z
    rw [← sq_abs] at this
    exact (sq_le_one_iff₀ (abs_nonneg _)).mp this
  have hsq (z : Fin L) : √|ψ z| = √|c| * √|theta L ω E z.val| := by
    rw [hD z, abs_mul, Real.sqrt_mul (abs_nonneg _)]
  have hty : ψ y ^ 2 ≤ √|ψ y| := by
    have hs0 : 0 ≤ √|ψ y| := Real.sqrt_nonneg _
    have hs1 : √|ψ y| ≤ 1 := Real.sqrt_le_one.mpr (habs y)
    have hs2 : √|ψ y| ^ 2 = |ψ y| := Real.sq_sqrt (abs_nonneg _)
    have h4 : ψ y ^ 2 = √|ψ y| ^ 4 := by
      calc ψ y ^ 2 = |ψ y| ^ 2 := (sq_abs _).symm
        _ = (√|ψ y| ^ 2) ^ 2 := by rw [hs2]
        _ = √|ψ y| ^ 4 := by ring
    rw [h4]
    exact pow_le_of_le_one hs0 hs1 (by norm_num)
  have hle : √|ψ y| ≤ √|theta L ω E y.val| / √|theta L ω E x.val| := by
    rw [le_div_iff₀ hpos, hsq y]
    have hx1 : √|c| * √|theta L ω E x.val| ≤ 1 := by
      rw [← hsq x]
      exact Real.sqrt_le_one.mpr (habs x)
    have hy0 : 0 ≤ √|theta L ω E y.val| := Real.sqrt_nonneg _
    calc √|c| * √|theta L ω E y.val| * √|theta L ω E x.val|
        = √|theta L ω E y.val| * (√|c| * √|theta L ω E x.val|) := by ring
      _ ≤ √|theta L ω E y.val| * 1 := mul_le_mul_of_nonneg_left hx1 hy0
      _ = √|theta L ω E y.val| := mul_one _
  rw [← ENNReal.ofReal_div_of_pos hpos, ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hty.trans hle) (sq_nonneg _))

theorem measurable_theta (L j : ℕ) :
    Measurable (fun p : (ℕ → ℝ) × ℝ => theta L p.1 p.2 j) := by
  unfold theta
  by_cases hj : j < L
  · simp only [hj, ↓reduceIte]
    exact measurable_sol (c := fun n (p : (ℕ → ℝ) × ℝ) => p.2 - p.1 (L - 1 - n))
      (fun n => measurable_snd.sub ((measurable_pi_apply _).comp measurable_fst)) _
  · simp only [hj, ↓reduceIte]
    exact measurable_const

/-- D5. Joint measurability. -/
theorem measurable_thetaRatio (L a b : ℕ) :
    Measurable (fun p : (ℕ → ℝ) × ℝ => thetaRatio L p.1 p.2 a b) := by
  unfold thetaRatio
  have hs (j : ℕ) : Measurable
      (fun p : (ℕ → ℝ) × ℝ => ENNReal.ofReal (Real.sqrt |theta L p.1 p.2 j|)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp (measurable_theta L j)))
  exact (hs b).div (hs a)

end Anderson