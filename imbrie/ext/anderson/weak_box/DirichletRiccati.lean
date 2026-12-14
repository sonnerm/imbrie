import imbrie.ext.anderson.weak_box.RatioAveraging
import imbrie.ext.anderson.weak_box.FiniteRatioChain

open MeasureTheory Finset Polynomial
open scoped ENNReal
noncomputable section
namespace AndersonTransfer

/-- Outgoing Riccati ratio from a finite segment. The vector lists potentials in
their order of application, starting at the incoming end. -/
def plainRatio (E : ℝ) : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ
  | 0, _, u => u
  | n+1, v, u => plainRatio E n (Fin.tail v) (E-u-v 0)⁻¹

/-- Joint Borel measurability of the energy, all potentials, and the incoming ratio. -/
theorem measurable_plainRatio (n : ℕ) :
    Measurable (fun z : ℝ × (Fin n → ℝ) × ℝ => plainRatio z.1 n z.2.1 z.2.2) := by
  induction n with
  | zero => exact measurable_snd.comp measurable_snd
  | succ n ih =>
    let update := fun z : ℝ × (Fin (n+1) → ℝ) × ℝ =>
      (z.1, Fin.tail z.2.1, (z.1-z.2.2-z.2.1 0)⁻¹)
    have mt : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) × ℝ => Fin.tail z.2.1) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply i.succ).comp (measurable_fst.comp measurable_snd)
    have mu : Measurable update :=
      measurable_fst.prodMk (mt.prodMk (by fun_prop))
    exact ih.comp mu

/-- A ratio path remains measurable when the energy, incoming ratio, potential and
terminal test all depend measurably on a common parameter. -/
theorem measurable_parametric_ratioPath {Ω : Type*} [MeasurableSpace Ω]
    (E : Ω → ℝ) (g : Ω → ℝ → ℝ≥0∞) (hE : Measurable E)
    (hg : Measurable fun z : Ω × ℝ => g z.1 z.2)
    (n : ℕ) (p : Ω → Fin n → ℝ) (u : Ω → ℝ) (hp : Measurable p) (hu : Measurable u) :
    Measurable (fun z => ratioPath (E z) (g z) n (p z) (u z)) := by
  induction n generalizing u with
  | zero => exact hg.comp (measurable_id.prodMk hu)
  | succ n ih =>
    let newRatio := fun z => (E z-u z-p z 0)⁻¹
    have hs : Measurable newRatio := ((hE.sub hu).sub ((measurable_pi_apply 0).comp hp)).inv
    have ht : Measurable (fun z => Fin.tail (p z)) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply i.succ).comp hp
    exact (ENNReal.measurable_ofReal.comp hs.abs).mul
      (ih (fun z => Fin.tail (p z)) newRatio ht hs)

private def dirichletPoly (p : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => (X-C (p n)) * dirichletPoly p (n+1) - dirichletPoly p n

private theorem eval_dirichletPoly (p : ℕ → ℝ) (E : ℝ) (n : ℕ) :
    (dirichletPoly p n).eval E = dirichletValue p E n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [dirichletPoly,dirichletValue]
  | one => simp [dirichletPoly,dirichletValue]
  | more n ih ih' => simp [dirichletPoly,dirichletValue,ih,ih']

private theorem dirichletPoly_monic (p : ℕ → ℝ) (n : ℕ) :
    (dirichletPoly p (n+1)).Monic ∧ (dirichletPoly p (n+1)).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [dirichletPoly]
  | one => simp [dirichletPoly,monic_X_sub_C]
  | more n ih ih' =>
    let P := (X-C (p (n+1))) * dirichletPoly p (n+2)
    have hP : P.Monic := (monic_X_sub_C _).mul ih'.1
    have deg : P.natDegree = n+2 := by
      rw [show P.natDegree = _ from natDegree_mul (monic_X_sub_C _).ne_zero ih'.1.ne_zero,
        natDegree_X_sub_C,ih'.2]
      omega
    have lt : (dirichletPoly p (n+1)).natDegree < P.natDegree := by rw [ih.2,deg]; omega
    change (P - dirichletPoly p (n+1)).Monic ∧ _ = _
    exact ⟨hP.sub_of_left (degree_lt_degree lt), (natDegree_sub_eq_left_of_natDegree_lt lt).trans deg⟩

/-- All the positive-index Dirichlet values for a fixed exterior potential are
nonzero for almost every energy. Each excluded set is the root set of a monic polynomial. -/
theorem ae_dirichlet_nonzero (p : ℕ → ℝ) :
    ∀ᵐ E : ℝ, ∀ n, dirichletValue p E (n+1) ≠ 0 := by
  apply ae_all_iff.mpr
  intro n
  have hf := Polynomial.finite_setOfPred_isRoot (dirichletPoly_monic p n).1.ne_zero
  have hz : volume {E | dirichletValue p E (n+1) = 0} = 0 := by
    simpa only [Polynomial.IsRoot,eval_dirichletPoly] using hf.measure_zero (μ := volume)
  exact ae_iff.mpr (by simpa using hz)

private def quotient (p : ℕ → ℝ) (E : ℝ) (j : ℕ) : ℝ :=
  dirichletValue p E j / dirichletValue p E (j+1)

private theorem riccati_step (p : ℕ → ℝ) (E : ℝ)
    (h : ∀ n, dirichletValue p E (n+1) ≠ 0) (j : ℕ) :
    (E - quotient p E j - p j)⁻¹ = quotient p E (j+1) := by
  unfold quotient
  have h0 := h j
  have h1 := h (j+1)
  change ((E-p j)*dirichletValue p E (j+1)-dirichletValue p E j) ≠ 0 at h1
  change _ = _ / ((E-p j)*dirichletValue p E (j+1)-dirichletValue p E j)
  have eq : E - dirichletValue p E j / dirichletValue p E (j+1) - p j =
      ((E-p j)*dirichletValue p E (j+1)-dirichletValue p E j) / dirichletValue p E (j+1) := by
    field_simp
    ring
  rw [eq,inv_div]

private theorem plainRatio_block (p : ℕ → ℝ) (E : ℝ)
    (h : ∀ n, dirichletValue p E (n+1) ≠ 0) (m n : ℕ) :
    plainRatio E n (fun i => p (m+i.val)) (quotient p E m) = quotient p E (m+n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [plainRatio, Fin.val_zero, Nat.add_zero,riccati_step p E h]
    have tail : Fin.tail (fun i : Fin (n+1) => p (m+i.val)) =
        (fun i : Fin n => p ((m+1)+i.val)) := by
      funext i
      simp [Fin.tail,add_comm,add_left_comm]
    rw [tail,ih]
    congr 1
    omega

private theorem ratioPath_block (p : ℕ → ℝ) (E : ℝ)
    (h : ∀ n, dirichletValue p E (n+1) ≠ 0) (m n : ℕ) (g : ℝ → ℝ≥0∞) :
    ratioPath E g n (fun i => p (m+i.val)) (quotient p E m) =
      ENNReal.ofReal |dirichletValue p E (m+1) / dirichletValue p E (m+n+1)| *
        g (quotient p E (m+n)) := by
  induction n generalizing m with
  | zero => simp [ratioPath,div_self (h m)]
  | succ n ih =>
    simp only [ratioPath, Fin.val_zero, Nat.add_zero,riccati_step p E h]
    have tail : Fin.tail (fun i : Fin (n+1) => p (m+i.val)) =
        (fun i : Fin n => p ((m+1)+i.val)) := by
      funext i
      simp [Fin.tail,add_comm,add_left_comm]
    rw [tail,ih (m+1),← mul_assoc,← ENNReal.ofReal_mul (abs_nonneg _),← abs_mul]
    have inds : m+1+n = m+(n+1) := by omega
    rw [inds]
    congr 2
    unfold quotient
    field_simp [h]
/-- Almost-everywhere conversion of the two-ended anchored kernel into a weighted gap
and two ordinary incoming ratios. The empty exterior segments both start at ratio zero. -/
theorem ae_shooting_eq_ratioPath (left right : ℕ → ℝ) (m exterior gap : ℕ) (g : ℝ → ℝ≥0∞) :
    ∀ᵐ E : ℝ, g (anchorPotential left right m (exterior+gap) E) *
      ENNReal.ofReal |dirichletValue right E (exterior+1) /
        dirichletValue right E (exterior+gap+1)| =
      ratioPath E (fun t => g (E -
        plainRatio E m (fun i => left i.val) 0 - t)) gap
        (fun i => right (exterior+i.val)) (plainRatio E exterior (fun i => right i.val) 0) := by
  filter_upwards [ae_dirichlet_nonzero left, ae_dirichlet_nonzero right] with E hl hr
  have init (p : ℕ → ℝ) : quotient p E 0 = 0 := by simp [quotient, dirichletValue]
  have outer (p : ℕ → ℝ) (h : ∀ n, dirichletValue p E (n+1) ≠ 0) (n : ℕ) :
      plainRatio E n (fun i => p i.val) 0 = quotient p E n := by
    simpa only [Nat.zero_add, init] using plainRatio_block p E h 0 n
  rw [outer left hl,outer right hr,ratioPath_block right E hr]
  exact mul_comm _ _

end AndersonTransfer
