import imbrie.ext.heavy_tail.Disordered

/-!
# Strong fields in arbitrary local directions

A product of spin reflections aligns the local fields. In that frame a fixed
exchange tensor gives bounded, generally inhomogeneous Pauli coefficients.
The additive uniform field variable stays independent of these coefficients.
-/

open MBL Matrix MeasureTheory
open WeakLink (Disorder field bondVar law)
noncomputable section

namespace HeavyTail

/-- Pauli operator along the direction with polar angle θ and azimuth φ. -/
def spinAlong (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sin θ * Real.cos φ : ℝ) : ℂ) • pauli 0 +
  ((Real.sin θ * Real.sin φ : ℝ) : ℂ) • pauli 1 + (Real.cos θ : ℂ) • pauli 2

private def halfAxis (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin (θ/2) * Real.cos φ, Real.sin (θ/2) * Real.sin φ, Real.cos (θ/2)]

private theorem halfAxis_sq (θ φ : ℝ) :
    halfAxis θ φ 0 ^ 2 + halfAxis θ φ 1 ^ 2 + halfAxis θ φ 2 ^ 2 = 1 := by
  simp [halfAxis, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq]

private def spin (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a, (v a : ℂ) • pauli a

private theorem star_spin (v : Fin 3 → ℝ) : star (spin v) = spin v := by
  simp [spin, star_smul, Anderson.star_pauli]

private theorem pauli_anticommutator (a b : Fin 3) :
    pauli a * pauli b + pauli b * pauli a = if a = b then (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [pauli]

private theorem spin_anticommutator (v : Fin 3 → ℝ) (a : Fin 3) :
    spin v * pauli a + pauli a * spin v = (2 * (v a : ℂ)) • 1 := by
  simp only [spin, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add, pauli_anticommutator]
  simp [smul_ite, smul_smul, mul_comm]

private theorem spin_sq {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    spin v * spin v = 1 := by
  have hs : ∑ a, (v a : ℂ) • (spin v * pauli a + pauli a * spin v) =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [spin_anticommutator, smul_smul, ← Finset.sum_smul]
    congr 1
    have hv' : (v 0 : ℂ)^2 + (v 1 : ℂ)^2 + (v 2 : ℂ)^2 = 1 := by exact_mod_cast hv
    rw [Fin.sum_univ_three]
    linear_combination 2 * hv'
  have hdouble : spin v * spin v + spin v * spin v = (2 : ℂ) • 1 := by
    convert hs using 1
    conv_lhs => lhs; rhs; unfold spin
    conv_lhs => rhs; lhs; unfold spin
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      smul_add, Finset.sum_add_distrib]
  ext i j
  have he := congrFun (congrFun hdouble i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he
  linear_combination he / 2

/-- Pauli coordinates after reflecting about the halfway direction. -/
private def mixAxis (θ φ : ℝ) (a b : Fin 3) : ℝ :=
  2 * halfAxis θ φ a * halfAxis θ φ b - if a = b then 1 else 0

private theorem spin_reflect (θ φ : ℝ) (a : Fin 3) :
    let g := spin (halfAxis θ φ)
    g * pauli a * star g = spin (mixAxis θ φ a) := by
  let v := halfAxis θ φ
  change spin v * pauli a * star (spin v) = _
  rw [star_spin, eq_sub_iff_add_eq.mpr (spin_anticommutator v a), sub_mul, smul_mul_assoc,
    one_mul, mul_assoc, spin_sq (halfAxis_sq θ φ), mul_one]
  simp [mixAxis, spin, Finset.smul_sum, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib, v, mul_assoc, ite_smul]
  apply Finset.sum_congr rfl
  intro b _
  change (2 * (halfAxis θ φ a : ℂ)) • ((halfAxis θ φ b : ℂ) • pauli b) = _
  rw [smul_smul, mul_assoc]

private theorem spin_axis (θ φ : ℝ) : spin (mixAxis θ φ 2) = spinAlong θ φ := by
  have hs : Real.sin θ = 2 * Real.sin (θ/2) * Real.cos (θ/2) := by
    convert Real.sin_two_mul (θ/2) using 1
    ring_nf
  have hc : Real.cos θ = 2 * Real.cos (θ/2)^2 - 1 := by
    convert Real.cos_two_mul (θ/2) using 1
    ring_nf
  simp only [spin, Fin.sum_univ_three, mixAxis, halfAxis, spinAlong, hs, hc]
  simp
  ring_nf

theorem star_spinAlong (θ φ : ℝ) : star (spinAlong θ φ) = spinAlong θ φ := by
  rw [← spin_axis, star_spin]

theorem spinAlong_mul_self (θ φ : ℝ) : spinAlong θ φ * spinAlong θ φ = 1 := by
  rw [← spin_axis, ← spin_reflect, star_spin]
  let g := spin (halfAxis θ φ)
  have hg : g*g = 1 := spin_sq (halfAxis_sq θ φ)
  change g * pauli 2 * g * (g * pauli 2 * g) = 1
  calc _ = g * pauli 2 * (g*g) * pauli 2 * g := by simp only [mul_assoc]
    _ = g * (pauli 2 * pauli 2) * g := by rw [hg,mul_one,mul_assoc g]
    _ = 1 := by rw [Anderson.pauli_mul_self,mul_one,hg]

private theorem mixAxis_bound (θ φ : ℝ) (a b : Fin 3) : |mixAxis θ φ a b| ≤ 3 := by
  have h (j : Fin 3) : |halfAxis θ φ j| ≤ 1 := by
    have hm {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hx (abs_nonneg y)).trans (by simpa using hy)
    fin_cases j
    · exact hm (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    · exact hm (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    · exact Real.abs_cos_le_one _
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hp := mul_le_mul (h a) (h b) (abs_nonneg _) zero_le_one
  split_ifs <;> norm_num <;> nlinarith

private theorem measurable_mixAxis {θ φ : ℝ → ℝ} (hθ : Measurable θ) (hφ : Measurable φ)
    (a b : Fin 3) : Measurable fun l => mixAxis (θ l) (φ l) a b := by
  have h (j : Fin 3) : Measurable fun l => halfAxis (θ l) (φ l) j := by
    fin_cases j <;> simp [halfAxis] <;> fun_prop
  exact ((measurable_const.mul (h a)).mul (h b)).sub measurable_const

/-- Open XYZ chain with fixed exchange constants and a site-dependent spherical
direction. Both angles can depend on the local heavy coordinate. -/
def xyzStrongHam (J : Fin 3 → ℝ) (θ φ : ℕ → ℝ → ℝ) (L : ℕ) (ω : Disorder) : Op L :=
  ∑ i : Fin L,
    (((strongPin (bondVar ω i.val) + field ω i.val 2 : ℝ) : ℂ) •
      siteOp i (spinAlong (θ i.val (bondVar ω i.val)) (φ i.val (bondVar ω i.val))) +
    ∑ a : Fin 3, (J a : ℂ) • wordOp i.val (some a, some a))

/-- The isotropic exchange is J times the sum of XX, YY and ZZ on each bond. -/
def heisenbergStrongHam (J : ℝ) := xyzStrongHam (fun _ => J)

def rotatedExchange (J : Fin 3 → ℝ) (θ φ : ℕ → ℝ → ℝ)
    (l : ℕ → ℝ) (k : ℕ) (b c : Fin 3) : ℝ :=
  ∑ a, J a * mixAxis (θ k (l k)) (φ k (l k)) a b *
    mixAxis (θ (k+1) (l (k+1))) (φ (k+1) (l (k+1))) a c

theorem abs_rotatedExchange_le (J θ φ l k b c) :
    |rotatedExchange J θ φ l k b c| ≤ ∑ a, |J a| * 3 * 3 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_mul]
  gcongr <;> exact mixAxis_bound ..

/-- Subtract the reference chain's ZZ here so that the total exchange is exactly J. -/
private def exchangeCorrection (J : Fin 3 → ℝ) (θ φ : ℕ → ℝ → ℝ)
    (l : ℕ → ℝ) (k : ℕ) : Word → ℝ
  | (some b, some c) => rotatedExchange J θ φ l k b c - if b = 2 ∧ c = 2 then 1 else 0
  | _ => 0

def exchangeBackground (J : Fin 3 → ℝ) (θ φ : ℕ → ℝ → ℝ)
    (hθ : ∀ k, Measurable (θ k)) (hφ : ∀ k, Measurable (φ k)) : Background where
  coeff := exchangeCorrection J θ φ
  measurable_coeff := by
    rintro k ⟨_ | b, _ | c⟩ <;> try exact measurable_const
    apply Measurable.sub _ measurable_const
    exact Finset.measurable_fun_sum _ fun a _ =>
      (measurable_const.mul ((measurable_mixAxis (hθ k) (hφ k) a b).comp (measurable_pi_apply k))).mul
        ((measurable_mixAxis (hθ (k+1)) (hφ (k+1)) a c).comp (measurable_pi_apply (k+1)))
  bound := 16 * ((∑ a, |J a| * 3 * 3) + 1)
  bounded := by
    intro l k
    refine (Finset.sum_le_sum (g := fun _ => (∑ a, |J a| * 3 * 3) + 1) fun w _ => ?_).trans_eq
      (by simp [Word, Fintype.card_prod]; ring)
    rcases w with ⟨_ | b, _ | c⟩ <;> simp only [exchangeCorrection, abs_zero] <;> try positivity
    apply (abs_sub _ _).trans (add_le_add (abs_rotatedExchange_le J θ φ l k b c) ?_)
    split_ifs <;> norm_num

private theorem correction_sum (J θ φ l k) (L : ℕ) :
    (∑ w : Word, (exchangeCorrection J θ φ l k w : ℂ) • wordOp (n := L) k w) =
      (∑ b, ∑ c, (rotatedExchange J θ φ l k b c : ℂ) • wordOp k (some b, some c)) -
      wordOp k (some 2, some 2) := by
  simp [Fintype.sum_prod_type, Fintype.sum_option, exchangeCorrection, sub_smul,
    Finset.sum_sub_distrib, ite_smul, ite_and]

abbrev fieldModel (D : Background) := strong (fun _ => 0) (fun _ => le_rfl) measurable_const D

private theorem full_interval (J θ φ hθ hφ) (ω : Disorder) (hn : ∀ k, bondVar ω k ≠ 0) (L : ℕ) :
    let D := exchangeBackground J θ φ hθ hφ
    @hamI (fieldModel D) ω 0 L false false 0 =
      ∑ i : Fin L, (((strongPin (bondVar ω i.val) + field ω i.val 2 : ℝ) : ℂ) • siteOp i (pauli 2) +
        ∑ b, ∑ c, (rotatedExchange J θ φ (bondVar ω) i.val b c : ℂ) • wordOp i.val (some b, some c)) := by
  let D := exchangeBackground J θ φ hθ hφ
  let _ : Site := fieldModel D
  have he : extra ω 0 L false false 0 = D.operator (bondVar ω) L := by
    simp [extra, Background.interval, Background.operator, Background.keep, Background.frozen, frz, hn]
    rfl
  change hamI ω 0 L false false 0 = _
  rw [hamI, isingI_full, he, chain, Background.operator, ← Finset.sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have ht (l : ℝ) : tilt l = 0 := by
    change (if l = 0 then (0 : ℝ) else 0) = 0
    simp
  have hca (l : ℝ) : ca l = 1 := by simp [ca, ht]
  have hcb (l : ℝ) : cb l = 0 := by simp [cb, ht]
  have hz : bondT L (fun k => ca (bondVar ω k)) (fun k => cb (bondVar ω k)) i.val =
      wordOp i.val (some 2, some 2) := by
    simp [bondT, wordOp, factor, i.isLt, hca, hcb, zeta]
  simp only [hz, siteT, i.isLt, ↓reduceDIte, Fin.eta, Background.term, zero_add]
  change _ + _ + (∑ w, (exchangeCorrection J θ φ (bondVar ω) i.val w : ℂ) • _) = _
  rw [correction_sum]
  rw [show mag ω i.val = strongPin (bondVar ω i.val) + field ω i.val 2 from rfl]
  abel

theorem exists_xyz_pauli_frame (J θ φ) (ω : Disorder) (L : ℕ) :
    ∃ R : Matrix.unitaryGroup (Config L) ℂ,
      (R : Op L) * xyzStrongHam J θ φ L ω * star (R : Op L) =
        ∑ i : Fin L, (((strongPin (bondVar ω i.val) + field ω i.val 2 : ℝ) : ℂ) • siteOp i (pauli 2) +
          ∑ b, ∑ c, (rotatedExchange J θ φ (bondVar ω) i.val b c : ℂ) • wordOp i.val (some b,some c)) ∧
      ∀ (i : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ), ∃ P',
        (R : Op L) * siteOp i P * star (R : Op L) = siteOp i P' := by
  let l := bondVar ω
  let g k := spin (halfAxis (θ k (l k)) (φ k (l k)))
  let m k := mixAxis (θ k (l k)) (φ k (l k))
  have hg k : g k * g k = 1 := spin_sq (halfAxis_sq ..)
  have hs k : star (g k) = g k := star_spin _
  obtain ⟨R, hR⟩ := exists_siteRot L g (fun k => by rw [hs, hg])
  refine ⟨R, ?_, fun i P => ⟨_, hR i P⟩⟩
  let conj (A : Op L) := (R : Op L) * A * star (R : Op L)
  have hmul (A B : Op L) : conj (A * B) = conj A * conj B := by
    have hu := Unitary.coe_star_mul_self R
    simp only [conj, mul_assoc]
    rw [← mul_assoc (star (R : Op L)), hu, one_mul]
  have hp (i : Fin L) (a : Fin 3) : conj (siteOp i (pauli a)) =
      ∑ b, (m i.val a b : ℂ) • siteOp i (pauli b) := by
    dsimp only [conj]
    rw [hR, show g i.val * pauli a * star (g i.val) = spin (m i.val a) from spin_reflect ..]
    simp only [spin, siteOp_sum, Anderson.siteOp_smul]
  have hf (i : Fin L) : conj (siteOp i (spinAlong (θ i.val (l i.val)) (φ i.val (l i.val)))) =
      siteOp i (pauli 2) := by
    dsimp only [conj]
    rw [hR, ← spin_axis, ← spin_reflect]
    change siteOp i (g i.val * (g i.val * pauli 2 * star (g i.val)) * star (g i.val)) = _
    simp only [hs, ← mul_assoc, hg, one_mul]
    rw [mul_assoc, hg, mul_one]
  have hw (i : Fin L) (a : Fin 3) : conj (wordOp i.val (some a, some a)) =
      ∑ b, ∑ c, ((m i.val a b * m (i.val+1) a c : ℝ) : ℂ) • wordOp i.val (some b, some c) := by
    by_cases h : i.val+1 < L
    · simp only [wordOp, i.isLt, h, ↓reduceDIte, Fin.eta, factor, hmul, hp,
        Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul,
        Complex.ofReal_mul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    · simp [wordOp, i.isLt, h, conj]
  rw [xyzStrongHam, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  change _ • conj (siteOp i (spinAlong (θ i.val (l i.val)) (φ i.val (l i.val)))) + _ = _
  rw [hf, Finset.mul_sum, Finset.sum_mul]
  congr 1
  simp only [mul_smul_comm, smul_mul_assoc]
  change (∑ a, (J a : ℂ) • conj (wordOp i.val (some a, some a))) = _
  simp only [hw, Finset.smul_sum, smul_smul, rotatedExchange, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_smul, mul_assoc, m, l]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem exists_xyz_frame (J θ φ hθ hφ) (ω : Disorder) (hn : ∀ k, bondVar ω k ≠ 0) (L : ℕ) :
    ∃ R : Matrix.unitaryGroup (Config L) ℂ,
      (R : Op L) * xyzStrongHam J θ φ L ω * star (R : Op L) =
        @hamI (fieldModel (exchangeBackground J θ φ hθ hφ)) ω 0 L false false 0 ∧
      ∀ (i : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ), ∃ P',
        (R : Op L) * siteOp i P * star (R : Op L) = siteOp i P' := by
  rw [full_interval J θ φ hθ hφ ω hn L]
  exact exists_xyz_pauli_frame J θ φ ω L

/-- Ensemble localization for every fixed XYZ exchange and every site-dependent pair
of measurable angles, with stretching exponent 3/4. -/
theorem xyzStrongHam_isPLIOMLocalized (J : Fin 3 → ℝ) (θ φ : ℕ → ℝ → ℝ)
    (hθ : ∀ k, Measurable (θ k)) (hφ : ∀ k, Measurable (φ k)) :
    IsPLIOMLocalized law (xyzStrongHam J θ φ) (3/4) := by
  classical
  let D := exchangeBackground J θ φ hθ hφ
  let S := fieldModel D
  have hb L (ω : Disorder) (good : WeakLink.Bounded ω ∧ ∀ k, bondVar ω k ≠ 0) :
      ∃ U : Matrix.unitaryGroup (Config L) ℂ,
        (∀ i, Commute (xyzStrongHam J θ φ L ω) (lbit U i 2)) ∧
        ∀ i a r, @clearAbove S ω L i.val r → tail U i a r ≤ 6 * (1/2 : ℝ)^r := by
    obtain ⟨R, he, hR⟩ := exists_xyz_frame J θ φ hθ hφ ω good.2 L
    exact @exists_basis_of_frame S (strong_restorable _ _ _ D) L ω good.1 _ R he hR
  let U L ω := if h : WeakLink.Bounded ω ∧ ∀ k, bondVar ω k ≠ 0 then (hb L ω h).choose else 1
  refine ⟨witnessOfBases law (fun _ _ => S) id (@initialWidth S) _ U ?_
    (fun _ => @law_fail_le S), rfl⟩
  intro L
  filter_upwards [WeakLink.ae_bounded, ae_nonzero_bondVar] with ω hbounded hn
  simpa only [U, dite_eq_left (And.intro hbounded hn), id_eq] using (hb L ω ⟨hbounded, hn⟩).choose_spec

/-- Constant Heisenberg bonds of any real strength with arbitrary local field directions. -/
theorem heisenbergStrongHam_isPLIOMLocalized (J : ℝ) (θ φ : ℕ → ℝ → ℝ)
    (hθ : ∀ k, Measurable (θ k)) (hφ : ∀ k, Measurable (φ k)) :
    IsPLIOMLocalized law (heisenbergStrongHam J θ φ) (3/4) :=
  xyzStrongHam_isPLIOMLocalized (fun _ => J) θ φ hθ hφ

end HeavyTail
