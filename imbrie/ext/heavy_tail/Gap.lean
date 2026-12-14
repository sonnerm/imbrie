import imbrie.ext.heavy_tail.Interval
import imbrie.ext.weak_link.EnsembleCuts

/-!
# Probability that an interval fails

The surrogate Hamiltonian `hamS` of an interval is, at fixed bond variables, an affine
function of the fields of the interval, and moving all fields along `2^{-(k+1)}` adds a
diagonal matrix with `2^{-n}`-separated entries. The translation trick then bounds the
probability of a level spacing below `gap n` (`law_not_SepS_le`). Together with the
probability that no interior site is frozen this bounds the probability of `fail o n`
(`law_fail_le`).
-/

open MBL Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace HeavyTail

open WeakLink (Disorder law field bondVar ensembleCutLevel unif patch intervalCoords)

variable [Site]

/-! ### Small gaps of an affine family with a diagonal direction -/

omit [Site] in
/-- For a measurable family of Hermitian matrices on the cube that changes by a multiple of
a fixed diagonal matrix with `g`-separated entries along the direction `v₀`, two eigenvalues
are closer than `γ` only on a small part of the cube. -/
theorem volume_gap_affine_le {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (Λ : (ι → ℝ) → Matrix n n ℂ) (hH : ∀ θ, (Λ θ).IsHermitian)
    (hmeas : ∀ i j, Measurable fun θ => Λ θ i j)
    (v₀ : ι → ℝ) (hv₀ : ∀ i, |v₀ i| ≤ 1) (f : n → ℝ)
    (hadd : ∀ (y : ι → ℝ) (r : ℝ),
      Λ (y + r • v₀) = Λ y + (r : ℂ) • Matrix.diagonal (fun s => ((f s : ℝ) : ℂ)))
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ θ ∈ Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1), ‖Λ θ‖ ≤ B)
    (g : ℝ) (hg : 0 < g) (hsep : ∀ s t, s ≠ t → g ≤ |f s - f t|)
    (hcard : 2 ≤ Fintype.card n) (γ : ℝ) (hγ : 0 ≤ γ) :
    volume ({θ : ι → ℝ | ∃ j k, j ≠ k ∧
        |(hH θ).eigenvalues j - (hH θ).eigenvalues k| < γ} ∩
      Set.pi Set.univ (fun _ : ι => Set.Icc (-1 : ℝ) 1)) ≤
      (4 : ℝ≥0∞) ^ Fintype.card ι *
        ENNReal.ofReal (2 * (Fintype.card n * (Fintype.card n - 1) / 2 : ℕ) *
          (((Fintype.card n : ℝ) ^ Fintype.card n *
              (2 * B) ^ (Fintype.card n * (Fintype.card n - 1) / 2 - 1) * γ) /
            g ^ (Fintype.card n * (Fintype.card n - 1) / 2)) ^
            ((1 : ℝ) / (Fintype.card n * (Fintype.card n - 1) / 2 : ℕ))) := by
  have hd : 1 ≤ Fintype.card n * (Fintype.card n - 1) / 2 :=
    Nat.div_pos (by simpa using Nat.mul_le_mul hcard (show 1 ≤ Fintype.card n - 1 by omega))
      two_pos
  have hF := WeakLink.measurable_det_Kry Λ hmeas
  have h2B : (0 : ℝ) ≤ 2 * B := mul_nonneg zero_le_two hB0
  have hNN : (0 : ℝ) ≤ (Fintype.card n : ℝ) ^ Fintype.card n :=
    pow_nonneg (Nat.cast_nonneg _) _
  have ht : 0 ≤ (Fintype.card n : ℝ) ^ Fintype.card n *
      (2 * B) ^ (Fintype.card n * (Fintype.card n - 1) / 2 - 1) * γ :=
    mul_nonneg (mul_nonneg hNN (pow_nonneg h2B _)) hγ
  refine le_trans (measure_mono ?_)
    (WeakLink.volume_cube_poly_le (fun θ => (TFIM.Kry (Λ θ) (fun _ => (1 : ℂ))).det) hF v₀ hv₀
      (Fintype.card n * (Fintype.card n - 1) / 2) hd _ _ (pow_pos hg _) ht ?_)
  · rintro θ ⟨⟨j, k, hjk, hlt⟩, hθ⟩
    refine ⟨?_, hθ⟩
    change ‖(TFIM.Kry (Λ θ) (fun _ => (1 : ℂ))).det‖ ≤ _
    refine (WeakLink.norm_det_Kry_le (Λ θ) (hH θ) j k hjk).trans ?_
    have hΛ : 2 * ‖Λ θ‖ ≤ 2 * B := by linarith [hB θ hθ]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg zero_le_two (norm_nonneg _)) hΛ _) hNN)
      hlt.le (abs_nonneg _) (mul_nonneg hNN (pow_nonneg h2B _))
  · intro y
    obtain ⟨p, hp1, hp2, hp3⟩ := WeakLink.exists_poly_det_Kry (Λ y)
      (Matrix.diagonal fun s => ((f s : ℝ) : ℂ)) (fun _ => (1 : ℂ))
    refine ⟨p, hp1, ?_, fun r => ?_⟩
    · rw [hp2]
      refine WeakLink.le_norm_det_Kry_diagonal _ g hg.le fun s t hst => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hsep s t hst
    · rw [hp3, ← hadd]

/-! ### Arithmetic -/

/-- The real number bounding the volume in `volume_gap_affine_le`, for a chain of `m` sites
(`N` configurations, norm bound `B`, separation `2^{-m}` of the diagonal direction). -/
def gapTB (N m : ℕ) (B γ : ℝ) : ℝ :=
  2 * (N * (N - 1) / 2 : ℕ) *
    (((N : ℝ) ^ N * (2 * B) ^ (N * (N - 1) / 2 - 1) * γ) /
      ((1 / 2 : ℝ) ^ m) ^ (N * (N - 1) / 2)) ^ ((1 : ℝ) / (N * (N - 1) / 2 : ℕ))

omit [Site] in
/-- The arithmetic behind the choice of `gap`. -/
theorem gapTB_le (N m P : ℕ) (hN : N = 2 ^ m) (hm : 1 ≤ m) (hP : 4 ^ m ≤ P) (K : ℝ)
    (hK : 1 ≤ K) (B : ℝ) (hB : 1 ≤ 2 * B) :
    (64 : ℝ) ^ m * gapTB N m B ((K⁻¹) ^ P) ≤ 2048 ^ m * (2 * B) * K⁻¹ := by
  unfold gapTB
  have hN2 : 2 ≤ N := by
    rw [hN]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hNN : N * N = 4 ^ m := by
    rw [hN, ← mul_pow]
    norm_num
  obtain ⟨d, hd⟩ : ∃ d, d = N * (N - 1) / 2 := ⟨_, rfl⟩
  rw [← hd]
  have h2d : 2 * d = N * (N - 1) := by
    rw [hd]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self N)
  have hNd : N ≤ 2 * d := by
    rw [h2d]
    exact Nat.le_mul_of_pos_right N (by omega)
  have hd1 : 1 ≤ d := by omega
  have h2d4 : 2 * d ≤ 4 ^ m := by
    rw [h2d, ← hNN]
    exact Nat.mul_le_mul_left N (Nat.sub_le N 1)
  have hdP : d ≤ P := by omega
  have hK0 : (0 : ℝ) < K := by linarith
  have hKi0 : (0 : ℝ) ≤ K⁻¹ := (inv_pos.2 hK0).le
  have hKi1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hB0 : (0 : ℝ) ≤ 2 * B := by linarith
  have hw : ((1 / 2 : ℝ) ^ m) ^ d = (((2 : ℝ) ^ m) ^ d)⁻¹ := by
    rw [one_div, inv_pow, inv_pow]
  have p1 : (0 : ℝ) ≤ (N : ℝ) ^ N := by positivity
  have p2 : (0 : ℝ) ≤ (2 * B) ^ (d - 1) := pow_nonneg hB0 _
  have p3 : (0 : ℝ) ≤ (K⁻¹) ^ P := pow_nonneg hKi0 _
  -- the bracket is at most a `d`-th power
  have hin : ((N : ℝ) ^ N * (2 * B) ^ (d - 1) * (K⁻¹) ^ P) /
      ((1 / 2 : ℝ) ^ m) ^ d ≤ ((N : ℝ) ^ 2 * (2 * B) * K⁻¹ * 2 ^ m) ^ d := by
    rw [hw, div_inv_eq_mul, mul_pow _ ((2 : ℝ) ^ m), mul_pow _ K⁻¹, mul_pow ((N : ℝ) ^ 2)]
    have e1 : (N : ℝ) ^ N ≤ ((N : ℝ) ^ 2) ^ d := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hNr hNd
    have e2 : (2 * B) ^ (d - 1) ≤ (2 * B) ^ d := pow_le_pow_right₀ hB (Nat.sub_le d 1)
    have e3 : (K⁻¹) ^ P ≤ (K⁻¹) ^ d := pow_le_pow_of_le_one hKi0 hKi1 hdP
    have p4 : (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ d := by positivity
    have q1 : (0 : ℝ) ≤ ((N : ℝ) ^ 2) ^ d := by positivity
    have q2 : (0 : ℝ) ≤ (2 * B) ^ d := pow_nonneg hB0 _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul e1 e2 p2 q1) e3 p3 (mul_nonneg q1 q2)) p4
  have hin0 : 0 ≤ ((N : ℝ) ^ N * (2 * B) ^ (d - 1) * (K⁻¹) ^ P) /
      ((1 / 2 : ℝ) ^ m) ^ d :=
    div_nonneg (mul_nonneg (mul_nonneg p1 p2) p3) (by positivity)
  have hbase : (0 : ℝ) ≤ (N : ℝ) ^ 2 * (2 * B) * K⁻¹ * 2 ^ m :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hB0) hKi0) (by positivity)
  have hroot : (((N : ℝ) ^ N * (2 * B) ^ (d - 1) * (K⁻¹) ^ P) /
      ((1 / 2 : ℝ) ^ m) ^ d) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (N : ℝ) ^ 2 * (2 * B) * K⁻¹ * 2 ^ m := by
    refine (Real.rpow_le_rpow hin0 hin (by positivity)).trans ?_
    rw [one_div, Real.pow_rpow_inv_natCast hbase (by omega)]
  have h2dr : 2 * (d : ℝ) ≤ 4 ^ m := by exact_mod_cast h2d4
  have hN2r : (N : ℝ) ^ 2 = 4 ^ m := by
    rw [sq]
    exact_mod_cast hNN
  have h64 : (0 : ℝ) ≤ 64 ^ m := by positivity
  calc (64 : ℝ) ^ m * (2 * (d : ℝ) *
        (((N : ℝ) ^ N * (2 * B) ^ (d - 1) * (K⁻¹) ^ P) /
          ((1 / 2 : ℝ) ^ m) ^ d) ^ ((1 : ℝ) / (d : ℝ)))
      ≤ (64 : ℝ) ^ m * (4 ^ m * ((N : ℝ) ^ 2 * (2 * B) * K⁻¹ * 2 ^ m)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h2dr hroot (Real.rpow_nonneg hin0 _) (by positivity)) h64
    _ = 2048 ^ m * (2 * B) * K⁻¹ := by
        rw [hN2r, show (2048 : ℝ) = 64 * 4 * 4 * 2 by norm_num, mul_pow, mul_pow, mul_pow]
        ring

/-! ### Measurability -/

omit [Site] in
/-- The entries of a chain with measurable parameters are measurable. -/
theorem measurable_chain_apply {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (F A B : Ω → ℕ → ℝ)
    (hF : ∀ k, Measurable fun ω => F ω k) (hA : ∀ k, Measurable fun ω => A ω k)
    (hB : ∀ k, Measurable fun ω => B ω k) (s t : Config n) :
    Measurable fun ω => chain n (F ω) (A ω) (B ω) s t := by
  have hc : ∀ g : Ω → ℝ, Measurable g → Measurable fun ω => ((g ω : ℝ) : ℂ) := fun g hg =>
    Complex.measurable_ofReal.comp hg
  unfold chain
  simp only [Matrix.sum_apply, Matrix.add_apply]
  refine Finset.measurable_fun_sum _ fun k _ => Measurable.add ?_ ?_
  · unfold siteT
    by_cases h : k < n
    · simp only [h, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul]
      exact (hc _ (hF k)).mul_const _
    · simp only [h, ↓reduceDIte, Matrix.zero_apply]
      exact measurable_const
  · unfold bondT
    by_cases h : k + 1 < n
    · simp only [h, ↓reduceDIte, siteOp_zeta, Matrix.mul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine Finset.measurable_fun_sum _ fun u _ => Measurable.mul ?_ ?_
      · exact ((hc _ (hA k)).mul_const _).add ((hc _ (hB k)).mul_const _)
      · exact ((hc _ (hA (k + 1))).mul_const _).add ((hc _ (hB (k + 1))).mul_const _)
    · simp only [h, ↓reduceDIte, Matrix.zero_apply]
      exact measurable_const

omit [Site] in
theorem measurableSet_frz_bondVar (N j : ℕ) :
    MeasurableSet {ω : Disorder | frz N (bondVar ω j)} := by
  have h : MeasurableSet ((fun ω : Disorder => ω (j, 3)) ⁻¹' {l : ℝ | frz N l}) :=
    measurableSet_preimage (measurable_pi_apply ((j, 3) : ℕ × Fin 7)) (measurableSet_frz N)
  exact h

theorem measurable_Fs (o n : ℕ) (fr : Bool) (k : ℕ) :
    Measurable fun ω : Disorder => Fs ω o n fr k := by
  unfold Fs mag
  refine Measurable.ite (MeasurableSet.const _) (measurable_pi_apply _)
    (Measurable.ite (measurableSet_frz_bondVar n (o + k)) (measurable_pi_apply _) ?_)
  exact ((measurable_pin (o + k)).comp (measurable_pi_apply ((o + k, 3) : ℕ × Fin 7))).add
    (measurable_pi_apply _)

theorem measurable_Ad (o k : ℕ) : Measurable fun ω : Disorder => Ad ω o k :=
  measurable_ca.comp (measurable_pi_apply ((o + k, 3) : ℕ × Fin 7))

theorem measurable_Bd (o n : ℕ) (fl fr : Bool) (N k : ℕ) :
    Measurable fun ω : Disorder => Bd ω o n fl fr N k := by
  unfold Bd
  refine Measurable.ite ?_ measurable_const
    (measurable_cb.comp (measurable_pi_apply ((o + k, 3) : ℕ × Fin 7)))
  exact (MeasurableSet.const _).union
    ((MeasurableSet.const _).union (measurableSet_frz_bondVar N (o + k)))

theorem measurable_hamS_apply (o n : ℕ) (fl fr : Bool) (s t : Config n) :
    Measurable fun ω : Disorder => hamS ω o n fl fr s t :=
  (measurable_chain_apply n (fun ω => Fs ω o n fr) (fun ω => Ad ω o)
    (fun ω => Bd ω o n fl fr n) (measurable_Fs o n fr) (measurable_Ad o)
    (measurable_Bd o n fl fr n) s t).add
      ((Site.background.measurable_interval o n fl fr n s t).comp
        (Measurable.of_eval fun i => measurable_pi_apply ((i,3) : ℕ × Fin 7)))

theorem measurableSet_not_SepS (o n : ℕ) (fl fr : Bool) :
    MeasurableSet {ω : Disorder | ¬ SepS ω o n fl fr} := by
  have hset : {ω : Disorder | SepS ω o n fl fr} =
      ⋂ u : Config n, ⋂ u' : Config n, ⋂ (_ : u ≠ u'),
        {ω : Disorder | gap n ≤ |(hamS_isHermitian ω o n fl fr).eigenvalues u -
          (hamS_isHermitian ω o n fl fr).eigenvalues u'|} := by
    ext ω
    simp only [Set.mem_iInter]
    exact Iff.rfl
  have hk : ∀ k : Config n,
      Measurable fun ω : Disorder => (hamS_isHermitian ω o n fl fr).eigenvalues k := fun k =>
    WeakLink.measurable_eigenvalues (fun ω => hamS ω o n fl fr)
      (fun ω => hamS_isHermitian ω o n fl fr) (measurable_hamS_apply o n fl fr) k
  have hmeas : MeasurableSet {ω : Disorder | SepS ω o n fl fr} := by
    rw [hset]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun u' =>
      MeasurableSet.iInter fun _ => measurableSet_le measurable_const ((hk u).sub (hk u')).abs
  exact hmeas.compl

/-! ### The surrogate as a function of the fields of the interval -/

theorem isingS_patch (o n : ℕ) (ω : Disorder) (θ : intervalCoords o n → ℝ) (fl fr : Bool) :
    isingS (patch (intervalCoords o n) ω θ) o n fl fr =
      chain n (Fs (patch (intervalCoords o n) ω θ) o n fr) (Ad ω o) (Bd ω o n fl fr n) := by
  unfold isingS
  refine chain_congr n (fun _ _ => rfl) (fun k _ => ?_) (fun k _ => ?_)
  · simp only [Ad, WeakLink.bondVar_patch]
  · unfold Bd
    rw [WeakLink.bondVar_patch]

open Classical in
/-- The fields of the surrogate of a patched sample. -/
theorem Fs_patch (o n : ℕ) (ω : Disorder) (θ : intervalCoords o n → ℝ) (fr : Bool) {k : ℕ}
    (hk : k < n) :
    Fs (patch (intervalCoords o n) ω θ) o n fr k =
      if k + 1 = n ∧ fr = true then
        θ ⟨(o + k, ⟨(0 : Fin 3).val, by omega⟩), WeakLink.field_mem_intervalCoords o n hk 0⟩
      else if frz n (bondVar ω (o + k)) then
        θ ⟨(o + k, ⟨(2 : Fin 3).val, by omega⟩), WeakLink.field_mem_intervalCoords o n hk 2⟩
      else pin (o + k) (bondVar ω (o + k)) +
        θ ⟨(o + k, ⟨(2 : Fin 3).val, by omega⟩), WeakLink.field_mem_intervalCoords o n hk 2⟩ := by
  unfold Fs mag
  rw [WeakLink.bondVar_patch, WeakLink.field_patch o n ω θ hk 0,
    WeakLink.field_patch o n ω θ hk 2]

/-- The diagonal entries of the direction along which the fields are moved. -/
def dirF (n : ℕ) (s : Config n) : ℝ :=
  ∑ k : Fin n, (1 / 2 : ℝ) ^ (k.val + 1) * (if s k = 1 then -1 else 1)

/-- The direction along which the fields are moved. -/
def dirV (o n : ℕ) (i : intervalCoords o n) : ℝ := (1 / 2 : ℝ) ^ (i.val.1 - o + 1)

omit [Site] in
theorem abs_dirV_le (o n : ℕ) (i : intervalCoords o n) : |dirV o n i| ≤ 1 := by
  unfold dirV
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

omit [Site] in
private theorem sep_aux (d : ℕ → ℝ) (hd : ∀ k, d k = 0 ∨ d k = 2 ∨ d k = -2) :
    ∀ m, (∃ k, k < m ∧ d k ≠ 0) →
      2 * (1 / 2 : ℝ) ^ m ≤ |∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) * d k| := by
  intro m
  induction m with
  | zero =>
    rintro ⟨k, hk, -⟩
    omega
  | succ m ih =>
    intro hex
    rw [Finset.sum_range_succ]
    have hp : (0 : ℝ) < (1 / 2) ^ m := by positivity
    have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) ^ m / 2 := by
      rw [pow_succ]
      ring
    rw [hpow]
    by_cases hA : ∃ k, k < m ∧ d k ≠ 0
    · rcases le_abs.1 (ih hA) with h2 | h2
      · rw [le_abs]
        left
        rcases hd m with h | h | h <;> rw [h] <;> linarith
      · rw [le_abs]
        right
        rcases hd m with h | h | h <;> rw [h] <;> linarith
    · have hS : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) * d k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have h0 : d k = 0 := by
          by_contra h
          exact hA ⟨k, Finset.mem_range.1 hk, h⟩
        rw [h0, mul_zero]
      have hm : d m ≠ 0 := by
        obtain ⟨k, hk, hk0⟩ := hex
        have hkm : k = m := by
          by_contra hne
          exact hA ⟨k, by omega, hk0⟩
        exact hkm ▸ hk0
      rw [hS, zero_add]
      rcases hd m with h | h | h
      · exact absurd h hm
      · rw [h, le_abs]
        left
        linarith
      · rw [h, le_abs]
        right
        linarith

omit [Site] in
theorem dirF_sep (n : ℕ) (s t : Config n) (hst : s ≠ t) :
    (1 / 2 : ℝ) ^ n ≤ |dirF n s - dirF n t| := by
  unfold dirF
  let d : ℕ → ℝ := fun k =>
    if h : k < n then
      (if s ⟨k, h⟩ = 1 then (-1 : ℝ) else 1) - (if t ⟨k, h⟩ = 1 then (-1 : ℝ) else 1)
    else 0
  have hd : ∀ k, d k = 0 ∨ d k = 2 ∨ d k = -2 := by
    intro k
    simp only [d]
    split_ifs <;> norm_num
  have hsum : (∑ k : Fin n, (1 / 2 : ℝ) ^ (k.val + 1) * (if s k = 1 then -1 else 1)) -
      (∑ k : Fin n, (1 / 2 : ℝ) ^ (k.val + 1) * (if t k = 1 then -1 else 1)) =
      ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * d k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1) * d k) n,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [d, k.isLt, ↓reduceDIte, Fin.eta]
    ring
  have hex : ∃ k, k < n ∧ d k ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hst
    refine ⟨k.val, k.isLt, ?_⟩
    have h2 : ∀ a b : Fin 2, a ≠ 1 → b ≠ 1 → a = b := by decide
    simp only [d, k.isLt, ↓reduceDIte, Fin.eta]
    by_cases hs : s k = 1 <;> by_cases ht : t k = 1
    · exact absurd (hs.trans ht.symm) hk
    · simp only [hs, ht, ↓reduceIte]
      norm_num
    · simp only [hs, ht, ↓reduceIte]
      norm_num
    · exact absurd (h2 _ _ hs ht) hk
  rw [hsum]
  have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
  linarith [sep_aux d hd n hex]

/-- Moving the fields of the interval along `dirV` adds a multiple of a diagonal matrix. -/
theorem extra_patch (o n : ℕ) (ω : Disorder) (θ : intervalCoords o n → ℝ) (fl fr : Bool) :
    extra (patch (intervalCoords o n) ω θ) o n fl fr n = extra ω o n fl fr n := by
  unfold extra
  rw [show bondVar (patch (intervalCoords o n) ω θ) = bondVar ω by
    funext i; exact WeakLink.bondVar_patch ..]

theorem hamS_patch_add (o n : ℕ) (ω : Disorder) (fl fr : Bool) (y : intervalCoords o n → ℝ)
    (r : ℝ) :
    hamS (patch (intervalCoords o n) ω (y + r • dirV o n)) o n fl fr =
      hamS (patch (intervalCoords o n) ω y) o n fl fr +
        (r : ℂ) • Matrix.diagonal (fun s : Config n => ((dirF n s : ℝ) : ℂ)) := by
  have hdiff : ∀ k, k < n →
      Fs (patch (intervalCoords o n) ω (y + r • dirV o n)) o n fr k -
        Fs (patch (intervalCoords o n) ω y) o n fr k = r * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k hk
    rw [Fs_patch o n ω _ fr hk, Fs_patch o n ω _ fr hk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dirV, Nat.add_sub_cancel_left]
    split_ifs <;> ring
  simp only [hamS, extra_patch, add_right_comm (isingS _ _ _ _ _) (extra _ _ _ _ _ _)]
  congr 1
  rw [isingS_patch, isingS_patch,
    chain_field n (Fs (patch (intervalCoords o n) ω (y + r • dirV o n)) o n fr)
      (Fs (patch (intervalCoords o n) ω y) o n fr)]
  congr 1
  have hsum : ∑ k ∈ Finset.range n,
        siteT n (fun j => Fs (patch (intervalCoords o n) ω (y + r • dirV o n)) o n fr j -
          Fs (patch (intervalCoords o n) ω y) o n fr j) k =
      ∑ k ∈ Finset.range n, siteT n (fun j => r * (1 / 2 : ℝ) ^ (j + 1)) k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [siteT, hk', ↓reduceDIte, hdiff k hk']
  rw [hsum, sum_siteT_eq_diagonal]
  ext s t
  by_cases hst : s = t
  · subst hst
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, dirF,
      Anderson.zsign]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> push_cast <;> ring
  · simp only [Matrix.diagonal_apply_ne _ hst, Matrix.smul_apply, smul_eq_mul, mul_zero]

/-- On the cube the surrogate is bounded. -/
theorem norm_hamS_patch_le (o n : ℕ) (hn : 1 ≤ n) (ω : Disorder) (fl fr : Bool)
    (θ : intervalCoords o n → ℝ) (hθ : ∀ i, |θ i| ≤ 1) (hwide : initialWidth ≤ n) :
    ‖hamS (patch (intervalCoords o n) ω θ) o n fl fr‖ ≤ (n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5) := by
  have hq : (0 : ℝ) ≤ Qb (n - 1) := Nat.cast_nonneg _
  rw [hamS, isingS_patch, extra_patch]
  have hx := Site.background.norm_interval_le (bondVar ω) o n fl fr n
  have hbnd : Site.background.bound ≤ (Qb (n-1) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hwide.trans (width_le_Qb n))
  apply (norm_add_le _ _).trans
  refine (add_le_add ?_ hx).trans (show (n : ℝ) * ((Qb (n-1) : ℝ) + 5) + n * Site.background.bound ≤ _
    by nlinarith [mul_le_mul_of_nonneg_left hbnd (Nat.cast_nonneg n)])
  refine (norm_chain_le n _ _ _ ((Qb (n - 1) : ℝ) + 1) (fun k hk => ?_) (abs_Ad_le ω o)
    (abs_Bd_le ω o n fl fr n)).trans_eq (by ring)
  rw [Fs_patch o n ω θ fr hk]
  split_ifs with h1 h2
  · exact (hθ _).trans (by linarith)
  · exact (hθ _).trans (by linarith)
  · have hp := pin_le_of_not_frz hn (o + k) h2
    have hp0 := pin_nonneg (o + k) (bondVar ω (o + k))
    have ht := abs_le.mp (hθ ⟨(o + k, ⟨(2 : Fin 3).val, by omega⟩),
      WeakLink.field_mem_intervalCoords o n hk 2⟩)
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2]

/-! ### The probability of a small gap -/

/-- Conditional gap estimate at arbitrary fixed bond variables. Only the fields are
resampled. -/
theorem resampled_SepS_le (o n : ℕ) (ω : Disorder) (fl fr : Bool) (hn : 1 ≤ n) (hwide : initialWidth ≤ n) :
    ∫⁻ v : intervalCoords o n → ℝ,
      Set.indicator {w | ¬ SepS w o n fl fr} (fun _ => (1 : ℝ≥0∞))
        (patch _ ω v) ∂(Measure.pi fun _ : intervalCoords o n => unif) ≤
      ENNReal.ofReal ((64 : ℝ) ^ n * gapTB (Fintype.card (Config n)) n
        ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) (gap n)) := by
  have hcardN : Fintype.card (Config n) = 2 ^ n := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have hcard2 : 2 ≤ Fintype.card (Config n) := by
    rw [hcardN]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hB0 : (0 : ℝ) ≤ (n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5) := by positivity
  have hγ0 : 0 ≤ gap n := (gap_pos hn).le
  have hT0 : 0 ≤ gapTB (Fintype.card (Config n)) n ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5))
      (gap n) := by
    unfold gapTB
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (div_nonneg (mul_nonneg
      (mul_nonneg (by positivity) (pow_nonneg (by positivity) _)) hγ0) (by positivity)) _)
  have hBad := measurableSet_not_SepS o n fl fr
  have h24 : (2 : ℝ≥0∞)⁻¹ * 4 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hpm : Measurable fun v : intervalCoords o n → ℝ => patch (intervalCoords o n) ω v :=
    (WeakLink.measurable_patch (intervalCoords o n)).comp
      (measurable_const.prodMk measurable_id)
  have hS : MeasurableSet {v : intervalCoords o n → ℝ |
      ¬ SepS (patch (intervalCoords o n) ω v) o n fl fr} := hpm hBad
  have hind : (fun v : intervalCoords o n → ℝ =>
      Set.indicator {ω | ¬ SepS ω o n fl fr} (fun _ => (1 : ℝ≥0∞))
        (patch (intervalCoords o n) ω v)) =
      Set.indicator {v : intervalCoords o n → ℝ |
        ¬ SepS (patch (intervalCoords o n) ω v) o n fl fr} 1 := by
    funext v
    rfl
  rw [hind, lintegral_indicator_one hS]
  have hvol := volume_gap_affine_le
    (fun v : intervalCoords o n → ℝ => hamS (patch (intervalCoords o n) ω v) o n fl fr)
    (fun v => hamS_isHermitian _ o n fl fr)
    (fun s t => (measurable_hamS_apply o n fl fr s t).comp hpm)
    (dirV o n) (abs_dirV_le o n) (dirF n) (hamS_patch_add o n ω fl fr)
    ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) hB0
    (fun θ hθ => norm_hamS_patch_le o n hn ω fl fr θ
      (fun i => abs_le.2 (hθ i (Set.mem_univ i))) hwide)
    ((1 / 2 : ℝ) ^ n) (by positivity) (dirF_sep n) hcard2 (gap n) hγ0
  have hsub : {v : intervalCoords o n → ℝ |
        ¬ SepS (patch (intervalCoords o n) ω v) o n fl fr} ∩
      Set.pi Set.univ (fun _ : intervalCoords o n => Set.Icc (-1 : ℝ) 1) ⊆
      {θ : intervalCoords o n → ℝ | ∃ j k, j ≠ k ∧
        |(hamS_isHermitian (patch (intervalCoords o n) ω θ) o n fl fr).eigenvalues j -
          (hamS_isHermitian (patch (intervalCoords o n) ω θ) o n fl fr).eigenvalues k| <
          gap n} ∩
      Set.pi Set.univ (fun _ : intervalCoords o n => Set.Icc (-1 : ℝ) 1) := by
    rintro v ⟨hv, hc⟩
    refine ⟨?_, hc⟩
    have hv' : ¬ SepS (patch (intervalCoords o n) ω v) o n fl fr := hv
    unfold SepS at hv'
    rw [not_forall] at hv'
    obtain ⟨u, hu⟩ := hv'
    rw [not_forall] at hu
    obtain ⟨u', hu'⟩ := hu
    rw [Classical.not_imp, not_le] at hu'
    exact ⟨u, u', hu'.1, hu'.2⟩
  have hcardI : Fintype.card (intervalCoords o n) ≤ 6 * n := by
    rw [Fintype.card_coe]
    exact WeakLink.card_intervalCoords_le o n
  calc (Measure.pi fun _ : intervalCoords o n => unif)
        {v | ¬ SepS (patch (intervalCoords o n) ω v) o n fl fr}
      = (2 : ℝ≥0∞)⁻¹ ^ Fintype.card (intervalCoords o n) *
          volume ({v : intervalCoords o n → ℝ |
              ¬ SepS (patch (intervalCoords o n) ω v) o n fl fr} ∩
            Set.pi Set.univ (fun _ : intervalCoords o n => Set.Icc (-1 : ℝ) 1)) := by
        rw [WeakLink.pi_unif_eq, Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ Fintype.card (intervalCoords o n) *
          ((4 : ℝ≥0∞) ^ Fintype.card (intervalCoords o n) *
            ENNReal.ofReal (gapTB (Fintype.card (Config n)) n
              ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) (gap n))) :=
        mul_le_mul_right ((measure_mono hsub).trans hvol) _
    _ = (2 : ℝ≥0∞) ^ Fintype.card (intervalCoords o n) *
          ENNReal.ofReal (gapTB (Fintype.card (Config n)) n
            ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) (gap n)) := by
        rw [← mul_assoc, ← mul_pow, h24]
    _ ≤ (2 : ℝ≥0∞) ^ (6 * n) *
          ENNReal.ofReal (gapTB (Fintype.card (Config n)) n
            ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) (gap n)) :=
        mul_le_mul_left (pow_le_pow_right₀ (by norm_num) hcardI) _
    _ = ENNReal.ofReal ((64 : ℝ) ^ n * gapTB (Fintype.card (Config n)) n
          ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) (gap n)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, pow_mul]
        norm_num

/-- The surrogate of a fixed interval has a `gap n`-separated spectrum with high
probability. -/
theorem law_not_SepS_le (o n : ℕ) (fl fr : Bool) (hn : 1 ≤ n) (hwide : initialWidth ≤ n) :
    WeakLink.law {ω | ¬ SepS ω o n fl fr} ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n / 8) := by
  have hcardN : Fintype.card (Config n) = 2 ^ n := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have hK : (1 : ℝ) ≤ gapK n := by exact_mod_cast gapK_pos hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (0 : ℝ) ≤ Qb (n - 1) := Nat.cast_nonneg _
  have hB : (1 : ℝ) ≤ 2 * ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) := by nlinarith
  have hreal : (64 : ℝ) ^ n * gapTB (Fintype.card (Config n)) n
      ((n : ℝ) * (2 * (Qb (n - 1) : ℝ) + 5)) (gap n) ≤ (1 / 2 : ℝ) ^ n / 8 :=
    (gapTB_le _ n (4 ^ n) hcardN hn le_rfl (gapK n) hK _ hB).trans (gap_prob hn)
  have hBad := measurableSet_not_SepS o n fl fr
  have hinner (ω : Disorder) := (resampled_SepS_le o n ω fl fr hn hwide).trans
    (ENNReal.ofReal_le_ofReal hreal)
  calc law {ω | ¬ SepS ω o n fl fr}
      = ∫⁻ ω, Set.indicator {ω | ¬ SepS ω o n fl fr} (fun _ => (1 : ℝ≥0∞)) ω ∂law := by
        rw [lintegral_indicator hBad, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
          Set.univ_inter, one_mul]
    _ = ∫⁻ ω, ∫⁻ v : intervalCoords o n → ℝ,
          Set.indicator {ω | ¬ SepS ω o n fl fr} (fun _ => (1 : ℝ≥0∞))
            (patch (intervalCoords o n) ω v)
          ∂(Measure.pi fun _ : intervalCoords o n => unif) ∂law :=
        WeakLink.lintegral_resample_finset _ _ (measurable_const.indicator hBad)
    _ ≤ ∫⁻ _ω, ENNReal.ofReal ((1 / 2 : ℝ) ^ n / 8) ∂law := lintegral_mono hinner
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n / 8) := by
        rw [lintegral_const, measure_univ, mul_one]

/-! ### The probability of failure -/

/-- A fixed interval fails with stretched-exponentially small probability. -/
theorem law_fail_le (o n : ℕ) (hn : 3 ≤ n) (hwide : initialWidth ≤ n) :
    WeakLink.law (fail o n) ≤ ENNReal.ofReal
      (Real.exp (-((n : ℝ) ^ (3 / 4 : ℝ)) / 6) + (1 / 2 : ℝ) ^ n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hc1 : ensembleCutLevel n ≤ 1 := by
    have := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    unfold ensembleCutLevel
    linarith
  have hc0 : 0 ≤ ensembleCutLevel n := by unfold ensembleCutLevel; positivity
  have hpow : (n : ℝ) ^ (-(1 / 4 : ℝ)) * n = (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add_one (by positivity : (n : ℝ) ≠ 0)]
    norm_num
  have hmiss := WeakLink.law_window_le (ensembleCutLevel n) (o + 1) (n - 2)
  rw [← ENNReal.ofReal_pow (by linarith)] at hmiss
  have hcount : (n : ℝ) / 3 ≤ ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  have hcost := mul_le_mul_of_nonneg_left hcount hc0
  have hb : (1 - ensembleCutLevel n) ^ (n - 2) ≤ Real.exp (-((n : ℝ) ^ (3 / 4 : ℝ)) / 6) := by
    calc
      _ ≤ (Real.exp (-(ensembleCutLevel n))) ^ (n - 2) :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        unfold ensembleCutLevel at hcost ⊢
        nlinarith only [hcost, hpow]
  have hp4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n / 8 := by positivity
  have hsub : {ω : Disorder | ∃ fl fr : Bool, ¬ SepS ω o n fl fr} ⊆
      ({ω | ¬ SepS ω o n false false} ∪ {ω | ¬ SepS ω o n false true}) ∪
        ({ω | ¬ SepS ω o n true false} ∪ {ω | ¬ SepS ω o n true true}) := by
    rintro ω ⟨fl, fr, h⟩
    rcases fl with _ | _ <;> rcases fr with _ | _
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hgap : law {ω : Disorder | ∃ fl fr : Bool, ¬ SepS ω o n fl fr} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n / 2) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add ((measure_union_le _ _).trans (add_le_add
          (law_not_SepS_le o n false false (by omega) hwide)
          (law_not_SepS_le o n false true (by omega) hwide)))
        ((measure_union_le _ _).trans (add_le_add
          (law_not_SepS_le o n true false (by omega) hwide)
          (law_not_SepS_le o n true true (by omega) hwide)))).trans_eq ?_))
    rw [← ENNReal.ofReal_add hp4 hp4, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hres : law {ω : Disorder | ∃ k, k + 1 < n ∧
      (bondVar ω (o + k), bondVar ω (o + k + 1)) ∈ Site.res n} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n / 2) := by
    have hsub' : {ω : Disorder | ∃ k, k + 1 < n ∧
        (bondVar ω (o + k), bondVar ω (o + k + 1)) ∈ Site.res n} ⊆
        ⋃ k ∈ Finset.range n,
          {ω : Disorder | (bondVar ω (o + k), bondVar ω (o + k + 1)) ∈ Site.res n} := by
      rintro ω ⟨k, hk, h⟩
      exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), h⟩
    calc _ ≤ ∑ k ∈ Finset.range n,
          law {ω : Disorder | (bondVar ω (o + k), bondVar ω (o + k + 1)) ∈ Site.res n} :=
          (measure_mono hsub').trans (measure_biUnion_finset_le ..)
      _ ≤ ∑ _k ∈ Finset.range n, ENNReal.ofReal ((1 / 2 : ℝ) ^ n / (2 * n)) :=
          Finset.sum_le_sum fun k _ => Site.law_res' n (o + k) (by omega)
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  unfold fail
  simp only [not_lt.mpr hwide, Set.ofPred_false, Set.union_empty]
  refine (measure_union_le ..).trans ((add_le_add ((measure_union_le ..).trans
    (add_le_add (hmiss.trans (ENNReal.ofReal_le_ofReal hb)) hgap)) hres).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end HeavyTail
