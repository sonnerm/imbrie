import imbrie.QUO2aRun
import imbrie.ext.bounded_mbl.OrderedHermitianWeyl

/-! # QUP4Mat · P4 at frozen frames, matrix level: the field of a free site in a frozen strong step

Round of 2026-12-07 21:00, row `QUP4` (`UP_BRIEF2.md`). Log: `QU_P4_log.md`.

Along the field coordinate `h_d` of a site `d`, the reference `D = Σ atoms` of a state contains the field atom
`h_d · Zop d` (`PX.bareTerm (.inl d)`). The **excess** of a family `A(·)` between two points `x, y` of a line
is `‖A(y) − A(x) − (y_d − x_d) · Zop d‖` (`L²` operator norm): what moves beyond the bare field term. This file
proves, at the level of matrices, how the excess passes through one strong step whose rotations are FROZEN
(constant along the line), and how the row value reads it:

* `Zop`, `slice_zop`, `zop_eq_join`: for `d ∉ Q`, `Zop d` is block diagonal over the contexts of `Q` with
  SCALAR blocks `spinSign(e_d) · 1`. Hence **`join_comm_zop`**, **`controlled_comm_zop`**, **`sRot_comm_zop`**,
  **`gates_comm_zop`**: every rotation `controlled (clip L B)` (the run's `I1OpStep.sRot`, QUO2b's aligned
  provider) commutes with `Zop d` when `d` lies outside the block `clip L B`; so does a product of them.
* **`canonTab_excess`** (a free site in a birth's cell, the canonical table of route B): for `d ∉ Q` and
  Hermitian slices, `‖canonTab Q A' − canonTab Q A − t Zop d‖ ≤ ‖A' − A − t Zop d‖` (per slice:
  `BoundedMBL.OrderedHermitianWeyl.shifted_sub_le`, the shifted Weyl inequality; `Zop d` is the scalar
  `spinSign(e_d)` on the slice `e`). **`canonTab_add_zop`**: the field of a context site enters a canonical
  table EXACTLY affinely, `canonTab Q (A + t Zop d) = canonTab Q A + t Zop d`.
* **`conj_excess`** (a table or a record conjugated by a frozen frame `T` commuting with `Zop d`):
  `‖T A' T* − T A T* − t Zop d‖ ≤ ‖A' − A − t Zop d‖`; `conj_sub_le` (records, no field part).
* **`step_excess`** (one frozen strong step on the reference, abstract index sets): unassigned atoms stay,
  each table is `canonTab` (mode `true`) or `T A_τ T*` (mode `false`) of its assigned sum; then the excess of
  the output reference is at most the sum of the excesses of the input atoms plus the changes of the assigned
  pending records: no loss, no `1/gap`.
* **`eref_read`** (the final read): for two states `X, X'` and labels `u, v`,
  `|(E_ref(X') u − E_ref(X') v − a t) − (E_ref(X) u − E_ref(X) v)| ≤ 2 ‖X'.D − X.D − t Zop d‖`,
  `a = spinSign(u_d) − spinSign(v_d)` (`norm_entry_le`: an entry is at most the operator norm). No support
  hypothesis: the read needs no `AtomSupp`.

The operator-norm helpers `sum_sq_mulVec_le`, `join_mulVec`, `norm_join_le`, `norm_slice_le`, `norm_unitary_le`
repeat QUO2b's (`QUO2bAlign`, `QUO2bSlice`, a worker of the previous wave) under this namespace, so that this
file does not depend on a file that may still change.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Matrix Finset

namespace QUP4Mat

open MBL ImbrieModel

variable {L : ℕ}

/-! ## 1. The field direction `Zop d` -/

/-- **The direction of the field coordinate `h_d`** in the reference: `diag(spinSign(s_d))` (the field atom
of the site `d` at offset `0` is `h_d · Zop d`, `PX.bareTerm (.inl d)`). -/
def Zop (d : Fin L) : Op L := diagonal fun s => ((spinSign (s d) : ℝ) : ℂ)

theorem zop_apply (d : Fin L) (x y : Config L) :
    Zop d x y = if x = y then ((spinSign (x d) : ℝ) : ℂ) else 0 := by
  unfold Zop
  rw [diagonal_apply]

theorem zop_diag (d : Fin L) (w : Config L) : Zop d w w = ((spinSign (w d) : ℝ) : ℂ) := by
  rw [zop_apply, ite_eq_left rfl]

theorem zop_herm (d : Fin L) : (Zop d).IsHermitian := by
  unfold Zop
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1
  funext s
  simp

/-- The context coordinate of a site outside `Q`. -/
theorem labels_out (Q : Finset (Fin L)) {d : Fin L} (hd : d ∉ Q) (x : Config L) :
    (BHFibers.labels Q x).2 ⟨d, hd⟩ = x d := rfl

theorem labels_symm_out (Q : Finset (Fin L)) {d : Fin L} (hd : d ∉ Q) (i : BHFibers.Inside Q)
    (e : BHFibers.Outside Q) : ((BHFibers.labels Q).symm (i, e)) d = e ⟨d, hd⟩ := by
  have h : BHFibers.labels Q ((BHFibers.labels Q).symm (i, e)) = (i, e) := Equiv.apply_symm_apply _ _
  exact (labels_out Q hd _).symm.trans (congrArg (fun p => p.2 ⟨d, hd⟩) h)

theorem labels_symm_inj (Q : Finset (Fin L)) {i j : BHFibers.Inside Q} (e : BHFibers.Outside Q)
    (h : (BHFibers.labels Q).symm (i, e) = (BHFibers.labels Q).symm (j, e)) : i = j := by
  have := (BHFibers.labels Q).symm.injective h
  exact (Prod.ext_iff.1 this).1

/-- **On a slice of `Q` (`d ∉ Q`), `Zop d` is the scalar `spinSign(e_d)`.** -/
theorem slice_zop {Q : Finset (Fin L)} {d : Fin L} (hd : d ∉ Q) (e : BHFibers.Outside Q) :
    BHFibers.slice Q (Zop d) e = ((spinSign (e ⟨d, hd⟩) : ℝ) : ℂ) • (1 : BHFibers.Block Q) := by
  ext i j
  simp only [BHFibers.slice, submatrix_apply, zop_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, labels_symm_out Q hd, mul_one]
  · have hne : (BHFibers.labels Q).symm (i, e) ≠ (BHFibers.labels Q).symm (j, e) :=
      fun h => hij (labels_symm_inj Q e h)
    rw [ite_eq_right hne, ite_eq_right hij, mul_zero]

/-- **`Zop d` is block diagonal over the contexts of `Q` (`d ∉ Q`) with scalar blocks.** -/
theorem zop_eq_join {Q : Finset (Fin L)} {d : Fin L} (hd : d ∉ Q) :
    Zop d = BHFibers.join Q
      (fun e => ((spinSign (e ⟨d, hd⟩) : ℝ) : ℂ) • (1 : BHFibers.Block Q)) := by
  ext x y
  rw [BHFibers.entry, zop_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ite_eq_left rfl, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, labels_out Q hd]
  · rw [ite_eq_right hxy]
    split_ifs with h2
    · have h1 : (BHFibers.labels Q x).1 ≠ (BHFibers.labels Q y).1 := fun h1 =>
        hxy ((BHFibers.labels Q).injective (Prod.ext h1 h2))
      simp [one_apply, h1]
    · rfl

/-! ## 2. Frames controlled on a block commute with the field direction of a site outside it -/

/-- **A block-diagonal operator over the contexts of `Q` commutes with `Zop d`, `d ∉ Q`.** -/
theorem join_comm_zop {Q : Finset (Fin L)} {d : Fin L} (hd : d ∉ Q)
    (A : BHFibers.Outside Q → BHFibers.Block Q) : Commute (BHFibers.join Q A) (Zop d) := by
  rw [zop_eq_join hd]
  show BHFibers.join Q A * BHFibers.join Q _ = BHFibers.join Q _ * BHFibers.join Q A
  rw [← BHFibers.mul_join, ← BHFibers.mul_join]
  congr 1
  funext e
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- **A controlled unitary on `Q` commutes with `Zop d`, `d ∉ Q`.** -/
theorem controlled_comm_zop {Q : Finset (Fin L)} {d : Fin L} (hd : d ∉ Q)
    (U : BHFibers.Outside Q → unitaryGroup (BHFibers.Inside Q) ℂ) :
    Commute (BHFibers.controlled Q U).val (Zop d) :=
  join_comm_zop hd _

/-- **The run's own rotation of a birth `(C, B, S)` commutes with `Zop d` when `d ∉ clip L B`**: a free site
(no core contains it) is at most a CONTROL of a birth, never a quantum site, so the rotation does not move it. -/
theorem sRot_comm_zop (P : PX.Params) (D : PX.RS.Diag L) (Z : PX.PW.GState L) (C B : PP.Iv)
    {d : Fin L} (hd : d ∉ PX.RS.clip L B) : Commute (I1OpStep.sRot P D Z C B).val (Zop d) :=
  controlled_comm_zop hd _

/-- **A product of cell rotations each commuting with `Zop d` commutes with it** (the step's `Tall`). -/
theorem gates_comm_zop (xs : List (BHComponents.Component L)) {d : Fin L}
    (h : ∀ x ∈ xs, Commute (x.2 : Op L) (Zop d)) :
    Commute ((BHComponents.gates xs : unitaryGroup (Config L) ℂ) : Op L) (Zop d) := by
  unfold BHComponents.gates
  rw [Submonoid.coe_list_prod]
  refine Commute.list_prod_left _ _ fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  exact h x hx

/-! ## 3. Operator-norm helpers (as in QUO2b's `QUO2bAlign`, `QUO2bSlice`) -/

theorem sum_sq_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (w : ι → ℂ) :
    ∑ i, ‖(M *ᵥ w) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 w)
  have h1 : ‖(EuclideanSpace.equiv ι ℂ).symm (M *ᵥ (WithLp.toLp 2 w : EuclideanSpace ℂ ι).ofLp)‖ ^ 2 =
      ∑ i, ‖(M *ᵥ w) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have h2 : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [← h1, ← h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **An entry is at most the operator norm.** -/
theorem norm_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (x y : ι) :
    ‖M x y‖ ≤ ‖M‖ := by
  have h := sum_sq_mulVec_le M (Pi.single y 1)
  have hv : ∀ i, (M *ᵥ Pi.single y (1 : ℂ)) i = M i y := by
    intro i
    simp [mulVec, dotProduct, Pi.single_apply]
  have hs : ∑ i, ‖(Pi.single y (1 : ℂ) : ι → ℂ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  simp only [hv, hs, mul_one] at h
  have h1 : ‖M x y‖ ^ 2 ≤ ‖M‖ ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun i => ‖M i y‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ x)) h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem re_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (w : ι) :
    |(M w w).re| ≤ ‖M‖ :=
  (Complex.abs_re_le_norm _).trans (norm_entry_le M w w)

/-- A unitary matrix has `L²` operator norm at most `1`. -/
theorem norm_unitary_le {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU] at h
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg U]

theorem join_mulVec (Q : Finset (Fin L)) (A : BHFibers.Outside Q → BHFibers.Block Q)
    (v : Config L → ℂ) (i : BHFibers.Inside Q) (e : BHFibers.Outside Q) :
    (BHFibers.join Q A *ᵥ v) ((BHFibers.labels Q).symm (i, e)) =
      (A e *ᵥ fun j => v ((BHFibers.labels Q).symm (j, e))) i := by
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp (BHFibers.labels Q).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single e]
  · rw [BHFibers.entry]
    simp
  · intro f _ hf
    rw [BHFibers.entry]
    simp [Ne.symm hf]
  · simp

/-- **A block-diagonal operator has operator norm at most the largest block norm.** -/
theorem norm_join_le (Q : Finset (Fin L)) (A : BHFibers.Outside Q → BHFibers.Block Q) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ e, ‖A e‖ ≤ M) : ‖BHFibers.join Q A‖ ≤ M := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM]
  rw [← Equiv.sum_comp (BHFibers.labels Q).symm (fun x => ‖(BHFibers.join Q A *ᵥ v.ofLp) x‖ ^ 2),
    ← Equiv.sum_comp (BHFibers.labels Q).symm (fun x => ‖v.ofLp x‖ ^ 2),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_comm (f := fun i e => ‖v.ofLp ((BHFibers.labels Q).symm (i, e))‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [join_mulVec]
  calc ∑ i, ‖(A e *ᵥ fun j => v.ofLp ((BHFibers.labels Q).symm (j, e))) i‖ ^ 2
      ≤ ‖A e‖ ^ 2 * ∑ i, ‖v.ofLp ((BHFibers.labels Q).symm (i, e))‖ ^ 2 := sum_sq_mulVec_le _ _
    _ ≤ M ^ 2 * ∑ i, ‖v.ofLp ((BHFibers.labels Q).symm (i, e))‖ ^ 2 := by
        gcongr
        exact h e

/-- **A slice has operator norm at most that of the operator** (it is a compression). -/
theorem norm_slice_le (Q : Finset (Fin L)) (H : Op L) (e : BHFibers.Outside Q) :
    ‖BHFibers.slice Q H e‖ ≤ ‖H‖ := by
  rw [Matrix.cstar_norm_def (BHFibers.slice Q H e)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  set u : Config L → ℂ := fun x =>
    if (BHFibers.labels Q x).2 = e then v.ofLp (BHFibers.labels Q x).1 else 0 with hu
  have hun : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Config L))‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp (BHFibers.labels Q).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single e]
    · simp [hu]
    · intro f _ hf
      simp [hu, hf]
    · simp
  have hsl : ∀ i, (BHFibers.slice Q H e *ᵥ v.ofLp) i =
      (H *ᵥ u) ((BHFibers.labels Q).symm (i, e)) := by
    intro i
    simp only [mulVec, dotProduct, BHFibers.slice, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp (BHFibers.labels Q).symm
      (fun y => H ((BHFibers.labels Q).symm (i, e)) y * u y), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single e]
    · simp [hu]
    · intro f _ hf
      simp [hu, hf]
    · simp
  have h1 : ‖Matrix.toEuclideanCLM (n := BHFibers.Inside Q) (𝕜 := ℂ) (BHFibers.slice Q H e) v‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := Config L) (𝕜 := ℂ) H (WithLp.toLp 2 u)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM]
    simp only [hsl]
    rw [← Equiv.sum_comp (BHFibers.labels Q).symm
      (fun x => ‖(H *ᵥ (WithLp.toLp 2 u : EuclideanSpace ℂ (Config L)).ofLp) x‖ ^ 2),
      Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum
      (f := fun f => ‖(H *ᵥ (WithLp.toLp 2 u : EuclideanSpace ℂ (Config L)).ofLp)
        ((BHFibers.labels Q).symm (i, f))‖ ^ 2) (fun f _ => by positivity) (Finset.mem_univ e)
  have h2 : ‖Matrix.toEuclideanCLM (n := Config L) (𝕜 := ℂ) H (WithLp.toLp 2 u)‖ ≤
      ‖H‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Config L))‖ := by
    rw [Matrix.cstar_norm_def H]
    exact ContinuousLinearMap.le_opNorm _ _
  have hn : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Config L))‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact hun
  rw [hn] at h2
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc _ ≤ ‖Matrix.toEuclideanCLM (n := Config L) (𝕜 := ℂ) H (WithLp.toLp 2 u)‖ ^ 2 := h1
    _ ≤ (‖H‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2

/-! ## 4. The excess through a table: canonical (route B, tested births) and conjugated (frozen frame) -/

/-- **The canonical table of a birth whose block misses `d`: the excess passes through.** Slice by slice,
`Zop d` is the scalar `spinSign(e_d)`, and the shifted Weyl inequality bounds every sorted eigenvalue. -/
theorem canonTab_excess {Q : Finset (Fin L)} {d : Fin L} (hd : d ∉ Q) {A A' : Op L}
    (hA : ∀ e, (BHFibers.slice Q A e).IsHermitian) (hA' : ∀ e, (BHFibers.slice Q A' e).IsHermitian)
    (t : ℝ) :
    ‖QUO2aRun.canonTab Q A' - QUO2aRun.canonTab Q A - (t : ℂ) • Zop d‖ ≤
      ‖A' - A - (t : ℂ) • Zop d‖ := by
  set c : BHFibers.Outside Q → ℝ := fun e => t * spinSign (e ⟨d, hd⟩) with hc
  have hcan : QUO2aRun.canonTab Q A' - QUO2aRun.canonTab Q A - (t : ℂ) • Zop d =
      BHFibers.join Q (fun e => diagonal fun a =>
        (((QUGaugeBorel.eig (BHFibers.slice Q A' e) a - QUGaugeBorel.eig (BHFibers.slice Q A e) a -
          c e : ℝ)) : ℂ)) := by
    rw [zop_eq_join hd]
    unfold QUO2aRun.canonTab
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, BHFibers.entry, smul_eq_mul]
    split_ifs with h
    · simp only [diagonal_apply, one_apply]
      split_ifs with h'
      · simp [hc]
      · simp
    · simp
  rw [hcan]
  refine norm_join_le Q _ (norm_nonneg _) fun e => ?_
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, QUGaugeBorel.eig_of (hA' e), QUGaugeBorel.eig_of (hA e)]
  have hw := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le (hA' e) (hA e) (c e) a
  have hs : BHFibers.slice Q A' e - BHFibers.slice Q A e - ((c e : ℝ) : ℂ) • (1 : BHFibers.Block Q) =
      BHFibers.slice Q (A' - A - (t : ℂ) • Zop d) e := by
    have hz := slice_zop hd e
    ext i j
    have hz' := congrFun (congrFun hz i) j
    simp only [BHFibers.slice, submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] at hz' ⊢
    rw [hz']
    simp only [hc, Complex.ofReal_mul]
    ring
  rw [hs] at hw
  exact hw.trans (norm_slice_le Q _ e)

/-- **The field of a context site enters a canonical table exactly affinely.** -/
theorem canonTab_add_zop {Q : Finset (Fin L)} {d : Fin L} (hd : d ∉ Q) {A : Op L} (t : ℝ)
    (hA : ∀ e, (BHFibers.slice Q A e).IsHermitian)
    (hA' : ∀ e, (BHFibers.slice Q (A + (t : ℂ) • Zop d) e).IsHermitian) :
    QUO2aRun.canonTab Q (A + (t : ℂ) • Zop d) = QUO2aRun.canonTab Q A + (t : ℂ) • Zop d := by
  have h := canonTab_excess hd hA hA' t
  rw [show A + (t : ℂ) • Zop d - A - (t : ℂ) • Zop d = 0 by abel, norm_zero] at h
  have h0 := norm_le_zero_iff.1 h
  rw [sub_sub, sub_eq_zero] at h0
  exact h0

/-- `U Zop U* = Zop` for a unitary commuting with `Zop d`. -/
theorem conj_zop {U : Op L} (hU : U ∈ unitaryGroup (Config L) ℂ) {d : Fin L}
    (hc : Commute U (Zop d)) : U * Zop d * star U = Zop d := by
  rw [hc.eq, mul_assoc, mem_unitaryGroup_iff.1 hU, mul_one]

/-- `‖U M U*‖ ≤ ‖M‖` for a unitary `U`. -/
theorem norm_conj_le {U : Op L} (hU : U ∈ unitaryGroup (Config L) ℂ) (M : Op L) :
    ‖U * M * star U‖ ≤ ‖M‖ := by
  have h1 := norm_unitary_le hU
  have h2 : ‖star U‖ ≤ 1 := norm_unitary_le (Unitary.star_mem hU)
  calc ‖U * M * star U‖ ≤ ‖U * M‖ * ‖star U‖ := norm_mul_le _ _
    _ ≤ ‖U‖ * ‖M‖ * ‖star U‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = ‖M‖ := by ring

/-- **A table or record conjugated by a frozen frame commuting with `Zop d`: the excess passes through.** -/
theorem conj_excess {U : Op L} (hU : U ∈ unitaryGroup (Config L) ℂ) {d : Fin L}
    (hc : Commute U (Zop d)) (A A' : Op L) (t : ℝ) :
    ‖U * A' * star U - U * A * star U - (t : ℂ) • Zop d‖ ≤ ‖A' - A - (t : ℂ) • Zop d‖ := by
  have e : U * (A' - A - (t : ℂ) • Zop d) * star U =
      U * A' * star U - U * A * star U - (t : ℂ) • (U * Zop d * star U) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  rw [conj_zop hU hc] at e
  rw [← e]
  exact norm_conj_le hU _

/-- Records carried by a frozen frame: `‖T g' T* − T g T*‖ ≤ ‖g' − g‖`. -/
theorem conj_sub_le {U : Op L} (hU : U ∈ unitaryGroup (Config L) ℂ) (A A' : Op L) :
    ‖U * A' * star U - U * A * star U‖ ≤ ‖A' - A‖ := by
  rw [← sub_mul, ← mul_sub]
  exact norm_conj_le hU _

/-! ## 5. One frozen strong step on the reference (abstract index sets) -/

/-- Split a sum over the fibres of an assignment `ι → Option τ`. -/
theorem sum_fibres {ι τ M : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ] [AddCommMonoid M]
    (asg : ι → Option τ) (f : ι → M) :
    ∑ i, f i = ∑ i ∈ univ.filter (fun i => asg i = none), f i +
      ∑ t, ∑ i ∈ univ.filter (fun i => asg i = some t), f i := by
  rw [← Finset.sum_fiberwise (s := univ) (g := asg) (f := f), Fintype.sum_option]

section Step
variable {ι τι : Type} [Fintype ι] [Fintype τι] [DecidableEq τι]

/-- **The assigned sum of the table `τ`**: the atoms assigned to it and its assigned pending records
(`PX.StrongData.Atab`). -/
def asum (asg : ι → Option τι) (a : ι → Op L) (p : τι → Op L) (τ : τι) : Op L :=
  ∑ i ∈ univ.filter (fun i => asg i = some τ), a i + p τ

/-- **The reference after a strong step**: the unassigned atoms and the new tables
(`PX.StrongData.out`, `QUO2aRun.outAtom`). -/
def outRef (asg : ι → Option τι) (tab : τι → Op L → Op L) (a : ι → Op L) (p : τι → Op L) : Op L :=
  ∑ i ∈ univ.filter (fun i => asg i = none), a i + ∑ τ, tab τ (asum asg a p τ)

/-- **The table of a frozen step**: canonical on its block (mode `true`, route B's tested births) or
conjugated by the frozen product frame `T` (mode `false`). -/
def frozenTab (m : τι → Bool) (Q : τι → Finset (Fin L)) (T : Op L) (τ : τι) (A : Op L) : Op L :=
  if m τ then QUO2aRun.canonTab (Q τ) A else T * A * star T

omit [Fintype τι] [DecidableEq τι] in
/-- **One table of a frozen step: the excess passes through** (canonical: `canonTab_excess`; conjugated:
`conj_excess`). -/
theorem frozenTab_excess (m : τι → Bool) (Q : τι → Finset (Fin L)) {T : Op L}
    (hT : T ∈ unitaryGroup (Config L) ℂ) {d : Fin L} (hTZ : Commute T (Zop d)) (τ : τι)
    (hQ : m τ = true → d ∉ Q τ) {A A' : Op L}
    (hH : m τ = true → ∀ e, (BHFibers.slice (Q τ) A e).IsHermitian)
    (hH' : m τ = true → ∀ e, (BHFibers.slice (Q τ) A' e).IsHermitian) (t : ℝ) :
    ‖frozenTab m Q T τ A' - frozenTab m Q T τ A - (t : ℂ) • Zop d‖ ≤ ‖A' - A - (t : ℂ) • Zop d‖ := by
  unfold frozenTab
  by_cases hm : m τ = true
  · rw [ite_eq_left hm, ite_eq_left hm]
    exact canonTab_excess (hQ hm) (hH hm) (hH' hm) t
  · rw [ite_eq_right hm, ite_eq_right hm]
    exact conj_excess hT hTZ A A' t

/-- **One strong step, on the reference: the excess passes through** (any table map whose tables pass the
excess of their assigned sums: `htab`). Atoms `a` (base point) and `a'` (moved point) with field content
`c i` (the coefficient of `Zop d`), assigned pending records `p`, `p'`: the excess of the output reference,
against the total field content, is at most the sum of the excesses of the input atoms and the changes of
the assigned pending records. -/
theorem step_excess_gen (asg : ι → Option τι) (tab : τι → Op L → Op L) {d : Fin L}
    (a a' : ι → Op L) (p p' : τι → Op L) (c : ι → ℝ)
    (htab : ∀ τ (t : ℝ), ‖tab τ (asum asg a' p' τ) - tab τ (asum asg a p τ) - (t : ℂ) • Zop d‖ ≤
      ‖asum asg a' p' τ - asum asg a p τ - (t : ℂ) • Zop d‖) :
    ‖outRef asg tab a' p' - outRef asg tab a p - ((∑ i, c i : ℝ) : ℂ) • Zop d‖ ≤
      ∑ i, ‖a' i - a i - (c i : ℂ) • Zop d‖ + ∑ τ, ‖p' τ - p τ‖ := by
  have hA : ∀ τ, ‖asum asg a' p' τ - asum asg a p τ -
      ((∑ i ∈ univ.filter (fun i => asg i = some τ), c i : ℝ) : ℂ) • Zop d‖ ≤
      ∑ i ∈ univ.filter (fun i => asg i = some τ), ‖a' i - a i - (c i : ℂ) • Zop d‖ +
        ‖p' τ - p τ‖ := by
    intro τ
    have e : asum asg a' p' τ - asum asg a p τ -
        ((∑ i ∈ univ.filter (fun i => asg i = some τ), c i : ℝ) : ℂ) • Zop d =
        ∑ i ∈ univ.filter (fun i => asg i = some τ), (a' i - a i - (c i : ℂ) • Zop d) +
          (p' τ - p τ) := by
      unfold asum
      simp only [Complex.ofReal_sum, Finset.sum_smul, Finset.sum_sub_distrib]
      abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
  have e : outRef asg tab a' p' - outRef asg tab a p - ((∑ i, c i : ℝ) : ℂ) • Zop d =
      ∑ i ∈ univ.filter (fun i => asg i = none), (a' i - a i - (c i : ℂ) • Zop d) +
        ∑ τ, (tab τ (asum asg a' p' τ) - tab τ (asum asg a p τ) -
          ((∑ i ∈ univ.filter (fun i => asg i = some τ), c i : ℝ) : ℂ) • Zop d) := by
    unfold outRef
    rw [sum_fibres asg c]
    simp only [Complex.ofReal_add, Complex.ofReal_sum, add_smul, Finset.sum_smul,
      Finset.sum_sub_distrib]
    abel
  rw [e]
  calc ‖∑ i ∈ univ.filter (fun i => asg i = none), (a' i - a i - (c i : ℂ) • Zop d) +
        ∑ τ, (tab τ (asum asg a' p' τ) - tab τ (asum asg a p τ) -
          ((∑ i ∈ univ.filter (fun i => asg i = some τ), c i : ℝ) : ℂ) • Zop d)‖
      ≤ ∑ i ∈ univ.filter (fun i => asg i = none), ‖a' i - a i - (c i : ℂ) • Zop d‖ +
        ∑ τ, ‖tab τ (asum asg a' p' τ) - tab τ (asum asg a p τ) -
          ((∑ i ∈ univ.filter (fun i => asg i = some τ), c i : ℝ) : ℂ) • Zop d‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    _ ≤ ∑ i ∈ univ.filter (fun i => asg i = none), ‖a' i - a i - (c i : ℂ) • Zop d‖ +
        ∑ τ, (∑ i ∈ univ.filter (fun i => asg i = some τ), ‖a' i - a i - (c i : ℂ) • Zop d‖ +
          ‖p' τ - p τ‖) :=
        add_le_add le_rfl (Finset.sum_le_sum fun τ _ => (htab τ _).trans (hA τ))
    _ = ∑ i, ‖a' i - a i - (c i : ℂ) • Zop d‖ + ∑ τ, ‖p' τ - p τ‖ := by
        rw [Finset.sum_add_distrib, sum_fibres asg (fun i => ‖a' i - a i - (c i : ℂ) • Zop d‖)]
        ring

/-- **One strong step at FROZEN frames, on the reference.** Canonical tables (mode `true`) on blocks that
miss `d`, with Hermitian slices; the other tables conjugated by a frozen product frame `T` that commutes
with `Zop d` (`gates_comm_zop`, `sRot_comm_zop`, `controlled_comm_zop`). Then the step does not amplify the
excess: output excess `≤ Σ_i` input atom excess `+ Σ_τ` change of the assigned pending records. -/
theorem step_excess (asg : ι → Option τι) (m : τι → Bool) (Q : τι → Finset (Fin L)) {T : Op L}
    (hT : T ∈ unitaryGroup (Config L) ℂ) {d : Fin L} (hTZ : Commute T (Zop d))
    (hQ : ∀ τ, m τ = true → d ∉ Q τ) (a a' : ι → Op L) (p p' : τι → Op L) (c : ι → ℝ)
    (hH : ∀ τ, m τ = true → ∀ e, (BHFibers.slice (Q τ) (asum asg a p τ) e).IsHermitian)
    (hH' : ∀ τ, m τ = true → ∀ e, (BHFibers.slice (Q τ) (asum asg a' p' τ) e).IsHermitian) :
    ‖outRef asg (frozenTab m Q T) a' p' - outRef asg (frozenTab m Q T) a p -
        ((∑ i, c i : ℝ) : ℂ) • Zop d‖ ≤
      ∑ i, ‖a' i - a i - (c i : ℂ) • Zop d‖ + ∑ τ, ‖p' τ - p τ‖ :=
  step_excess_gen asg _ a a' p p' c fun τ t =>
    frozenTab_excess m Q hT hTZ τ (hQ τ) (hH τ) (hH' τ) t

end Step

/-! ## 6. The final read -/

/-- **The final read.** For two states and two labels, the row value minus the field term `a t`
(`a = spinSign(u_d) − spinSign(v_d)`) moves by at most twice the excess of the reference. No support
hypothesis. -/
theorem eref_read (X X' : PX.State L) (u v : Config L) (d : Fin L) (t : ℝ) :
    |((PX.Weak.eref X' u - PX.Weak.eref X' v) - (spinSign (u d) - spinSign (v d)) * t) -
        (PX.Weak.eref X u - PX.Weak.eref X v)| ≤ 2 * ‖X'.D - X.D - (t : ℂ) • Zop d‖ := by
  set M := X'.D - X.D - (t : ℂ) • Zop d with hM
  have hw : ∀ w, (M w w).re = PX.Weak.eref X' w - PX.Weak.eref X w - t * spinSign (w d) := by
    intro w
    simp only [hM, Matrix.sub_apply, Matrix.smul_apply, zop_diag, PX.Weak.eref, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have e : ((PX.Weak.eref X' u - PX.Weak.eref X' v) - (spinSign (u d) - spinSign (v d)) * t) -
      (PX.Weak.eref X u - PX.Weak.eref X v) = (M u u).re - (M v v).re := by
    rw [hw, hw]
    ring
  rw [e]
  have ha := abs_le.mp (re_diag_le M u)
  have hb := abs_le.mp (re_diag_le M v)
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

end QUP4Mat
