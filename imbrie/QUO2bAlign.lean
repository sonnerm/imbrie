import imbrie.QPDFull
import imbrie.QUGaugeBorel

/-! # QUO2bAlign · DR-O2's base-point aligned provider `rotA` and the endpoint frame bound P6

Round of 2026-12-07 20:00, item 2, row `QUO2b` (`UP_BRIEF2.md`). Log: `QU_O2B_log.md`. Design:
`handoff_DRO2.md`, finding 3. Matrix level (one matrix, one reference); the per-slice (controlled)
form and the births of the local history are in `QUO2bSlice.lean`, `QUO2bRun.lean`.

**Construction** (`rotA R A`, `A` the slice, `R` the reference rotation, rotation convention
`R A R* = diag`). `w_a` = column `a` of `R*` (`wref`); the aligned column is `P_a w_a / ‖P_a w_a‖`
with `P_a = QPDFull.projF A a` the cluster projector of `QPDFull` (`acol`, frame `Wa`); `rotA R A =
(Wa R A)*` when `A` is Hermitian and the aligned columns are orthonormal (`Good`), and the family's
`QPDFull.UFm A` otherwise. A function of `A` and `R` only.

**§1–§4: what the run copy and P3a/P3b need.**
* `rotA_mem` (unitary always); **`rotA_canon`**: canonical in EVERY case, `rotA R A · A · rotA R A* =
  diag(eigenvalues)` for every Hermitian `A` and every `R` (degenerate `A` included), the same table as
  `UFm` (`table_rotA`, from `QPDFull.UFm_canon`).
* **`rotA_of_canon`: recovery is EXACT** (equality, no phase, no simplicity): if `R` is unitary with
  `R A R* = diag(eigenvalues)`, then `rotA R A = R`. Hence **`rotA_UFm`: `rotA (UFm A) A = UFm A` for
  every matrix `A`** (the run at its own frames, `D = Dfull`), and `rotA_rule` for every canonical rule
  (`QPGauge.Canon`).
* `rotA_of_simple`: at simple spectrum with nonzero alignment columns the aligned columns are used
  (`Good`) and `rotA R A = (Wa R A)*` diagonalises `A` (`good_of_sep`).
* Gauge (`QUGCc.UFm_conj`'s analogue): `rotA_phase` (simple spectrum: `rotA R A = q · UFm A`, `q` a
  diagonal phase), **`rotA_conj`**: `rotA R' (V A V*) = q · UFm A · V*` for every unitary `V`, every
  reference `R'` (simple spectrum). With a non-canonical reference, equality holds only up to this phase.

**§5–§6: P6 as matrix lemmas.**
* `col_bound` (the column lemma, cluster form, no simplicity): for a unit `w` whose weight off the
  cluster of `λ'_a(A')` is `s < 1`, `P_a w ≠ 0` and `‖P_a w/‖P_a w‖ − w‖² = 2 − 2√(1−s) ≤ 2s`.
* `endpoint_cols` (**dimension-free, column by column**): `R` canonical for `A`, `A'` Hermitian, all
  eigenvalues of `A'` at labels `b ≠ a` at distance `≥ δ > ‖A' − A‖` from `λ_a(A)`: the aligned column
  `a` moves from `w_a` by at most `√2 ‖(A' − A) w_a‖ / δ` (endpoint sin θ via Parseval).
* `endpoint_op`: plus distinct eigenvalues of `A'`: `Good R A'` (no fallback) and
  `‖rotA R A' − R‖ ≤ √(2N) ‖A' − A‖ / δ` (`L²` operator norm, `N = |ι|`; via `opNorm_le_cols`).
  `endpoint_frob` (**dimension-free, Frobenius**): `‖rotA R A' − R‖_F² ≤ 2 ‖A' − A‖_F² / δ²`.
* **`endpoint_gap`** (the requested form): `A` Hermitian with all gaps `≥ 2g > 0`, `R` canonical for
  `A`, `A'` Hermitian: `‖rotA R A' − rotA R A‖ = ‖rotA R A' − R‖ ≤ 2 √N ‖A' − A‖ / g`. Weyl at Mathlib's
  labels from `BoundedMBL.OrderedHermitianWeyl` (`weyl`).

**The dimension factor.** In operator norm the constant is `2√N`, `N = 2^{|Q_B|}` for a birth slice:
the factor `2^{|Q_B|/2}` that `handoff_DRO2.md` feared is present in what is proved here. It enters only
through `‖·‖_op ≤ ‖·‖_F` (`opNorm_le_cols`) and `‖(A' − A) w_a‖ ≤ ‖A' − A‖_op` summed over the `N`
columns; the column form and the Frobenius form are dimension-free. A dimension-free operator-norm bound
would need a Schur-multiplier (Bhatia–Davis–McIntosh / Hilbert-type) inequality for the off-diagonal
part `(W* Δ W')_{ba}/(λ'_a − λ_b)`, not proved here.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Matrix Finset

namespace QUO2b

open QPDFull QUGaugeBorel

/-! ## 1. The aligned provider -/

section Def
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Column `a` of `R*`: `w_a i = conj (R a i)`. When `R` is a rotation with `R A R* = diag`, it is the
reference eigenvector of label `a`. -/
def wref (R : Matrix ι ι ℂ) (a : ι) : ι → ℂ := fun i => star (R a i)

/-- The Euclidean norm of a vector. -/
def vnorm (v : ι → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖

/-- The raw aligned column `P_a w_a` (`P_a = QPDFull.projF A a`, the cluster projector). -/
def acolRaw (R A : Matrix ι ι ℂ) (a : ι) : ι → ℂ := projF A a *ᵥ wref R a

/-- The aligned column, normalised (`0` if the raw column vanishes). -/
def acol (R A : Matrix ι ι ℂ) (a : ι) : ι → ℂ := ((vnorm (acolRaw R A a) : ℂ))⁻¹ • acolRaw R A a

/-- The aligned frame: column `a` is `acol R A a`. -/
def Wa (R A : Matrix ι ι ℂ) : Matrix ι ι ℂ := Matrix.of fun i a => acol R A a i

/-- The aligned columns are usable: `A` is Hermitian and the columns are orthonormal. -/
def Good (R A : Matrix ι ι ℂ) : Prop := A.IsHermitian ∧ star (Wa R A) * Wa R A = 1

/-- **The aligned provider** `rotA R A`: the rotation `(Wa R A)*` when the aligned columns are usable,
`QPDFull.UFm A` (the family's canonical diagonaliser) otherwise. -/
def rotA (R A : Matrix ι ι ℂ) : Matrix ι ι ℂ := if Good R A then star (Wa R A) else UFm A

theorem rotA_mem (R A : Matrix ι ι ℂ) : rotA R A ∈ unitaryGroup ι ℂ := by
  unfold rotA
  split_ifs with h
  · rw [mem_unitaryGroup_iff, star_star]
    exact h.2
  · exact UFm_mem A

theorem rotA_of_good {R A : Matrix ι ι ℂ} (h : Good R A) : rotA R A = star (Wa R A) := by
  unfold rotA
  rw [ite_eq_left h]

theorem rotA_of_not_good {R A : Matrix ι ι ℂ} (h : ¬ Good R A) : rotA R A = UFm A := by
  unfold rotA
  rw [ite_eq_right h]

theorem mulVec_acolRaw {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (R : Matrix ι ι ℂ) (a : ι) :
    A *ᵥ acolRaw R A a = ((eig A a : ℝ) : ℂ) • acolRaw R A a := by
  unfold acolRaw
  rw [mulVec_mulVec, mul_projF hA a, Matrix.smul_mulVec]

theorem mulVec_acol {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (R : Matrix ι ι ℂ) (a : ι) :
    A *ᵥ acol R A a = ((eig A a : ℝ) : ℂ) • acol R A a := by
  unfold acol
  rw [Matrix.mulVec_smul, mulVec_acolRaw hA, smul_comm]

theorem mul_Wa {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (R : Matrix ι ι ℂ) :
    A * Wa R A = Wa R A * diagonal (fun a => ((eig A a : ℝ) : ℂ)) := by
  ext i a
  rw [mul_diagonal]
  have h := congrFun (mulVec_acol hA R a) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [Matrix.mul_apply, Wa, Matrix.of_apply]
  rw [h, mul_comm]

/-- **The aligned provider is canonical**: for every Hermitian `A` and every reference `R`,
`rotA R A · A · (rotA R A)* = diag(eigenvalues)` (Mathlib's labelling), the same table as `UFm`. -/
theorem rotA_canon {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (R : Matrix ι ι ℂ) :
    rotA R A * A * star (rotA R A) = diagonal (fun a => (hA.eigenvalues a : ℂ)) := by
  unfold rotA
  split_ifs with h
  · rw [star_star, mul_assoc, mul_Wa hA, ← mul_assoc, h.2, one_mul, eig_of hA]
  · exact UFm_canon hA

/-- **The table does not depend on the provider**: `rotA R A` and `UFm A` write the same table. -/
theorem table_rotA {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (R : Matrix ι ι ℂ) :
    rotA R A * A * star (rotA R A) = UFm A * A * star (UFm A) := by
  rw [rotA_canon hA, UFm_canon hA]

end Def

/-! ## 2. Recovery at a canonical reference -/

section Recover
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The cluster projector fixes the eigenspace**: `A x = λ_a x` gives `P_a x = x` (every factor
fixes `x`; no Hermiticity needed). -/
theorem projF_mulVec_of_eig {A : Matrix ι ι ℂ} {a : ι} {x : ι → ℂ}
    (hx : A *ᵥ x = ((eig A a : ℝ) : ℂ) • x) : projF A a *ᵥ x = x := by
  unfold projF
  rw [list_map_prod_mulVec _ _ (fun _ => (1 : ℂ)) x ?_]
  · simp only [List.map_const', List.prod_replicate, one_pow, one_smul]
  · intro b _
    unfold facF
    split_ifs with hb
    · rw [one_mulVec, one_smul]
    · have hne : eig A a - eig A b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
      unfold fac
      rw [Matrix.smul_mulVec, sub_mulVec, hx, Matrix.smul_mulVec, one_mulVec, ← sub_smul, smul_smul]
      have h1 : (((eig A a - eig A b)⁻¹ : ℝ) : ℂ) * (((eig A a : ℝ) : ℂ) - ((eig A b : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one]
      rw [h1, one_smul]

/-- The columns of `R*` for a canonical `R` are eigenvectors of `A`. -/
theorem wref_eig {R A : Matrix ι ι ℂ} (hR : R ∈ unitaryGroup ι ℂ) (hA : A.IsHermitian)
    (hc : R * A * star R = diagonal (fun a => (hA.eigenvalues a : ℂ))) (a : ι) :
    A *ᵥ wref R a = ((eig A a : ℝ) : ℂ) • wref R a := by
  have hRR : star R * R = 1 := mem_unitaryGroup_iff'.1 hR
  have h1 : A * star R = star R * diagonal (fun a => (hA.eigenvalues a : ℂ)) := by
    rw [← hc]
    simp only [← Matrix.mul_assoc, hRR, Matrix.one_mul]
  funext i
  have h2 := congrFun (congrFun h1 i) a
  rw [mul_diagonal] at h2
  simp only [Matrix.mul_apply, star_apply] at h2
  simp only [mulVec, dotProduct, wref, Pi.smul_apply, smul_eq_mul, eig_of hA]
  rw [h2, mul_comm]

/-- The columns of `R*` are unit vectors. -/
theorem vnorm_wref {R : Matrix ι ι ℂ} (hR : R ∈ unitaryGroup ι ℂ) (a : ι) : vnorm (wref R a) = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hR) a) a
  rw [Matrix.mul_apply, one_apply_eq] at h
  have hs : ∑ i, ‖R a i‖ ^ 2 = 1 := by
    have h2 : (∑ i, R a i * star R i a).re = 1 := by rw [h, Complex.one_re]
    rw [Complex.re_sum] at h2
    simpa only [star_apply, re_mul_star_self] using h2
  unfold vnorm
  rw [EuclideanSpace.norm_eq]
  simp only [wref, norm_star]
  rw [hs, Real.sqrt_one]

/-- At a canonical reference the aligned frame is `R*`. -/
theorem Wa_of_canon {R A : Matrix ι ι ℂ} (hR : R ∈ unitaryGroup ι ℂ) (hA : A.IsHermitian)
    (hc : R * A * star R = diagonal (fun a => (hA.eigenvalues a : ℂ))) : Wa R A = star R := by
  ext i a
  simp only [Wa, Matrix.of_apply, star_apply]
  have e1 : acolRaw R A a = wref R a := projF_mulVec_of_eig (wref_eig hR hA hc a)
  rw [acol, e1, vnorm_wref hR a]
  simp only [wref, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, inv_one, one_mul]

/-- **Recovery, exact** (no phase, no simplicity): if `R` is a unitary with `R A R* = diag(eigenvalues)`
(e.g. the run's own rotation of the slice), the aligned provider returns `R` itself. -/
theorem rotA_of_canon {R A : Matrix ι ι ℂ} (hR : R ∈ unitaryGroup ι ℂ) (hA : A.IsHermitian)
    (hc : R * A * star R = diagonal (fun a => (hA.eigenvalues a : ℂ))) : rotA R A = R := by
  have hW := Wa_of_canon hR hA hc
  have hg : Good R A := ⟨hA, by rw [hW, star_star]; exact mem_unitaryGroup_iff.1 hR⟩
  rw [rotA_of_good hg, hW, star_star]

/-- **The run at its own frames**: `rotA (UFm A) A = UFm A` for EVERY matrix `A` (Hermitian: exact
recovery; otherwise both sides are the fallback). -/
theorem rotA_UFm (A : Matrix ι ι ℂ) : rotA (UFm A) A = UFm A := by
  by_cases hA : A.IsHermitian
  · exact rotA_of_canon (UFm_mem A) hA (UFm_canon hA)
  · exact rotA_of_not_good (fun h => hA h.1)

/-- The same for every canonical rule (`QPGauge.Canon`: `Dfull`, `Diag.spectral`, …) on a Hermitian
block. -/
theorem rotA_rule {L : ℕ} {D : PX.RS.Diag L} (hD : QPGauge.Canon D) {Q : Finset (Fin L)}
    (A : ImbrieModel.BHFibers.Block Q) (hA : A.IsHermitian) :
    rotA (D.U Q A).val A = (D.U Q A).val :=
  rotA_of_canon (D.U Q A).2 hA (hD Q A hA)

end Recover

/-! ## 3. Usable columns at separated spectrum -/

section GoodSep
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem star_dot (x y : ι → ℂ) :
    star x ⬝ᵥ y = inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

theorem toLp_acol (R A : Matrix ι ι ℂ) (a : ι) :
    (WithLp.toLp 2 (acol R A a) : EuclideanSpace ℂ ι) =
      ((‖(WithLp.toLp 2 (acolRaw R A a) : EuclideanSpace ℂ ι)‖ : ℂ))⁻¹ •
        (WithLp.toLp 2 (acolRaw R A a) : EuclideanSpace ℂ ι) := by
  rw [acol, WithLp.toLp_smul]
  rfl

theorem norm_acol {R A : Matrix ι ι ℂ} {a : ι} (h : acolRaw R A a ≠ 0) :
    ‖(WithLp.toLp 2 (acol R A a) : EuclideanSpace ℂ ι)‖ = 1 := by
  rw [toLp_acol]
  refine norm_smul_inv_norm fun h0 => h ?_
  exact (WithLp.toLp_injective 2) (h0.trans (WithLp.toLp_zero 2).symm)

/-- **Usable columns at separated spectrum**: if `A` is Hermitian, its eigenvalues are pairwise
distinct and no raw aligned column vanishes, the aligned columns are orthonormal. -/
theorem good_of_sep {R A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hsep : ∀ a b, a ≠ b → eig A a ≠ eig A b) (hne : ∀ a, acolRaw R A a ≠ 0) : Good R A := by
  refine ⟨hA, ?_⟩
  ext a b
  have e : (star (Wa R A) * Wa R A) a b = star (acol R A a) ⬝ᵥ acol R A b := by
    simp only [Matrix.mul_apply, star_apply, Wa, Matrix.of_apply, dotProduct, Pi.star_apply]
  rw [e, star_dot, Matrix.one_apply]
  split_ifs with hab
  · subst hab
    rw [inner_self_eq_norm_sq_to_K, norm_acol (hne a), RCLike.ofReal_one, one_pow]
  · refine inner_eq_zero_of_Eig hA (hsep a b hab) ?_ ?_
    · rw [mem_Eig]
      exact mulVec_acol hA R a
    · rw [mem_Eig]
      exact mulVec_acol hA R b

/-- **The aligned provider diagonalises `A` with the aligned columns** when `A` is Hermitian with
simple spectrum and no alignment column vanishes: `rotA R A = (Wa R A)*`, and the columns of
`Wa R A` are the normalised `P_a w_a`. -/
theorem rotA_of_simple {R A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hinj : Function.Injective hA.eigenvalues) (hne : ∀ a, acolRaw R A a ≠ 0) :
    Good R A ∧ rotA R A = star (Wa R A) := by
  have hsep : ∀ a b, a ≠ b → eig A a ≠ eig A b := by
    intro a b hab h
    rw [eig_of hA] at h
    exact hab (hinj h)
  have hg := good_of_sep hA hsep hne
  exact ⟨hg, rotA_of_good hg⟩

end GoodSep

/-! ## 4. Gauge facts (what P3b needs) -/

section Gauge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two unitaries that send a Hermitian matrix with simple spectrum to the same diagonal differ by
diagonal phases. -/
theorem canon_phase {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hinj : Function.Injective hA.eigenvalues)
    (U U' : unitaryGroup ι ℂ)
    (h : U.val * A * star U.val = diagonal (fun a => (hA.eigenvalues a : ℂ)))
    (h' : U'.val * A * star U'.val = diagonal (fun a => (hA.eigenvalues a : ℂ))) :
    ∃ q : QPGauge.Phase ι, U'.val = q.U.val * U.val := by
  have hd : (U' * star U).val.IsDiag :=
    QPGauge.isDiag_of_comm_diagonal hinj (QPGauge.frame_comm U U' h h')
  refine ⟨QPGauge.Phase.ofDiag _ hd, ?_⟩
  rw [QPGauge.Phase.ofDiag_U]
  show U'.val = U'.val * star U.val * U.val
  rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]

/-- **At simple spectrum the aligned provider is `UFm` up to diagonal phases** (any reference). -/
theorem rotA_phase {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hinj : Function.Injective hA.eigenvalues)
    (R : Matrix ι ι ℂ) : ∃ q : QPGauge.Phase ι, rotA R A = q.U.val * UFm A :=
  canon_phase hA hinj ⟨UFm A, UFm_mem A⟩ ⟨rotA R A, rotA_mem R A⟩ (UFm_canon hA) (rotA_canon hA R)

/-- **Gauge covariance of the aligned provider** (the analogue of `QUGCc.UFm_conj` and of
`QPGauge.block_gauge`, for every reference `R'`): at simple spectrum,
`rotA R' (V A V*) = q · UFm A · V*` for a diagonal phase `q`. -/
theorem rotA_conj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hinj : Function.Injective hA.eigenvalues)
    (V : unitaryGroup ι ℂ) (R' : Matrix ι ι ℂ) :
    ∃ q : QPGauge.Phase ι, rotA R' (V.val * A * star V.val) = q.U.val * UFm A * star V.val := by
  have hA' : (V.val * A * star V.val).IsHermitian := QPGauge.cj_isHermitian V hA
  have hev : hA'.eigenvalues = hA.eigenvalues := QPGauge.eigenvalues_cj hA V hA'
  have hinj' : Function.Injective hA'.eigenvalues := by rw [hev]; exact hinj
  set U : unitaryGroup ι ℂ := ⟨UFm A, UFm_mem A⟩ * star V with hU
  have h1 : U.val * (V.val * A * star V.val) * star U.val =
      diagonal (fun a => (hA'.eigenvalues a : ℂ)) := by
    rw [hev]
    have e1 : U.val = UFm A * star V.val := rfl
    rw [e1, star_mul, star_star]
    calc UFm A * star V.val * (V.val * A * star V.val) * (V.val * star (UFm A))
        = UFm A * (star V.val * V.val) * A * (star V.val * V.val) * star (UFm A) := by
          simp only [Matrix.mul_assoc]
      _ = UFm A * A * star (UFm A) := by
          rw [Unitary.coe_star_mul_self, Matrix.mul_one, Matrix.mul_one]
      _ = _ := UFm_canon hA
  obtain ⟨q, hq⟩ := canon_phase hA' hinj' U ⟨rotA R' _, rotA_mem _ _⟩ h1 (rotA_canon hA' R')
  refine ⟨q, ?_⟩
  have e : rotA R' (V.val * A * star V.val) = q.U.val * U.val := hq
  rw [e]
  show q.U.val * (UFm A * star V.val) = _
  rw [Matrix.mul_assoc]

end Gauge

/-! ## 5. The column lemma (sin θ for one aligned column, cluster form) -/

section Column
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coef_eq_inner {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (b : ι) (w : ι → ℂ) :
    star (hA.eigenvectorBasis b).ofLp ⬝ᵥ w =
      inner ℂ (hA.eigenvectorBasis b) (WithLp.toLp 2 w : EuclideanSpace ℂ ι) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

theorem dot_eig_eig {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (b c : ι) :
    star (hA.eigenvectorBasis b).ofLp ⬝ᵥ (hA.eigenvectorBasis c).ofLp = if b = c then 1 else 0 := by
  rw [← orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal b c,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Expansion of a vector in the eigenbasis of a Hermitian matrix. -/
theorem expand {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (w : ι → ℂ) :
    w = ∑ c, (star (hA.eigenvectorBasis c).ofLp ⬝ᵥ w) • (hA.eigenvectorBasis c).ofLp := by
  have h := congrArg WithLp.ofLp (hA.eigenvectorBasis.sum_repr' (WithLp.toLp 2 w))
  rw [WithLp.ofLp_sum] at h
  simp only [WithLp.ofLp_smul] at h
  simp only [coef_eq_inner hA]
  exact h.symm

/-- **Parseval** in the eigenbasis. -/
theorem parseval {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (w : ι → ℂ) :
    ∑ b, ‖star (hA.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  have h := hA.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 w)
  rw [EuclideanSpace.norm_sq_eq] at h
  simp only [coef_eq_inner hA]
  exact h

/-- **The coefficients of `P_a w`**: those of `w` on the cluster of `a`, `0` off it. -/
theorem coef_projF {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a b : ι) (w : ι → ℂ) :
    star (hA.eigenvectorBasis b).ofLp ⬝ᵥ (projF A a *ᵥ w) =
      if eig A b = eig A a then star (hA.eigenvectorBasis b).ofLp ⬝ᵥ w else 0 := by
  conv_lhs => rw [expand hA w]
  rw [Matrix.mulVec_sum, dotProduct_sum]
  simp only [Matrix.mulVec_smul, projF_mulVec hA, dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · split_ifs with h
    · rw [dot_eig_eig, ite_eq_left rfl, mul_one]
    · rw [dotProduct_zero, mul_zero]
  · intro c _ hcb
    split_ifs
    · rw [dot_eig_eig, ite_eq_right (Ne.symm hcb), mul_zero]
    · rw [dotProduct_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- **`⟨w, P_a w⟩`** is the weight of `w` on the cluster of `a`. -/
theorem dot_projF {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ι) (w : ι → ℂ) :
    star w ⬝ᵥ (projF A a *ᵥ w) =
      ((∑ b ∈ univ.filter (fun b => eig A b = eig A a),
        ‖star (hA.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
  have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 w : EuclideanSpace ℂ ι)
    (WithLp.toLp 2 (projF A a *ᵥ w))
  rw [← star_dot] at h
  rw [← h, Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← inner_conj_symm, ← coef_eq_inner hA, ← coef_eq_inner hA, coef_projF hA]
  split_ifs
  · rw [Complex.conj_mul', Complex.ofReal_pow, sq]
  · rw [mul_zero, Complex.ofReal_zero]

/-- **The weight of `P_a w`**: `‖P_a w‖² = Σ_{b in the cluster} |⟨v_b, w⟩|²`. -/
theorem normSq_projF {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a : ι) (w : ι → ℂ) :
    ∑ i, ‖(projF A a *ᵥ w) i‖ ^ 2 =
      ∑ b ∈ univ.filter (fun b => eig A b = eig A a),
        ‖star (hA.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2 := by
  rw [← parseval hA, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coef_projF hA]
  split_ifs
  · rfl
  · rw [norm_zero, zero_pow two_ne_zero]

/-- **The column lemma.** Let `A'` be Hermitian, `w` a unit vector and `s` the weight of `w` off the
cluster of `λ'_a` (in the eigenbasis of `A'`). If `s < 1`, then `P_a w ≠ 0` and the normalised
`P_a w / ‖P_a w‖` is within `√(2s)` of `w`: `‖P_a w/‖P_a w‖ − w‖² = 2 − 2√(1 − s) ≤ 2s`. -/
theorem col_bound {A' : Matrix ι ι ℂ} (hA' : A'.IsHermitian) (a : ι) (w : ι → ℂ)
    (hw : ∑ i, ‖w i‖ ^ 2 = 1)
    (hs : ∑ b ∈ univ.filter (fun b => ¬ eig A' b = eig A' a),
        ‖star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2 < 1) :
    projF A' a *ᵥ w ≠ 0 ∧
      ∑ i, ‖((vnorm (projF A' a *ᵥ w) : ℂ))⁻¹ * (projF A' a *ᵥ w) i - w i‖ ^ 2 ≤
        2 * ∑ b ∈ univ.filter (fun b => ¬ eig A' b = eig A' a),
          ‖star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2 := by
  set u := projF A' a *ᵥ w with hu
  set s := ∑ b ∈ univ.filter (fun b => ¬ eig A' b = eig A' a),
    ‖star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2 with hs_def
  set c := ∑ b ∈ univ.filter (fun b => eig A' b = eig A' a),
    ‖star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2 with hc_def
  have hcs : c + s = 1 := by
    rw [hc_def, hs_def, Finset.sum_filter_add_sum_filter_not, parseval hA', hw]
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set x : EuclideanSpace ℂ ι := WithLp.toLp 2 w with hx
  set y : EuclideanSpace ℂ ι := WithLp.toLp 2 u with hy
  have hx2 : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact hw
  have hy2 : ‖y‖ ^ 2 = c := by
    rw [EuclideanSpace.norm_sq_eq]
    exact normSq_projF hA' a w
  have hxy : inner ℂ x y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [hy2, hx, hy, ← star_dot]
    exact dot_projF hA' a w
  have hc0 : 0 < c := by linarith
  have hyn : 0 < ‖y‖ := by
    rcases (norm_nonneg y).eq_or_lt with h | h
    · rw [← h] at hy2
      linarith
    · exact h
  have hy1 : ‖y‖ ≤ 1 := by
    have hsq : ‖y‖ ^ 2 ≤ 1 ^ 2 := by linarith
    exact le_of_sq_le_sq hsq zero_le_one
  have hu0 : u ≠ 0 := by
    intro h0
    apply hyn.ne'
    rw [hy, h0, WithLp.toLp_zero, norm_zero]
  refine ⟨hu0, ?_⟩
  have hvn : vnorm u = ‖y‖ := rfl
  have e1 : ∑ i, ‖((vnorm u : ℂ))⁻¹ * u i - w i‖ ^ 2 = ‖x - ((‖y‖ : ℂ))⁻¹ • y‖ ^ 2 := by
    rw [← norm_neg, neg_sub, EuclideanSpace.norm_sq_eq, hvn]
    rfl
  have e2 : ‖((‖y‖ : ℂ))⁻¹ • y‖ = 1 := norm_smul_inv_norm (by
    intro h0
    rw [h0, norm_zero] at hyn
    exact lt_irrefl _ hyn)
  have e3 : RCLike.re (inner ℂ x (((‖y‖ : ℂ))⁻¹ • y)) = ‖y‖ := by
    rw [inner_smul_right, hxy, RCLike.re_to_complex]
    have : ((‖y‖ : ℂ))⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ) = ((‖y‖ : ℝ) : ℂ) := by
      rw [sq, Complex.ofReal_mul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hyn.ne')]
    rw [this, Complex.ofReal_re]
  rw [e1, norm_sub_sq (𝕜 := ℂ), hx2, e2, e3]
  have hyle : ‖y‖ ^ 2 ≤ ‖y‖ := by
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg y) hy1
  linarith

end Column

/-! ## 6. P6, the endpoint frame bound, as matrix lemmas -/

section Endpoint
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_sq_mulVec_le (M : Matrix ι ι ℂ) (w : ι → ℂ) :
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

/-- The `L²` operator norm is at most the Frobenius norm (square root of the sum of the squared
moduli of the entries, here summed column by column). -/
theorem opNorm_le_cols (X : Matrix ι ι ℂ) : ‖X‖ ≤ Real.sqrt (∑ a, ∑ i, ‖X i a‖ ^ 2) := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  have hv : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X v‖ ^ 2 ≤
      (∑ a, ∑ i, ‖X i a‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM]
    have key : ∀ i, ‖(X *ᵥ v.ofLp) i‖ ^ 2 ≤ (∑ a, ‖X i a‖ ^ 2) * ∑ a, ‖v.ofLp a‖ ^ 2 := by
      intro i
      have h1 : ‖(X *ᵥ v.ofLp) i‖ ≤ ∑ a, ‖X i a‖ * ‖v.ofLp a‖ := by
        simp only [mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
      calc ‖(X *ᵥ v.ofLp) i‖ ^ 2 ≤ (∑ a, ‖X i a‖ * ‖v.ofLp a‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    calc ∑ i, ‖(X *ᵥ v.ofLp) i‖ ^ 2 ≤ ∑ i, (∑ a, ‖X i a‖ ^ 2) * ∑ a, ‖v.ofLp a‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => key i
      _ = (∑ a, ∑ i, ‖X i a‖ ^ 2) * ∑ a, ‖v.ofLp a‖ ^ 2 := by
          rw [← Finset.sum_mul, Finset.sum_comm]
  have h0 : 0 ≤ Real.sqrt (∑ a, ∑ i, ‖X i a‖ ^ 2) * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) h0, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact hv

/-- A unitary matrix has `L²` operator norm at most `1`. -/
theorem norm_unitary_le {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU] at h
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hsq : ‖U‖ ^ 2 ≤ 1 ^ 2 := by rw [sq, one_pow, ← h]; exact h1
  exact le_of_sq_le_sq hsq zero_le_one

/-- **Weyl at Mathlib's labels** (`BoundedMBL.OrderedHermitianWeyl`). -/
theorem weyl {A A' : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA' : A'.IsHermitian) (b : ι) :
    |hA'.eigenvalues b - hA.eigenvalues b| ≤ ‖A' - A‖ := by
  have h := BoundedMBL.OrderedHermitianWeyl.shifted_sub_le hA' hA 0 b
  simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using h

/-- **The endpoint bound, column by column (dimension-free).** `A` Hermitian with a canonical
unitary `R` (`R A R* = diag(eigenvalues)`), `A'` Hermitian, and every eigenvalue of `A'` of a label
`b ≠ a` at distance `≥ δ > ‖A' − A‖` from `λ_a(A)`: then the raw aligned column of `a` does not
vanish, and column `a` of the aligned frame moves from `w_a` (column `a` of `R*`) by at most
`√2 ‖(A' − A) w_a‖ / δ`. -/
theorem endpoint_cols {A A' R : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    (hR : R ∈ unitaryGroup ι ℂ) (hc : R * A * star R = diagonal (fun a => (hA.eigenvalues a : ℂ)))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ a b, a ≠ b → δ ≤ |hA'.eigenvalues b - hA.eigenvalues a|)
    (hd : ‖A' - A‖ < δ) (a : ι) :
    acolRaw R A' a ≠ 0 ∧
      ∑ i, ‖acol R A' a i - wref R a i‖ ^ 2 ≤
        2 * (∑ i, ‖((A' - A) *ᵥ wref R a) i‖ ^ 2) / δ ^ 2 := by
  set w := wref R a with hw_def
  have hw : ∑ i, ‖w i‖ ^ 2 = 1 := by
    have h := vnorm_wref hR a
    unfold vnorm at h
    have h2 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 w : EuclideanSpace ℂ ι)
    rw [h, one_pow] at h2
    exact h2.symm
  have heig : A *ᵥ w = ((hA.eigenvalues a : ℝ) : ℂ) • w := by
    rw [hw_def, wref_eig hR hA hc a, eig_of hA]
  have hgap : ∀ b, hA'.eigenvalues b ≠ hA'.eigenvalues a →
      δ ≤ |hA'.eigenvalues b - hA.eigenvalues a| := by
    intro b hb
    exact hδ a b fun h => hb (by rw [h])
  have hsin : δ ^ 2 * ∑ b ∈ univ.filter (fun b => hA'.eigenvalues b ≠ hA'.eigenvalues a),
      ‖star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2 ≤ ∑ i, ‖((A' - A) *ᵥ w) i‖ ^ 2 := by
    have hw_coef : ∀ b, star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ ((A' - A) *ᵥ w) =
        ((hA'.eigenvalues b : ℂ) - (hA.eigenvalues a : ℂ)) *
          (star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ w) := by
      intro b
      have hcoef : star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ (A' *ᵥ w) =
          (hA'.eigenvalues b : ℂ) * (star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ w) := by
        rw [dotProduct_mulVec]
        have h1 : star (hA'.eigenvectorBasis b).ofLp ᵥ* A' =
            star (A' *ᵥ (hA'.eigenvectorBasis b).ofLp) := by
          rw [star_mulVec, hA'.eq]
        rw [h1]
        change star (A' *ᵥ ⇑(hA'.eigenvectorBasis b)) ⬝ᵥ w = _
        rw [hA'.mulVec_eigenvectorBasis b, star_smul, smul_dotProduct, star_trivial, Complex.real_smul]
      rw [sub_mulVec, heig, dotProduct_sub, hcoef, dotProduct_smul, smul_eq_mul, sub_mul]
    rw [← parseval hA', Finset.mul_sum]
    calc ∑ b ∈ univ.filter (fun b => hA'.eigenvalues b ≠ hA'.eigenvalues a),
          δ ^ 2 * ‖star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2
        ≤ ∑ b ∈ univ.filter (fun b => hA'.eigenvalues b ≠ hA'.eigenvalues a),
          ‖star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ ((A' - A) *ᵥ w)‖ ^ 2 := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [hw_coef, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hδ0.le (hgap b (Finset.mem_filter.1 hb).2) 2) (sq_nonneg _)
      _ ≤ ∑ b, ‖star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ ((A' - A) *ᵥ w)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  set n2 := ∑ i, ‖((A' - A) *ᵥ w) i‖ ^ 2 with hn2
  have hn2le : n2 ≤ ‖A' - A‖ ^ 2 := by
    have h := sum_sq_mulVec_le (A' - A) w
    rw [hw, mul_one] at h
    exact h
  have hn2lt : n2 < δ ^ 2 := lt_of_le_of_lt hn2le (pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero)
  set S := ∑ b ∈ univ.filter (fun b => ¬ eig A' b = eig A' a),
    ‖star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2 with hS
  have hSeq : S = ∑ b ∈ univ.filter (fun b => hA'.eigenvalues b ≠ hA'.eigenvalues a),
      ‖star (hA'.eigenvectorBasis b).ofLp ⬝ᵥ w‖ ^ 2 := by
    rw [hS, eig_of hA']
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ0 2
  have hSle : S ≤ n2 / δ ^ 2 := by
    rw [le_div_iff₀ hδ2, mul_comm, hSeq]
    exact hsin
  have hS1 : S < 1 := by
    calc S ≤ n2 / δ ^ 2 := hSle
      _ < 1 := by rw [div_lt_one hδ2]; exact hn2lt
  obtain ⟨hne, hb⟩ := col_bound hA' a w hw hS1
  refine ⟨hne, ?_⟩
  have e : ∀ i, acol R A' a i = ((vnorm (projF A' a *ᵥ w) : ℂ))⁻¹ * (projF A' a *ᵥ w) i := by
    intro i
    rfl
  simp only [e]
  calc _ ≤ 2 * S := hb
    _ ≤ 2 * (n2 / δ ^ 2) := by linarith
    _ = 2 * n2 / δ ^ 2 := (mul_div_assoc 2 n2 (δ ^ 2)).symm

/-- **P6, general form.** Under the hypotheses of `endpoint_cols` and pairwise distinct eigenvalues
of `A'`, the aligned columns are usable at `A'` (`Good R A'`, so `rotA R A' = (Wa R A')*`, no
fallback), and `‖rotA R A' − R‖ ≤ √(2N) ‖A' − A‖ / δ` in the `L²` operator norm, `N = |ι|`. -/
theorem endpoint_op {A A' R : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    (hR : R ∈ unitaryGroup ι ℂ) (hc : R * A * star R = diagonal (fun a => (hA.eigenvalues a : ℂ)))
    {δ : ℝ} (hδ0 : 0 < δ) (hsep : ∀ a b, a ≠ b → hA'.eigenvalues a ≠ hA'.eigenvalues b)
    (hδ : ∀ a b, a ≠ b → δ ≤ |hA'.eigenvalues b - hA.eigenvalues a|) (hd : ‖A' - A‖ < δ) :
    Good R A' ∧ ‖rotA R A' - R‖ ≤ Real.sqrt (2 * Fintype.card ι) * ‖A' - A‖ / δ := by
  have hcols := endpoint_cols hA hA' hR hc hδ0 hδ hd
  have hsep' : ∀ a b, a ≠ b → eig A' a ≠ eig A' b := by
    intro a b hab
    rw [eig_of hA']
    exact hsep a b hab
  have hg : Good R A' := good_of_sep hA' hsep' fun a => (hcols a).1
  refine ⟨hg, ?_⟩
  have e1 : rotA R A' - R = star (Wa R A' - star R) := by
    rw [rotA_of_good hg, star_sub, star_star]
  rw [e1, star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  have hent : ∀ a i, (Wa R A' - star R) i a = acol R A' a i - wref R a i := fun _ _ => rfl
  have hsum : ∑ a, ∑ i, ‖(Wa R A' - star R) i a‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * (2 * ‖A' - A‖ ^ 2 / δ ^ 2) := by
    have hδ2 : 0 < δ ^ 2 := pow_pos hδ0 2
    calc ∑ a, ∑ i, ‖(Wa R A' - star R) i a‖ ^ 2
        ≤ ∑ a : ι, 2 * ‖A' - A‖ ^ 2 / δ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          simp only [hent]
          refine (hcols a).2.trans ?_
          have h := sum_sq_mulVec_le (A' - A) (wref R a)
          have hw : ∑ i, ‖wref R a i‖ ^ 2 = 1 := by
            have h1 := vnorm_wref hR a
            unfold vnorm at h1
            have h2 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (wref R a) : EuclideanSpace ℂ ι)
            rw [h1, one_pow] at h2
            exact h2.symm
          rw [hw, mul_one] at h
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) hδ2.le
      _ = (Fintype.card ι : ℝ) * (2 * ‖A' - A‖ ^ 2 / δ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc ‖Wa R A' - star R‖ ≤ Real.sqrt (∑ a, ∑ i, ‖(Wa R A' - star R) i a‖ ^ 2) := opNorm_le_cols _
    _ ≤ Real.sqrt ((Fintype.card ι : ℝ) * (2 * ‖A' - A‖ ^ 2 / δ ^ 2)) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (2 * Fintype.card ι) * ‖A' - A‖ / δ := by
        have e : (Fintype.card ι : ℝ) * (2 * ‖A' - A‖ ^ 2 / δ ^ 2) =
            (2 * Fintype.card ι) * (‖A' - A‖ / δ) ^ 2 := by
          rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, mul_comm (Fintype.card ι : ℝ) 2]
        rw [e, Real.sqrt_mul (mul_nonneg zero_le_two (Nat.cast_nonneg _)),
          Real.sqrt_sq (div_nonneg (norm_nonneg _) hδ0.le), mul_div_assoc]

/-- The trivial branch: two unitaries are at operator distance at most `2`. -/
theorem norm_rotA_sub_le_two {A' R : Matrix ι ι ℂ} (hR : R ∈ unitaryGroup ι ℂ) :
    ‖rotA R A' - R‖ ≤ 2 := by
  calc ‖rotA R A' - R‖ ≤ ‖rotA R A'‖ + ‖R‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_unitary_le (rotA_mem R A')) (norm_unitary_le hR)
    _ = 2 := one_add_one_eq_two

/-- From the trivial branch to the stated form: if `g ≤ ‖A' − A‖` then `2 ≤ 2 √N ‖A' − A‖ / g` (or
both sides vanish when `ι` is empty). -/
theorem le_of_large {A A' R : Matrix ι ι ℂ} (hR : R ∈ unitaryGroup ι ℂ) {g : ℝ} (hg : 0 < g)
    (hdg : g ≤ ‖A' - A‖) :
    ‖rotA R A' - R‖ ≤ 2 * Real.sqrt (Fintype.card ι) * ‖A' - A‖ / g := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : rotA R A' - R = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (norm_nonneg _)) hg.le
  · have hN : 1 ≤ Real.sqrt (Fintype.card ι) :=
      Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)
    have hdg' : 1 ≤ ‖A' - A‖ / g := by rw [le_div_iff₀ hg]; linarith
    calc ‖rotA R A' - R‖ ≤ 2 := norm_rotA_sub_le_two hR
      _ ≤ 2 * Real.sqrt (Fintype.card ι) * (‖A' - A‖ / g) := by
          have h1 : 1 ≤ Real.sqrt (Fintype.card ι) * (‖A' - A‖ / g) :=
            one_le_mul_of_one_le_of_one_le hN hdg'
          rw [mul_assoc]
          linarith
      _ = 2 * Real.sqrt (Fintype.card ι) * ‖A' - A‖ / g := (mul_div_assoc _ _ g).symm

theorem aux_div {s t d g : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hd : 0 ≤ d) (hg : 0 < g) (hdg : d < g) :
    s * d / (2 * g - d) ≤ t * d / g := by
  have h1 : 0 < 2 * g - d := by linarith
  rw [div_le_div_iff₀ h1 hg]
  have e1 : s * d * g ≤ t * d * g :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hst hd) hg.le
  have e2 : t * d * g ≤ t * d * (2 * g - d) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hs.trans hst) hd)
    linarith
  linarith

theorem sqrt_two_mul_le (N : ℝ) : Real.sqrt (2 * N) ≤ 2 * Real.sqrt N := by
  rw [Real.sqrt_mul zero_le_two]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    linarith
  exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)

/-- **P6, the endpoint frame bound (gaps at the reference point `A`).** `A` Hermitian with every
gap `≥ 2g > 0`, `R` a canonical unitary of `A` (`R A R* = diag(eigenvalues)`, e.g. `UFm A` or the
run's own rotation), `A'` Hermitian: `‖rotA R A' − R‖ ≤ 2 √N ‖A' − A‖ / g` (`L²` operator norm,
`N = |ι|`). Here `R = rotA R A` (`rotA_of_canon`), so this is
`‖rotA R A' − rotA R A‖ ≤ 2 √N ‖A' − A‖ / g`. For `‖A' − A‖ < g` both sides use the aligned columns
(`Good R A`, `Good R A'`: no fallback) and the sharper `√(2N) ‖A' − A‖ / (2g − ‖A' − A‖)` holds
(`endpoint_op`); the dimension-free column form is `endpoint_cols`. -/
theorem endpoint_gap {A A' R : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    (hR : R ∈ unitaryGroup ι ℂ) (hc : R * A * star R = diagonal (fun a => (hA.eigenvalues a : ℂ)))
    {g : ℝ} (hg : 0 < g) (hgap : ∀ a b, a ≠ b → 2 * g ≤ |hA.eigenvalues a - hA.eigenvalues b|) :
    ‖rotA R A' - R‖ ≤ 2 * Real.sqrt (Fintype.card ι) * ‖A' - A‖ / g := by
  have hW := weyl hA hA'
  by_cases hdg : ‖A' - A‖ < g
  · have hδ0 : 0 < 2 * g - ‖A' - A‖ := by linarith
    have hsep : ∀ a b, a ≠ b → hA'.eigenvalues a ≠ hA'.eigenvalues b := by
      intro a b hab heq
      have h1 := hgap a b hab
      have h2 := hW a
      have h3 := hW b
      have t1 := abs_sub_le (hA.eigenvalues a) (hA'.eigenvalues a) (hA.eigenvalues b)
      have e : |hA'.eigenvalues a - hA.eigenvalues b| = |hA'.eigenvalues b - hA.eigenvalues b| := by
        rw [heq]
      rw [abs_sub_comm] at h2
      linarith
    have hδ : ∀ a b, a ≠ b → 2 * g - ‖A' - A‖ ≤ |hA'.eigenvalues b - hA.eigenvalues a| := by
      intro a b hab
      have h1 := hgap b a (Ne.symm hab)
      have h3 := hW b
      have t1 := abs_sub_le (hA.eigenvalues b) (hA'.eigenvalues b) (hA.eigenvalues a)
      rw [abs_sub_comm] at h3
      linarith
    obtain ⟨_, hb⟩ := endpoint_op hA hA' hR hc hδ0 hsep hδ (by linarith)
    exact hb.trans (aux_div (Real.sqrt_nonneg _) (sqrt_two_mul_le _)
      (norm_nonneg _) hg hdg)
  · exact le_of_large hR hg (not_lt.1 hdg)

/-- Unitary matrices preserve the Euclidean norm. -/
theorem sum_sq_unitary_mulVec {R : Matrix ι ι ℂ} (hR : R ∈ unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ a, ‖(R *ᵥ v) a‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  have key : ∀ u : ι → ℂ, star u ⬝ᵥ u = ((∑ a, ‖u a‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have h : star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 hR, vecMul_one]
  rw [key, key] at h
  exact_mod_cast h

/-- `Σ_a ‖M w_a‖² = ‖M R*‖_F² = ‖M‖_F²` for a unitary `R` (`w_a` the columns of `R*`). -/
theorem frob_unitary {R : Matrix ι ι ℂ} (hR : R ∈ unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    ∑ a, ∑ i, ‖(M *ᵥ wref R a) i‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ a, (M *ᵥ wref R a) i = star ((R *ᵥ fun j => star (M i j)) a) := by
    intro a
    simp only [mulVec, dotProduct, wref, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [e, norm_star]
  rw [sum_sq_unitary_mulVec hR]
  simp only [norm_star]

/-- **P6, dimension-free (Frobenius) form.** Under the hypotheses of `endpoint_op`:
`‖rotA R A' − R‖_F² ≤ 2 ‖A' − A‖_F² / δ²` (Frobenius norms written as sums of squared moduli). Row
`a` of `rotA R A' − R` is the conjugate of the aligned column's move, bounded in `endpoint_cols`. -/
theorem endpoint_frob {A A' R : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    (hR : R ∈ unitaryGroup ι ℂ) (hc : R * A * star R = diagonal (fun a => (hA.eigenvalues a : ℂ)))
    {δ : ℝ} (hδ0 : 0 < δ) (hsep : ∀ a b, a ≠ b → hA'.eigenvalues a ≠ hA'.eigenvalues b)
    (hδ : ∀ a b, a ≠ b → δ ≤ |hA'.eigenvalues b - hA.eigenvalues a|) (hd : ‖A' - A‖ < δ) :
    ∑ a, ∑ i, ‖(rotA R A' - R) a i‖ ^ 2 ≤ 2 * (∑ i, ∑ j, ‖(A' - A) i j‖ ^ 2) / δ ^ 2 := by
  obtain ⟨hg, _⟩ := endpoint_op hA hA' hR hc hδ0 hsep hδ hd
  have hcols := endpoint_cols hA hA' hR hc hδ0 hδ hd
  have hent : ∀ a i, (rotA R A' - R) a i = star (acol R A' a i - wref R a i) := by
    intro a i
    rw [rotA_of_good hg, star_sub]
    simp only [Wa, wref, Matrix.star_apply, Matrix.of_apply, Matrix.sub_apply, star_star]
  simp only [hent, norm_star]
  rw [← frob_unitary hR (A' - A), Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_le_sum fun a _ => (hcols a).2

end Endpoint

end QUO2b
