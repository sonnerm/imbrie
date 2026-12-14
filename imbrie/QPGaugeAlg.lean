import imbrie.RPStep

/-! # GAUGE · the algebra of the gauge freedom of the diagonalisation rule

`QP_GAUGE_log.md` §5, items 1–5. No `sorry`.

* §1 `eigenvalues_of_conj`: a Hermitian matrix written as `V diag(μ) V*` with `μ` decreasing along
  Mathlib's fixed enumeration has `eigenvalues = μ`. Corollaries: `eigenvalues_cj` (unitary
  invariance), `eigenvalues_add_scalar`.
* §2 `Canon D` (`D.U A · A · D.U A* = diag(eigenvalues A)`), **`spectral_canon`**.
* §3 `isDiag_of_comm_diagonal` and `frame_comm`: unitaries sending `A` to the same diagonal differ
  by a unitary commuting with it (diagonal at simple spectrum).
* §4 diagonal phases `Phase n` and the covariance lemmas (`cj_apply`, `pinch_cj`, `comm_cj`,
  `norm_cj`, `cj_eq_zero_iff`, `slice_cj`, `join_phase`, …).
* §5 **`controlled_gauge`**, **`rotG_gauge`** (the rotation of a gated birth changes by diagonal
  phases on both sides) and **`ftab_gauge`** (the table is invariant).
* §6 **`degenerate_gauge_breaks`** (finding F1): two canonical rules, a degenerate (zero) block and
  a record whose pinched rotation differs. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QPGauge

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

/-! ## §1 Eigenvalues of a unitary conjugate of a diagonal -/

section Eig
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Mathlib's fixed enumeration of the index type (`eigenvalues = eigenvalues₀ ∘ enum.symm`). -/
abbrev enum (n : Type*) [Fintype n] : Fin (Fintype.card n) ≃ n :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

theorem eigenvalues_enum {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hA.eigenvalues ∘ enum n = hA.eigenvalues₀ := by
  funext j; simp [IsHermitian.eigenvalues]

theorem eigenvalues_antitone {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    Antitone (hA.eigenvalues ∘ enum n) := by
  rw [eigenvalues_enum]; exact hA.eigenvalues₀_antitone

theorem diag_of_star {n : Type*} [Fintype n] [DecidableEq n] (U : unitaryGroup n ℂ)
    {A M : Matrix n n ℂ} (h : U.val * A * star U.val = M) : A = star U.val * M * U.val := by
  rw [← h]
  simp only [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]

open Polynomial in
/-- **The eigenvalues of `V diag(μ) V*`** are `μ`, when `μ` is decreasing along the enumeration. -/
theorem eigenvalues_of_conj {A : Matrix n n ℂ} (hA : A.IsHermitian) (V : unitaryGroup n ℂ)
    (μ : n → ℝ) (hμ : Antitone (μ ∘ enum n))
    (h : A = V.val * diagonal (fun i => (μ i : ℂ)) * star V.val) : hA.eigenvalues = μ := by
  have hc : A.charpoly = ∏ i, (X - C (μ i : ℂ)) := by
    rw [h, charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul, charpoly_diagonal]
  have hr : A.charpoly.roots = Multiset.map (fun i => (μ i : ℂ)) Finset.univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h0 : hA.eigenvalues₀ = μ ∘ enum n := by
    rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀, hr, Multiset.map_map]
    have hu : (Finset.univ : Finset n).val =
        Multiset.map (enum n) (Finset.univ : Finset (Fin (Fintype.card n))).val := by
      rw [← Finset.map_univ_equiv (enum n)]; rfl
    rw [hu, Multiset.map_map, Fin.univ_val_map, Multiset.coe_sort]
    have hl : List.ofFn ((RCLike.re ∘ fun i => (μ i : ℂ)) ∘ enum n) = List.ofFn (μ ∘ enum n) := by
      congr 1
    rw [hl]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hμ.sortedGE_ofFn
  funext i
  simp [IsHermitian.eigenvalues, h0]

/-- Unitary conjugation does not change the eigenvalues. -/
theorem eigenvalues_cj {A : Matrix n n ℂ} (hA : A.IsHermitian) (W : unitaryGroup n ℂ)
    (hB : (W.val * A * star W.val).IsHermitian) : hB.eigenvalues = hA.eigenvalues := by
  set U := star hA.eigenvectorUnitary
  have hd : U.val * A * star U.val = diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    have e := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, Function.comp_def, U] using e
  apply eigenvalues_of_conj hB (W * star U) _ (eigenvalues_antitone hA)
  have hA' := diag_of_star U hd
  show W.val * A * star W.val = (W.val * star U.val) * _ * star (W.val * star U.val)
  conv_lhs => rw [hA']
  rw [star_mul, star_star]; simp only [Matrix.mul_assoc]

end Eig

/-! ## §2 Canonical rules -/

/-- **A canonical rule**: its unitary sends every Hermitian block to the diagonal of Mathlib's
eigenvalues (eigenvalue `i` at label `i`). -/
def Canon {L : ℕ} (D : Diag L) : Prop :=
  ∀ (Q : Finset (Fin L)) (A : BHFibers.Block Q) (hA : A.IsHermitian),
    (D.U Q A).val * A * star (D.U Q A).val = diagonal (fun i => (hA.eigenvalues i : ℂ))

/-- The eigenvalues shift with a scalar. -/
theorem eigenvalues_add_scalar {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    (hB : B.IsHermitian) (c : ℝ) (hBc : (B + (c : ℂ) • 1).IsHermitian) :
    hBc.eigenvalues = fun i => hB.eigenvalues i + c := by
  set U := star hB.eigenvectorUnitary
  have hd : U.val * B * star U.val = diagonal (fun i => (hB.eigenvalues i : ℂ)) := by
    have e := hB.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, Function.comp_def, U] using e
  apply eigenvalues_of_conj hBc (star U)
  · intro a b hab
    have := eigenvalues_antitone hB hab
    simp only [Function.comp_apply] at this ⊢
    linarith
  · have hB' := diag_of_star U hd
    have : diagonal (fun i => ((hB.eigenvalues i + c : ℝ) : ℂ)) =
        diagonal (fun i => (hB.eigenvalues i : ℂ)) + (c : ℂ) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [this, Unitary.coe_star, star_star, Matrix.mul_add, Matrix.add_mul, ← hB']
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    show _ = _ • (star U.val * U.val)
    rw [Unitary.coe_star_mul_self]

/-- **`Diag.spectral` is canonical** (`QP_GAUGE_log.md` §2, first bullet). -/
theorem spectral_canon (L : ℕ) : Canon (Diag.spectral L) := by
  intro Q A hA
  have hs : ((BHFibers.offset A : ℂ) • (1 : BHFibers.Block Q)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hc : (BHFibers.center A).IsHermitian := hA.sub hs
  have hU : (Diag.spectral L).U Q A = star hc.eigenvectorUnitary := by
    dsimp only [Diag.spectral, BHFibers.basis]
    exact dite_eq_left hc
  have hd : (star hc.eigenvectorUnitary).val * BHFibers.center A *
      star (star hc.eigenvectorUnitary).val = diagonal (fun i => (hc.eigenvalues i : ℂ)) := by
    have e := hc.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, Function.comp_def] using e
  have hA' : A = BHFibers.center A + ((BHFibers.offset A : ℝ) : ℂ) • 1 := (sub_add_cancel ..).symm
  have hev : hA.eigenvalues = fun i => hc.eigenvalues i + BHFibers.offset A := by
    have h2 := eigenvalues_add_scalar hc (BHFibers.offset A) (hA' ▸ hA)
    rw [← h2]
    congr 1
  rw [hU, hev]
  set V := star hc.eigenvectorUnitary
  conv_lhs => rw [hA']
  rw [Matrix.mul_add, Matrix.add_mul, hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← Unitary.coe_star, Unitary.coe_mul_star_self]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-! ## §3 The frame between two canonical rules -/

section Frame
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix commuting with a diagonal of distinct real entries is diagonal. -/
theorem isDiag_of_comm_diagonal {Φ : Matrix n n ℂ} {μ : n → ℝ} (hμ : Function.Injective μ)
    (h : Φ * diagonal (fun i => (μ i : ℂ)) = diagonal (fun i => (μ i : ℂ)) * Φ) : Φ.IsDiag := by
  intro s t hst
  have := congrFun (congrFun h s) t
  simp only [mul_diagonal, diagonal_mul] at this
  have hne : (μ t : ℂ) ≠ μ s := by exact_mod_cast fun e => hst (hμ e).symm
  have : Φ s t * ((μ t : ℂ) - μ s) = 0 := by rw [mul_sub, this]; ring
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)

/-- Two unitaries sending `A` to the same diagonal differ by a unitary commuting with it. -/
theorem frame_comm (U U' : unitaryGroup n ℂ) {A : Matrix n n ℂ} {μ : n → ℝ}
    (h : U.val * A * star U.val = diagonal (fun i => (μ i : ℂ)))
    (h' : U'.val * A * star U'.val = diagonal (fun i => (μ i : ℂ))) :
    (U' * star U).val * diagonal (fun i => (μ i : ℂ)) =
      diagonal (fun i => (μ i : ℂ)) * (U' * star U).val := by
  have e1 : (U' * star U).val * diagonal (fun i => (μ i : ℂ)) = U'.val * A * star U.val := by
    rw [← h]; show U'.val * star U.val * (U.val * A * star U.val) = _
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc U'.val (star U.val) U.val, Unitary.coe_star_mul_self, Matrix.mul_one]
  have e2 : diagonal (fun i => (μ i : ℂ)) * (U' * star U).val = U'.val * A * star U.val := by
    rw [← h']; show U'.val * A * star U'.val * (U'.val * star U.val) = _
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U'.val * A) (star U'.val) U'.val, Unitary.coe_star_mul_self, Matrix.mul_one]
  rw [e1, e2]

end Frame

/-! ## §4 Diagonal phases and covariance -/

/-- A diagonal unitary, as its phases. -/
structure Phase (n : Type*) where
  φ : n → ℂ
  norm : ∀ s, ‖φ s‖ = 1

namespace Phase
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem star_mul_self (p : Phase n) (s : n) : star (p.φ s) * p.φ s = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, p.norm]; simp

theorem mul_star_self (p : Phase n) (s : n) : p.φ s * star (p.φ s) = 1 := by
  rw [mul_comm]; exact p.star_mul_self s

/-- The diagonal unitary of a phase. -/
def U (p : Phase n) : unitaryGroup n ℂ :=
  ⟨diagonal p.φ, by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext s; exact p.mul_star_self s⟩

theorem U_val (p : Phase n) : p.U.val = diagonal p.φ := rfl

theorem star_U_val (p : Phase n) : star p.U.val = diagonal (fun s => star (p.φ s)) := by
  rw [U_val, star_eq_conjTranspose, diagonal_conjTranspose]; rfl

/-- The phases of a diagonal unitary. -/
def ofDiag (Φ : unitaryGroup n ℂ) (h : Φ.val.IsDiag) : Phase n where
  φ := fun s => Φ.val s s
  norm := fun s => by
    have hu := congrFun (congrFun (Unitary.coe_star_mul_self Φ) s) s
    rw [Matrix.mul_apply, Finset.sum_eq_single s (fun b _ hb => by
      rw [h hb]; simp) (by simp)] at hu
    simp only [star_apply, one_apply_eq] at hu
    have h2 : ((Complex.normSq (Φ.val s s) : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]; exact hu
    have this : Complex.normSq (Φ.val s s) = 1 := by exact_mod_cast h2
    rw [Complex.normSq_eq_norm_sq, sq_eq_one_iff] at this
    exact this.resolve_right (by linarith [norm_nonneg (Φ.val s s)])

theorem ofDiag_U (Φ : unitaryGroup n ℂ) (h : Φ.val.IsDiag) : (ofDiag Φ h).U = Φ := by
  apply Subtype.ext
  ext s t
  show diagonal _ s t = _
  by_cases hst : s = t
  · subst hst; simp [ofDiag]
  · rw [diagonal_apply_ne _ hst, h hst]

/-- Product of phases. -/
def mul (p q : Phase n) : Phase n := ⟨fun s => p.φ s * q.φ s, fun s => by rw [norm_mul, p.norm, q.norm, one_mul]⟩

/-- Inverse phase. -/
def inv (p : Phase n) : Phase n := ⟨fun s => star (p.φ s), fun s => by rw [norm_star, p.norm]⟩

theorem mul_U (p q : Phase n) : (p.mul q).U.val = p.U.val * q.U.val := by
  rw [U_val, U_val, U_val, diagonal_mul_diagonal]; rfl

theorem inv_U (p : Phase n) : p.inv.U.val = star p.U.val := by rw [star_U_val]; rfl

end Phase

section Cov
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation by a unitary. -/
def cj (Φ : unitaryGroup n ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ := Φ.val * A * star Φ.val

theorem cj_apply (p : Phase n) (A : Matrix n n ℂ) (s t : n) :
    cj p.U A s t = p.φ s * A s t * star (p.φ t) := by
  rw [cj, Phase.star_U_val, Phase.U_val, mul_diagonal, diagonal_mul]

theorem cj_diag_entry (p : Phase n) (A : Matrix n n ℂ) (s : n) : cj p.U A s s = A s s := by
  rw [cj_apply, mul_comm (p.φ s), mul_assoc, p.mul_star_self, mul_one]

theorem cj_of_isDiag (p : Phase n) {M : Matrix n n ℂ} (hM : M.IsDiag) : cj p.U M = M := by
  ext s t
  by_cases hst : s = t
  · subst hst; exact cj_diag_entry p M s
  · rw [cj_apply, hM hst]; simp

theorem cj_add (Φ : unitaryGroup n ℂ) (A B : Matrix n n ℂ) : cj Φ (A + B) = cj Φ A + cj Φ B := by
  simp [cj, Matrix.mul_add, Matrix.add_mul]

theorem cj_sub (Φ : unitaryGroup n ℂ) (A B : Matrix n n ℂ) : cj Φ (A - B) = cj Φ A - cj Φ B := by
  simp [cj, Matrix.mul_sub, Matrix.sub_mul]

theorem cj_smul (Φ : unitaryGroup n ℂ) (c : ℂ) (A : Matrix n n ℂ) : cj Φ (c • A) = c • cj Φ A := by
  simp [cj]

theorem cj_zero (Φ : unitaryGroup n ℂ) : cj Φ 0 = 0 := by simp [cj]

theorem cj_one (Φ : unitaryGroup n ℂ) : cj Φ 1 = 1 := by
  simp [cj]

theorem cj_mul (Φ : unitaryGroup n ℂ) (A B : Matrix n n ℂ) : cj Φ (A * B) = cj Φ A * cj Φ B := by
  simp only [cj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star Φ.val) Φ.val, Unitary.coe_star_mul_self, Matrix.one_mul]

theorem cj_star (Φ : unitaryGroup n ℂ) (A : Matrix n n ℂ) : cj Φ (star A) = star (cj Φ A) := by
  simp [cj, star_mul, Matrix.mul_assoc]

theorem cj_sum {ι : Type*} (s : Finset ι) (Φ : unitaryGroup n ℂ) (A : ι → Matrix n n ℂ) :
    cj Φ (∑ i ∈ s, A i) = ∑ i ∈ s, cj Φ (A i) := by
  simp [cj, Matrix.mul_sum, Matrix.sum_mul]

theorem cj_one_left (A : Matrix n n ℂ) : cj 1 A = A := by simp [cj]

theorem cj_cj (Φ Ψ : unitaryGroup n ℂ) (A : Matrix n n ℂ) : cj Φ (cj Ψ A) = cj (Φ * Ψ) A := by
  simp only [cj, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

theorem cj_star_cj (Φ : unitaryGroup n ℂ) (A : Matrix n n ℂ) : cj (star Φ) (cj Φ A) = A := by
  rw [cj_cj, Unitary.star_mul_self]; simp [cj]

theorem cj_eq_zero_iff (Φ : unitaryGroup n ℂ) (A : Matrix n n ℂ) : cj Φ A = 0 ↔ A = 0 := by
  constructor
  · intro h; rw [← cj_star_cj Φ A, h, cj_zero]
  · rintro rfl; exact cj_zero Φ

theorem cj_isHermitian (Φ : unitaryGroup n ℂ) {A : Matrix n n ℂ} (h : A.IsHermitian) :
    (cj Φ A).IsHermitian := by
  unfold IsHermitian at *
  rw [← star_eq_conjTranspose, ← cj_star, star_eq_conjTranspose, h]

variable {L : ℕ}

/-- The commutator is covariant. -/
theorem comm_cj (Φ : unitaryGroup (Config L) ℂ) (A B : Op L) :
    PX.comm (cj Φ A) (cj Φ B) = cj Φ (PX.comm A B) := by
  simp [PX.comm, cj_sub, cj_mul]

theorem antisym_cj (Φ : unitaryGroup (Config L) ℂ) (A : Op L) :
    PX.antisym (cj Φ A) = cj Φ (PX.antisym A) := by
  simp only [PX.antisym, cj_smul, cj_sub, ← star_eq_conjTranspose, cj_star]

/-- Pinching is invariant. -/
theorem pinch_cj (p : Phase (Config L)) (A : Op L) : PX.pinch (cj p.U A) = PX.pinch A := by
  ext s t; simp [PX.pinch, cj_diag_entry]

/-- The norm is invariant. -/
theorem norm_cj (Φ : unitaryGroup (Config L) ℂ) (A : Op L) : ‖cj Φ A‖ = ‖A‖ := by
  have hle : ∀ (Ψ : unitaryGroup (Config L) ℂ) (B : Op L), ‖cj Ψ B‖ ≤ ‖B‖ := by
    intro Ψ B
    have h1 : ‖(Ψ : Op L)‖ = 1 := CStarRing.norm_coe_unitary Ψ
    have h2 : ‖star (Ψ : Op L)‖ = 1 := by rw [norm_star, h1]
    calc ‖cj Ψ B‖ ≤ ‖(Ψ : Op L) * B‖ * ‖star (Ψ : Op L)‖ := norm_mul_le _ _
      _ ≤ ‖(Ψ : Op L)‖ * ‖B‖ * ‖star (Ψ : Op L)‖ := by gcongr; exact norm_mul_le _ _
      _ = ‖B‖ := by rw [h1, h2]; ring
  refine le_antisymm (hle Φ A) ?_
  calc ‖A‖ = ‖cj (star Φ) (cj Φ A)‖ := by rw [cj_star_cj]
    _ ≤ ‖cj Φ A‖ := hle _ _

end Cov

/-! ### Slices and controlled phases -/

namespace Phase
variable {L : ℕ}

/-- The phases of the slice at the outside label `e`. -/
def restr (p : Phase (Config L)) (Q : Finset (Fin L)) (e : BHFibers.Outside Q) :
    Phase (BHFibers.Inside Q) :=
  ⟨fun z => p.φ ((BHFibers.labels Q).symm (z, e)), fun _ => p.norm _⟩

/-- Glue phases of the slices into a phase of the volume. -/
def glue (Q : Finset (Fin L)) (q : BHFibers.Outside Q → Phase (BHFibers.Inside Q)) :
    Phase (Config L) :=
  ⟨fun x => (q (BHFibers.labels Q x).2).φ (BHFibers.labels Q x).1, fun _ => (q _).norm _⟩

theorem ext' {n : Type*} {p q : Phase n} (h : p.φ = q.φ) : p = q := by
  cases p; cases q; cases h; rfl

theorem restr_glue (Q : Finset (Fin L)) (q : BHFibers.Outside Q → Phase (BHFibers.Inside Q))
    (e : BHFibers.Outside Q) : (glue Q q).restr Q e = q e := by
  apply ext'; funext z; simp [restr, glue]

theorem restr_inv (p : Phase (Config L)) (Q : Finset (Fin L)) (e : BHFibers.Outside Q) :
    (p.restr Q e).inv = p.inv.restr Q e := rfl

end Phase

section Slice
variable {L : ℕ}

/-- **Slices of a phase-conjugate** are the phase-conjugates of the slices. -/
theorem slice_cj (p : Phase (Config L)) (Q : Finset (Fin L)) (H : Op L) (e : BHFibers.Outside Q) :
    BHFibers.slice Q (cj p.U H) e = cj (p.restr Q e).U (BHFibers.slice Q H e) := by
  ext z w; simp [BHFibers.slice, cj_apply, Phase.restr]

/-- **The controlled unitary of the restricted phases is the phase.** -/
theorem join_phase (p : Phase (Config L)) (Q : Finset (Fin L)) :
    BHFibers.join Q (fun e => (p.restr Q e).U.val) = p.U.val := by
  ext x y
  rw [BHFibers.entry]
  simp only [Phase.U_val, Phase.restr]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [diagonal_apply_ne _ hxy]
    split_ifs with h
    · rw [diagonal_apply_ne]
      intro h1; exact hxy ((BHFibers.labels Q).injective (Prod.ext h1 h))
    · rfl

end Slice

/-! ## §5 One gated birth: the rotation and the table -/

section Birth
variable {L : ℕ} {D D' : Diag L}

/-- **One block.** At simple spectrum, the rule `D'` applied to a phase-conjugate block is the rule
`D` up to diagonal phases on both sides. -/
theorem block_gauge (hD : Canon D) (hD' : Canon D') {Q : Finset (Fin L)} (S : BHFibers.Block Q)
    (hS : S.IsHermitian) (hinj : Function.Injective hS.eigenvalues) (r : Phase (BHFibers.Inside Q)) :
    ∃ q : Phase (BHFibers.Inside Q),
      (D'.U Q (cj r.U S)).val = q.U.val * (D.U Q S).val * star r.U.val := by
  have hS' : (cj r.U S).IsHermitian := cj_isHermitian _ hS
  have hev : hS'.eigenvalues = hS.eigenvalues := eigenvalues_cj hS r.U hS'
  set U := D.U Q S * star r.U
  set U' := D'.U Q (cj r.U S)
  have h : U.val * cj r.U S * star U.val = diagonal (fun i => (hS.eigenvalues i : ℂ)) := by
    show cj U (cj r.U S) = _
    rw [cj_cj, mul_assoc, Unitary.star_mul_self, mul_one]; exact hD Q S hS
  have h' : U'.val * cj r.U S * star U'.val = diagonal (fun i => (hS.eigenvalues i : ℂ)) := by
    rw [hD' Q _ hS', hev]
  have hd : (U' * star U).val.IsDiag :=
    isDiag_of_comm_diagonal hinj (QPGauge.frame_comm U U' h h')
  refine ⟨Phase.ofDiag _ hd, ?_⟩
  rw [Phase.ofDiag_U]
  show U'.val = U'.val * star U.val * (D.U Q S).val * star r.U.val
  show U'.val = U'.val * star ((D.U Q S).val * star r.U.val) * (D.U Q S).val * star r.U.val
  rw [star_mul, star_star]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (D.U Q S).val) (D.U Q S).val, Unitary.coe_star_mul_self, Matrix.one_mul,
    Unitary.mul_star_self_of_mem r.U.2, Matrix.mul_one]

/-- **The controlled rotation of a phase-conjugate operator** with simple-spectrum slices. -/
theorem controlled_gauge (hD : Canon D) (hD' : Canon D') (Q : Finset (Fin L)) (H : Op L)
    (p : Phase (Config L))
    (hsimp : ∀ e, ∃ h : (BHFibers.slice Q H e).IsHermitian, Function.Injective h.eigenvalues) :
    ∃ q : Phase (Config L),
      (BHFibers.controlled Q fun e => D'.U Q (BHFibers.slice Q (cj p.U H) e)).val =
        q.U.val * (BHFibers.controlled Q fun e => D.U Q (BHFibers.slice Q H e)).val *
          star p.U.val := by
  have hb : ∀ e, ∃ q : Phase (BHFibers.Inside Q),
      (D'.U Q (BHFibers.slice Q (cj p.U H) e)).val =
        q.U.val * (D.U Q (BHFibers.slice Q H e)).val * star (p.restr Q e).U.val := by
    intro e
    obtain ⟨hh, hinj⟩ := hsimp e
    rw [slice_cj]
    exact block_gauge hD hD' _ hh hinj _
  choose q hq using hb
  refine ⟨Phase.glue Q q, ?_⟩
  have h1 : BHFibers.join Q (fun e => (q e).U.val) = (Phase.glue Q q).U.val := by
    rw [← join_phase (Phase.glue Q q) Q]
    simp only [Phase.restr_glue]
  have h2 : BHFibers.join Q (fun e => star (p.restr Q e).U.val) = star p.U.val := by
    rw [← Phase.inv_U, ← join_phase p.inv Q]
    exact congrArg (BHFibers.join Q) (funext fun e => by rw [← Phase.restr_inv, Phase.inv_U])
  change BHFibers.join Q _ = _ * BHFibers.join Q _ * _
  rw [funext hq, BHFibers.mul_join, BHFibers.mul_join, h1, h2]

/-- Distinct eigenvalues from a positive gap threshold. -/
theorem injective_of_gap {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {thr : ℝ} (hthr : 0 < thr)
    (h : ∀ x y, x ≠ y → thr ≤ |hA.eigenvalues x - hA.eigenvalues y|) :
    Function.Injective hA.eigenvalues := by
  intro x y hxy
  by_contra hne
  have := h x y hne
  rw [hxy, sub_self, abs_zero] at this
  linarith

/-- **`rotG_gauge`** (`QP_GAUGE_log.md` §5 item 4): at a birth that passed the rule's gate (with
`τ₀ > 0`, `ε > 0`), if the `D'`-run's birth matrix is the phase-conjugate of the `D`-run's, the
rotations differ by diagonal phases on both sides: `T' = Ψ T Φ*`. -/
theorem rotG_gauge (hD : Canon D) (hD' : Canon D') (bp : PX.RP.BoxPar) (P : Params) {ω : Disorder}
    {o : ℤ} (pass pass' : Pass L) (Y Y' : GState L) (R : PP.Reg) (C B : PP.Iv)
    (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (hg : ruleGate bp P ω o (pass Y) R C B = true)
    (p : Phase (Config L)) (hB : birthOp P (pass' Y') C B = cj p.U (birthOp P (pass Y) C B)) :
    ∃ q : Phase (Config L),
      (rotG P D' pass' Y' C B).val = q.U.val * (rotG P D pass Y C B).val * star p.U.val := by
  obtain ⟨hrad, hgap⟩ := ruleGate_pass bp P hτ.le hg
  unfold rotG
  rw [hB]
  refine controlled_gauge hD hD' _ _ p fun e => ?_
  obtain ⟨hh, hgp⟩ := hgap e
  refine ⟨hh, injective_of_gap hh ?_ hgp⟩
  unfold thrB
  exact mul_pos (lt_of_lt_of_le hτ hrad) (Real.rpow_pos_of_pos hε _)

/-- Gauge-related rotations act covariantly: `T'(ΦAΦ*)T'* = Ψ (TAT*) Ψ*`. -/
theorem conj_gauge {T T' : unitaryGroup (Config L) ℂ} {p q : Phase (Config L)}
    (h : T'.val = q.U.val * T.val * star p.U.val) (A : Op L) :
    T'.val * cj p.U A * star T'.val = cj q.U (T.val * A * star T.val) := by
  rw [h]
  simp only [cj, star_mul, star_star, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star p.U.val) p.U.val, Unitary.coe_star_mul_self, Matrix.one_mul,
    ← Matrix.mul_assoc (star p.U.val) p.U.val, Unitary.coe_star_mul_self, Matrix.one_mul]

/-- **Tables are invariant**: if `TAT*` is diagonal, then `T'(ΦAΦ*)T'* = TAT*`. -/
theorem conj_gauge_diag {T T' : unitaryGroup (Config L) ℂ} {p q : Phase (Config L)}
    (h : T'.val = q.U.val * T.val * star p.U.val) (A : Op L) (hd : (T.val * A * star T.val).IsDiag) :
    T'.val * cj p.U A * star T'.val = T.val * A * star T.val := by
  rw [conj_gauge h, cj_of_isDiag _ hd]

/-- **`ftab_gauge`**: the tables of two strong steps whose total rotations are gauge-related
and whose assigned sums are phase-conjugate coincide (given `IsStrong.diag` of the first). -/
theorem ftab_gauge {I I' : Inter L} (s : StrongData I) (s' : StrongData I') (τ : s.tIdx)
    (τ' : s'.tIdx) {p q : Phase (Config L)} (hT : s'.Tall.val = q.U.val * s.Tall.val * star p.U.val)
    (hA : s'.Atab τ' = cj p.U (s.Atab τ)) (hd : (s.Ftab τ).IsDiag) : s'.Ftab τ' = s.Ftab τ := by
  unfold StrongData.Ftab; rw [hA]; exact conj_gauge_diag hT _ hd

end Birth

/-! ## §6 Finding F1: a degenerate birth breaks the gauge invariance -/

section F1
variable {L : ℕ}

/-- The rule that takes `V Q` at the zero block and the spectral rule elsewhere. -/
def patch (V : ∀ Q : Finset (Fin L), unitaryGroup (BHFibers.Inside Q) ℂ) : Diag L where
  U := fun Q A => if A = 0 then V Q else (Diag.spectral L).U Q A
  spec := fun Q A h => by
    by_cases hA : A = 0
    · simp only [hA, ite_true, Matrix.mul_zero, Matrix.zero_mul]; exact isDiag_zero
    · simp only [hA, ite_false]; exact (Diag.spectral L).spec Q A h

/-- Every patch of the spectral rule at the zero block is canonical. -/
theorem patch_canon (V : ∀ Q : Finset (Fin L), unitaryGroup (BHFibers.Inside Q) ℂ) :
    Canon (patch V) := by
  intro Q A hA
  by_cases h0 : A = 0
  · subst h0
    have : hA.eigenvalues = 0 := (hA.eigenvalues_eq_zero_iff).2 rfl
    simp only [patch, ite_true, Matrix.mul_zero, Matrix.zero_mul, this]
    ext i j; simp [diagonal_apply]
  · dsimp only [patch]
    rw [ite_eq_right h0]
    exact spectral_canon L Q A hA

/-- The rational rotation `[[3/5, -4/5], [4/5, 3/5]]`. -/
def rot35 : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, -4/5; 4/5, 3/5]

/-- The flip `σx` on two labels. -/
def flip2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem rot35_unitary : rot35 ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [rot35, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose,
      conjTranspose_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      one_apply, Fin.isValue, ite_true];
      norm_num)

/-- `rot35` reindexed along an equivalence. -/
def rotOn {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ Fin 2) : unitaryGroup m ℂ :=
  ⟨rot35.submatrix e e, by
    have h := rot35_unitary
    rw [Matrix.mem_unitaryGroup_iff] at h ⊢
    rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose,
      h, submatrix_one_equiv]⟩

/-- The non-diagonal frame: `rot35` on a two-label block, `1` otherwise. -/
def vRot (Q : Finset (Fin L)) : unitaryGroup (BHFibers.Inside Q) ℂ :=
  if h : Fintype.card (BHFibers.Inside Q) = 2 then rotOn (Fintype.equivFinOfCardEq h) else 1

/-- The off-diagonal all-ones matrix (`σx` on two labels). -/
def flipM (m : Type*) [DecidableEq m] : Matrix m m ℂ := fun x y => if x = y then 0 else 1

/-- The flip on a two-element type is `flip2` in any enumeration. -/
theorem flip_eq {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ Fin 2) :
    flipM m = flip2.submatrix e e := by
  funext x y
  unfold flipM
  have key : ∀ i j : Fin 2, flip2 i j = if i = j then 0 else 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [flip2]
  simp only [submatrix_apply, key, e.injective.eq_iff]

theorem card_inside_univ : Fintype.card (BHFibers.Inside (Finset.univ : Finset (Fin 1))) = 2 := by
  simp [BHFibers.Inside]

/-- **Finding F1** (`QP_GAUGE_log.md` §3): two canonical rules on `L = 1` and a record `g = σx` such
that, at the zero (fully degenerate) birth block, the pinched rotated record is `0` for one rule and
not `0` for the other. So the run's energies (`gd = pinch g`, W3) are not a function of the gauge
class at a degenerate birth. -/
theorem degenerate_gauge_breaks :
    ∃ D1 D2 : Diag 1, Canon D1 ∧ Canon D2 ∧
      (∀ s, cj (D1.U Finset.univ 0) (flipM _) s s = 0) ∧
      ∃ s, cj (D2.U Finset.univ 0) (flipM _) s s ≠ 0 := by
  refine ⟨patch fun _ => 1, patch vRot, patch_canon _, patch_canon _, ?_, ?_⟩
  · intro s
    have h1 : (patch (L := 1) fun _ => 1).U Finset.univ 0 = 1 := by simp [patch]
    rw [h1, cj_one_left]; simp [flipM]
  · set e := Fintype.equivFinOfCardEq card_inside_univ
    refine ⟨e.symm 0, ?_⟩
    have hU : (patch vRot).U (Finset.univ : Finset (Fin 1)) 0 = rotOn e := by
      simp only [patch, ite_true, vRot, dite_eq_left card_inside_univ]; rfl
    rw [hU, flip_eq e]
    simp only [cj, rotOn]
    rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_apply, Equiv.apply_symm_apply]
    simp only [rot35, flip2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.isValue]
    norm_num

end F1

end QPGauge
