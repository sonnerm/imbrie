import Mathlib

/-!
# Abelian commutants from cyclic vectors, and genericity along a line

Pure linear algebra. A vector `v` is cyclic for `M` when the Krylov matrix `Kry M v` (columns
`M ^ k *ᵥ v`, `k < card n`) has non-zero determinant.

* a matrix with a cyclic vector has an abelian commutant (`commutant_abelian_of_cyclic`);
* a matrix with `card n` distinct eigenvalues has a cyclic vector (`exists_cyclic`);
* the determinant of the Krylov matrix of `A + g • B` is a polynomial in `g`, so cyclicity of a
  fixed vector fails for at most finitely many `g` (`finite_nonabelian`).
-/

namespace TFIM

open Matrix

/-- The Krylov matrix of `M` and `v`: its columns are `M ^ k *ᵥ v` for `k < card n`. -/
noncomputable def Kry {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (M : Matrix n n R) (v : n → R) :
    Matrix n n R :=
  Matrix.of fun i j => ((M ^ (Fintype.equivFin n j : ℕ)) *ᵥ v) i

theorem Kry_apply {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (M : Matrix n n R)
    (v : n → R) (i j : n) : Kry M v i j = ((M ^ (Fintype.equivFin n j : ℕ)) *ᵥ v) i := rfl

/-- Ring homomorphisms commute with the Krylov determinant. -/
theorem map_det_Kry {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix n n R) (v : n → R) :
    f (Kry M v).det = (Kry (M.map f) (f ∘ v)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  have h : ∀ k : ℕ, (M ^ k).map f = (M.map f) ^ k := fun k => map_pow f.mapMatrix M k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Kry_apply, RingHom.map_mulVec, h]

/-- If `v` is cyclic for `M`, every vector is `P *ᵥ v` for some `P` commuting with the whole
commutant of `M` (a polynomial in `M`). -/
theorem exists_poly_of_cyclic {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (v : n → ℂ) (hK : (Kry M v).det ≠ 0) (w : n → ℂ) :
    ∃ P : Matrix n n ℂ, (∀ Z : Matrix n n ℂ, Commute Z M → Commute Z P) ∧ P *ᵥ v = w := by
  set c : n → ℂ := (Kry M v)⁻¹ *ᵥ w with hc
  refine ⟨∑ j, c j • M ^ (Fintype.equivFin n j : ℕ), fun Z hZ => ?_, ?_⟩
  · exact Commute.sum_right _ _ _ fun j _ => (hZ.pow_right _).smul_right _
  · have hw : w = Kry M v *ᵥ c := by
      rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hK),
        Matrix.one_mulVec]
    rw [hw, Matrix.sum_mulVec]
    ext x
    simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Kry_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A matrix with a cyclic vector has an abelian commutant. -/
theorem commutant_abelian_of_cyclic {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (v : n → ℂ) (hK : (Kry M v).det ≠ 0) :
    ∀ X Y : Matrix n n ℂ, Commute X M → Commute Y M → Commute X Y := by
  intro X Y hX hY
  obtain ⟨P, hP, hPv⟩ := exists_poly_of_cyclic M v hK (X *ᵥ v)
  obtain ⟨Q, hQ, hQv⟩ := exists_poly_of_cyclic M v hK (Y *ᵥ v)
  have hPQ : Commute P Q := hQ P (hP M (Commute.refl M)).symm
  -- `X * Y` and `Y * X` agree on `v`
  have hv : (X * Y) *ᵥ v = (Y * X) *ᵥ v := by
    calc (X * Y) *ᵥ v = X *ᵥ (Q *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hQv]
      _ = (Q * X) *ᵥ v := by rw [Matrix.mulVec_mulVec, (hQ X hX).eq]
      _ = (Q * P) *ᵥ v := by rw [← Matrix.mulVec_mulVec, ← hPv, Matrix.mulVec_mulVec]
      _ = (P * Q) *ᵥ v := by rw [hPQ.eq]
      _ = (P * Y) *ᵥ v := by rw [← Matrix.mulVec_mulVec, hQv, Matrix.mulVec_mulVec]
      _ = (Y * P) *ᵥ v := by rw [(hP Y hY).eq]
      _ = (Y * X) *ᵥ v := by rw [← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_mulVec]
  -- hence on every Krylov vector
  have hcol : ∀ Z : Matrix n n ℂ, Commute Z M → ∀ i j,
      (Z * Kry M v) i j = ((M ^ (Fintype.equivFin n j : ℕ)) *ᵥ (Z *ᵥ v)) i := by
    intro Z hZ i j
    have h1 : (Z * Kry M v) i j = (Z *ᵥ ((M ^ (Fintype.equivFin n j : ℕ)) *ᵥ v)) i := rfl
    rw [h1, Matrix.mulVec_mulVec, (hZ.pow_right _).eq, ← Matrix.mulVec_mulVec]
  have hXY : Commute (X * Y) M := hX.mul_left hY
  have hYX : Commute (Y * X) M := hY.mul_left hX
  have hmul : (X * Y) * Kry M v = (Y * X) * Kry M v := by
    ext i j
    rw [hcol _ hXY, hcol _ hYX, hv]
  have hU : IsUnit (Kry M v) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hK)
  exact hU.mul_left_inj.1 hmul

/-- A matrix with as many distinct eigenvalues as its size has a cyclic vector. -/
theorem exists_cyclic {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (A : Matrix n n ℂ) (E : ι → ℂ) (hE : Function.Injective E)
    (hcard : Fintype.card ι = Fintype.card n)
    (hev : ∀ i, ∃ ψ : n → ℂ, ψ ≠ 0 ∧ A *ᵥ ψ = E i • ψ) :
    ∃ v : n → ℂ, (Kry A v).det ≠ 0 := by
  choose ψ hψ0 hψ using hev
  have hli : LinearIndependent ℂ ψ := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.mulVecLin A) E hE ψ fun i => ?_
    refine ⟨?_, hψ0 i⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    exact hψ i
  have hpow : ∀ (k : ℕ) (i : ι), (A ^ k) *ᵥ ψ i = E i ^ k • ψ i := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hψ i, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  refine ⟨∑ i, ψ i, fun hdet => ?_⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hc0
  -- the coefficient vector gives a polynomial vanishing at all the eigenvalues
  have hsum : ∑ i, (∑ j, c j * E i ^ (Fintype.equivFin n j : ℕ)) • ψ i = 0 := by
    rw [← hc]
    ext x
    have h2 : ∀ j : n, ((A ^ (Fintype.equivFin n j : ℕ)) *ᵥ ∑ i, ψ i) x
        = ∑ i, E i ^ (Fintype.equivFin n j : ℕ) * ψ i x := by
      intro j
      rw [Matrix.mulVec_sum]
      simp only [hpow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : (Kry A (∑ i, ψ i) *ᵥ c) x
        = ∑ j, ((A ^ (Fintype.equivFin n j : ℕ)) *ᵥ ∑ i, ψ i) x * c j := rfl
    rw [h3]
    simp only [h2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hroot := Fintype.linearIndependent_iff.1 hli _ hsum
  -- Vandermonde
  let τ : ι ≃ Fin (Fintype.card n) := Fintype.equivFinOfCardEq hcard
  have hV : (Matrix.vandermonde (E ∘ τ.symm)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.2 (hE.comp τ.symm.injective)
  have hmv : Matrix.vandermonde (E ∘ τ.symm) *ᵥ (c ∘ (Fintype.equivFin n).symm) = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Function.comp_apply,
      Pi.zero_apply]
    rw [← hroot (τ.symm k)]
    symm
    refine Fintype.sum_equiv (Fintype.equivFin n) _ _ fun j => ?_
    simp [mul_comm]
  have hc' := Matrix.eq_zero_of_mulVec_eq_zero hV hmv
  ext j
  have := congrFun hc' (Fintype.equivFin n j)
  simpa using this

/-- A matrix with as many distinct eigenvalues as its size has an abelian commutant. -/
theorem commutant_abelian_of_eigenvectors {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (A : Matrix n n ℂ) (E : ι → ℂ) (hE : Function.Injective E)
    (hcard : Fintype.card ι = Fintype.card n)
    (hev : ∀ i, ∃ ψ : n → ℂ, ψ ≠ 0 ∧ A *ᵥ ψ = E i • ψ) :
    ∀ X Y : Matrix n n ℂ, Commute X A → Commute Y A → Commute X Y := by
  obtain ⟨v, hv⟩ := exists_cyclic A E hE hcard hev
  exact commutant_abelian_of_cyclic A v hv

/-- Along a line `A + g • B` through such a matrix, the commutant is abelian for all
but finitely many `g`. -/
theorem finite_nonabelian {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (A B : Matrix n n ℂ) (E : ι → ℂ) (hE : Function.Injective E)
    (hcard : Fintype.card ι = Fintype.card n)
    (hev : ∀ i, ∃ ψ : n → ℂ, ψ ≠ 0 ∧ A *ᵥ ψ = E i • ψ) :
    {g : ℂ | ¬ ∀ X Y : Matrix n n ℂ,
      Commute X (A + g • B) → Commute Y (A + g • B) → Commute X Y}.Finite := by
  obtain ⟨v, hv⟩ := exists_cyclic A E hE hcard hev
  let P : Polynomial ℂ :=
    (Kry (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C)
      (Polynomial.C ∘ v)).det
  have heval : ∀ g : ℂ, P.eval g = (Kry (A + g • B) v).det := by
    intro g
    have h := map_det_Kry (Polynomial.evalRingHom g)
      (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C)
      (Polynomial.C ∘ v)
    have hM : (A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).map
        (Polynomial.evalRingHom g) = A + g • B := by
      ext i j
      simp
      exact mul_comm _ _
    have hvec : (Polynomial.evalRingHom g) ∘ (Polynomial.C ∘ v) = v := by
      funext i
      simp
    rw [hM, hvec] at h
    exact h
  have hP : P ≠ 0 := by
    intro h0
    apply hv
    have := heval 0
    rw [h0, zero_smul, add_zero, Polynomial.eval_zero] at this
    exact this.symm
  refine (Polynomial.finite_setOfPred_isRoot hP).subset fun g hg => ?_
  by_contra hroot
  apply hg
  refine commutant_abelian_of_cyclic (A + g • B) v ?_
  rw [← heval g]
  exact hroot

end TFIM