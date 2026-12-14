import Mathlib

/-!
# Unitaries near a reference unitary

Two perturbative facts about a unitary `U` that diagonalizes a matrix and lies within
operator-norm distance `1/2` of a reference unitary `U₀`:

* `HeavyTail.diag_entries_close`: if `U` diagonalizes `K₀ + V` and `U₀` diagonalizes `K₀`,
  the two diagonals differ by at most `2 ‖V‖`.
* `HeavyTail.commute_diag_of_near`: if `U` diagonalizes `K` with distinct diagonal entries
  and `U₀` commutes with a diagonal sign matrix that commutes with `K`, then so does `U`.
-/

namespace HeavyTail

open scoped Matrix.Norms.L2Operator

/-- A matrix entry is bounded by the operator norm. -/
private theorem norm_entry_le {q : Type*} [Fintype q] [DecidableEq q]
    (M : Matrix q q ℂ) (i j : q) : ‖M i j‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j (1 : ℂ))
  have hsingle : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by simp
  rw [hsingle, mul_one] at h
  refine le_trans ?_ h
  have h2 := PiLp.norm_apply_le
    ((EuclideanSpace.equiv q ℂ).symm (M.mulVec (EuclideanSpace.single j (1 : ℂ)))) i
  simpa using h2

/-- A unitary matrix has operator norm at most one. -/
private theorem norm_unitary_le_one {q : Type*} [Fintype q] [DecidableEq q]
    (U : Matrix.unitaryGroup q ℂ) : ‖(U : Matrix q q ℂ)‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix q q ℂ)‖ * ‖(1 : Matrix q q ℂ)‖ = ‖(1 : Matrix q q ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, star_one, one_mul]
  have hU : ‖(U : Matrix q q ℂ)‖ * ‖(U : Matrix q q ℂ)‖ = ‖(1 : Matrix q q ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, Unitary.coe_star_mul_self]
  have hone : ‖(1 : Matrix q q ℂ)‖ ≤ 1 := by
    have h : ‖(1 : Matrix q q ℂ)‖ * (‖(1 : Matrix q q ℂ)‖ - 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 h with h | h <;> linarith
  nlinarith [norm_nonneg (U : Matrix q q ℂ)]

private theorem norm_star_unitary_le_one {q : Type*} [Fintype q] [DecidableEq q]
    (U : Matrix.unitaryGroup q ℂ) : ‖star (U : Matrix q q ℂ)‖ ≤ 1 := by
  rw [norm_star]
  exact norm_unitary_le_one U

private theorem norm_mul_mul_le {q : Type*} [Fintype q] [DecidableEq q]
    (A B C : Matrix q q ℂ) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- If `U` diagonalizes `K₀ + V` and a nearby unitary `U₀` diagonalizes `K₀`, the two
diagonals differ by at most `2 ‖V‖`, with no dependence on the size of `K₀`. -/
theorem diag_entries_close {q : Type*} [Fintype q] [DecidableEq q]
    (K₀ V : Matrix q q ℂ) (U U₀ : Matrix.unitaryGroup q ℂ) (d : q → ℂ) (e : q → ℝ)
    (hU : (U : Matrix q q ℂ) * (K₀ + V) * star (U : Matrix q q ℂ) = Matrix.diagonal d)
    (hU₀ : (U₀ : Matrix q q ℂ) * K₀ * star (U₀ : Matrix q q ℂ) =
      Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)))
    (hnear : ‖(U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)‖ ≤ 1 / 2) :
    ∀ k, ‖d k - (e k : ℂ)‖ ≤ 2 * ‖V‖ := by
  intro k
  have hUs : star (U : Matrix q q ℂ) * (U : Matrix q q ℂ) = 1 := Unitary.coe_star_mul_self U
  have hUs' : (U : Matrix q q ℂ) * star (U : Matrix q q ℂ) = 1 := Unitary.coe_mul_star_self U
  have hU₀s : star (U₀ : Matrix q q ℂ) * (U₀ : Matrix q q ℂ) = 1 :=
    Unitary.coe_star_mul_self U₀
  -- intertwining relations
  have h1 : (K₀ + V) * star (U : Matrix q q ℂ) = star (U : Matrix q q ℂ) * Matrix.diagonal d := by
    rw [← hU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUs, one_mul]
  have h2 : (U₀ : Matrix q q ℂ) * K₀ =
      Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)) * (U₀ : Matrix q q ℂ) := by
    rw [← hU₀, Matrix.mul_assoc, hU₀s, mul_one]
  have key : (U₀ : Matrix q q ℂ) * star (U : Matrix q q ℂ) * Matrix.diagonal d =
      Matrix.diagonal (fun k => ((e k : ℝ) : ℂ)) *
        ((U₀ : Matrix q q ℂ) * star (U : Matrix q q ℂ)) +
      (U₀ : Matrix q q ℂ) * V * star (U : Matrix q q ℂ) := by
    rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, mul_add, add_mul, h2, Matrix.mul_assoc]
  have hent := congrFun (congrFun key k) k
  rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
  -- the remainder entry
  have hR : ‖((U₀ : Matrix q q ℂ) * V * star (U : Matrix q q ℂ)) k k‖ ≤ ‖V‖ := by
    refine (norm_entry_le _ k k).trans ((norm_mul_mul_le _ _ _).trans ?_)
    calc ‖(U₀ : Matrix q q ℂ)‖ * ‖V‖ * ‖star (U : Matrix q q ℂ)‖ ≤ 1 * ‖V‖ * 1 := by
          gcongr
          · exact norm_unitary_le_one U₀
          · exact norm_star_unitary_le_one U
      _ = ‖V‖ := by ring
  -- `X k k` is close to one
  have hX : (U₀ : Matrix q q ℂ) * star (U : Matrix q q ℂ) - 1 =
      ((U₀ : Matrix q q ℂ) - (U : Matrix q q ℂ)) * star (U : Matrix q q ℂ) := by
    rw [sub_mul, hUs']
  have hXk : ‖((U₀ : Matrix q q ℂ) * star (U : Matrix q q ℂ)) k k - 1‖ ≤ 1 / 2 := by
    have h := norm_entry_le ((U₀ : Matrix q q ℂ) * star (U : Matrix q q ℂ) - 1) k k
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at h
    refine h.trans ?_
    rw [hX]
    refine (norm_mul_le _ _).trans ?_
    have hn : ‖(U₀ : Matrix q q ℂ) - (U : Matrix q q ℂ)‖ ≤ 1 / 2 := by
      rw [norm_sub_rev]; exact hnear
    calc ‖(U₀ : Matrix q q ℂ) - (U : Matrix q q ℂ)‖ * ‖star (U : Matrix q q ℂ)‖
        ≤ 1 / 2 * 1 := by
          gcongr
          exact norm_star_unitary_le_one U
      _ = 1 / 2 := by ring
  set x : ℂ := ((U₀ : Matrix q q ℂ) * star (U : Matrix q q ℂ)) k k with hx
  have hxlow : 1 / 2 ≤ ‖x‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (1 - x)
    have h' : (1 : ℂ) - (1 - x) = x := by ring
    rw [h', norm_one, norm_sub_rev] at h
    linarith
  have hprod : (d k - (e k : ℂ)) * x =
      ((U₀ : Matrix q q ℂ) * V * star (U : Matrix q q ℂ)) k k := by
    linear_combination hent
  have hnorm : ‖d k - (e k : ℂ)‖ * ‖x‖ ≤ ‖V‖ := by
    rw [← norm_mul, hprod]; exact hR
  nlinarith [norm_nonneg (d k - (e k : ℂ))]

/-- A unitary that diagonalizes `K` with distinct diagonal entries, and is close to a unitary
commuting with a diagonal sign matrix `Z` that commutes with `K`, itself commutes with `Z`. -/
theorem commute_diag_of_near {q : Type*} [Fintype q] [DecidableEq q]
    (K : Matrix q q ℂ) (U U₀ : Matrix.unitaryGroup q ℂ) (d : q → ℂ)
    (hd : Function.Injective d)
    (hU : (U : Matrix q q ℂ) * K * star (U : Matrix q q ℂ) = Matrix.diagonal d)
    (z : q → ℂ) (hz : ∀ s, z s = 1 ∨ z s = -1)
    (hK : Commute K (Matrix.diagonal z))
    (hU₀ : Commute (U₀ : Matrix q q ℂ) (Matrix.diagonal z))
    (hnear : ‖(U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)‖ < 1 / 2) :
    Commute (U : Matrix q q ℂ) (Matrix.diagonal z) := by
  have hUs : star (U : Matrix q q ℂ) * (U : Matrix q q ℂ) = 1 := Unitary.coe_star_mul_self U
  have hUs' : (U : Matrix q q ℂ) * star (U : Matrix q q ℂ) = 1 := Unitary.coe_mul_star_self U
  have hU₀s' : (U₀ : Matrix q q ℂ) * star (U₀ : Matrix q q ℂ) = 1 :=
    Unitary.coe_mul_star_self U₀
  have hcancel : ∀ B : Matrix q q ℂ,
      star (U : Matrix q q ℂ) * ((U : Matrix q q ℂ) * B) = B := by
    intro B
    rw [← Matrix.mul_assoc, hUs, one_mul]
  have hzz : ∀ s, z s * z s = 1 := by
    intro s
    rcases hz s with h | h <;> rw [h] <;> norm_num
  have hZZ : Matrix.diagonal z * Matrix.diagonal z = (1 : Matrix q q ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext s
    exact hzz s
  set M : Matrix q q ℂ := (U : Matrix q q ℂ) * Matrix.diagonal z * star (U : Matrix q q ℂ)
    with hM
  -- `M` commutes with `diagonal d`
  have hcomm : M * Matrix.diagonal d = Matrix.diagonal d * M := by
    rw [← hU, hM]
    simp only [Matrix.mul_assoc, hcancel]
    rw [← Matrix.mul_assoc (Matrix.diagonal z), ← Matrix.mul_assoc K, hK.eq]
  have hoff : ∀ s t, s ≠ t → M s t = 0 := by
    intro s t hst
    have h := congrFun (congrFun hcomm s) t
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    have h' : M s t * (d t - d s) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact h0
    · exact absurd (hd (sub_eq_zero.1 h0)).symm hst
  have hMM : M * M = 1 := by
    rw [hM]
    simp only [Matrix.mul_assoc, hcancel]
    rw [← Matrix.mul_assoc (Matrix.diagonal z), hZZ, one_mul, hUs']
  have hsq : ∀ s, M s s = 1 ∨ M s s = -1 := by
    intro s
    have h := congrFun (congrFun hMM s) s
    rw [Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_eq_single s (fun t _ hts => by rw [hoff s t (Ne.symm hts), zero_mul])
        (fun h => absurd (Finset.mem_univ s) h)] at h
    exact mul_self_eq_one_iff.1 h
  -- `M` is close to `Z`
  have hZ₀ : (U₀ : Matrix q q ℂ) * Matrix.diagonal z * star (U₀ : Matrix q q ℂ) =
      Matrix.diagonal z := by
    rw [hU₀.eq, Matrix.mul_assoc, hU₀s', mul_one]
  have hdiff : M - Matrix.diagonal z =
      ((U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)) * Matrix.diagonal z *
        star (U : Matrix q q ℂ) +
      (U₀ : Matrix q q ℂ) * Matrix.diagonal z *
        star ((U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)) := by
    rw [star_sub, mul_sub, hZ₀, hM, sub_mul, sub_mul]
    abel
  have hZnorm : ‖(Matrix.diagonal z : Matrix q q ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => ?_
    rcases hz s with h | h <;> rw [h] <;> simp
  have hnorm : ‖M - Matrix.diagonal z‖ < 1 := by
    rw [hdiff]
    have hδ := norm_nonneg ((U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ))
    have t1 : ‖((U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)) * Matrix.diagonal z *
        star (U : Matrix q q ℂ)‖ ≤ ‖(U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)‖ := by
      refine (norm_mul_mul_le _ _ _).trans ?_
      calc ‖(U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)‖ * ‖(Matrix.diagonal z : Matrix q q ℂ)‖ *
            ‖star (U : Matrix q q ℂ)‖
          ≤ ‖(U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)‖ * 1 * 1 := by
            gcongr
            exact norm_star_unitary_le_one U
        _ = ‖(U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)‖ := by ring
    have t2 : ‖(U₀ : Matrix q q ℂ) * Matrix.diagonal z *
        star ((U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ))‖ ≤
        ‖(U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)‖ := by
      refine (norm_mul_mul_le _ _ _).trans ?_
      rw [norm_star]
      calc ‖(U₀ : Matrix q q ℂ)‖ * ‖(Matrix.diagonal z : Matrix q q ℂ)‖ *
            ‖(U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)‖
          ≤ 1 * 1 * ‖(U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)‖ := by
            gcongr
            exact norm_unitary_le_one U₀
        _ = ‖(U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)‖ := by ring
    have := norm_add_le
      (((U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)) * Matrix.diagonal z * star (U : Matrix q q ℂ))
      ((U₀ : Matrix q q ℂ) * Matrix.diagonal z * star ((U : Matrix q q ℂ) - (U₀ : Matrix q q ℂ)))
    linarith
  have hdiag : ∀ s, M s s = z s := by
    intro s
    have h := (norm_entry_le (M - Matrix.diagonal z) s s).trans_lt hnorm
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq] at h
    rcases hsq s with h1 | h1 <;> rcases hz s with h2 | h2 <;> rw [h1, h2] at h
    · rw [h1, h2]
    · norm_num at h
    · norm_num at h
    · rw [h1, h2]
  have hMZ : M = Matrix.diagonal z := by
    ext s t
    by_cases hst : s = t
    · subst hst
      rw [hdiag, Matrix.diagonal_apply_eq]
    · rw [hoff s t hst, Matrix.diagonal_apply_ne _ hst]
  show (U : Matrix q q ℂ) * Matrix.diagonal z = Matrix.diagonal z * (U : Matrix q q ℂ)
  calc (U : Matrix q q ℂ) * Matrix.diagonal z
      = (U : Matrix q q ℂ) * Matrix.diagonal z *
          (star (U : Matrix q q ℂ) * (U : Matrix q q ℂ)) := by rw [hUs, mul_one]
    _ = M * (U : Matrix q q ℂ) := by simp only [hM, Matrix.mul_assoc]
    _ = Matrix.diagonal z * (U : Matrix q q ℂ) := by rw [hMZ]

end HeavyTail
