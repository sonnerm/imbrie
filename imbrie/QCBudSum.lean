import imbrie.QCBudArith

/-! # QCBudSum · the closures with a per-tag SUM bound instead of a multiplicity (Mathlib only)

`QCBudArith.core_closure` and `free_closure` bound `Σ_j ν · term_j` over the tags `j`: they are closures for
"at most `ν` contributing births per tag". The number of frozen births of one tag grows with the box; what is
bounded per tag is a SUM of endpoint moduli (the coordinator's `EndSum`: for a fixed coordinate `c`,
`Σ_{b of one clock} D̄_b(c) ≤ 3/2`). Here the closures take:

* a finite set `Bs` of births (any index type), a tag `tag b : ℕ` and a weight `d b : ℝ` for each;
* `hD`: for every tag `j`, `Σ_{b ∈ Bs, tag b = j} d b ≤ D̄` (no bound on the number of births, no sign
  condition on `d`);
* the term of tag `j`: `term ε u lam A j = A ε^{u (j+1)} ε^{−lam j}` (weight exponent `u`, loss exponent
  `lam`, prefactor `A`), as in `QCBudArith`.

* `sum_terms_le_real`: `QCBudArith.sum_terms_le` with a real constant `c ≥ 0` in place of `ν`.
* `sum_births_le`: `Σ_{b ∈ Bs} d b · term (tag b) ≤ Σ_{j ∈ tags} D̄ · term j`.
* **`core_closure_sum`**: tags `≥ m`, `r + lam ≤ u`, `D̄ A ε^u ≤ 1 − ε^{u − lam}` give
  `Σ_b d b · term (tag b) ≤ ε^{r m}`.
* **`free_closure_sum`**: tags `≥ m0`, `D̄ A ε^u (ε^{u−lam})^{m0} ≤ (1 − ε^{u−lam})/10` give `≤ 1/10`.
* `core_closure_of_mult`: the multiplicity form is the case `d = 1`, at most `ν` births per tag.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace QCBudSum

/-- The term of tag `j`: `A ε^{u (j+1)} ε^{−lam j}`. -/
def term (ε u lam A : ℝ) (j : ℕ) : ℝ := A * ε ^ (u * ((j : ℝ) + 1)) * ε ^ (-(lam * (j : ℝ)))

theorem term_nonneg {ε u lam A : ℝ} (hε0 : 0 < ε) (hA : 0 ≤ A) (j : ℕ) : 0 ≤ term ε u lam A j :=
  mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hε0.le _)) (Real.rpow_nonneg hε0.le _)

/-- `QCBudArith.sum_terms_le` with a real constant `c ≥ 0` in place of the multiplicity. -/
theorem sum_terms_le_real {ε u lam A c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hlam : lam < u) (m : ℕ) (T : Finset ℕ) (hT : ∀ j ∈ T, m ≤ j) :
    ∑ j ∈ T, c * term ε u lam A j ≤
      c * A * ε ^ u * ((ε ^ (u - lam)) ^ m / (1 - ε ^ (u - lam))) := by
  have hx0 : 0 < ε ^ (u - lam) := Real.rpow_pos_of_pos hε0 _
  have hx1 : ε ^ (u - lam) < 1 := Real.rpow_lt_one hε0.le hε1 (by linarith)
  have hterm : ∀ j : ℕ, c * term ε u lam A j = c * A * ε ^ u * (ε ^ (u - lam)) ^ j := by
    intro j
    have h : ε ^ (u * ((j : ℝ) + 1)) * ε ^ (-(lam * (j : ℝ))) = ε ^ u * (ε ^ (u - lam)) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le, ← Real.rpow_add hε0, ← Real.rpow_add hε0]
      congr 1
      ring
    unfold term
    rw [mul_assoc A, h]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (QCBudArith.geom_tail hx0.le hx1 m T hT)
    (mul_nonneg (mul_nonneg hc hA) (Real.rpow_nonneg hε0.le _))

section Births
variable {ι : Type*} (Bs : Finset ι) (tag : ι → ℕ) (d : ι → ℝ)

/-- **Regrouping by tag**: with the per-tag sums of the weights at most `D̄`, the sum over the births is at
most `Σ_{j ∈ tags} D̄ · term j`. -/
theorem sum_births_le {ε u lam A Dbar : ℝ} (hε0 : 0 < ε) (hA : 0 ≤ A)
    (hD : ∀ j, ∑ b ∈ Bs.filter (fun b => tag b = j), d b ≤ Dbar) :
    ∑ b ∈ Bs, d b * term ε u lam A (tag b) ≤ ∑ j ∈ Bs.image tag, Dbar * term ε u lam A j := by
  have hfib : ∑ j ∈ Bs.image tag, ∑ b ∈ Bs.filter (fun b => tag b = j),
      d b * term ε u lam A (tag b) = ∑ b ∈ Bs, d b * term ε u lam A (tag b) :=
    Finset.sum_fiberwise_of_maps_to (fun b hb => Finset.mem_image_of_mem tag hb) _
  rw [← hfib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hin : ∑ b ∈ Bs.filter (fun b => tag b = j), d b * term ε u lam A (tag b) =
      (∑ b ∈ Bs.filter (fun b => tag b = j), d b) * term ε u lam A j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [(Finset.mem_filter.1 hb).2]
  rw [hin]
  exact mul_le_mul_of_nonneg_right (hD j) (term_nonneg hε0 hA j)

/-- **The core closure with a per-tag sum bound.** Births of tags `≥ m`, weights with per-tag sums `≤ D̄`,
`r + lam ≤ u`, `D̄ A ε^u ≤ 1 − ε^{u − lam}`: the sum of the frame terms is at most the core budget
`ε^{r m}`. No bound on the number of births per tag. -/
theorem core_closure_sum {ε u r lam A Dbar : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A)
    (hDb : 0 ≤ Dbar) (hlam : lam < u) (hexp : r + lam ≤ u) (m : ℕ)
    (htag : ∀ b ∈ Bs, m ≤ tag b)
    (hD : ∀ j, ∑ b ∈ Bs.filter (fun b => tag b = j), d b ≤ Dbar)
    (hconst : Dbar * A * ε ^ u ≤ 1 - ε ^ (u - lam)) :
    ∑ b ∈ Bs, d b * term ε u lam A (tag b) ≤ ε ^ (r * (m : ℝ)) := by
  have hx0 : 0 < ε ^ (u - lam) := Real.rpow_pos_of_pos hε0 _
  have hx1 : ε ^ (u - lam) < 1 := Real.rpow_lt_one hε0.le hε1 (by linarith)
  have hd : 0 < 1 - ε ^ (u - lam) := by linarith
  have hq : 0 ≤ (ε ^ (u - lam)) ^ m / (1 - ε ^ (u - lam)) :=
    div_nonneg (pow_nonneg hx0.le _) hd.le
  have hT : ∀ j ∈ Bs.image tag, m ≤ j := by
    intro j hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    exact htag b hb
  calc ∑ b ∈ Bs, d b * term ε u lam A (tag b)
      ≤ ∑ j ∈ Bs.image tag, Dbar * term ε u lam A j := sum_births_le Bs tag d hε0 hA hD
    _ ≤ Dbar * A * ε ^ u * ((ε ^ (u - lam)) ^ m / (1 - ε ^ (u - lam))) :=
        sum_terms_le_real hε0 hε1 hA hDb hlam m _ hT
    _ ≤ (1 - ε ^ (u - lam)) * ((ε ^ (u - lam)) ^ m / (1 - ε ^ (u - lam))) :=
        mul_le_mul_of_nonneg_right hconst hq
    _ = (ε ^ (u - lam)) ^ m := by field_simp
    _ = ε ^ ((u - lam) * (m : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    _ ≤ ε ^ (r * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
          (by nlinarith [mul_nonneg (sub_nonneg.2 hexp) (Nat.cast_nonneg (α := ℝ) m)])

/-- **The free closure with a per-tag sum bound**: `Σ_b d b · term (tag b) ≤ 1/10` over births of tags
`≥ m0`. -/
theorem free_closure_sum {ε u lam A Dbar : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A)
    (hDb : 0 ≤ Dbar) (hlam : lam < u) (m0 : ℕ) (htag : ∀ b ∈ Bs, m0 ≤ tag b)
    (hD : ∀ j, ∑ b ∈ Bs.filter (fun b => tag b = j), d b ≤ Dbar)
    (hconst : Dbar * A * ε ^ u * (ε ^ (u - lam)) ^ m0 ≤ (1 - ε ^ (u - lam)) / 10) :
    ∑ b ∈ Bs, d b * term ε u lam A (tag b) ≤ 1 / 10 := by
  have hx1 : ε ^ (u - lam) < 1 := Real.rpow_lt_one hε0.le hε1 (by linarith)
  have hd : 0 < 1 - ε ^ (u - lam) := by linarith
  have hT : ∀ j ∈ Bs.image tag, m0 ≤ j := by
    intro j hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    exact htag b hb
  refine (sum_births_le Bs tag d hε0 hA hD).trans
    ((sum_terms_le_real hε0 hε1 hA hDb hlam m0 _ hT).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ hd]
  linarith

/-- The multiplicity form is the case of unit weights: at most `ν` births per tag. -/
theorem core_closure_of_mult {ε u r lam A : ℝ} {ν : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A)
    (hlam : lam < u) (hexp : r + lam ≤ u) (m : ℕ) (htag : ∀ b ∈ Bs, m ≤ tag b)
    (hν : ∀ j, (Bs.filter (fun b => tag b = j)).card ≤ ν)
    (hconst : (ν : ℝ) * A * ε ^ u ≤ 1 - ε ^ (u - lam)) :
    ∑ b ∈ Bs, term ε u lam A (tag b) ≤ ε ^ (r * (m : ℝ)) := by
  have h := core_closure_sum Bs tag (fun _ => (1 : ℝ)) hε0 hε1 hA (Nat.cast_nonneg ν) hlam hexp m
    htag (fun j => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hν j) hconst
  simpa using h

end Births

end QCBudSum
