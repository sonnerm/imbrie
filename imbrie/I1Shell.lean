import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# I1Shell: antisymmetrisation, commutator norm, and the crowded norm arithmetic of W1

Pure algebra and real-number norm bounds used by `I1ETr`, `I1EShell`, `I1ES3Inst`, and
`QAGaugeWindowCrowded`:

* `antisym`, `norm_antisym_le`, `antisym_real_smul`: antisymmetrisation `(V − V*)/2` and its
  operator-norm contraction and real scalar homogeneity.
* `comm`, `norm_comm_le`: matrix commutator `[E, V]` and `‖[E, V]‖ ≤ 2‖E‖‖V‖`.
* `list_prod_le`, `CrowdHyp`, `crowded_arith`: W1 (iii) norm arithmetic chain (IB §3.2).
-/

set_option autoImplicit false

noncomputable section

namespace I1Shell

open Matrix
open scoped Matrix.Norms.L2Operator

variable {m : Type*} [Fintype m] [DecidableEq m]

/-! ### Antisymmetrisation -/

/-- `antisym V = (V − V*)/2`. -/
def antisym (V : Matrix m m ℂ) : Matrix m m ℂ := (1 / 2 : ℂ) • (V - Vᴴ)

theorem norm_antisym_le (V : Matrix m m ℂ) : ‖antisym V‖ ≤ ‖V‖ := by
  unfold antisym
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have h1 := norm_sub_le V Vᴴ
  have h2 : ‖Vᴴ‖ = ‖V‖ := Matrix.l2_opNorm_conjTranspose V
  linarith

omit [Fintype m] [DecidableEq m] in
theorem antisym_real_smul (c : ℝ) (V : Matrix m m ℂ) :
    antisym ((c : ℂ) • V) = (c : ℂ) • antisym V := by
  have h : star (c : ℂ) = c := Complex.conj_ofReal c
  unfold antisym
  rw [conjTranspose_smul, h, ← smul_sub, smul_comm]

/-! ### Commutator -/

/-- `ad E · V = [E, V]`. -/
def comm (E V : Matrix m m ℂ) : Matrix m m ℂ := E * V - V * E

theorem norm_comm_le (E V : Matrix m m ℂ) : ‖comm E V‖ ≤ 2 * ‖E‖ * ‖V‖ := by
  unfold comm
  calc ‖E * V - V * E‖ ≤ ‖E * V‖ + ‖V * E‖ := norm_sub_le _ _
    _ ≤ ‖E‖ * ‖V‖ + ‖V‖ * ‖E‖ := add_le_add (norm_mul_le E V) (norm_mul_le V E)
    _ = 2 * ‖E‖ * ‖V‖ := by ring

/-! ### W1 (iii): the chain of IB 3.2 -/

/-- Products of norms against products of weights: if `0 ≤ c j ≤ α j Γ^{p j}` on a list, then
`∏ c ≤ (∏ α) Γ^{Σ p}`. -/
theorem list_prod_le {ι : Type*} (cs : List ι) (c α : ι → ℝ) (p : ι → ℕ) {Γ : ℝ}
    (hc0 : ∀ j ∈ cs, 0 ≤ c j) (hc : ∀ j ∈ cs, c j ≤ α j * Γ ^ p j) :
    (cs.map c).prod ≤ (cs.map α).prod * Γ ^ (cs.map p).sum ∧ 0 ≤ (cs.map c).prod := by
  induction cs with
  | nil => simp
  | cons j js ih =>
    have hj0 := hc0 j List.mem_cons_self
    have hj := hc j List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun k hk => hc0 k (List.mem_cons_of_mem j hk))
      (fun k hk => hc k (List.mem_cons_of_mem j hk))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨?_, mul_nonneg hj0 h2⟩
    calc c j * (js.map c).prod ≤ (α j * Γ ^ p j) * ((js.map α).prod * Γ ^ (js.map p).sum) :=
          mul_le_mul hj h1 h2 (hj0.trans hj)
      _ = α j * (js.map α).prod * Γ ^ (p j + (js.map p).sum) := by rw [pow_add]; ring

/-- The hypotheses of the chain of IB 3.2 for one shell with `d` the sum of the connector grades:
`Γ = ε^{B−1}`, `γ = ε^B`, the window `δ ≥ τ₀ ε^{κ n}` ((RQ)), C 2.2.1, (J4), and the smallness in
the form the chain uses. -/
structure CrowdHyp (ε κ B β δaux Ksh Kχ τ0 δ : ℝ) (n Pg d : ℕ) : Prop where
  ε_pos : 0 < ε
  ε_le_one : ε ≤ 1
  κ_nonneg : 0 ≤ κ
  one_le_B : 1 ≤ B
  ε_le_δaux : ε ≤ δaux
  τ0_pos : 0 < τ0
  τ0_le_one : τ0 ≤ 1
  window : τ0 * ε ^ (κ * n) ≤ δ
  Kχ_nonneg : 0 ≤ Kχ
  small : 2 * Kχ * (τ0⁻¹) ^ 3 * ε ^ (2 + ((B - 1) * (1 - β) - 3 - 3 * κ) * n) ≤ Ksh
  reset_le : Pg ≤ n
  reset_le_β : (Pg : ℝ) ≤ β * n
  conn_grade : d + 2 ≤ 2 * n

/-- **The chain of IB 3.2** (C 2.6 with the factor `τ₀⁻³`), in real numbers: (S2) with at most two
connectors gives `‖A_t‖ ≤ S_t`. -/
theorem crowded_arith {ι : Type*} (cs : List ι) (α c : ι → ℝ) (p : ι → ℕ)
    {ε κ B β δaux Ksh Kχ τ0 δ αg W nA : ℝ} {n Pg : ℕ}
    (H : CrowdHyp ε κ B β δaux Ksh Kχ τ0 δ n Pg (cs.map p).sum) (hlen : cs.length ≤ 2)
    (hW0 : 0 ≤ W) (hW : W ≤ 2 * (αg * (ε ^ (B - 1)) ^ n))
    (hc0 : ∀ j ∈ cs, 0 ≤ c j) (hc : ∀ j ∈ cs, c j ≤ α j * (ε ^ (B - 1)) ^ p j)
    (hT2g : nA ≤ Kχ * (δ⁻¹) ^ (cs.length + 1) * W * (cs.map c).prod) :
    nA ≤ Ksh * δaux ^ (n - Pg) * αg * (cs.map α).prod * (ε ^ B) ^ (Pg + (cs.map p).sum) := by
  obtain ⟨hε0, hε1, hκ, hB, hεδ, hτ0, hτ1, hδ, hK0, hsmall, hPn, hPβ, hd⟩ := H
  set d := (cs.map p).sum with hd_def
  set αc := (cs.map α).prod with hαc
  have hΓ : 0 < ε ^ (B - 1) := Real.rpow_pos_of_pos hε0 _
  obtain ⟨hprod, hprod0⟩ := list_prod_le cs c α p hc0 hc
  have hαc0 : 0 ≤ αc := nonneg_of_mul_nonneg_left (hprod0.trans hprod) (pow_pos hΓ _)
  have hαg : 0 ≤ αg := by
    have h : 0 ≤ αg * (ε ^ (B - 1)) ^ n := by linarith
    exact nonneg_of_mul_nonneg_left h (pow_pos hΓ _)
  have hτi : 0 ≤ (τ0⁻¹) ^ 3 := pow_nonneg (inv_nonneg.2 hτ0.le) 3
  have hKsh0 : 0 ≤ Ksh :=
    le_trans (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hτi)
      (Real.rpow_nonneg hε0.le _)) hsmall
  have hδ0 : 0 < τ0 * ε ^ (κ * n) := mul_pos hτ0 (Real.rpow_pos_of_pos hε0 _)
  have hδ01 : τ0 * ε ^ (κ * n) ≤ 1 := by
    have h : ε ^ (κ * n) ≤ 1 := Real.rpow_le_one hε0.le hε1 (mul_nonneg hκ (Nat.cast_nonneg n))
    calc τ0 * ε ^ (κ * n) ≤ 1 * 1 := mul_le_mul hτ1 h (Real.rpow_nonneg hε0.le _) zero_le_one
      _ = 1 := one_mul 1
  have hδpos : 0 < δ := hδ0.trans_le hδ
  have hinv : δ⁻¹ ≤ (τ0 * ε ^ (κ * n))⁻¹ := inv_anti₀ hδ0 hδ
  have hinv1 : 1 ≤ (τ0 * ε ^ (κ * n))⁻¹ := (one_le_inv₀ hδ0).2 hδ01
  have hpow : (δ⁻¹) ^ (cs.length + 1) ≤ ((τ0 * ε ^ (κ * n))⁻¹) ^ 3 :=
    (pow_le_pow_left₀ (inv_nonneg.2 hδpos.le) hinv _).trans
      (pow_le_pow_right₀ hinv1 (by omega))
  have hδ3 : ((τ0 * ε ^ (κ * n))⁻¹) ^ 3 = (τ0⁻¹) ^ 3 * ε ^ (-(3 * κ * n)) := by
    rw [mul_inv, mul_pow, ← Real.rpow_neg hε0.le, ← Real.rpow_natCast (ε ^ (-(κ * n))) 3,
      ← Real.rpow_mul hε0.le]
    congr 2
    push_cast
    ring
  have hstep1 : nA ≤ (2 * Kχ * (τ0⁻¹) ^ 3) * (αg * αc) *
      (ε ^ (-(3 * κ * n)) * (ε ^ (B - 1)) ^ (n + d)) := by
    refine hT2g.trans ?_
    calc Kχ * (δ⁻¹) ^ (cs.length + 1) * W * (cs.map c).prod
        ≤ Kχ * ((τ0⁻¹) ^ 3 * ε ^ (-(3 * κ * n))) * (2 * (αg * (ε ^ (B - 1)) ^ n)) *
            (αc * (ε ^ (B - 1)) ^ d) := by
          rw [← hδ3]
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow hK0) hW hW0 ?_) hprod
            hprod0 ?_
          · exact mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 hδ0.le) 3)
          · exact mul_nonneg (mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 hδ0.le) 3))
              (mul_nonneg (by norm_num) (mul_nonneg hαg (pow_nonneg hΓ.le _)))
      _ = _ := by rw [pow_add]; ring
  have hLHS : ε ^ (-(3 * κ * n)) * (ε ^ (B - 1)) ^ (n + d) =
      ε ^ ((B - 1) * ((n : ℝ) + d) - 3 * κ * n) := by
    rw [← Real.rpow_natCast (ε ^ (B - 1)) (n + d), ← Real.rpow_mul hε0.le, ← Real.rpow_add hε0]
    congr 1
    push_cast
    ring
  have hRHS : ε ^ (((n - Pg : ℕ) : ℝ) + B * ((Pg : ℝ) + d)) ≤
      δaux ^ (n - Pg) * (ε ^ B) ^ (Pg + d) := by
    have h1 : ε ^ (((n - Pg : ℕ) : ℝ)) ≤ δaux ^ (n - Pg) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ hε0.le hεδ _
    have h2 : ε ^ (B * ((Pg : ℝ) + d)) = (ε ^ B) ^ (Pg + d) := by
      rw [← Real.rpow_natCast (ε ^ B) (Pg + d), ← Real.rpow_mul hε0.le]
      congr 1
      push_cast
      ring
    rw [Real.rpow_add hε0, h2]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (Real.rpow_nonneg hε0.le _) _)
  have hexp : ((n - Pg : ℕ) : ℝ) + B * ((Pg : ℝ) + d) +
      (2 + ((B - 1) * (1 - β) - 3 - 3 * κ) * n) ≤ (B - 1) * ((n : ℝ) + d) - 3 * κ * n := by
    have hsub : ((n - Pg : ℕ) : ℝ) = (n : ℝ) - Pg := Nat.cast_sub hPn
    have hd' : (d : ℝ) + 2 ≤ 2 * n := by exact_mod_cast hd
    have h1 : 0 ≤ (B - 1) * (β * n - Pg) := mul_nonneg (by linarith) (by linarith)
    have hdiff : ((B - 1) * ((n : ℝ) + d) - 3 * κ * n) -
        (((n : ℝ) - Pg) + B * ((Pg : ℝ) + d) + (2 + ((B - 1) * (1 - β) - 3 - 3 * κ) * n)) =
        (2 * (n : ℝ) - d - 2) + (B - 1) * (β * n - Pg) := by ring
    rw [hsub]
    linarith
  have hε_le : ε ^ ((B - 1) * ((n : ℝ) + d) - 3 * κ * n) ≤
      ε ^ (2 + ((B - 1) * (1 - β) - 3 - 3 * κ) * n) *
        ε ^ (((n - Pg : ℕ) : ℝ) + B * ((Pg : ℝ) + d)) := by
    rw [← Real.rpow_add hε0]
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith [hexp])
  have hαα : 0 ≤ αg * αc := mul_nonneg hαg hαc0
  calc nA ≤ (2 * Kχ * (τ0⁻¹) ^ 3) * (αg * αc) *
        ε ^ ((B - 1) * ((n : ℝ) + d) - 3 * κ * n) := by rw [← hLHS]; exact hstep1
    _ ≤ (2 * Kχ * (τ0⁻¹) ^ 3) * (αg * αc) *
        (ε ^ (2 + ((B - 1) * (1 - β) - 3 - 3 * κ) * n) *
          ε ^ (((n - Pg : ℕ) : ℝ) + B * ((Pg : ℝ) + d))) :=
        mul_le_mul_of_nonneg_left hε_le
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) hτi) hαα)
    _ = (2 * Kχ * (τ0⁻¹) ^ 3 * ε ^ (2 + ((B - 1) * (1 - β) - 3 - 3 * κ) * n)) * (αg * αc) *
        ε ^ (((n - Pg : ℕ) : ℝ) + B * ((Pg : ℝ) + d)) := by ring
    _ ≤ Ksh * (αg * αc) * (δaux ^ (n - Pg) * (ε ^ B) ^ (Pg + d)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsmall hαα) hRHS (Real.rpow_nonneg hε0.le _)
          (mul_nonneg hKsh0 hαα)
    _ = _ := by ring

end I1Shell

end
