import imbrie.I1P3Aux

/-!
# I1Ser: the serial recurrence W4′

Source: `imbrie/i1_bounds.md` (IB) at the tip `a929821`: §1 W4′ (l.100–113), 5.3 (l.896–959).

## The recurrence (IB 5.3)

`Bd x₀ F M p K` : `‖F(x₀)‖ ≤ M` and `F` has a derivative at `x₀` of norm `≤ M·p·K` (one coordinate varies).
Step lemmas, "bounds for the inputs of a constructor at clock `k` ⟹ bound for its output":
* `shell_step` — item 3, the arithmetic from (S3) (IB 2.4, supplied by the paper as the hypothesis `hS3`,
  with two connectors; an absent connector is `‖C‖ = 1`, `∂C = 0`, `α = 1`, `p = 0`) to
  `‖∂A_t‖ ≤ 11 C_χ δ^{−4} α_g α_{C_1} α_{C_2} Γ^{n+d} (n+d) K′` (`I1P3Aux.shell_arith`). Here `δ` is the
  lower bound `τ_0 ε^{κn} ≤ 1` of the threshold, as in IB.
* `gen_step` — item 3, end: with the cap (`‖∂Â_t‖ ≤ 2‖∂A_t‖`, the 2-Lipschitz retraction: `I1Retract`),
  `M_t = K_sh α_t Γ^{p_t}`, `δ ≥ τ_0 ε^{κn}`, `n ≤ a_{k+1}`: `‖∂Â_t‖ ≤ M_t p_t K^{gen}`,
  `K^{gen} = (22C_χ/K_sh) τ_0^{−4} ε^{−4κ a_{k+1}} K′`.
* `resid_pre` — item 4 before the count: `‖∂R_g‖ ≤ ‖∂g^{off}‖ + Σ_t (2 M_t p_t K^{gen} ‖D_t‖ + 4 M_t)`.
  The count that turns the sum into `c_R C_res (1+n)^5 α_g Γ^n n K^{gen}` (S 6.41) is TAKEN in IB and is
  not here.
* `Bd.word` — item 5: `[Â, V]` has weight `2 M_A M_V`, grade `p_A + p_V`, the same `K`. `Bd.mono`.
* `SerPar.K` — the constants: `K_{−1} = K_pre`, `K_k = C_ser τ_0^{−4} (1+Θ_k) ε^{−4κ a_{k+1}} K_{k−1}`
  (`S.K n = K_{n−1}`), with `K_mono` and `Kprime_le_K`.
-/

set_option autoImplicit false

namespace I1Ser

/-! ### The step lemmas of IB 5.3 -/

section Steps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `‖F(x₀)‖ ≤ M` and `‖∂_xF(x₀)‖ ≤ M·p·K`. -/
def Bd (x₀ : ℝ) (F : ℝ → E) (M p K : ℝ) : Prop :=
  ‖F x₀‖ ≤ M ∧ ∃ F' : E, HasDerivAt F F' x₀ ∧ ‖F'‖ ≤ M * p * K

theorem Bd.mono {x₀ : ℝ} {F : ℝ → E} {M p K K₂ : ℝ} (h : Bd x₀ F M p K) (hp : 0 ≤ p)
    (hK : K ≤ K₂) : Bd x₀ F M p K₂ := by
  obtain ⟨hM, F', hF, hd⟩ := h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  exact ⟨hM, F', hF, hd.trans (mul_le_mul_of_nonneg_left hK (mul_nonneg hM0 hp))⟩

end Steps

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- IB 5.3 item 5 (words): weights multiply, grades add, `K` is preserved. -/
theorem Bd.word {x₀ : ℝ} {a c : ℝ → 𝔸} {Ma Mc pa pc K : ℝ} (ha : Bd x₀ a Ma pa K)
    (hc : Bd x₀ c Mc pc K) (hpa : 0 ≤ pa) (hK : 0 ≤ K) :
    Bd x₀ (fun x => a x * c x - c x * a x) (2 * Ma * Mc) (pa + pc) K := by
  obtain ⟨hMa, a', ha', hda⟩ := ha
  obtain ⟨hMc, c', hc', hdc⟩ := hc
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans hMa
  obtain ⟨hv, hdv⟩ := I1P3Aux.bracket_step (K := K) (da := pa) (dc := pc) hMa0 hK hpa hMa
    (hda.trans_eq (by ring)) hMc (hdc.trans_eq (by ring))
  exact ⟨hv, _, I1P3Aux.hasDerivAt_bracket ha' hc', hdv.trans_eq (by ring)⟩

/-- IB 5.3 item 4, before the count of S 6.41: `∂R_g = ∂g^{off} + Σ_t([∂Â_t, D_t] + [Â_t, ∂D_t])`,
`‖∂R_g‖ ≤ ‖∂g^{off}‖ + Σ_t(2 M_t p_t K^{gen} ‖D_t‖ + 4 M_t)` (`‖∂D_t^{rel}‖ ≤ 2`). -/
theorem resid_pre {ι : Type*} (s : Finset ι) {goff : ℝ → 𝔸} {goff' : 𝔸} {A D : ι → ℝ → 𝔸}
    {A' D' : ι → 𝔸} {x₀ G Kgen : ℝ} {Mt pt : ι → ℝ}
    (hg : HasDerivAt goff goff' x₀) (hA : ∀ t ∈ s, HasDerivAt (A t) (A' t) x₀)
    (hD : ∀ t ∈ s, HasDerivAt (D t) (D' t) x₀) (hG : ‖goff'‖ ≤ G)
    (hAn : ∀ t ∈ s, ‖A t x₀‖ ≤ Mt t) (hA' : ∀ t ∈ s, ‖A' t‖ ≤ Mt t * pt t * Kgen)
    (hD' : ∀ t ∈ s, ‖D' t‖ ≤ 2) :
    ∃ R' : 𝔸, HasDerivAt (fun x => goff x + ∑ t ∈ s, (A t x * D t x - D t x * A t x)) R' x₀ ∧
      ‖R'‖ ≤ G + ∑ t ∈ s, (2 * (Mt t * pt t * Kgen) * ‖D t x₀‖ + 4 * Mt t) := by
  refine ⟨goff' + ∑ t ∈ s, (A' t * D t x₀ + A t x₀ * D' t - (D' t * A t x₀ + D t x₀ * A' t)),
    hg.fun_add (HasDerivAt.fun_sum fun t ht => I1P3Aux.hasDerivAt_bracket (hA t ht) (hD t ht)), ?_⟩
  refine (norm_add_le _ _).trans (add_le_add hG ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))
  intro t ht
  have hM0 : 0 ≤ Mt t := (norm_nonneg _).trans (hAn t ht)
  have h1 : 2 * ‖A' t‖ * ‖D t x₀‖ ≤ 2 * (Mt t * pt t * Kgen) * ‖D t x₀‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA' t ht) (by norm_num)) (norm_nonneg _)
  have h2 : 2 * ‖A t x₀‖ * ‖D' t‖ ≤ 2 * Mt t * 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hAn t ht) (by norm_num)) (hD' t ht) (norm_nonneg _)
      (by positivity)
  calc ‖A' t * D t x₀ + A t x₀ * D' t - (D' t * A t x₀ + D t x₀ * A' t)‖
      ≤ 2 * ‖A' t‖ * ‖D t x₀‖ + 2 * ‖A t x₀‖ * ‖D' t‖ := I1P3Aux.norm_dbracket_le _ _ _ _
    _ ≤ 2 * (Mt t * pt t * Kgen) * ‖D t x₀‖ + 2 * Mt t * 2 := add_le_add h1 h2
    _ = 2 * (Mt t * pt t * Kgen) * ‖D t x₀‖ + 4 * Mt t := by ring

end Algebra

/-- IB 5.3 item 3: from (S3) (hypothesis `hS3`) with `‖W‖ ≤ 2α_gΓ^n`, `‖∂W‖ ≤ 3α_gΓ^n n K′`,
`‖C_i‖ ≤ α_iΓ^{p_i}`, `‖∂C_i‖ ≤ α_iΓ^{p_i} p_i K′`, `max‖∂E_*‖ ≤ 2`, `|∂δ| ≤ 1`, `‖∂ϱ̂‖_1 ≤ K′`, `δ ≤ 1`,
`r ≤ 3`: `‖∂A_t‖ ≤ 11 C_χ δ^{−4} α_gα_1α_2 Γ^{n+p_1+p_2} (n+p_1+p_2) K′`. -/
theorem shell_step {Cχ δ αg α1 α2 Γ K' nW dW n1 d1 n2 d2 dE dδ dρ dA : ℝ} {n p1 p2 r : ℕ}
    (hCχ : 0 ≤ Cχ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : r ≤ 3) (hn : 1 ≤ n) (hK' : 1 ≤ K')
    (hαg : 0 ≤ αg) (hα1 : 0 ≤ α1) (hα2 : 0 ≤ α2) (hΓ : 0 ≤ Γ)
    (hnW0 : 0 ≤ nW) (hnW : nW ≤ 2 * (αg * Γ ^ n)) (hdW : dW ≤ 3 * (αg * Γ ^ n) * n * K')
    (hn10 : 0 ≤ n1) (hn1 : n1 ≤ α1 * Γ ^ p1) (hd1 : d1 ≤ α1 * Γ ^ p1 * p1 * K')
    (hn20 : 0 ≤ n2) (hn2 : n2 ≤ α2 * Γ ^ p2) (hd2 : d2 ≤ α2 * Γ ^ p2 * p2 * K')
    (hdE : dE ≤ 2) (hdδ : dδ ≤ 1) (hdρ : dρ ≤ K')
    (hS3 : dA ≤ Cχ * δ⁻¹ ^ r * (dW * (n1 * n2) + nW * (d1 * n2 + n1 * d2)
      + nW * (n1 * n2) * (δ⁻¹ * dE + δ⁻¹ * dδ + dρ))) :
    dA ≤ 11 * Cχ * δ⁻¹ ^ 4 * (αg * α1 * α2 * Γ ^ (n + p1 + p2)) * ((n + p1 + p2 : ℕ) : ℝ) * K' := by
  have h := I1P3Aux.shell_arith hCχ ((one_le_inv₀ hδ).2 hδ1) hr (by exact_mod_cast hn : (1 : ℝ) ≤ n)
    (Nat.cast_nonneg p1) (Nat.cast_nonneg p2) hK' (mul_nonneg hαg (pow_nonneg hΓ n))
    (mul_nonneg hα1 (pow_nonneg hΓ p1)) (mul_nonneg hα2 (pow_nonneg hΓ p2)) hnW0 hnW hdW hn10 hn1
    hd1 hn20 hn2 hd2 hdE hdδ hdρ hS3
  refine h.trans_eq ?_
  push_cast
  rw [pow_add, pow_add]
  ring

/-- IB 5.3 item 3, end: the cap costs a factor 2 and `δ ≥ τ_0 ε^{κn}`, `n ≤ a_{k+1}` give
`‖∂Â_t‖ ≤ M_t p_t K^{gen}` with `M_t = K_sh α_t Γ^{p_t}`,
`K^{gen} = (22C_χ/K_sh) τ_0^{−4} ε^{−4κ a_{k+1}} K′`. -/
theorem gen_step {Cχ Ksh δ τ0 ε κ αt Γ K' dA dAhat anext : ℝ} {n pt : ℕ}
    (hKsh : 0 < Ksh) (hCχ : 0 ≤ Cχ) (hτ : 0 < τ0) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 ≤ κ)
    (hδ : τ0 * ε ^ (κ * n) ≤ δ) (hn : (n : ℝ) ≤ anext) (hα : 0 ≤ αt) (hΓ : 0 ≤ Γ) (hK' : 0 ≤ K')
    (hdA : dA ≤ 11 * Cχ * δ⁻¹ ^ 4 * (αt * Γ ^ pt) * pt * K') (hcap : dAhat ≤ 2 * dA) :
    dAhat ≤ Ksh * αt * Γ ^ pt * pt *
      (22 * Cχ / Ksh * τ0⁻¹ ^ 4 * ε ^ (-(4 * κ * anext)) * K') := by
  have hδ0 : 0 < τ0 * ε ^ (κ * n) := mul_pos hτ (Real.rpow_pos_of_pos hε _)
  have hδpos : 0 < δ := hδ0.trans_le hδ
  have h1 : δ⁻¹ ≤ τ0⁻¹ * ε ^ (-(κ * n)) := by
    rw [Real.rpow_neg hε.le, ← mul_inv]
    exact inv_anti₀ hδ0 hδ
  have h2 : δ⁻¹ ^ 4 ≤ τ0⁻¹ ^ 4 * ε ^ (-(4 * κ * anext)) := by
    calc δ⁻¹ ^ 4 ≤ (τ0⁻¹ * ε ^ (-(κ * n))) ^ 4 := pow_le_pow_left₀ (inv_nonneg.2 hδpos.le) h1 4
      _ = τ0⁻¹ ^ 4 * ε ^ (-(4 * κ * n)) := by
        rw [mul_pow, ← Real.rpow_natCast (ε ^ (-(κ * n))) 4, ← Real.rpow_mul hε.le]
        congr 2
        push_cast
        ring
      _ ≤ τ0⁻¹ ^ 4 * ε ^ (-(4 * κ * anext)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hε hε1
            (neg_le_neg (mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) hκ))))
          (pow_nonneg (inv_nonneg.2 hτ.le) 4)
  have hc : 0 ≤ 11 * Cχ * (αt * Γ ^ pt) * pt * K' :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCχ)
      (mul_nonneg hα (pow_nonneg hΓ pt))) (Nat.cast_nonneg pt)) hK'
  calc dAhat ≤ 2 * dA := hcap
    _ ≤ 2 * (11 * Cχ * δ⁻¹ ^ 4 * (αt * Γ ^ pt) * pt * K') := by linarith
    _ = 2 * (δ⁻¹ ^ 4 * (11 * Cχ * (αt * Γ ^ pt) * pt * K')) := by ring
    _ ≤ 2 * (τ0⁻¹ ^ 4 * ε ^ (-(4 * κ * anext)) * (11 * Cχ * (αt * Γ ^ pt) * pt * K')) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hc) (by norm_num)
    _ = (Ksh * (22 * Cχ / Ksh)) * (αt * Γ ^ pt * pt * (τ0⁻¹ ^ 4 * ε ^ (-(4 * κ * anext)) * K')) := by
      rw [mul_div_cancel₀ _ hKsh.ne']
      ring
    _ = Ksh * αt * Γ ^ pt * pt * (22 * Cχ / Ksh * τ0⁻¹ ^ 4 * ε ^ (-(4 * κ * anext)) * K') := by
      ring

/-! ### The constants `K_k` -/

/-- The data of the recurrence: `K_pre`, `C_ser`, `τ_0`, `ε`, `κ`, the numbers `Θ_k`, the schedule. -/
structure SerPar where
  /-- `K_{−1} = K_pre` -/
  Kpre : ℝ
  /-- `C_ser` -/
  Cser : ℝ
  /-- `τ_0` -/
  τ0 : ℝ
  /-- `ε` -/
  ε : ℝ
  /-- `κ` -/
  κ : ℝ
  /-- `Θ_k` -/
  Θ : ℕ → ℝ
  /-- the schedule `a_k` -/
  a : ℕ → ℝ
  Kpre_nonneg : 0 ≤ Kpre
  Cser_nonneg : 0 ≤ Cser
  τ0_pos : 0 < τ0
  τ0_le : τ0 ≤ 1
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  κ_nonneg : 0 ≤ κ
  Θ_nonneg : ∀ k, 0 ≤ Θ k
  a_nonneg : ∀ k, 0 ≤ a k

namespace SerPar

variable (S : SerPar)

/-- The factor of clock `k`: `C_ser τ_0^{−4} (1 + Θ_k) ε^{−4κ a_{k+1}}`. -/
noncomputable def fac (k : ℕ) : ℝ :=
  S.Cser * S.τ0⁻¹ ^ 4 * (1 + S.Θ k) * S.ε ^ (-(4 * S.κ * S.a (k + 1)))

/-- `S.K n = K_{n−1}`: `K_{−1} = K_pre`, `K_k = fac_k · K_{k−1}`. -/
noncomputable def K : ℕ → ℝ
  | 0 => S.Kpre
  | n + 1 => S.fac n * K n

lemma K_succ (n : ℕ) : S.K (n + 1) = S.fac n * S.K n := rfl

lemma one_le_inv_τ0 : 1 ≤ S.τ0⁻¹ := (one_le_inv₀ S.τ0_pos).2 S.τ0_le

lemma one_le_rpow_neg {y : ℝ} (hy : 0 ≤ y) : 1 ≤ S.ε ^ (-y) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos S.ε_pos S.ε_le (by linarith)

lemma fac_nonneg (k : ℕ) : 0 ≤ S.fac k := by
  have h1 := S.Cser_nonneg
  have h2 := S.τ0_pos
  have h3 := S.Θ_nonneg k
  have h4 := S.ε_pos
  unfold fac
  positivity

lemma K_nonneg (n : ℕ) : 0 ≤ S.K n := by
  induction n with
  | zero => exact S.Kpre_nonneg
  | succ n ih => exact mul_nonneg (S.fac_nonneg n) ih

/-- `K′_k = (1+Θ_k)K_{k−1} ≤ K_k` as soon as `C_ser τ_0^{−4} ε^{−4κ a_{k+1}} ≥ 1`. -/
theorem Kprime_le_K (n : ℕ) (h : 1 ≤ S.Cser * S.τ0⁻¹ ^ 4 * S.ε ^ (-(4 * S.κ * S.a (n + 1)))) :
    (1 + S.Θ n) * S.K n ≤ S.K (n + 1) := by
  have h0 : 0 ≤ (1 + S.Θ n) * S.K n :=
    mul_nonneg (by linarith [S.Θ_nonneg n]) (S.K_nonneg n)
  calc (1 + S.Θ n) * S.K n ≤ S.Cser * S.τ0⁻¹ ^ 4 * S.ε ^ (-(4 * S.κ * S.a (n + 1))) *
        ((1 + S.Θ n) * S.K n) := le_mul_of_one_le_left h0 h
    _ = S.K (n + 1) := by rw [K_succ, fac]; ring

lemma one_le_core (hC : 1 ≤ S.Cser) (n : ℕ) :
    1 ≤ S.Cser * S.τ0⁻¹ ^ 4 * S.ε ^ (-(4 * S.κ * S.a (n + 1))) :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ S.one_le_inv_τ0))
    (S.one_le_rpow_neg (mul_nonneg (mul_nonneg (by norm_num) S.κ_nonneg) (S.a_nonneg _)))

/-- With `C_ser ≥ 1` the constants are nondecreasing: `K_{k−1} ≤ K′_k ≤ K_k`. -/
theorem K_mono (hC : 1 ≤ S.Cser) (n : ℕ) : S.K n ≤ S.K (n + 1) :=
  (le_mul_of_one_le_left (S.K_nonneg n) (by linarith [S.Θ_nonneg n])).trans
    (S.Kprime_le_K n (S.one_le_core hC n))

end SerPar

end I1Ser
