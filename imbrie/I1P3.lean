import imbrie.I1P3Aux

/-!
# I1P3: the derivative of a prefix record, (P3-der′) of `i1_bounds.md` 5.1

Source: `imbrie/i1_bounds.md` (IB) 5.1 at the tip `a929821` (statement l.687–701, proof l.703–730), which
extends `imbrie/prefix_written_out.md` (BT) §7 to the pending constructors; grammar of records: BT §3.2,
`rule_spec.md` (RS) 1.3.1–1.3.2. Readers: `judge_i1_iso2.md` F-1, `judge_ext_i1_iso2.md` F1 (the first
form (P3-der) is false for inverses), `judge_i1_repairs.md` 3.1 (the repaired form re-derived).

## What is formalised

One coordinate `x` varies, the others are frozen; a record is a function `F : ℝ → 𝔸` into a normed algebra
(the operators); `x₀` is the point of `𝔇_μ` at which the statement is made. `Par` (in
`imbrie/I1P3Aux.lean`) carries `χ`, `γ`, `0 < ε ≤ 1`, `0 ≤ κ_pre ≤ 1`, `0 < τ_0 ≤ 1`. Derived:
`e = ε^{κ_pre}`, `C_K = 4‖χ′‖_∞ + 2` (this is `4‖χ′‖_∞ + 2‖χ‖_∞` with `‖χ‖_∞ = 1`), `δ_* = τ_0 e`,
`K = C_K/δ_*`, `b = γ/e`, `K_pre = (2C_K/τ_0) ε^{1−κ_pre}`, `M = α Γ^w` with `Γ = γ/ε`.

`Rec P diag x₀ k F α w d g` is the predicate "`F` is a prefix record of kind `k` (regular coefficient
record, generator = inverse, pending record) with weight `α`, bare weight `w`, count `d` (letters + inverse
units + switches), anchor value `g = |Γ_λ(x₀)|`", closed under the constructors of IB 5.1 "Objects":
* `hard`: a hard letter `γΓ_k X_k` (`‖X_k‖ ≤ 1`, `|∂Γ_k| ≤ 1`, `τ_0 ≤ |Γ_k| ≤ 1`: the point is in `𝔇_μ`);
* `inv`: the inverse `a(c) = f_δ(F⁰(Z)) F_c` of a regular coefficient record `c`, in sector form: left
  multiplication by `diag (f_{δ(x)}(F⁰_σ(x)))_σ`. Hypotheses, exactly fact (t) of IB 5.1:
  `|∂F⁰_σ| ≤ 2`, `|∂δ| ≤ 1`, `ε^{κ_pre} |Γ_λ| ≤ δ` (`Γ_λ ∈ Q(I)`, `δ_I = r_I ε^{κ_pre}`). `α` is unchanged
  (`c_0 = 1`). That `δ ≥ δ_*` is derived (the anchor is hard), not assumed;
* `word`: one bracket `[a, c]` with a generator, `α = 2α_aα_c`; `scale`: a factor `κ_m ≥ 0`. A stage word
  `κ_m ad_{a_1}⋯ad_{a_m} F_s` is `m` brackets and one scaling, with BT's weight `2^m κ_m α_s ∏α_{a_i}`;
* `soft` (π1), `resid` (π2: `(1 − χ(F⁰/δ)) F_c`, a switch), `transp` (π3: a bracket with a pending seed).
The class so generated contains the prefix records of BT §3.2 and RS 1.3.2 (it does not impose the stage
discipline or retention, which the bound does not use). A pending record is never inverted: `inv` and
`resid` take a coefficient record only.

`diag : (ι → ℝ) →L[ℝ] 𝔸` with `‖diag v‖ ≤ ‖v‖` is the sector calculus, fact (s) of IB 5.1
(`g(ad E_0)(vX_S) = g(F⁰_S(Z))·vX_S`, of norm `≤ sup |g|`); `ι` is the set of configurations.

## Statements

* `Rec.bound` — **(P3-der′) (c), (g), (p)** together with the norms (n) (BT (P2), RS (P6)), in one
  induction: `‖F‖ ≤ N` and `‖∂_xF‖ ≤ d·K·N` with `N = N′_c = α b^w e g`, `N_a = α b^w`, `N″_q = α b^w e`
  (`b^w = γ^w ε^{−κ_pre w}`). The norms are proved here, not taken.
* `p3der_i` — **(i)**: a record that is not an inverse has
  `‖∂_xF‖ ≤ M·w·(2C_K/τ_0)·ε^{(1−κ_pre)w} ≤ M·w·K_pre`.

## Between this file and the paper statement

The paper supplies: that every prefix record of the formal run is in the class (BT 4.1 and RS 1.3.3
(sector), the sector form; BT §3.2, RS 1.3.2, the list of constructors), with `diag` the diagonal
operators in the `Z` basis, and fact (t) for each inverted record. Not formalised: smoothness on all of
`𝔇_μ` (here: differentiability at the point, which is what the bound uses), and the count
`d = (letters) + (units) + (switches)` as a syntactic count (here `d` is carried by the predicate and
`d ≤ 2w` is proved, `Rec.basic`).
-/

set_option autoImplicit false

namespace I1P3

open I1P3Aux

/-- The three kinds of prefix record: regular coefficient record, generator (inverse), pending record. -/
inductive Kind
  | coef
  | gen
  | pend

/-- The last factor of the majorant: `ε^{κ_pre}|Γ_λ|` (coefficient), `1` (inverse), `ε^{κ_pre}` (pending). -/
noncomputable def tail (P : Par) : Kind → ℝ → ℝ
  | Kind.coef, g => P.e * g
  | Kind.gen, _ => 1
  | Kind.pend, _ => P.e

/-- The majorants `N′_c = α γ^w ε^{−κ(w−1)}|Γ_λ|`, `N_a = α γ^w ε^{−κ w}`, `N″_q = α γ^w ε^{−κ(w−1)}`. -/
noncomputable def maj (P : Par) (k : Kind) (α : ℝ) (w : ℕ) (g : ℝ) : ℝ := α * P.b ^ w * tail P k g

section

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {ι : Type*} [Fintype ι]

/-- The prefix records at the point `x₀`, as functions of one coordinate: kind, value, weight `α`, bare
weight `w`, count `d`, anchor value `g = |Γ_λ(x₀)|` (meaningful for coefficient records). -/
inductive Rec (P : Par) (diag : (ι → ℝ) →L[ℝ] 𝔸) (x₀ : ℝ) :
    Kind → (ℝ → 𝔸) → ℝ → ℕ → ℕ → ℝ → Prop
  | hard (X : 𝔸) (Γ : ℝ → ℝ) (Γ' : ℝ) (hX : ‖X‖ ≤ 1) (hΓ : HasDerivAt Γ Γ' x₀) (hΓ' : |Γ'| ≤ 1)
      (hhard : P.τ0 ≤ |Γ x₀|) (hΓ1 : |Γ x₀| ≤ 1) :
      Rec P diag x₀ Kind.coef (fun x => (P.γ * Γ x) • X) 1 1 1 |Γ x₀|
  | inv {c : ℝ → 𝔸} {α : ℝ} {w d : ℕ} {g : ℝ} (F0 : ι → ℝ → ℝ) (F0' : ι → ℝ) (δ : ℝ → ℝ) (δ' : ℝ)
      (hc : Rec P diag x₀ Kind.coef c α w d g)
      (hF0 : ∀ σ, HasDerivAt (F0 σ) (F0' σ) x₀) (hF0' : ∀ σ, |F0' σ| ≤ 2)
      (hδ : HasDerivAt δ δ' x₀) (hδ' : |δ'| ≤ 1) (hanchor : P.e * g ≤ δ x₀) :
      Rec P diag x₀ Kind.gen (fun x => diag (fun σ => P.cut.finv (δ x) (F0 σ x)) * c x) α w (d + 1) g
  | word {a c : ℝ → 𝔸} {αa αc : ℝ} {wa wc da dc : ℕ} {ga g : ℝ}
      (ha : Rec P diag x₀ Kind.gen a αa wa da ga) (hc : Rec P diag x₀ Kind.coef c αc wc dc g) :
      Rec P diag x₀ Kind.coef (fun x => a x * c x - c x * a x) (2 * αa * αc) (wa + wc) (da + dc) g
  | scale {k : Kind} {c : ℝ → 𝔸} {α : ℝ} {w d : ℕ} {g : ℝ} (κm : ℝ) (hκ : 0 ≤ κm)
      (hc : Rec P diag x₀ k c α w d g) : Rec P diag x₀ k (fun x => κm • c x) (κm * α) w d g
  | soft (X : 𝔸) (Γ : ℝ → ℝ) (Γ' : ℝ) (hX : ‖X‖ ≤ 1) (hΓ : HasDerivAt Γ Γ' x₀) (hΓ' : |Γ'| ≤ 1)
      (hΓ1 : |Γ x₀| ≤ 1) :
      Rec P diag x₀ Kind.pend (fun x => (P.γ * Γ x) • X) 1 1 1 1
  | resid {c : ℝ → 𝔸} {α : ℝ} {w d : ℕ} {g : ℝ} (F0 : ι → ℝ → ℝ) (F0' : ι → ℝ) (δ : ℝ → ℝ) (δ' : ℝ)
      (hc : Rec P diag x₀ Kind.coef c α w d g)
      (hF0 : ∀ σ, HasDerivAt (F0 σ) (F0' σ) x₀) (hF0' : ∀ σ, |F0' σ| ≤ 2)
      (hδ : HasDerivAt δ δ' x₀) (hδ' : |δ'| ≤ 1) (hanchor : P.e * g ≤ δ x₀) :
      Rec P diag x₀ Kind.pend (fun x => diag (fun σ => 1 - P.cut.χ (F0 σ x / δ x)) * c x) α w (d + 1) 1
  | transp {a q : ℝ → 𝔸} {αa αq : ℝ} {wa wq da dq : ℕ} {ga g : ℝ}
      (ha : Rec P diag x₀ Kind.gen a αa wa da ga) (hq : Rec P diag x₀ Kind.pend q αq wq dq g) :
      Rec P diag x₀ Kind.pend (fun x => a x * q x - q x * a x) (2 * αa * αq) (wa + wq) (da + dq) g

variable {P : Par} {diag : (ι → ℝ) →L[ℝ] 𝔸} {x₀ : ℝ}

omit [Fintype ι] in
/-- `α ≥ 0`, `w ≥ 1`, `d ≤ 2w` (a coefficient record has `d ≤ 2w − 1`), and the anchor of a coefficient
record is hard: `τ_0 ≤ |Γ_λ| ≤ 1`. -/
theorem Rec.basic {k : Kind} {F : ℝ → 𝔸} {α : ℝ} {w d : ℕ} {g : ℝ} (h : Rec P diag x₀ k F α w d g) :
    0 ≤ α ∧ 1 ≤ w ∧ d ≤ 2 * w ∧ (k = Kind.coef → d + 1 ≤ 2 * w ∧ P.τ0 ≤ g ∧ g ≤ 1) := by
  induction h with
  | hard X Γ Γ' hX hΓ hΓ' hhard hΓ1 =>
    exact ⟨zero_le_one, le_rfl, Nat.le_succ 1, fun _ => ⟨le_rfl, hhard, hΓ1⟩⟩
  | inv F0 F0' δ δ' hc hF0 hF0' hδ hδ' hanchor ih =>
    exact ⟨ih.1, ih.2.1, (ih.2.2.2 rfl).1, fun h => by cases h⟩
  | word ha hc iha ihc =>
    have h4 := ihc.2.2.2 rfl
    exact ⟨mul_nonneg (mul_nonneg zero_le_two iha.1) ihc.1,
      Nat.le_trans iha.2.1 (Nat.le_add_right _ _),
      by rw [Nat.mul_add]; exact Nat.add_le_add iha.2.2.1 ihc.2.2.1,
      fun _ => ⟨by rw [Nat.mul_add, Nat.add_assoc]; exact Nat.add_le_add iha.2.2.1 h4.1, h4.2⟩⟩
  | scale κm hκ hc ih => exact ⟨mul_nonneg hκ ih.1, ih.2.1, ih.2.2.1, ih.2.2.2⟩
  | soft X Γ Γ' hX hΓ hΓ' hΓ1 => exact ⟨zero_le_one, le_rfl, Nat.le_succ 1, fun h => by cases h⟩
  | resid F0 F0' δ δ' hc hF0 hF0' hδ hδ' hanchor ih =>
    exact ⟨ih.1, ih.2.1, (ih.2.2.2 rfl).1, fun h => by cases h⟩
  | transp ha hq iha ihq =>
    exact ⟨mul_nonneg (mul_nonneg zero_le_two iha.1) ihq.1,
      Nat.le_trans iha.2.1 (Nat.le_add_right _ _),
      by rw [Nat.mul_add]; exact Nat.add_le_add iha.2.2.1 ihq.2.2.1,
      fun h => by cases h⟩

lemma maj_gen (P : Par) (α : ℝ) (w : ℕ) (g : ℝ) : maj P Kind.gen α w g = α * P.b ^ w := by
  simp only [maj, tail, mul_one]

lemma maj_bracket (P : Par) (k : Kind) (αa αc : ℝ) (wa wc : ℕ) (g : ℝ) :
    maj P k (2 * αa * αc) (wa + wc) g = 2 * (αa * P.b ^ wa) * maj P k αc wc g := by
  simp only [maj, pow_add]
  ring

/-- **(P3-der′) (c), (g), (p)** with the norms: for every prefix record, `‖F‖ ≤ N` and
`‖∂_xF‖ ≤ d·K·N`, `N` the majorant of its kind. -/
theorem Rec.bound (hdiag : ∀ v, ‖diag v‖ ≤ ‖v‖) {k : Kind} {F : ℝ → 𝔸} {α : ℝ} {w d : ℕ} {g : ℝ}
    (h : Rec P diag x₀ k F α w d g) :
    ‖F x₀‖ ≤ maj P k α w g ∧
      ∃ F' : 𝔸, HasDerivAt F F' x₀ ∧ ‖F'‖ ≤ d * P.K * maj P k α w g := by
  have hK := P.K_pos
  induction h with
  | hard X Γ Γ' hX hΓ hΓ' hhard hΓ1 =>
    have hmaj : maj P Kind.coef 1 1 |Γ x₀| = P.γ * |Γ x₀| := by
      simp only [maj, tail, one_mul, pow_one]
      rw [← mul_assoc, P.b_mul_e]
    rw [hmaj]
    refine ⟨?_, (P.γ * Γ') • X, (hΓ.const_mul P.γ).smul_const X, ?_⟩
    · beta_reduce
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg P.γ_nonneg]
      calc P.γ * |Γ x₀| * ‖X‖ ≤ P.γ * |Γ x₀| * 1 :=
            mul_le_mul_of_nonneg_left hX (mul_nonneg P.γ_nonneg (abs_nonneg _))
        _ = P.γ * |Γ x₀| := mul_one _
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg P.γ_nonneg]
      have h1 : P.γ * |Γ'| * ‖X‖ ≤ P.γ := by
        calc P.γ * |Γ'| * ‖X‖ ≤ P.γ * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hΓ' P.γ_nonneg) hX (norm_nonneg _)
                (mul_nonneg P.γ_nonneg zero_le_one)
          _ = P.γ := by rw [mul_one, mul_one]
      calc P.γ * |Γ'| * ‖X‖ ≤ P.γ := h1
        _ ≤ P.γ * (P.K * |Γ x₀|) := le_mul_of_one_le_right P.γ_nonneg (P.one_le_K_mul hhard)
        _ = ((1 : ℕ) : ℝ) * P.K * (P.γ * |Γ x₀|) := by rw [Nat.cast_one, one_mul]; ring
  | @inv c α w d g F0 F0' δ δ' hc hF0 hF0' hδ hδ' hanchor ih =>
    obtain ⟨hα, -, -, hcoef⟩ := hc.basic
    obtain ⟨-, hτg, -⟩ := hcoef rfl
    obtain ⟨hN, c', hc', hdc⟩ := ih
    have hN0 : 0 ≤ maj P Kind.coef α w g := (norm_nonneg _).trans hN
    have hδs : P.δs ≤ δ x₀ :=
      calc P.δs = P.e * P.τ0 := mul_comm _ _
        _ ≤ P.e * g := mul_le_mul_of_nonneg_left hτg P.e_pos.le
        _ ≤ δ x₀ := hanchor
    have hδ0 : 0 < δ x₀ := P.δs_pos.trans_le hδs
    have hCK := P.CK_pos
    have h1δ : 0 ≤ 1 / δ x₀ := div_nonneg zero_le_one hδ0.le
    have hm := hasDerivAt_diag diag (u := fun σ x => P.cut.finv (δ x) (F0 σ x))
      (u' := fun σ => P.cut.dfinv (F0 σ x₀) (δ x₀) (F0' σ) δ')
      (fun σ => P.cut.hasDerivAt_finv (hF0 σ) hδ hδ0)
    have hm0 : ‖diag (fun σ => P.cut.finv (δ x₀) (F0 σ x₀))‖ ≤ 1 / δ x₀ :=
      norm_diag_le hdiag h1δ (fun σ => P.cut.abs_finv_le hδ0 _)
    have hm1 : ‖diag (fun σ => P.cut.dfinv (F0 σ x₀) (δ x₀) (F0' σ) δ')‖ ≤ P.CK / δ x₀ ^ 2 :=
      norm_diag_le hdiag (div_nonneg hCK.le (sq_nonneg _)) (fun σ => P.cut.abs_dfinv_le hδ0 (hF0' σ) hδ')
    have hNa : 0 ≤ α * P.b ^ w := mul_nonneg hα (pow_nonneg P.b_nonneg w)
    have hkey : 1 / δ x₀ * maj P Kind.coef α w g ≤ α * P.b ^ w := by
      rw [one_div, inv_mul_le_iff₀ hδ0]
      calc maj P Kind.coef α w g = α * P.b ^ w * (P.e * g) := rfl
        _ ≤ α * P.b ^ w * δ x₀ := mul_le_mul_of_nonneg_left hanchor hNa
        _ = δ x₀ * (α * P.b ^ w) := mul_comm _ _
    have hkey0 : 0 ≤ 1 / δ x₀ * maj P Kind.coef α w g := mul_nonneg h1δ hN0
    obtain ⟨hv, hdv⟩ := mul_step h1δ hm0 hm1 hN hdc
    rw [maj_gen]
    refine ⟨hv.trans hkey, _, hm.fun_mul hc', hdv.trans ?_⟩
    have h1 : P.CK / δ x₀ ^ 2 * maj P Kind.coef α w g ≤ P.K * (α * P.b ^ w) := by
      calc P.CK / δ x₀ ^ 2 * maj P Kind.coef α w g
          = P.CK / δ x₀ * (1 / δ x₀ * maj P Kind.coef α w g) := by rw [sq]; ring
        _ ≤ P.K * (α * P.b ^ w) := mul_le_mul (P.CK_div_le_K hδs) hkey hkey0 hK.le
    have h2 : 1 / δ x₀ * (d * P.K * maj P Kind.coef α w g) ≤ d * P.K * (α * P.b ^ w) := by
      calc 1 / δ x₀ * (d * P.K * maj P Kind.coef α w g)
          = d * P.K * (1 / δ x₀ * maj P Kind.coef α w g) := by ring
        _ ≤ d * P.K * (α * P.b ^ w) := mul_le_mul_of_nonneg_left hkey (mul_nonneg (Nat.cast_nonneg d) hK.le)
    calc P.CK / δ x₀ ^ 2 * maj P Kind.coef α w g + 1 / δ x₀ * (d * P.K * maj P Kind.coef α w g)
        ≤ P.K * (α * P.b ^ w) + d * P.K * (α * P.b ^ w) := add_le_add h1 h2
      _ = ((d + 1 : ℕ) : ℝ) * P.K * (α * P.b ^ w) := by rw [Nat.cast_add, Nat.cast_one]; ring
  | @word a c αa αc wa wc da dc ga g ha hc iha ihc =>
    obtain ⟨hαa, -, -, -⟩ := ha.basic
    obtain ⟨hNa, a', ha', hda⟩ := iha
    obtain ⟨hNc, c', hc', hdc⟩ := ihc
    rw [maj_gen] at hNa hda
    obtain ⟨hv, hdv⟩ := bracket_step (mul_nonneg hαa (pow_nonneg P.b_nonneg wa)) hK.le
      (Nat.cast_nonneg da) hNa hda hNc hdc
    rw [maj_bracket]
    exact ⟨hv, _, hasDerivAt_bracket ha' hc', by rw [Nat.cast_add]; exact hdv⟩
  | @scale k c α w d g κm hκ hc ih =>
    obtain ⟨hN, c', hc', hdc⟩ := ih
    have hmaj : maj P k (κm * α) w g = κm * maj P k α w g := by
      simp only [maj]
      ring
    rw [hmaj]
    refine ⟨?_, κm • c', hc'.const_smul κm, ?_⟩
    · beta_reduce
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ]
      exact mul_le_mul_of_nonneg_left hN hκ
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ]
      calc κm * ‖c'‖ ≤ κm * (d * P.K * maj P k α w g) := mul_le_mul_of_nonneg_left hdc hκ
        _ = d * P.K * (κm * maj P k α w g) := by ring
  | soft X Γ Γ' hX hΓ hΓ' hΓ1 =>
    have hmaj : maj P Kind.pend 1 1 1 = P.γ := by
      simp only [maj, tail, one_mul, pow_one]
      exact P.b_mul_e
    rw [hmaj]
    refine ⟨?_, (P.γ * Γ') • X, (hΓ.const_mul P.γ).smul_const X, ?_⟩
    · beta_reduce
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg P.γ_nonneg]
      calc P.γ * |Γ x₀| * ‖X‖ ≤ P.γ * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΓ1 P.γ_nonneg) hX (norm_nonneg _)
              (mul_nonneg P.γ_nonneg zero_le_one)
        _ = P.γ := by rw [mul_one, mul_one]
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg P.γ_nonneg]
      calc P.γ * |Γ'| * ‖X‖ ≤ P.γ * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hΓ' P.γ_nonneg) hX (norm_nonneg _)
              (mul_nonneg P.γ_nonneg zero_le_one)
        _ = 1 * P.γ := by rw [mul_one, mul_one, one_mul]
        _ ≤ P.K * P.γ := mul_le_mul_of_nonneg_right P.one_le_K P.γ_nonneg
        _ = ((1 : ℕ) : ℝ) * P.K * P.γ := by rw [Nat.cast_one, one_mul]
  | @resid c α w d g F0 F0' δ δ' hc hF0 hF0' hδ hδ' hanchor ih =>
    obtain ⟨hα, -, -, hcoef⟩ := hc.basic
    obtain ⟨-, hτg, hg1⟩ := hcoef rfl
    obtain ⟨hN, c', hc', hdc⟩ := ih
    have hδs : P.δs ≤ δ x₀ :=
      calc P.δs = P.e * P.τ0 := mul_comm _ _
        _ ≤ P.e * g := mul_le_mul_of_nonneg_left hτg P.e_pos.le
        _ ≤ δ x₀ := hanchor
    have hδ0 : 0 < δ x₀ := P.δs_pos.trans_le hδs
    have hm := hasDerivAt_diag diag (u := fun σ x => 1 - P.cut.χ (F0 σ x / δ x))
      (u' := fun σ => -(P.cut.χ' (F0 σ x₀ / δ x₀) * (F0' σ / δ x₀ - F0 σ x₀ * δ' / δ x₀ ^ 2)))
      (fun σ => (P.cut.hasDerivAt_switch (hF0 σ) hδ hδ0.ne').const_sub 1)
    have hm0 : ‖diag (fun σ => 1 - P.cut.χ (F0 σ x₀ / δ x₀))‖ ≤ 1 :=
      norm_diag_le hdiag zero_le_one (fun σ => by
        rw [abs_of_nonneg (sub_nonneg.mpr (P.cut.le_one _))]
        exact sub_le_self 1 (P.cut.nonneg _))
    have hm1 : ‖diag (fun σ =>
        -(P.cut.χ' (F0 σ x₀ / δ x₀) * (F0' σ / δ x₀ - F0 σ x₀ * δ' / δ x₀ ^ 2)))‖ ≤ P.K :=
      norm_diag_le hdiag hK.le (fun σ => by
        rw [abs_neg]
        exact (P.cut.abs_dswitch_le hδ0 (hF0' σ) hδ').trans (P.four_X1_div_le_K hδs))
    have hNa : 0 ≤ α * P.b ^ w := mul_nonneg hα (pow_nonneg P.b_nonneg w)
    have hle : maj P Kind.coef α w g ≤ maj P Kind.pend α w 1 := by
      calc maj P Kind.coef α w g = α * P.b ^ w * (P.e * g) := rfl
        _ ≤ α * P.b ^ w * (P.e * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg1 P.e_pos.le) hNa
        _ = maj P Kind.pend α w 1 := by simp only [maj, tail, mul_one]
    obtain ⟨hv, hdv⟩ := mul_step zero_le_one hm0 hm1 hN hdc
    refine ⟨(hv.trans_eq (one_mul _)).trans hle, _, hm.fun_mul hc', hdv.trans ?_⟩
    calc P.K * maj P Kind.coef α w g + 1 * (d * P.K * maj P Kind.coef α w g)
        = ((d + 1 : ℕ) : ℝ) * P.K * maj P Kind.coef α w g := by rw [Nat.cast_add, Nat.cast_one]; ring
      _ ≤ ((d + 1 : ℕ) : ℝ) * P.K * maj P Kind.pend α w 1 :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg (Nat.cast_nonneg _) hK.le)
  | @transp a q αa αq wa wq da dq ga g ha hq iha ihq =>
    obtain ⟨hαa, -, -, -⟩ := ha.basic
    obtain ⟨hNa, a', ha', hda⟩ := iha
    obtain ⟨hNq, q', hq', hdq⟩ := ihq
    rw [maj_gen] at hNa hda
    obtain ⟨hv, hdv⟩ := bracket_step (mul_nonneg hαa (pow_nonneg P.b_nonneg wa)) hK.le
      (Nat.cast_nonneg da) hNa hda hNq hdq
    rw [maj_bracket]
    exact ⟨hv, _, hasDerivAt_bracket ha' hq', by rw [Nat.cast_add]; exact hdv⟩

/-- **(P3-der′) (i)**: a prefix record that is not an inverse has
`‖∂_xF‖ ≤ M·w·(2C_K/τ_0)·ε^{(1−κ_pre)w} ≤ M·w·K_pre`. -/
theorem p3der_i (hdiag : ∀ v, ‖diag v‖ ≤ ‖v‖) {k : Kind} {F : ℝ → 𝔸} {α : ℝ} {w d : ℕ} {g : ℝ}
    (h : Rec P diag x₀ k F α w d g) (hk : k ≠ Kind.gen) :
    ‖deriv F x₀‖ ≤ P.M α w * w * (2 * P.CK / P.τ0) * P.ε ^ ((1 - P.κ) * w) ∧
      P.M α w * w * (2 * P.CK / P.τ0) * P.ε ^ ((1 - P.κ) * w) ≤ P.M α w * w * P.Kpre := by
  obtain ⟨hα, hw, hd2, hcoef⟩ := h.basic
  obtain ⟨-, F', hF', hd⟩ := h.bound hdiag
  rw [hF'.deriv]
  have hK := P.K_pos
  have hNa : 0 ≤ α * P.b ^ w := mul_nonneg hα (pow_nonneg P.b_nonneg w)
  have htail : tail P k g ≤ P.e := by
    cases k with
    | coef =>
      have := (hcoef rfl).2.2
      calc tail P Kind.coef g = P.e * g := rfl
        _ ≤ P.e * 1 := mul_le_mul_of_nonneg_left this P.e_pos.le
        _ = P.e := mul_one _
    | gen => exact absurd rfl hk
    | pend => exact le_rfl
  have htail0 : 0 ≤ tail P k g := by
    cases k with
    | coef => exact mul_nonneg P.e_pos.le (P.τ0_pos.le.trans (hcoef rfl).2.1)
    | gen => exact absurd rfl hk
    | pend => exact P.e_pos.le
  have hd2' : (d : ℝ) ≤ 2 * w := by exact_mod_cast hd2
  have hCKτ : 0 ≤ 2 * P.CK / P.τ0 := div_nonneg (mul_nonneg zero_le_two P.CK_pos.le) P.τ0_pos.le
  constructor
  · calc ‖F'‖ ≤ d * P.K * maj P k α w g := hd
      _ = d * P.K * (α * P.b ^ w * tail P k g) := rfl
      _ ≤ 2 * w * P.K * (α * P.b ^ w * P.e) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hd2' hK.le)
          (mul_le_mul_of_nonneg_left htail hNa) (mul_nonneg hNa htail0)
          (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg w)) hK.le)
      _ = w * (2 * (P.K * P.e)) * (α * P.b ^ w) := by ring
      _ = w * (2 * (P.CK / P.τ0)) * (P.M α w * P.ε ^ ((1 - P.κ) * w)) := by
        rw [P.K_mul_e, P.M_mul_rpow]
      _ = P.M α w * w * (2 * P.CK / P.τ0) * P.ε ^ ((1 - P.κ) * w) := by ring
  · have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hexp : 1 - P.κ ≤ (1 - P.κ) * w := le_mul_of_one_le_right (sub_nonneg.mpr P.κ_le) hw'
    have hpow : P.ε ^ ((1 - P.κ) * w) ≤ P.ε ^ (1 - P.κ) :=
      Real.rpow_le_rpow_of_exponent_ge P.ε_pos P.ε_le hexp
    have hM := P.M_nonneg hα w
    calc P.M α w * w * (2 * P.CK / P.τ0) * P.ε ^ ((1 - P.κ) * w)
        ≤ P.M α w * w * (2 * P.CK / P.τ0) * P.ε ^ (1 - P.κ) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hM (Nat.cast_nonneg w)) hCKτ)
      _ = P.M α w * w * P.Kpre := by
        unfold Par.Kpre
        ring

end

end I1P3
