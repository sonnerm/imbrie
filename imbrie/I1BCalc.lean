import imbrie.I1Retract
import imbrie.I1LipAux
import imbrie.TCCompletedMap

/-!
# I1BCalc: the analytic steps of `i1_bounds.md` §5 that a run needs, at one point of one line

Round of 2026-12-07, worker B1. Everything is at one point `x₀` of one coordinate line (IB 5.0:
"`∂ = ∂_x` of the physical value, almost everywhere"). The bounds are proved through **local slopes**
(`SlopeLE`): `∀ η > 0, eventually ‖f x − f x₀‖ ≤ (s + η)|x − x₀|`; a derivative, where it exists, has
norm at most the slope (`norm_le_of_slopeLE`). No step below needs a derivative of an operation that
is only Lipschitz (the cap, the ordered eigenvalues, the completed map): the slope is enough.

* `norm_le_of_slopeLE`, `slopeLE_of_hasDerivAt`, `norm_deriv_le_of_lip`: the calculus of slopes.
* `norm_deriv_retr_le` (IB 5.3 item 3, the cap): `‖∂Â_t‖ ≤ 2‖∂A_t‖` wherever `Â_t = retr_{M_t}(A_t)`
  is differentiable (`I1Retract.lipschitzWith_retr`).
* `abs_deriv_le_of_table` (IB 5.2, the table lemma): if an eigenvalue moves by at most
  `‖K(x) − K(x₀)‖ + c|x − x₀|²` (Weyl, `BoundedMBL.OrderedHermitianWeyl.sorted_sub_le`, plus the
  second-order term of the compression of `iso2.md` §5 Step 3, `I1Lip.cblock_sub_le`), then
  `|∂λ| ≤ ‖∂K‖`.
* `psi_scale`, `Tg` (FR 5.2 `T_B = χ_BΨ_B + (1 − χ_B)τ_B` with `Ψ_B = ∫μ_0(t)e^{itK/g}·e^{−itK/g}dt`,
  `TC.Psi`), `Tg_lip`, `Tg_defect` (W6′ for one map, finite differences:
  `‖T(x)V − T(x₀)V‖ ≤ (2|Δχ| + 2m₁‖Δ(K/g)‖)‖V‖`, from `TC.M3_gate`, `TC.M2_lipschitz` at `g = 1`).
* `foldT`, `foldT_lip`, `foldT_defect` (W6, the composite `𝒯 = T_{B_r} ∘ ⋯ ∘ T_{B_1}`: the defects add
  with no growth factor; list version of `TC.M3_telescope`).
* `split_deriv_le` (IB 5.3 item 1, the split): if the maps move by `(Θ + η)|x − x₀|‖V‖` uniformly in `V`,
  then `‖∂(𝒯Φ)‖ ≤ Θ‖Φ(x₀)‖ + ‖∂Φ‖`.
-/

set_option autoImplicit false

noncomputable section

namespace I1BCalc

open Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ## 1. Local slopes -/

section Slope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local slope of `f` at `x₀` is at most `s`. -/
def SlopeLE (f : ℝ → E) (x₀ s : ℝ) : Prop :=
  ∀ η > 0, ∀ᶠ x in 𝓝 x₀, ‖f x - f x₀‖ ≤ (s + η) * |x - x₀|

/-- A nonnegative defect `e` (vanishing at `x₀`) of local slope at most `s`. -/
def SmallLE (e : ℝ → ℝ) (x₀ s : ℝ) : Prop :=
  ∀ η > 0, ∀ᶠ x in 𝓝 x₀, e x ≤ (s + η) * |x - x₀|

theorem slopeLE_of_hasDerivAt {f : ℝ → E} {f' : E} {x₀ : ℝ} (hf : HasDerivAt f f' x₀) :
    SlopeLE f x₀ ‖f'‖ :=
  I1LipAux.slope_le_of_hasDerivAt hf

omit [NormedSpace ℝ E] in
theorem SlopeLE.smallLE {f : ℝ → E} {x₀ s : ℝ} (h : SlopeLE f x₀ s) :
    SmallLE (fun x => ‖f x - f x₀‖) x₀ s := h

/-- **A derivative has norm at most the local slope.** -/
theorem norm_le_of_slopeLE {f : ℝ → E} {f' : E} {x₀ s : ℝ} (hf : HasDerivAt f f' x₀)
    (h : SlopeLE f x₀ s) : ‖f'‖ ≤ s := by
  have hs := hasDerivAt_iff_tendsto_slope.mp hf
  have ht : Tendsto (fun t => ‖slope f x₀ t‖) (𝓝[≠] x₀) (𝓝 ‖f'‖) :=
    (continuous_norm.tendsto f').comp hs
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hle : ‖f'‖ ≤ s + ε / 2 := by
    refine le_of_tendsto ht ?_
    filter_upwards [nhdsWithin_le_nhds (h (ε / 2) (by positivity)), self_mem_nhdsWithin]
      with t ht1 ht2
    have hne : t - x₀ ≠ 0 := sub_ne_zero.mpr ht2
    have hpos : 0 < |t - x₀| := abs_pos.mpr hne
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ hpos]
    linarith [ht1, mul_comm (s + ε / 2) |t - x₀|]
  linarith

theorem SmallLE.mono {e e' : ℝ → ℝ} {x₀ s s' : ℝ} (h : SmallLE e x₀ s) (hs : s ≤ s')
    (he : ∀ᶠ x in 𝓝 x₀, e' x ≤ e x) : SmallLE e' x₀ s' := by
  intro η hη
  filter_upwards [h η hη, he] with x hx hx'
  exact hx'.trans <| hx.trans <| mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem SmallLE.add {e e' : ℝ → ℝ} {x₀ s s' : ℝ} (h : SmallLE e x₀ s) (h' : SmallLE e' x₀ s') :
    SmallLE (fun x => e x + e' x) x₀ (s + s') := by
  intro η hη
  filter_upwards [h (η / 2) (by positivity), h' (η / 2) (by positivity)] with x hx hx'
  linarith

theorem SmallLE.const_mul {e : ℝ → ℝ} {x₀ s c : ℝ} (hc : 0 ≤ c) (h : SmallLE e x₀ s) :
    SmallLE (fun x => c * e x) x₀ (c * s) := by
  intro η hη
  filter_upwards [h (η / (c + 1)) (by positivity)] with x hx
  have hx' := mul_le_mul_of_nonneg_left hx hc
  have h1 : c * (η / (c + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (by linarith : c ≤ c + 1) hη.le
    linarith
  have h2 : c * ((s + η / (c + 1)) * |x - x₀|) ≤ (c * s + η) * |x - x₀| := by
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (x - x₀))
    linarith
  linarith

theorem smallLE_zero (x₀ : ℝ) : SmallLE (fun _ => 0) x₀ 0 := by
  intro η hη
  exact Eventually.of_forall fun x => by positivity

theorem SmallLE.list_sum {ι : Type*} (l : List ι) {e : ι → ℝ → ℝ} {x₀ : ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ l, SmallLE (e i) x₀ (c i)) :
    SmallLE (fun x => (l.map fun i => e i x).sum) x₀ (l.map c).sum := by
  induction l with
  | nil => simpa using smallLE_zero x₀
  | cons a l ih =>
    have := (h a List.mem_cons_self).add (ih fun i hi => h i (List.mem_cons_of_mem a hi))
    simpa using this

/-- Lipschitz transfer: if `‖f x − f x₀‖ ≤ L‖g x − g x₀‖` near `x₀` then `‖f′‖ ≤ L‖g′‖`. -/
theorem norm_deriv_le_of_lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {x₀ L : ℝ} (hL : 0 ≤ L)
    (hf : HasDerivAt f f' x₀) (hg : HasDerivAt g g' x₀)
    (h : ∀ᶠ x in 𝓝 x₀, ‖f x - f x₀‖ ≤ L * ‖g x - g x₀‖) : ‖f'‖ ≤ L * ‖g'‖ := by
  refine norm_le_of_slopeLE hf ?_
  have h1 := ((slopeLE_of_hasDerivAt hg).smallLE).const_mul hL
  intro η hη
  filter_upwards [h1 η hη, h] with x hx hx'
  exact hx'.trans hx

end Slope

/-! ## 2. The cap (IB 5.3 item 3) -/

section Cap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The cap costs a factor `2`**: wherever `Â = retr_M(A)` is differentiable,
`‖∂Â‖ ≤ 2‖∂A‖` (the radial retraction is 2-Lipschitz, `I1Retract.lipschitzWith_retr`). -/
theorem norm_deriv_retr_le {A : ℝ → E} {A' Ah' : E} {M x₀ : ℝ} (hM : 0 ≤ M)
    (hA : HasDerivAt A A' x₀) (hAh : HasDerivAt (fun x => I1Retract.retr M (A x)) Ah' x₀) :
    ‖Ah'‖ ≤ 2 * ‖A'‖ := by
  refine norm_deriv_le_of_lip (by norm_num) hAh hA (Eventually.of_forall fun x => ?_)
  have h := (I1Retract.lipschitzWith_retr (E := E) hM).dist_le_mul (A x) (A x₀)
  simpa [dist_eq_norm] using h

end Cap

/-! ## 3. The table lemma (IB 5.2) -/

section Table

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The table lemma, derivative form.** If `|λ(x) − λ(x₀)| ≤ ‖K(x) − K(x₀)‖ + c|x − x₀|²` near `x₀`
(Weyl's inequality, with the second-order term of a moving compression), then `|∂λ| ≤ ‖∂K‖`. -/
theorem abs_deriv_le_of_table {lam : ℝ → ℝ} {K : ℝ → E} {lam' : ℝ} {K' : E} {x₀ c : ℝ}
    (hl : HasDerivAt lam lam' x₀) (hK : HasDerivAt K K' x₀)
    (h : ∀ᶠ x in 𝓝 x₀, |lam x - lam x₀| ≤ ‖K x - K x₀‖ + c * |x - x₀| ^ 2) :
    |lam'| ≤ ‖K'‖ := by
  have := norm_le_of_slopeLE hl (s := ‖K'‖) ?_
  · simpa [Real.norm_eq_abs] using this
  intro η hη
  have hsK := slopeLE_of_hasDerivAt hK (η / 2) (by positivity)
  have hnear : ∀ᶠ x in 𝓝 x₀, c * |x - x₀| ≤ η / 2 := by
    have hcont : Continuous fun x : ℝ => c * |x - x₀| := by fun_prop
    have := hcont.tendsto x₀
    simp only [sub_self, abs_zero, mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [h, hsK, hnear] with x hx hx1 hx2
  rw [Real.norm_eq_abs]
  have h3 : c * |x - x₀| ^ 2 ≤ η / 2 * |x - x₀| := by
    have := mul_le_mul_of_nonneg_right hx2 (abs_nonneg (x - x₀))
    rw [sq]
    linarith
  linarith

end Table

/-! ## 4. One gated map and the composite (W6′, W6) -/

section Map

open MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Ψ_g(K) = Ψ_1(K/g)` (the integrand `e^{i(t/g)K}` is `e^{it(K/g)}`). -/
theorem psi_scale (μ : Measure ℝ) (g : ℝ) (K W : Matrix n n ℂ) :
    TC.Psi μ g K W = TC.Psi μ 1 ((g⁻¹ : ℝ) • K) W := by
  unfold TC.Psi TC.conj TC.U
  congr 1
  funext t
  have h : (t / g) • (Complex.I • K) = (t / 1) • (Complex.I • ((g⁻¹ : ℝ) • K)) := by
    rw [div_one, smul_comm Complex.I (g⁻¹ : ℝ) K, smul_smul, div_eq_mul_inv]
  rw [h]

omit [Fintype n] [DecidableEq n] in
theorem herm_smul_real {K : Matrix n n ℂ} (hK : K.IsHermitian) (r : ℝ) : (r • K).IsHermitian :=
  hK.smul (IsSelfAdjoint.all _)

/-- `T(W) = χ Ψ_g(K)(W) + (1 − χ) τ(W)` (FR 5.2 l.488–489). -/
def Tg (μ : Measure ℝ) (χ g : ℝ) (K : Matrix n n ℂ) (τ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (W : Matrix n n ℂ) : Matrix n n ℂ :=
  (χ : ℂ) • TC.Psi μ g K W + ((1 - χ : ℝ) : ℂ) • τ W

theorem Tg_eq_gate (μ : Measure ℝ) [IsFiniteMeasure μ] {χ g : ℝ} {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (τ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (W : Matrix n n ℂ) :
    Tg μ χ g K τ W = TC.gate χ (TC.PsiL μ (herm_smul_real hK g⁻¹) 1) τ W := by
  rw [Tg, TC.gate_apply, psi_scale]
  rfl

/-- One gated map is `1`-Lipschitz (a linear contraction, `TC.M3_gate_contraction`). -/
theorem Tg_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] {χ g : ℝ} {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (hχ : 0 ≤ χ ∧ χ ≤ 1) {τ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hτ : TC.Contraction τ) (V V' : Matrix n n ℂ) :
    ‖Tg μ χ g K τ V - Tg μ χ g K τ V'‖ ≤ ‖V - V'‖ := by
  rw [Tg_eq_gate μ hK, Tg_eq_gate μ hK, ← map_sub]
  exact TC.M3_gate_contraction hχ.1 hχ.2 (TC.PsiL_contraction μ _ 1) hτ (V - V')

theorem Tg_contr (μ : Measure ℝ) [IsProbabilityMeasure μ] {χ g : ℝ} {K : Matrix n n ℂ}
    (hK : K.IsHermitian) (hχ : 0 ≤ χ ∧ χ ≤ 1) {τ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hτ : TC.Contraction τ) (V : Matrix n n ℂ) : ‖Tg μ χ g K τ V‖ ≤ ‖V‖ := by
  have h := Tg_lip (g := g) μ hK hχ hτ V 0
  have h0 : Tg μ χ g K τ 0 = 0 := by
    rw [Tg_eq_gate μ hK, map_zero]
  rwa [h0, sub_zero, sub_zero] at h

/-- **W6′ for one map, finite differences** (`TC.M3_gate` with `TC.M2_lipschitz` at `g = 1`, the
threshold moved into `K/g` by `psi_scale`): `‖T(x)V − T(x₀)V‖ ≤ (2|χ − χ₀| + 2m₁‖K/g − K₀/g₀‖)‖V‖`. -/
theorem Tg_defect (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Integrable (fun t => |t|) μ)
    {χ χ₀ g g₀ : ℝ} {K K₀ : Matrix n n ℂ} (hK : K.IsHermitian) (hK₀ : K₀.IsHermitian)
    (hχ₀ : 0 ≤ χ₀ ∧ χ₀ ≤ 1) {τ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hτ : TC.Contraction τ)
    (V : Matrix n n ℂ) :
    ‖Tg μ χ g K τ V - Tg μ χ₀ g₀ K₀ τ V‖ ≤
      (2 * |χ - χ₀| + 2 * (∫ t, |t| ∂μ) * ‖(g⁻¹ : ℝ) • K - (g₀⁻¹ : ℝ) • K₀‖) * ‖V‖ := by
  rw [Tg_eq_gate μ hK, Tg_eq_gate μ hK₀]
  have hL : ∀ W, ‖TC.PsiL μ (herm_smul_real hK g⁻¹) 1 W - TC.PsiL μ (herm_smul_real hK₀ g₀⁻¹) 1 W‖
      ≤ (2 * (∫ t, |t| ∂μ) * ‖(g⁻¹ : ℝ) • K - (g₀⁻¹ : ℝ) • K₀‖) * ‖W‖ := fun W => by
    have := TC.PsiL_lipschitz μ hμ (herm_smul_real hK g⁻¹) (herm_smul_real hK₀ g₀⁻¹)
      one_pos W
    simpa [div_one] using this
  have h := TC.M3_gate (χ := χ) hχ₀.1 (TC.PsiL_contraction μ (herm_smul_real hK g⁻¹) 1) hτ hL V
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hm : 0 ≤ 2 * (∫ t, |t| ∂μ) * ‖(g⁻¹ : ℝ) • K - (g₀⁻¹ : ℝ) • K₀‖ :=
    mul_nonneg (mul_nonneg zero_le_two (integral_nonneg fun t => abs_nonneg t)) (norm_nonneg _)
  have hχm := mul_le_mul_of_nonneg_right hχ₀.2 hm
  linarith

/-- The composite `𝒯 = T_{b_r} ∘ ⋯ ∘ T_{b_1}` over a list (the first applied first). -/
def foldT {β : Type*} (T : β → Matrix n n ℂ → Matrix n n ℂ) (l : List β) (W : Matrix n n ℂ) :
    Matrix n n ℂ :=
  l.foldl (fun V b => T b V) W

omit [Fintype n] [DecidableEq n] in
@[simp] theorem foldT_nil {β : Type*} (T : β → Matrix n n ℂ → Matrix n n ℂ) (W : Matrix n n ℂ) :
    foldT T [] W = W := rfl

omit [Fintype n] [DecidableEq n] in
theorem foldT_cons {β : Type*} (T : β → Matrix n n ℂ → Matrix n n ℂ) (b : β) (l : List β)
    (W : Matrix n n ℂ) : foldT T (b :: l) W = foldT T l (T b W) := rfl

theorem foldT_lip {β : Type*} {T : β → Matrix n n ℂ → Matrix n n ℂ} {l : List β}
    (hT : ∀ b ∈ l, ∀ V V', ‖T b V - T b V'‖ ≤ ‖V - V'‖) (V V' : Matrix n n ℂ) :
    ‖foldT T l V - foldT T l V'‖ ≤ ‖V - V'‖ := by
  induction l generalizing V V' with
  | nil => simp
  | cons b l ih =>
    rw [foldT_cons, foldT_cons]
    exact (ih (fun c hc => hT c (List.mem_cons_of_mem b hc)) _ _).trans
      (hT b List.mem_cons_self V V')

/-- **The defects of a composite add** (list form of `TC.M3_telescope`). -/
theorem foldT_defect {β : Type*} {T T₀ : β → Matrix n n ℂ → Matrix n n ℂ} {l : List β}
    {e : β → ℝ} (hT : ∀ b ∈ l, ∀ V V', ‖T b V - T b V'‖ ≤ ‖V - V'‖)
    (hT₀ : ∀ b ∈ l, ∀ V, ‖T₀ b V‖ ≤ ‖V‖) (he : ∀ b ∈ l, ∀ V, ‖T b V - T₀ b V‖ ≤ e b * ‖V‖)
    (he0 : ∀ b ∈ l, 0 ≤ e b) (W : Matrix n n ℂ) :
    ‖foldT T l W - foldT T₀ l W‖ ≤ (l.map e).sum * ‖W‖ := by
  induction l generalizing W with
  | nil => simp
  | cons b l ih =>
    rw [foldT_cons, foldT_cons, List.map_cons, List.sum_cons]
    have hT' : ∀ c ∈ l, ∀ V V', ‖T c V - T c V'‖ ≤ ‖V - V'‖ :=
      fun c hc => hT c (List.mem_cons_of_mem b hc)
    have h1 := foldT_lip hT' (T b W) (T₀ b W)
    have h2 := ih hT' (fun c hc => hT₀ c (List.mem_cons_of_mem b hc))
      (fun c hc => he c (List.mem_cons_of_mem b hc)) (fun c hc => he0 c (List.mem_cons_of_mem b hc))
      (T₀ b W)
    have h3 := he b List.mem_cons_self W
    have h4 := hT₀ b List.mem_cons_self W
    have hs : 0 ≤ (l.map e).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact he0 c (List.mem_cons_of_mem b hc)
    calc ‖foldT T l (T b W) - foldT T₀ l (T₀ b W)‖
        ≤ ‖foldT T l (T b W) - foldT T l (T₀ b W)‖ + ‖foldT T l (T₀ b W) - foldT T₀ l (T₀ b W)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ e b * ‖W‖ + (l.map e).sum * ‖T₀ b W‖ := add_le_add (h1.trans h3) h2
      _ ≤ e b * ‖W‖ + (l.map e).sum * ‖W‖ := by gcongr
      _ = (e b + (l.map e).sum) * ‖W‖ := by ring

theorem foldT_contr {β : Type*} {T : β → Matrix n n ℂ → Matrix n n ℂ} {l : List β}
    (hT : ∀ b ∈ l, ∀ V, ‖T b V‖ ≤ ‖V‖) (W : Matrix n n ℂ) : ‖foldT T l W‖ ≤ ‖W‖ := by
  induction l generalizing W with
  | nil => simp
  | cons b l ih =>
    rw [foldT_cons]
    exact (ih (fun c hc => hT c (List.mem_cons_of_mem b hc)) _).trans (hT b List.mem_cons_self W)

end Map

/-! ## 5. The split (IB 5.3 item 1) -/

section Split

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The split**: if the maps `T x` are `1`-Lipschitz at `x₀` and move by `(Θ + η)|x − x₀|‖V‖`
uniformly in `V` near `x₀`, then `‖∂_x(T(x)Φ(x))‖ ≤ Θ‖Φ(x₀)‖ + ‖∂Φ‖` wherever it is differentiable. -/
theorem split_deriv_le {T : ℝ → Matrix n n ℂ → Matrix n n ℂ} {Φ : ℝ → Matrix n n ℂ}
    {Φ' D' : Matrix n n ℂ} {x₀ Θ : ℝ} (hΘ : 0 ≤ Θ) (hΦ : HasDerivAt Φ Φ' x₀)
    (hD : HasDerivAt (fun x => T x (Φ x)) D' x₀)
    (hlip : ∀ V V', ‖T x₀ V - T x₀ V'‖ ≤ ‖V - V'‖)
    (hdef : ∀ η > 0, ∀ᶠ x in 𝓝 x₀, ∀ V, ‖T x V - T x₀ V‖ ≤ (Θ + η) * |x - x₀| * ‖V‖) :
    ‖D'‖ ≤ Θ * ‖Φ x₀‖ + ‖Φ'‖ := by
  refine norm_le_of_slopeLE hD ?_
  intro η hη
  set N := ‖Φ x₀‖
  have hN : 0 ≤ N := norm_nonneg _
  set η₁ : ℝ := η / (3 * (N + 1)) with hη₁
  set δ₁ : ℝ := min 1 (η / (3 * (Θ + 1))) with hδ₁
  have hη₁0 : 0 < η₁ := by positivity
  have hδ₁0 : 0 < δ₁ := lt_min one_pos (by positivity)
  have hδ₁1 : δ₁ ≤ 1 := min_le_left _ _
  have hδ₁2 : δ₁ ≤ η / (3 * (Θ + 1)) := min_le_right _ _
  have hcont : ∀ᶠ x in 𝓝 x₀, ‖Φ x‖ ≤ N + δ₁ := by
    have h := hΦ.continuousAt.norm
    exact h.eventually (ge_mem_nhds (by linarith))
  have hsΦ := slopeLE_of_hasDerivAt hΦ (η / 3) (by positivity)
  filter_upwards [hdef η₁ hη₁0, hcont, hsΦ] with x hx1 hx2 hx3
  have hax := abs_nonneg (x - x₀)
  have e1 : ‖T x (Φ x) - T x₀ (Φ x)‖ ≤ (Θ + η₁) * |x - x₀| * (N + δ₁) :=
    (hx1 (Φ x)).trans (mul_le_mul_of_nonneg_left hx2 (by positivity))
  have e2 : ‖T x₀ (Φ x) - T x₀ (Φ x₀)‖ ≤ (‖Φ'‖ + η / 3) * |x - x₀| := (hlip _ _).trans hx3
  have key : (Θ + η₁) * (N + δ₁) ≤ Θ * N + 2 * η / 3 := by
    have a1 : Θ * δ₁ ≤ η / 3 := by
      have := mul_le_mul_of_nonneg_left hδ₁2 hΘ
      have h3 : Θ * (η / (3 * (Θ + 1))) ≤ η / 3 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have := mul_le_mul_of_nonneg_right (by linarith : Θ ≤ Θ + 1) hη.le
        linarith
      linarith
    have a2 : η₁ * (N + δ₁) ≤ η / 3 := by
      have h1 : η₁ * (N + δ₁) ≤ η₁ * (N + 1) := mul_le_mul_of_nonneg_left (by linarith) hη₁0.le
      have h2 : η₁ * (N + 1) = η / 3 := by
        rw [hη₁]
        field_simp
      linarith
    linarith
  calc ‖T x (Φ x) - T x₀ (Φ x₀)‖
      ≤ ‖T x (Φ x) - T x₀ (Φ x)‖ + ‖T x₀ (Φ x) - T x₀ (Φ x₀)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (Θ + η₁) * |x - x₀| * (N + δ₁) + (‖Φ'‖ + η / 3) * |x - x₀| := add_le_add e1 e2
    _ = ((Θ + η₁) * (N + δ₁)) * |x - x₀| + (‖Φ'‖ + η / 3) * |x - x₀| := by ring
    _ ≤ (Θ * N + 2 * η / 3) * |x - x₀| + (‖Φ'‖ + η / 3) * |x - x₀| := by gcongr
    _ = (Θ * N + ‖Φ'‖ + η) * |x - x₀| := by ring

end Split

end I1BCalc
