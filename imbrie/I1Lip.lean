import imbrie.I1DK
import imbrie.I1LipAux

/-!
# I1Lip: the abstract core of Lemma Lip (a)–(e) of `iso2.md` §5 (W6ρ′ of `i1_bounds.md`)

Round of 2026-12-07, worker L6 (took over from a stopped worker; its trace norm is in `I1LipAux`).
Sources at the tip `a929821`: `iso2.md` l.520–535 (statement), l.560–621 (proof of (e) by the convex
expansion, Steps 0–4), l.627–633 (no gluing); `i1_repairs.md` item 3 (l.47); `judge_i1_repairs.md`
§3.3 (l.248–256) and W-2 (l.141); IB `i1_bounds.md` §1 W6ρ′ (l.128–138), Lemma JR (iii) (l.195–214),
independence of the choices (l.292–294), 5.2 "States" and GAP-Lip (l.845–877). (The brief's "IB
l.145–156" is an older numbering: at the tip those lines are W7/W8; the expansion is Lemma JR (iii).)

**Objects.** A cell with units `u : Fin n` in the order of birth (free sites and cores), factors
`ℂ^{d u}`, cell space `Cell d = ⊗_u ℂ^{d u}` (`I1LipAux`). At a point: gates `χ_u ∈ [0, 1]` (a free
site has `χ = 1` and a constant basis); conditional orthonormal bases `B u y` of the factor of `u`
(depending on the labels of older units only: `Causal`); `cellState p χ B = Σ_y w(y) P_y`,
`w(y) = ∏_u (χ_u 1[y_u = p_u] + (1 − χ_u)/d_u)`, `P_y` the projector on `⊗_u B_u(y)(y_u)`: this is
IB Lemma JR (iii) taken as the definition. `Collapsed B k`: the younger units' bases do not depend
on the label of `k` (W11 (b) where `χ_k = 0`). Trace norm `trN` = sup of `|tr(AX)|` over `‖X‖ ≤ 1`.

**Headline statements** (all proved, no `sorry`):
* `cellState_sub_le` (item 2; Steps 0–4 in finite differences): for two points, if every unit with
  `χ_u = 0` at the first point is `Collapsed` there and every unit with `χ_u > 0` there moves its
  vectors by sines `≤ s_u`: `‖ϱ − ϱ′‖₁ ≤ Σ_u [2|χ_u − χ′_u| + 2·1_{χ_u > 0} s_u]`. No gap, no motion
  bound is asked of a unit with `χ_u = 0`. `cellState_sub_le_gap`: the same with
  `s_u = κ_u/(g_u − κ_u)` from the sin θ theorem (`I1DK.sin_theta_two_sided`).
* `lipE_slope` (**(e) at every point, no exceptional set**): under `LipHyp` at `t₀` and local slopes
  `m_u` of the gates and `k_u` of the conditional blocks, the local slope of `t ↦ ϱ(t)` in trace norm
  is `≤ Σ_u [2 m_u + 2·1_{χ_u(t₀) > 0} k_u/g_u]`. `lipE_deriv`: the derivative form.
* `cblock_slope`, `lemmaLip_e_ph` (Step 3 and **the paper's (e)**): with the conditional blocks the
  compressions `J_y† K_u^{ph} J_y` of the full tables, `K_u^{ph}` commuting with `J_y J_y†` and the
  vectors moving Lipschitz, `‖∂ϱ‖₁ ≤ Σ_u [2|∂χ_u| + 2·1_{χ_u > 0}‖∂K_u^{ph}‖/g_u]`.

**What the formal run has to supply to get (e) from `lemmaLip_e_ph`**, at a point of a coordinate
line in `U`: the units of the cell (G1), (G3); gates in `[0, 1]` (FR 5.2); bases as in Lemma JR (ii)
chosen as in Lemma Lip (b) (eigenvectors of the ordered blocks, phases a function of the block,
Lipschitz; a fixed basis on the units of `𝒜`); `coll`: W11 (b) where `χ_u = 0`; `sa`, `gap`, `eig`:
W11 (c) and the gate (G) where `χ_u > 0`; `weyl`: Weyl's inequality for the ordered eigenvalues;
`hcomm`: W11 (c) (block form) and the support of `K_u^{ph}` (the Claim in the proof of (a)–(d));
differentiability of the state, gates and tables (Rademacher; not needed by `lipE_slope`).
W5 (`‖∂K^{ph}‖ ≤ 2`) and W6 (gate) then bound the right side; they are not used in the proof.

**Findings.** No statement or constant of (e) fails: constant `2` (with `2(1 − 1/d)` for the
weights) as stated. Two points that the paper leaves implicit and the finite-difference form needs:
(i) the indicator sits at the base point, and the telescoping must move the **older** units first
(`tel`): then only the base point need be collapsed; moving the younger ones first would need the
younger bases to ignore the label at both points. (ii) Step 3 has a second-order term:
`‖ΔK^{(η)}‖ ≤ ‖ΔK^{ph}‖ + 2 Σ sin² ‖K^{ph}‖` (`cblock_sub_le`); it drops out of the slope.

**Remaining between these statements and Lemma Lip:** that the formal run's objects satisfy
`LipHyp`, `hcomm`, `hmove` near every point of `U` (the paper's proof of (a)–(d): continuity of
the gaps, Riesz projectors); `trN` equals the
sum of singular values (standard, not proved); the a.e. statement in all coordinates is the
derivative form applied on each coordinate line.

**Edits other files need** (not made): `iso2.md` §5 proof of (e): add (i) and (ii) above, cite this
file; `state_of_proof.md` §4.1 rows "Lemma Lip (a)–(d)" and "Lemma Lip (e)": abstract core in Lean
(`I1Lip`), the formal run's objects not; IB §1 W6ρ′ note: the same.
-/

set_option autoImplicit false

namespace I1Lip

open scoped InnerProductSpace
open I1DK (proj)
open I1LipAux
open Filter Topology

noncomputable section

/-! ## 2. The cell state as a convex combination of product states (IB Lemma JR (iii)) -/

variable {n : ℕ} {d : Fin n → ℕ}

/-- The weight of the label `a` of a unit with gate value `χ` and plus label `p`:
`χ 1[a = p] + (1 − χ)/d` (FR 5.2; IB Lemma JR (iii)). A free site is a unit with `χ = 1`. -/
def wt (d₀ : ℕ) (χ : ℝ) (p a : Fin d₀) : ℝ := χ * (if a = p then 1 else 0) + (1 - χ) / d₀

/-- The weight of a label of the cell, `w(y) = ∏_u w_u(y_u)`. -/
def W (p : ∀ u, Fin (d u)) (χ : Fin n → ℝ) (y : Lab d) : ℝ := ∏ u, wt (d u) (χ u) (p u) (y u)

variable (d) in
/-- Conditional orthonormal bases: `B u y` is the basis of the factor of `u` used at the labels `y`
(for a core with `χ > 0` its conditional eigenbasis; for a collapsed core any basis; for a free
site the `Z` basis). The vector of `u` at `y` is `B u y (y u)`. -/
abbrev Bases : Type := ∀ u, Lab d → OrthonormalBasis (Fin (d u)) ℂ (Fac d u)

/-- The basis of `u` depends on the labels of older units only (the controls are older: (G3)). -/
def Causal (B : Bases d) : Prop :=
  ∀ u (y y' : Lab d), (∀ v, v < u → y v = y' v) → B u y = B u y'

/-- The younger units do not see the label of `k` (W11 (b) at a point where `χ_k = 0`). -/
def Collapsed (B : Bases d) (k : Fin n) : Prop :=
  ∀ v, k < v → ∀ (y : Lab d) (c : Fin (d k)), B v (Function.update y k c) = B v y

/-- The vectors at the labels `y`. -/
def vec (B : Bases d) (y : Lab d) : ∀ u, Fac d u := fun u => B u y (y u)

/-- **The cell state** `ϱ_c^+ = Σ_y w(y) P_y`, `P_y` the projector on `⊗_u B_u(y)(y_u)`. -/
def cellState (p : ∀ u, Fin (d u)) (χ : Fin n → ℝ) (B : Bases d) : Cell d →L[ℂ] Cell d :=
  ∑ y : Lab d, ((W p χ y : ℝ) : ℂ) • proj (pvec d (vec B y))

theorem wt_nonneg {d₀ : ℕ} {χ : ℝ} (h : 0 ≤ χ ∧ χ ≤ 1) (p a : Fin d₀) : 0 ≤ wt d₀ χ p a := by
  unfold wt
  have h1 : 0 ≤ (1 - χ) / d₀ := div_nonneg (sub_nonneg.mpr h.2) (Nat.cast_nonneg _)
  have h2 : 0 ≤ χ * (if a = p then (1 : ℝ) else 0) :=
    mul_nonneg h.1 (by split_ifs <;> [exact zero_le_one; exact le_rfl])
  exact add_nonneg h2 h1

theorem sum_wt {d₀ : ℕ} (χ : ℝ) (p : Fin d₀) : ∑ a, wt d₀ χ p a = 1 := by
  have hd : (d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos p).ne'
  simp only [wt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one, mul_div_cancel₀ _ hd, add_sub_cancel]

theorem sum_abs_wt_sub_le {d₀ : ℕ} (χ χ' : ℝ) (p : Fin d₀) :
    ∑ a, |wt d₀ χ p a - wt d₀ χ' p a| ≤ 2 * |χ - χ'| := by
  have hd : (0 : ℝ) < d₀ := Nat.cast_pos.mpr (Fin.pos p)
  have e : ∀ a, wt d₀ χ p a - wt d₀ χ' p a =
      (χ - χ') * ((if a = p then (1 : ℝ) else 0) - 1 / d₀) := by
    intro a
    unfold wt
    ring
  have hb : ∀ a : Fin d₀, |(if a = p then (1 : ℝ) else 0) - 1 / d₀| ≤
      (if a = p then (1 : ℝ) else 0) + 1 / d₀ := by
    intro a
    have hinv : 0 < 1 / (d₀ : ℝ) := one_div_pos.mpr hd
    rw [abs_le]
    constructor <;> split_ifs <;> linarith
  calc ∑ a, |wt d₀ χ p a - wt d₀ χ' p a|
      = ∑ a, |χ - χ'| * |(if a = p then (1 : ℝ) else 0) - 1 / d₀| := by
        simp_rw [e, abs_mul]
    _ ≤ ∑ a, |χ - χ'| * ((if a = p then (1 : ℝ) else 0) + 1 / d₀) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb a) (abs_nonneg _)
    _ = 2 * |χ - χ'| := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hd.ne']
        ring

theorem W_nonneg (p : ∀ u, Fin (d u)) {χ : Fin n → ℝ} (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (y : Lab d) : 0 ≤ W p χ y :=
  Finset.prod_nonneg fun u _ => wt_nonneg (hχ u) _ _

theorem sum_W (p : ∀ u, Fin (d u)) (χ : Fin n → ℝ) : ∑ y : Lab d, W p χ y = 1 :=
  sum_prod_eq_one (fun u => wt (d u) (χ u) (p u)) fun _ => sum_wt _ _

/-- Where `χ_k = 0` the weight does not see the label of `k`. -/
theorem W_update (p : ∀ u, Fin (d u)) {χ : Fin n → ℝ} {k : Fin n} (hk : χ k = 0) (y : Lab d)
    (c : Fin (d k)) : W p χ (Function.update y k c) = W p χ y := by
  refine Finset.prod_congr rfl fun u _ => ?_
  by_cases hu : u = k
  · subst hu
    simp only [wt, hk, zero_mul, sub_zero, zero_add]
  · rw [Function.update_of_ne hu]

theorem norm_vec (B : Bases d) (y : Lab d) (u : Fin n) : ‖vec B y u‖ = 1 :=
  (B u y).orthonormal.1 (y u)

theorem norm_hyb (B B' : Bases d) (y : Lab d) (m : ℕ) (u : Fin n) :
    ‖hyb (vec B y) (vec B' y) m u‖ = 1 := by
  unfold hyb
  split_ifs
  exacts [norm_vec B' y u, norm_vec B y u]

/-- The `k`-th term of the telescoping of `P_y − P′_y` over the units (older units already moved
to the second point, younger ones still at the first). -/
def tel (B B' : Bases d) (k : Fin n) (y : Lab d) : Cell d →L[ℂ] Cell d :=
  proj (pvec d (Function.update (hyb (vec B y) (vec B' y) k) k (vec B y k))) -
    proj (pvec d (Function.update (hyb (vec B y) (vec B' y) k) k (vec B' y k)))

theorem proj_sub_eq_sum_tel (B B' : Bases d) (y : Lab d) :
    proj (pvec d (vec B y)) - proj (pvec d (vec B' y)) = ∑ k, tel B B' k y :=
  telescope (fun v => proj (pvec d v)) (vec B y) (vec B' y)

/-- Step 3 (the motion of the projector of one unit, the others of trace norm one). -/
theorem trN_tel_le (B B' : Bases d) (k : Fin n) (y : Lab d) :
    trN (tel B B' k y) ≤ 2 * sinD (B k y (y k)) (B' k y (y k)) :=
  trN_update_sub_le (fun u _ => norm_hyb B B' y k u) (norm_vec B y k) (norm_vec B' y k)

/-- **Step 4 (a collapsed unit).** If the younger units do not see the label of `k` at the first
point, the sum over the label of `k` of the `k`-th telescoping term vanishes: both families of `k`
are complete, and nothing else depends on the label of `k`. -/
theorem sum_tel_update {B B' : Bases d} (hB : Causal B) (hB' : Causal B') {k : Fin n}
    (hk : Collapsed B k) (y : Lab d) : ∑ c, tel B B' k (Function.update y k c) = 0 := by
  have hvk : ∀ c, vec B (Function.update y k c) k = B k y c := by
    intro c
    simp only [vec, Function.update_self]
    rw [hB k (Function.update y k c) y fun v hv => Function.update_of_ne hv.ne _ _]
  have hvk' : ∀ c, vec B' (Function.update y k c) k = B' k y c := by
    intro c
    simp only [vec, Function.update_self]
    rw [hB' k (Function.update y k c) y fun v hv => Function.update_of_ne hv.ne _ _]
  have hhyb : ∀ c (u : Fin n), u ≠ k →
      hyb (vec B (Function.update y k c)) (vec B' (Function.update y k c)) k u =
        hyb (vec B y) (vec B' y) k u := by
    intro c u hu
    have hu' : (u : ℕ) ≠ k := fun h => hu (Fin.ext h)
    simp only [hyb, vec, Function.update_of_ne hu]
    split_ifs with h
    · rw [hB' u (Function.update y k c) y fun v hv =>
        Function.update_of_ne (Fin.ne_of_lt (lt_trans hv (Fin.lt_def.mpr h))) _ _]
    · rw [hk u (Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) hu'.symm)) y c]
  have hupd : ∀ c (x : Fac d k),
      Function.update (hyb (vec B (Function.update y k c)) (vec B' (Function.update y k c)) k)
        k x = Function.update (hyb (vec B y) (vec B' y) k) k x := by
    intro c x
    funext u
    by_cases hu : u = k
    · subst hu
      simp only [Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu, hhyb c u hu]
  have e : ∀ c, tel B B' k (Function.update y k c) =
      proj (pvec d (Function.update (hyb (vec B y) (vec B' y) k) k (B k y c))) -
        proj (pvec d (Function.update (hyb (vec B y) (vec B' y) k) k (B' k y c))) := by
    intro c
    simp only [tel, hupd, hvk, hvk']
  simp only [e, Finset.sum_sub_distrib, sum_proj_update, sub_self]

private theorem smul_sub_smul_split {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a b : ℝ) (x y : M) :
    (a : ℂ) • x - (b : ℂ) • y = (a : ℂ) • (x - y) + ((a - b : ℝ) : ℂ) • y := by
  rw [Complex.ofReal_sub, smul_sub, sub_smul, sub_add_sub_cancel]

private theorem sum_const_smul_eq_zero {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (s : Finset ι) (a : ℂ) (f : ι → M) (h : ∑ i ∈ s, f i = 0) :
    ∑ i ∈ s, a • f i = 0 := by
  rw [← Finset.smul_sum, h, smul_zero]

/-- **The finite-difference form of Lemma Lip (e), sine version.** For two parameter points with
gates `χ, χ′` and conditional bases `B, B′`: if every unit with `χ_u = 0` at the first point is
collapsed there (the younger units do not see its label: W11 (b)), and every unit with `χ_u > 0`
there has its vectors moved by an angle with sine at most `s_u`, then
`‖ϱ − ϱ′‖₁ ≤ Σ_u [2|χ_u − χ′_u| + 2·1_{χ_u > 0} s_u]`. Where `χ_u = 0` nothing is asked of the
basis of `u` but completeness: no gap, no motion bound. -/
theorem cellState_sub_le (p : ∀ u, Fin (d u)) {χ χ' : Fin n → ℝ} {B B' : Bases d}
    (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1) (hχ' : ∀ u, 0 ≤ χ' u ∧ χ' u ≤ 1)
    (hB : Causal B) (hB' : Causal B') (hcoll : ∀ u, χ u = 0 → Collapsed B u)
    (s : Fin n → ℝ) (hs : ∀ u, 0 < χ u → ∀ y : Lab d, sinD (B u y (y u)) (B' u y (y u)) ≤ s u) :
    trN (cellState p χ B - cellState p χ' B') ≤
      ∑ u, (2 * |χ u - χ' u| + if 0 < χ u then 2 * s u else 0) := by
  have hsplit : cellState p χ B - cellState p χ' B' =
      ∑ k, ∑ y, ((W p χ y : ℝ) : ℂ) • tel B B' k y +
        ∑ y, ((W p χ y - W p χ' y : ℝ) : ℂ) • proj (pvec d (vec B' y)) := by
    calc cellState p χ B - cellState p χ' B'
        = ∑ y, (((W p χ y : ℝ) : ℂ) • proj (pvec d (vec B y)) -
            ((W p χ' y : ℝ) : ℂ) • proj (pvec d (vec B' y))) := by
          rw [cellState, cellState, Finset.sum_sub_distrib]
      _ = ∑ y, (((W p χ y : ℝ) : ℂ) • (∑ k, tel B B' k y) +
            ((W p χ y - W p χ' y : ℝ) : ℂ) • proj (pvec d (vec B' y))) :=
          Finset.sum_congr rfl fun y _ => by
            rw [smul_sub_smul_split, proj_sub_eq_sum_tel]
      _ = ∑ y, ∑ k, ((W p χ y : ℝ) : ℂ) • tel B B' k y +
            ∑ y, ((W p χ y - W p χ' y : ℝ) : ℂ) • proj (pvec d (vec B' y)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun y _ => Finset.smul_sum
      _ = _ := by rw [Finset.sum_comm]
  rw [hsplit, Finset.sum_add_distrib, add_comm (∑ u, 2 * |χ u - χ' u|)]
  refine (trN_add_le _ _).trans (add_le_add ((trN_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ => ?_)) ?_)
  · -- the projector of the unit `k`
    split_ifs with hk
    · calc trN (∑ y, ((W p χ y : ℝ) : ℂ) • tel B B' k y)
          ≤ ∑ y, trN (((W p χ y : ℝ) : ℂ) • tel B B' k y) := trN_sum_le _ _
        _ ≤ ∑ y : Lab d, W p χ y * (2 * s k) := Finset.sum_le_sum fun y _ => by
            refine (trN_smul_le _ _).trans ?_
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (W_nonneg p hχ y)]
            exact mul_le_mul_of_nonneg_left
              ((trN_tel_le B B' k y).trans (mul_le_mul_of_nonneg_left (hs k hk y) zero_le_two))
              (W_nonneg p hχ y)
        _ = 2 * s k := by rw [← Finset.sum_mul, sum_W, one_mul]
    · have hk0 : χ k = 0 := le_antisymm (not_lt.mp hk) (hχ k).1
      have h0 : ∑ y, ((W p χ y : ℝ) : ℂ) • tel B B' k y = 0 := by
        refine sum_eq_zero_of_fiber k _ fun y => ?_
        simp_rw [W_update p hk0]
        exact sum_const_smul_eq_zero _ _ _ (sum_tel_update hB hB' (hcoll k hk0) y)
      rw [h0, trN_zero]
  · -- the weights
    calc trN (∑ y, ((W p χ y - W p χ' y : ℝ) : ℂ) • proj (pvec d (vec B' y)))
        ≤ ∑ y, trN (((W p χ y - W p χ' y : ℝ) : ℂ) • proj (pvec d (vec B' y))) :=
          trN_sum_le _ _
      _ ≤ ∑ y : Lab d, |W p χ y - W p χ' y| := Finset.sum_le_sum fun y _ => by
          refine (trN_smul_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          calc |W p χ y - W p χ' y| * trN (proj (pvec d (vec B' y)))
              ≤ |W p χ y - W p χ' y| * 1 :=
                mul_le_mul_of_nonneg_left (trN_proj_le (norm_pvec_eq_one (norm_vec B' y)))
                  (abs_nonneg _)
            _ = |W p χ y - W p χ' y| := mul_one _
      _ ≤ ∑ u, ∑ a, |wt (d u) (χ u) (p u) a - wt (d u) (χ' u) (p u) a| :=
          sum_abs_prod_sub_prod_le _ _ (fun u a => wt_nonneg (hχ u) _ _)
            (fun u a => wt_nonneg (hχ' u) _ _) (fun u => sum_wt _ _) (fun u => sum_wt _ _)
      _ ≤ ∑ u, 2 * |χ u - χ' u| := Finset.sum_le_sum fun u _ => sum_abs_wt_sub_le _ _ _

/-- **The same, with the conditional blocks.** At the first point, where `χ_u > 0`, the vector of
`u` is an eigenvector of the self-adjoint block `K_u(y)` isolated by `g_u` (W11 (c), gate (G)); at
the second point it is an eigenvector of `K′_u(y)` with the eigenvalue of the same index (Weyl:
`|l′ − l| ≤ ‖K′ − K‖`), and `‖K′_u(y) − K_u(y)‖ ≤ κ_u < g_u`. Then
`‖ϱ − ϱ′‖₁ ≤ Σ_u [2|χ_u − χ′_u| + 2·1_{χ_u > 0} κ_u/(g_u − κ_u)]`. -/
theorem cellState_sub_le_gap (p : ∀ u, Fin (d u)) {χ χ' : Fin n → ℝ} {B B' : Bases d}
    (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1) (hχ' : ∀ u, 0 ≤ χ' u ∧ χ' u ≤ 1)
    (hB : Causal B) (hB' : Causal B') (hcoll : ∀ u, χ u = 0 → Collapsed B u)
    (K K' : ∀ u, Lab d → (Fac d u →L[ℂ] Fac d u)) (l l' : Fin n → Lab d → ℝ) (g κ : Fin n → ℝ)
    (hsa : ∀ u, 0 < χ u → ∀ y, IsSelfAdjoint (K u y))
    (heig : ∀ u, 0 < χ u → ∀ y, K u y (B u y (y u)) = (l u y : ℂ) • B u y (y u))
    (hgap : ∀ u, 0 < χ u → ∀ y (ψ : Fac d u), ⟪B u y (y u), ψ⟫_ℂ = 0 →
      g u * ‖ψ‖ ≤ ‖K u y ψ - (l u y : ℂ) • ψ‖)
    (heig' : ∀ u, 0 < χ u → ∀ y, K' u y (B' u y (y u)) = (l' u y : ℂ) • B' u y (y u))
    (hweyl : ∀ u, 0 < χ u → ∀ y, |l' u y - l u y| ≤ ‖K' u y - K u y‖)
    (hκ : ∀ u, 0 < χ u → ∀ y, ‖K' u y - K u y‖ ≤ κ u) (hκg : ∀ u, 0 < χ u → κ u < g u) :
    trN (cellState p χ B - cellState p χ' B') ≤
      ∑ u, (2 * |χ u - χ' u| + if 0 < χ u then 2 * (κ u / (g u - κ u)) else 0) := by
  refine cellState_sub_le p hχ hχ' hB hB' hcoll (fun u => κ u / (g u - κ u)) fun u hu y => ?_
  have hsmall : ‖K' u y - K u y‖ < g u := lt_of_le_of_lt (hκ u hu y) (hκg u hu)
  have h := I1DK.sin_theta_two_sided (hsa u hu y) (norm_vec B y u) (norm_vec B' y u)
    (heig u hu y) (heig' u hu y) (hgap u hu y) (hweyl u hu y) hsmall
  rw [← sinD_eq_norm (norm_vec B y u) (norm_vec B' y u)] at h
  refine h.trans ?_
  have h1 : 0 < g u - κ u := sub_pos.mpr (hκg u hu)
  have h2 : 0 < g u - ‖K' u y - K u y‖ := sub_pos.mpr hsmall
  rw [div_le_div_iff₀ h2 h1]
  have hg : 0 ≤ g u := (norm_nonneg (K' u y - K u y)).trans hsmall.le
  have hmul := mul_le_mul_of_nonneg_right (hκ u hu y) hg
  linarith

/-! ## 3. Lemma Lip (e) on a line: the local slope at every point, and its consequences -/

/-- What the formal run supplies at the point `t₀` of a line `t ↦ ω(t)` (in any one coordinate):
`χ t u` the gates, `B t` the conditional bases, `K t u y` the conditional block of `u` at the
labels `y` and `l t u y` the eigenvalue of the vector used. `coll` is W11 (b) where `χ_u(t₀) = 0`;
`sa`, `gap`, `eig` are W11 (c) and the gate (G) where `χ_u(t₀) > 0` (all conditional gaps `> g_u`);
`weyl` says that near `t₀` the vector of `u` is the eigenvector of the same index (Lemma Lip (b)). -/
structure LipHyp (p : ∀ u, Fin (d u)) (χ : ℝ → Fin n → ℝ) (B : ℝ → Bases d)
    (K : ℝ → ∀ u, Lab d → (Fac d u →L[ℂ] Fac d u)) (l : ℝ → Fin n → Lab d → ℝ)
    (g : Fin n → ℝ) (t₀ : ℝ) : Prop where
  range : ∀ t u, 0 ≤ χ t u ∧ χ t u ≤ 1
  causal : ∀ t, Causal (B t)
  coll : ∀ u, χ t₀ u = 0 → Collapsed (B t₀) u
  gpos : ∀ u, 0 < g u
  sa : ∀ u, 0 < χ t₀ u → ∀ y, IsSelfAdjoint (K t₀ u y)
  gap : ∀ u, 0 < χ t₀ u → ∀ y (ψ : Fac d u), ⟪B t₀ u y (y u), ψ⟫_ℂ = 0 →
    g u * ‖ψ‖ ≤ ‖K t₀ u y ψ - (l t₀ u y : ℂ) • ψ‖
  eig : ∀ᶠ t in 𝓝 t₀, ∀ u, 0 < χ t₀ u → ∀ y,
    K t u y (B t u y (y u)) = (l t u y : ℂ) • B t u y (y u)
  weyl : ∀ᶠ t in 𝓝 t₀, ∀ u, 0 < χ t₀ u → ∀ y, |l t u y - l t₀ u y| ≤ ‖K t u y - K t₀ u y‖

/-- The right side of Lemma Lip (e): `Σ_u [2 m_u + 2·1_{χ_u > 0} k_u/g_u]`. -/
def lipBound (χ₀ g m k : Fin n → ℝ) : ℝ := ∑ u, (2 * m u + if 0 < χ₀ u then 2 * k u / g u else 0)

/-- **Lemma Lip (e), local slope form.** If at `t₀` the gate of `u` has local slope `≤ m_u` and
(where `χ_u(t₀) > 0`) its conditional blocks have local slope `≤ k_u`, uniformly in the labels,
then the cell state has local slope `≤ Σ_u [2 m_u + 2·1_{χ_u(t₀) > 0} k_u/g_u]` in trace norm at
`t₀`. This holds at every point, also on `∂{χ_u > 0}`: no exceptional set. -/
theorem lipE_slope {p : ∀ u, Fin (d u)} {χ : ℝ → Fin n → ℝ} {B : ℝ → Bases d}
    {K : ℝ → ∀ u, Lab d → (Fac d u →L[ℂ] Fac d u)} {l : ℝ → Fin n → Lab d → ℝ}
    {g : Fin n → ℝ} {t₀ : ℝ} (h : LipHyp p χ B K l g t₀) (m k : Fin n → ℝ)
    (hχs : ∀ u, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, |χ t u - χ t₀ u| ≤ (m u + ε) * |t - t₀|)
    (hKs : ∀ u, 0 < χ t₀ u → ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ y,
      ‖K t u y - K t₀ u y‖ ≤ (k u + ε) * |t - t₀|) :
    ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, trN (cellState p (χ t) (B t) - cellState p (χ t₀) (B t₀)) ≤
      (lipBound (χ t₀) g m k + ε) * |t - t₀| := by
  intro ε hε
  set c : ℝ := ∑ u : Fin n, (3 + 2 / g u) with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun u _ =>
    add_nonneg (by norm_num) (div_nonneg zero_le_two (h.gpos u).le)
  set η : ℝ := ε / (c + 1) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  have hηc : η * c ≤ ε := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hA : ∀ᶠ t in 𝓝 t₀, ∀ u, |χ t u - χ t₀ u| ≤ (m u + η) * |t - t₀| :=
    eventually_all.mpr fun u => hχs u η hη0
  have hBK : ∀ᶠ t in 𝓝 t₀, ∀ u, 0 < χ t₀ u → ∀ y,
      ‖K t u y - K t₀ u y‖ ≤ (k u + η) * |t - t₀| := by
    refine eventually_all.mpr fun u => ?_
    by_cases hu : 0 < χ t₀ u
    · filter_upwards [hKs u hu η hη0] with t ht _ using ht
    · exact Eventually.of_forall fun t hu' => absurd hu' hu
  have hR : ∀ u, ∀ᶠ t in 𝓝 t₀, (k u + η) * |t - t₀| < g u ∧
      2 * ((k u + η) * |t - t₀| / (g u - (k u + η) * |t - t₀|)) ≤
        (2 * (k u + η) / g u + η) * |t - t₀| := by
    intro u
    have hg := h.gpos u
    have hcont2 : ContinuousAt (fun t => (k u + η) * |t - t₀|) t₀ :=
      (continuous_const.mul (continuous_id.sub continuous_const).abs).continuousAt
    have hcont : ContinuousAt (fun t => 2 * (k u + η) / (g u - (k u + η) * |t - t₀|)) t₀ := by
      refine ContinuousAt.div continuousAt_const (continuousAt_const.sub hcont2) ?_
      simp only [sub_self, abs_zero, mul_zero, sub_zero]
      exact hg.ne'
    have hlim := hcont.tendsto
    simp only [sub_self, abs_zero, mul_zero, sub_zero] at hlim
    have h1 : ∀ᶠ t in 𝓝 t₀, 2 * (k u + η) / (g u - (k u + η) * |t - t₀|) <
        2 * (k u + η) / g u + η := hlim.eventually (gt_mem_nhds (by linarith))
    have hlim2 := hcont2.tendsto
    simp only [sub_self, abs_zero, mul_zero] at hlim2
    have h2 : ∀ᶠ t in 𝓝 t₀, (k u + η) * |t - t₀| < g u := hlim2.eventually (gt_mem_nhds hg)
    filter_upwards [h1, h2] with t ht1 ht2
    refine ⟨ht2, ?_⟩
    have e1 : 2 * ((k u + η) * |t - t₀| / (g u - (k u + η) * |t - t₀|)) =
        2 * (k u + η) / (g u - (k u + η) * |t - t₀|) * |t - t₀| := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right ht1.le (abs_nonneg _)
  filter_upwards [hA, hBK, eventually_all.mpr hR, h.eig, h.weyl] with t hAt hBt hRt heigt hweylt
  rw [trN_sub_comm]
  refine (cellState_sub_le_gap p (h.range t₀) (h.range t) (h.causal t₀) (h.causal t) h.coll
    (K t₀) (K t) (l t₀) (l t) g (fun u => (k u + η) * |t - t₀|) h.sa h.eig.self_of_nhds h.gap
    heigt hweylt hBt fun u _ => (hRt u).1).trans ?_
  have hterm : ∀ u, 2 * |χ t₀ u - χ t u| +
      (if 0 < χ t₀ u then 2 * ((k u + η) * |t - t₀| / (g u - (k u + η) * |t - t₀|)) else 0) ≤
      (2 * m u + if 0 < χ t₀ u then 2 * k u / g u else 0) * |t - t₀| +
        η * (3 + 2 / g u) * |t - t₀| := by
    intro u
    have hg := h.gpos u
    have h1 : 2 * |χ t₀ u - χ t u| ≤ 2 * ((m u + η) * |t - t₀|) := by
      rw [abs_sub_comm]
      linarith [hAt u]
    have habs := abs_nonneg (t - t₀)
    have hq : 0 ≤ 2 * η / g u * |t - t₀| :=
      mul_nonneg (div_nonneg (mul_nonneg zero_le_two hη0.le) hg.le) habs
    have hq2 : 0 ≤ η * |t - t₀| := mul_nonneg hη0.le habs
    split_ifs with hu
    · have h2 := (hRt u).2
      have e : (2 * m u + 2 * k u / g u) * |t - t₀| + η * (3 + 2 / g u) * |t - t₀| =
          2 * ((m u + η) * |t - t₀|) + (2 * (k u + η) / g u + η) * |t - t₀| := by
        ring
      linarith
    · have e : (2 * m u + 0) * |t - t₀| + η * (3 + 2 / g u) * |t - t₀| =
          2 * ((m u + η) * |t - t₀|) + (2 * η / g u * |t - t₀| + η * |t - t₀|) := by
        ring
      linarith
  calc ∑ u, (2 * |χ t₀ u - χ t u| +
        (if 0 < χ t₀ u then 2 * ((k u + η) * |t - t₀| / (g u - (k u + η) * |t - t₀|)) else 0))
      ≤ ∑ u, ((2 * m u + if 0 < χ t₀ u then 2 * k u / g u else 0) * |t - t₀| +
          η * (3 + 2 / g u) * |t - t₀|) := Finset.sum_le_sum fun u _ => hterm u
    _ = lipBound (χ t₀) g m k * |t - t₀| + η * c * |t - t₀| := by
        rw [Finset.sum_add_distrib, lipBound, Finset.sum_mul, hc, Finset.mul_sum,
          Finset.sum_mul]
    _ ≤ (lipBound (χ t₀) g m k + ε) * |t - t₀| := by
        have := mul_le_mul_of_nonneg_right hηc (abs_nonneg (t - t₀))
        linarith

/-- **Lemma Lip (e), derivative form** (the paper's a.e. statement, at every point where the state
is differentiable): `‖∂ϱ_c^+‖₁ ≤ Σ_u [2 m_u + 2·1_{χ_u > 0} k_u/g_u]`. -/
theorem lipE_deriv {p : ∀ u, Fin (d u)} {χ : ℝ → Fin n → ℝ} {B : ℝ → Bases d}
    {K : ℝ → ∀ u, Lab d → (Fac d u →L[ℂ] Fac d u)} {l : ℝ → Fin n → Lab d → ℝ}
    {g : Fin n → ℝ} {t₀ : ℝ} (h : LipHyp p χ B K l g t₀) (m k : Fin n → ℝ)
    (hχs : ∀ u, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, |χ t u - χ t₀ u| ≤ (m u + ε) * |t - t₀|)
    (hKs : ∀ u, 0 < χ t₀ u → ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ y,
      ‖K t u y - K t₀ u y‖ ≤ (k u + ε) * |t - t₀|)
    {ϱ' : Cell d →L[ℂ] Cell d} (hϱ : HasDerivAt (fun t => cellState p (χ t) (B t)) ϱ' t₀) :
    trN ϱ' ≤ lipBound (χ t₀) g m k :=
  trN_le_of_hasDerivAt hϱ (lipE_slope h m k hχs hKs)

/-! ## 4. Step 3 in the cell: conditional blocks are compressions of the full tables

The conditional block of `K_u^{ph}` (an operator of the cell, acting trivially outside `S_u`) at the
labels `y` is its compression by the slot embedding at the vectors of the other units:
`K_u^{(y)} = J_y† K_u^{ph} J_y`. Where `K_u^{ph}` commutes with `J_y J_y†` (W11 (c), the block form,
and the support), the block moves no faster than `K_u^{ph}` (`cblock_slope`); the motion of the
other units' vectors enters at second order. -/

/-- The conditional block of an operator `K` of the cell at the unit `k`, the other units at `α`. -/
def cblock (α : ∀ u, Fac d u) (k : Fin n) (K : Cell d →L[ℂ] Cell d) : Fac d k →L[ℂ] Fac d k :=
  ContinuousLinearMap.adjoint (slot d α k) ∘L K ∘L slot d α k

/-- The projector `J_α J_α†` onto `(⊗_{u ≠ k} α_u) ⊗ ℂ^{d k}`. -/
def slotProj (α : ∀ u, Fac d u) (k : Fin n) : Cell d →L[ℂ] Cell d :=
  slot d α k ∘L ContinuousLinearMap.adjoint (slot d α k)

/-- Step 3, finite differences: `‖K′^{(α′)} − K^{(α)}‖ ≤ ‖K′ − K‖ + 2 Σ_{u≠k} sin²∠(α′_u, α_u) ‖K′‖`. -/
theorem cblock_sub_le {α α' : ∀ u, Fac d u} {k : Fin n} (hα : ∀ u, ‖α u‖ = 1)
    (hα' : ∀ u, ‖α' u‖ = 1) {K K' : Cell d →L[ℂ] Cell d}
    (hK' : K' ∘L slotProj α' k = slotProj α' k ∘L K') :
    ‖cblock α' k K' - cblock α k K‖ ≤
      ‖K' - K‖ + 2 * (∑ u ∈ Finset.univ.erase k, sinD (α' u) (α u) ^ 2) * ‖K'‖ := by
  have h := compress_sub_le (K := K) (slot_isometry fun u _ => hα u)
    (slot_isometry fun u _ => hα' u) (slot_overlap α α' k) (norm_overlap_le hα hα') hK'
  refine h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_sub_norm_overlap_sq_le (k := k) hα hα') zero_le_two)
    (norm_nonneg K')

/-- Step 3, local slopes: if `K` has local slope `≤ κ` at `t₀`, commutes with the slot projector, and
the other units' vectors move Lipschitz, the conditional block has local slope `≤ κ`. -/
theorem cblock_slope {KP : ℝ → (Cell d →L[ℂ] Cell d)} {α : ℝ → ∀ u, Fac d u} {k : Fin n}
    {t₀ κ L : ℝ} (hα : ∀ t u, ‖α t u‖ = 1)
    (hcomm : ∀ᶠ t in 𝓝 t₀, KP t ∘L slotProj (α t) k = slotProj (α t) k ∘L KP t)
    (hmove : ∀ᶠ t in 𝓝 t₀, ∀ u, sinD (α t u) (α t₀ u) ≤ L * |t - t₀|)
    (hcont : ContinuousAt KP t₀)
    (hKs : ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ‖KP t - KP t₀‖ ≤ (κ + ε) * |t - t₀|) :
    ∀ ε > 0, ∀ᶠ t in 𝓝 t₀,
      ‖cblock (α t) k (KP t) - cblock (α t₀) k (KP t₀)‖ ≤ (κ + ε) * |t - t₀| := by
  intro ε hε
  set M : ℝ := ‖KP t₀‖ + 1 with hM
  set C : ℝ := 2 * ((n : ℝ) * L ^ 2) * M with hCdef
  have hbdd : ∀ᶠ t in 𝓝 t₀, ‖KP t‖ ≤ M := by
    have h1 : ∀ᶠ t in 𝓝 t₀, ‖KP t‖ < M :=
      (continuous_norm.continuousAt.comp hcont).eventually_lt continuousAt_const (lt_add_one _)
    filter_upwards [h1] with t ht using ht.le
  have hsmall : ∀ᶠ t in 𝓝 t₀, C * |t - t₀| ≤ ε / 2 := by
    have hlim : Tendsto (fun t => C * |t - t₀|) (𝓝 t₀) (𝓝 0) := by
      have h1 : Continuous fun t : ℝ => C * |t - t₀| :=
        continuous_const.mul (continuous_id.sub continuous_const).abs
      have ht := h1.tendsto t₀
      rwa [sub_self, abs_zero, mul_zero] at ht
    exact hlim.eventually (ge_mem_nhds (by linarith))
  filter_upwards [hcomm, hmove, hbdd, hsmall, hKs (ε / 2) (by linarith)] with t hct hmt hbt hst hkt
  have h := cblock_sub_le (α := α t₀) (α' := α t) (k := k) (K := KP t₀) (hα t₀) (hα t) hct
  have habs := abs_nonneg (t - t₀)
  have hsum : ∑ u ∈ Finset.univ.erase k, sinD (α t u) (α t₀ u) ^ 2 ≤
      (n : ℝ) * (L * |t - t₀|) ^ 2 := by
    calc ∑ u ∈ Finset.univ.erase k, sinD (α t u) (α t₀ u) ^ 2
        ≤ ∑ _u ∈ Finset.univ.erase k, (L * |t - t₀|) ^ 2 :=
          Finset.sum_le_sum fun u _ => pow_le_pow_left₀ (sinD_nonneg _ _) (hmt u) 2
      _ = ((Finset.univ.erase k).card : ℝ) * (L * |t - t₀|) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (L * |t - t₀|) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast (Finset.card_erase_le).trans (Finset.card_univ.trans (Fintype.card_fin n)).le
  have h2 : 2 * (∑ u ∈ Finset.univ.erase k, sinD (α t u) (α t₀ u) ^ 2) * ‖KP t‖ ≤
      C * |t - t₀| * |t - t₀| := by
    calc 2 * (∑ u ∈ Finset.univ.erase k, sinD (α t u) (α t₀ u) ^ 2) * ‖KP t‖
        ≤ 2 * ((n : ℝ) * (L * |t - t₀|) ^ 2) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum zero_le_two) hbt (norm_nonneg _)
            (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
      _ = C * |t - t₀| * |t - t₀| := by ring
  have h3 : C * |t - t₀| * |t - t₀| ≤ ε / 2 * |t - t₀| := mul_le_mul_of_nonneg_right hst habs
  calc ‖cblock (α t) k (KP t) - cblock (α t₀) k (KP t₀)‖
      ≤ ‖KP t - KP t₀‖ + 2 * (∑ u ∈ Finset.univ.erase k, sinD (α t u) (α t₀ u) ^ 2) * ‖KP t‖ := h
    _ ≤ (κ + ε) * |t - t₀| := by linarith

/-- **Lemma Lip (e), the paper's form** (`iso2.md` §5): with the conditional blocks the compressions
of the full tables `K_u^{ph}` (a function of the point), almost everywhere —at every point where the
state, the gates and the tables are differentiable—
`‖∂ϱ_c^+‖₁ ≤ Σ_u [2|∂χ_u| + 2·1_{χ_u > 0} ‖∂K_u^{ph}‖/g_u]`. -/
theorem lemmaLip_e_ph {p : ∀ u, Fin (d u)} {χ : ℝ → Fin n → ℝ} {B : ℝ → Bases d}
    {KP : ℝ → Fin n → (Cell d →L[ℂ] Cell d)} {l : ℝ → Fin n → Lab d → ℝ} {g : Fin n → ℝ}
    {t₀ : ℝ} (h : LipHyp p χ B (fun t u y => cblock (vec (B t) y) u (KP t u)) l g t₀)
    {χ' : Fin n → ℝ} (hχ' : ∀ u, HasDerivAt (fun t => χ t u) (χ' u) t₀)
    {KP' : Fin n → (Cell d →L[ℂ] Cell d)}
    (hKP' : ∀ u, 0 < χ t₀ u → HasDerivAt (fun t => KP t u) (KP' u) t₀)
    (hcomm : ∀ u, 0 < χ t₀ u → ∀ᶠ t in 𝓝 t₀, ∀ y,
      KP t u ∘L slotProj (vec (B t) y) u = slotProj (vec (B t) y) u ∘L KP t u)
    (L : ℝ) (hmove : ∀ᶠ t in 𝓝 t₀, ∀ y v, sinD (vec (B t) y v) (vec (B t₀) y v) ≤ L * |t - t₀|)
    {ϱ' : Cell d →L[ℂ] Cell d} (hϱ : HasDerivAt (fun t => cellState p (χ t) (B t)) ϱ' t₀) :
    trN ϱ' ≤ ∑ u, (2 * |χ' u| + if 0 < χ t₀ u then 2 * ‖KP' u‖ / g u else 0) := by
  refine lipE_deriv h (fun u => |χ' u|) (fun u => ‖KP' u‖) (fun u ε hε => ?_)
    (fun u hu ε hε => ?_) hϱ
  · filter_upwards [slope_le_of_hasDerivAt (hχ' u) ε hε] with t ht
    rwa [Real.norm_eq_abs] at ht
  · refine eventually_all.mpr fun y => ?_
    exact cblock_slope (KP := fun t => KP t u) (α := fun t => vec (B t) y)
      (fun t v => norm_vec (B t) y v) (by filter_upwards [hcomm u hu] with t ht using ht y)
      (by filter_upwards [hmove] with t ht using ht y) (hKP' u hu).continuousAt
      (slope_le_of_hasDerivAt (hKP' u hu)) ε hε

end

end I1Lip
