import imbrie.QPS2IRun
import imbrie.QUO2aRun
import imbrie.QPFRow

/-! # QPS2JCols · the columns grow with the clock (S2 assembly, milestone 1)

`QA_ROADMAP.md` item S2; log `QP_S2J_log.md` §1.

**Truth check of the clock induction at a FIXED column set.** `QPS2.itemInv_run` carries `ItemInv` over one
column set `cols` at every clock. At the clock `b.1` of a frozen birth `b` the step injects `2 M_q` into
column `b` of every record its rotation conjugates (`QPS2.frz_rot_dist`, `QPS2.step_cols`). With `cols` fixed,
the invariant before the step allows column `b` to hold already `W · env₁` (it does not remember that the
births of later clocks have not been read yet), so the step's output is only bounded by `(W + 2) env₁`, an
ADDITIVE loss. `fixed_cols_loss`: for every `θ < 2/W` this exceeds `W (1+θ) env₁`, so the multiplicative
per-clock loss `1 + θ_K` with `Σ θ_K ≤ 1/2` is FALSE at fixed columns once more than `W/4` clocks carry a
frozen birth (the number of such clocks is not bounded independently of the row).

**What fits**: the columns read so far, `colsAt cols k = {b ∈ cols | b.1 < k}`. Before clock `b.1` column `b`
is absent (coefficient `0`), so at its own clock it receives only the injection `2 M_q ≤ 2 env₁ ≤ W env₁`
(`QPS2.inj_env`, `W ≥ 2`), no additive loss.

* `itemInv_cols_mono`: `ItemInv` over `cols ⊆ cols'` gives `ItemInv` over `cols'` (zero coefficients on the
  new columns; `W, ε ≥ 0`);
* `colsAt_zero`, `colsAt_mono`, `colsAt_IxG`: at clock `0` there are no columns; at the row's clock
  `colsAt (IxG rt) ρ.clock = IxG rt`;
* `itemInv_run_cols`: the clock induction over the growing column sets. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QPS2

open ImbrieModel PX PX.PW QUO2aRun QPFRow

variable {L : ℕ}

/-! ## 1. Fixed columns: the additive loss -/

/-- **Fixed columns lose additively** (scalar exhibit): a coefficient at the envelope `W e` plus the injection
`2 e` is above `W (1 + θ) e` whenever `θ W < 2` and `e > 0`. -/
theorem fixed_cols_loss {W θ e : ℝ} (he : 0 < e) (hθ : θ * W < 2) : W * (1 + θ) * e < W * e + 2 * e := by
  nlinarith

/-! ## 2. Columns read so far -/

/-- **The columns read before clock `k`**: the births of `cols` at clocks `< k`. -/
def colsAt (cols : Finset Bix) (k : ℕ) : Finset Bix := cols.filter fun b => b.1 < k

theorem colsAt_zero (cols : Finset Bix) : colsAt cols 0 = ∅ := by
  ext b; simp [colsAt]

theorem colsAt_mono (cols : Finset Bix) {k k' : ℕ} (h : k ≤ k') : colsAt cols k ⊆ colsAt cols k' := by
  intro b hb
  simp only [colsAt, Finset.mem_filter] at hb ⊢
  exact ⟨hb.1, lt_of_lt_of_le hb.2 h⟩

/-- At the row's clock every frozen birth of the route has been read. -/
theorem colsAt_IxG {ρ : FormalRow} (rt : RouteG ρ) : colsAt (IxG rt) ρ.clock = IxG rt := by
  ext b
  simp only [colsAt, Finset.mem_filter, IxG, mem_bixG]
  constructor
  · rintro ⟨h, -⟩; exact h
  · intro h; exact ⟨h, h.1.1⟩

/-! ## 3. Monotonicity in the columns -/

/-- **More columns, same invariant**: the new columns get coefficient `0`. -/
theorem itemInv_cols_mono {W ε u : ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε) {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ}
    {cols cols' : Finset Bix} (hsub : cols ⊆ cols') {d : Bix → ℝ} {Y Y' : GState L}
    (h : ItemInv W ε u Pf φ cols d Y Y') : ItemInv W ε u Pf φ cols' d Y Y' := by
  obtain ⟨e, ua, uo, up, h1, h2, h3, hA1, hO1, hP1, hA2, hO2, hP2, hA3, hO3, hP3⟩ := h
  have hs : ∀ b, 0 ≤ W * ε ^ (u * (Pf b : ℝ)) := fun b => mul_nonneg hW (Real.rpow_nonneg hε _)
  -- the extension by zero of a column family keeps every guarded sum
  have hsum : ∀ {α : Type} (f : Bix → α → ℝ) (a : α),
      ∑ b ∈ cols', (if b ∈ cols then f b a else 0) * d b = ∑ b ∈ cols, f b a * d b := by
    intro α f a
    rw [← Finset.sum_subset hsub (fun b _ hb => by simp only [hb, ↓reduceIte, zero_mul])]
    exact Finset.sum_congr rfl fun b hb => by simp only [hb, ↓reduceIte]
  refine ⟨e, fun b j => if b ∈ cols then ua b j else 0, fun b i => if b ∈ cols then uo b i else 0,
    fun b q => if b ∈ cols then up b q else 0, fun b j => ?_, fun b i => ?_, fun b q => ?_,
    fun j => (hA1 j).trans (le_of_eq (hsum ua j).symm), fun i => (hO1 i).trans (le_of_eq (hsum uo i).symm),
    fun q => (hP1 q).trans (le_of_eq (hsum up q).symm), fun b _ j => ?_, fun b _ i => ?_,
    fun b _ q => ?_, fun b _ => ?_, fun b _ s => ?_, fun b _ s => ?_⟩
  · by_cases hb : b ∈ cols <;> simp only [hb, ↓reduceIte, le_refl, h1]
  · by_cases hb : b ∈ cols <;> simp only [hb, ↓reduceIte, le_refl, h2]
  · by_cases hb : b ∈ cols <;> simp only [hb, ↓reduceIte, le_refl, h3]
  · by_cases hb : b ∈ cols
    · simp only [hb, ↓reduceIte]; exact hA2 b hb j
    · simp only [hb, ↓reduceIte]; exact env_nonneg hW hε _ _ _ _
  · by_cases hb : b ∈ cols
    · simp only [hb, ↓reduceIte]; exact hO2 b hb i
    · simp only [hb, ↓reduceIte]; exact env_nonneg hW hε _ _ _ _
  · by_cases hb : b ∈ cols
    · simp only [hb, ↓reduceIte]; exact hP2 b hb q
    · simp only [hb, ↓reduceIte]; exact env_nonneg hW hε _ _ _ _
  · by_cases hb : b ∈ cols
    · simp only [hb, ↓reduceIte]; exact hA3 b hb
    · simp only [hb, ↓reduceIte, Finset.sum_const_zero]; exact hs b
  · by_cases hb : b ∈ cols
    · simp only [hb, ↓reduceIte]; exact hO3 b hb s
    · simp only [hb, ↓reduceIte, Finset.sum_const_zero]; exact hs b
  · by_cases hb : b ∈ cols
    · simp only [hb, ↓reduceIte]; exact hP3 b hb s
    · simp only [hb, ↓reduceIte, Finset.sum_const_zero]; exact hs b

/-! ## 4. The clock induction over the growing column sets -/

/-- **The clock induction with the columns read so far**: base case on no columns, each clock carries
`ItemInv` over `colsAt cols k` to `ItemInv` over `colsAt cols (k+1)`. -/
theorem itemInv_run_cols {ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix}
    {d : Bix → ℝ} (Y Y' : ℕ → GState L) (W₀ : ℝ) (θ : ℕ → ℝ) (N : ℕ)
    (h0 : ItemInv W₀ ε u Pf φ (colsAt cols 0) d (Y 0) (Y' 0))
    (hk : ∀ k < N, ItemInv (Wrun W₀ θ k) ε u Pf φ (colsAt cols k) d (Y k) (Y' k) →
      ItemInv (Wrun W₀ θ k * (1 + θ k)) ε u Pf φ (colsAt cols (k + 1)) d (Y (k + 1)) (Y' (k + 1))) :
    ∀ j ≤ N, ItemInv (Wrun W₀ θ j) ε u Pf φ (colsAt cols j) d (Y j) (Y' j) := by
  intro j
  induction j with
  | zero => intro _; simpa [Wrun] using h0
  | succ j ih =>
    intro hj
    have := hk j (Nat.lt_of_succ_le hj) (ih (Nat.le_of_succ_le hj))
    simpa [Wrun, Finset.prod_range_succ, mul_assoc] using this

end QPS2
