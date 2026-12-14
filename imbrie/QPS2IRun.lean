import imbrie.QPS2IEnv
import imbrie.QPS2IFilt
import imbrie.QUO2aRun
import imbrie.QPFRow

/-! # QPS2IRun · the clock induction and the constants (S2 induction, milestone 4)

`QA_ROADMAP.md` item S2; log `QP_S2I_log.md` §4.

* `itemInv_mono`: `ItemInv` is monotone in `W` (so per-clock losses compose).
* **`itemInv_clock`**: one clock = pass (loss `1 + θP`), filter (no loss, any metadata filter:
  `itemInv_metaZF`), step (loss `1 + θS`): `ItemInv W` before ⇒ `ItemInv (W (1+θP)(1+θS))` after.
* **`itemInv_run`**: the clock induction along any pair of state sequences (in particular the two frozen
  filtered copies `stZF fl` at `π x x`, `π x y`, base case `itemInv_start_ZF`): `ItemInv (W₀ ∏_{k<j} (1+θ_k))`
  at every clock `j ≤ N`; `prod_le_two`: `Σ θ_k ≤ 1/2` keeps the product `≤ 2`; `sens_of_run` gives P5 at
  the row's clock with `J_b = 2 W_N ε^{u P_b}`.
* **The injection** (truth check of the step's source term). A frozen birth `b` injects `2 M_q · d_b` into
  every record `q` its rotation conjugates (`frz_rot_dist`, `step_cols` with `ρ_b = 1`). With `M_q ≤ |α_q|
  Γ^{p_q}` and `Γ ≤ ε^u`:
  - `inj_env`: if `p_q ≥ P_b` and `φ ≤ p_q` (the INJECTION FLOOR) the coefficient `2 M_q` is within the
    envelope with `W ≥ 2`;
  - `inj_needs_floor`: FALSE without the floor: for `p_q < P_b` at the extremal majorant `Γ = ε^u`, for
    every `W` the envelope fails once `ε^{u (P_b − p_q)} < 2 / W`;
  - `inj_sector`: the injection's sector is `≤ W ε^{u P_b}` iff the reached records' weighted inventory
    `Σ_q 2|α_q| (Γ/ε^u)^{p_q} ε^{u (p_q − P_b)}` is `≤ W` (named; reach/inventory, log §5).
* **Constants against `ledSp`** (`ledSp_fields`: `us = 160`, `A = 96 · 1813 (1 + C_res)/τ₀`, i.e.
  `J_b ≤ 16 W₀ ε^{160 P_b}`, `W₀ = 1813 (1 + C_res)`): `jinv_le_ledSp`: P5 from the run at `u = 160` fits
  `ledSp` as soon as the final constant `W_N ≤ 8 W₀`; `ledSp_room`: the previous round's paper value
  `W₀′ = 3983 (1 + C_res)` with the run's factor `≤ 2` uses `7966 ≤ 14504`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QPS2

open ImbrieModel PX PX.PW QUO2aRun QPFRow

variable {L : ℕ}

/-! ## 1. Monotonicity in `W` -/

theorem env_mono {W W' ε u : ℝ} (hW : W ≤ W') (hε : 0 ≤ ε) (α : ℝ) (p Pb : ℕ) (φ : ℝ) :
    env W ε u α p Pb φ ≤ env W' ε u α p Pb φ := by
  unfold env
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (abs_nonneg _)) (Real.rpow_nonneg hε _)

/-- **`ItemInv` is monotone in `W`.** -/
theorem itemInv_mono {W W' ε u : ℝ} (hW : W ≤ W') (hε : 0 ≤ ε) {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ}
    {cols : Finset Bix} {d : Bix → ℝ} {Y Y' : GState L} (h : ItemInv W ε u Pf φ cols d Y Y') :
    ItemInv W' ε u Pf φ cols d Y Y' := by
  obtain ⟨e, ua, uo, up, h1, h2, h3, hA1, hO1, hP1, hA2, hO2, hP2, hA3, hO3, hP3⟩ := h
  have hs : ∀ b, W * ε ^ (u * (Pf b : ℝ)) ≤ W' * ε ^ (u * (Pf b : ℝ)) := fun b =>
    mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg hε _)
  exact ⟨e, ua, uo, up, h1, h2, h3, hA1, hO1, hP1,
    fun b hb j => (hA2 b hb j).trans (env_mono hW hε _ _ _ _),
    fun b hb i => (hO2 b hb i).trans (env_mono hW hε _ _ _ _),
    fun b hb q => (hP2 b hb q).trans (env_mono hW hε _ _ _ _),
    fun b hb => (hA3 b hb).trans (hs b), fun b hb s => (hO3 b hb s).trans (hs b),
    fun b hb s => (hP3 b hb s).trans (hs b)⟩

/-! ## 2. One clock, and the induction -/

/-- **One clock**: pass (loss `1+θP`), metadata filter (no loss), step (loss `1+θS`). The pass and the
step are hypotheses in the form `QPS2IEnv.itemInv_pass` / `QPS2IStep.step_cols` deliver them. -/
theorem itemInv_clock {W θP θS ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix}
    {d : Bix → ℝ} {fl : ℕ → GState L → GState L} (hfl : MetaZF fl) (k : ℕ)
    {Y Y' Z Z' Y1 Y1' : GState L}
    (hpass : ItemInv W ε u Pf φ cols d Y Y' → ItemInv (W * (1 + θP)) ε u Pf φ cols d Z Z')
    (hstep : ItemInv (W * (1 + θP)) ε u Pf φ cols d (fl k Z) (fl k Z') →
      ItemInv (W * (1 + θP) * (1 + θS)) ε u Pf φ cols d Y1 Y1')
    (h : ItemInv W ε u Pf φ cols d Y Y') :
    ItemInv (W * (1 + θP) * (1 + θS)) ε u Pf φ cols d Y1 Y1' :=
  hstep (itemInv_metaZF hfl k (hpass h))

/-- The running constant `W₀ ∏_{k<j} (1 + θ_k)`. -/
def Wrun (W₀ : ℝ) (θ : ℕ → ℝ) (j : ℕ) : ℝ := W₀ * ∏ k ∈ range j, (1 + θ k)

/-- **The clock induction** along two state sequences (the base-frame and the moved run). -/
theorem itemInv_run {ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {cols : Finset Bix} {d : Bix → ℝ}
    (Y Y' : ℕ → GState L) (W₀ : ℝ) (θ : ℕ → ℝ) (N : ℕ)
    (h0 : ItemInv W₀ ε u Pf φ cols d (Y 0) (Y' 0))
    (hk : ∀ k < N, ItemInv (Wrun W₀ θ k) ε u Pf φ cols d (Y k) (Y' k) →
      ItemInv (Wrun W₀ θ k * (1 + θ k)) ε u Pf φ cols d (Y (k + 1)) (Y' (k + 1))) :
    ∀ j ≤ N, ItemInv (Wrun W₀ θ j) ε u Pf φ cols d (Y j) (Y' j) := by
  intro j
  induction j with
  | zero => intro _; simpa [Wrun] using h0
  | succ j ih =>
    intro hj
    have := hk j (Nat.lt_of_succ_le hj) (ih (Nat.le_of_succ_le hj))
    simpa [Wrun, Finset.prod_range_succ, mul_assoc] using this

/-- **The product of the losses stays `≤ 2`** when `Σ θ_k ≤ 1/2` (`1 + x ≤ eˣ`, `e^{1/2} < 2`). -/
theorem prod_le_two (θ : ℕ → ℝ) (hθ : ∀ k, 0 ≤ θ k) (N : ℕ) (hs : ∑ k ∈ range N, θ k ≤ 1 / 2) :
    ∏ k ∈ range N, (1 + θ k) ≤ 2 := by
  have h1 : ∏ k ∈ range N, (1 + θ k) ≤ ∏ k ∈ range N, Real.exp (θ k) :=
    Finset.prod_le_prod₀ (fun k _ => by linarith [hθ k]) fun k _ => by
      have := Real.add_one_le_exp (θ k); linarith
  rw [← Real.exp_sum] at h1
  refine h1.trans ((Real.exp_le_exp.2 hs).trans ?_)
  have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos (1 / 2)]

/-- **P5 at the row's clock from the clock induction** on any frozen filtered copy (the invariant at the
row's clock is all `sens_of_itemInv_ZF` reads). -/
theorem sens_of_run {ρ : FormalRow} {rt : RouteG ρ} (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L)
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {ε u : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin ρ.L → ℝ}
    (W₀ : ℝ) (θ : ℕ → ℝ)
    (h : ∀ x y, Pr x y → ∀ j ≤ ρ.clock, ItemInv (Wrun W₀ θ j) ε u Pf φ (IxG rt)
      (fun b => dist (piR rt x y b) (piR rt x x b))
      (stZF ρ (fl) rt.T rt.cn y (piR rt x x) j).Y (stZF ρ fl rt.T rt.cn y (piR rt x y) j).Y)
    (x y : ρ.κ → ℝ) (hxy : Pr x y) :
    |readG ρ (stZF ρ fl rt.T rt.cn y (piR rt x y) ρ.clock) -
        readG ρ (stZF ρ fl rt.T rt.cn y (piR rt x x) ρ.clock)| ≤
      ∑ b ∈ IxG rt, 2 * Wrun W₀ θ ρ.clock * ε ^ (u * (Pf b : ℝ)) *
        dist (piR rt x y b) (piR rt x x b) :=
  sens_of_itemInv_ZF fl (fun x y hxy => h x y hxy ρ.clock le_rfl) x y hxy

/-! ## 3. The injection of a frozen birth -/

/-- **The injection is within the envelope above the injection floor.** -/
theorem inj_env {ε u Γ W α M : ℝ} {p Pb : ℕ} {φ : ℝ} (hε : 0 < ε) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u) (hW : 2 ≤ W) (hM : M ≤ |α| * Γ ^ p) (hp : Pb ≤ p) (hφ : φ ≤ p) :
    2 * M ≤ env W ε u α p Pb φ := by
  rw [env_eq_flr]
  have hmax : max (max (p : ℝ) (Pb : ℝ)) φ = p := by
    have : (Pb : ℝ) ≤ p := by exact_mod_cast hp
    rw [max_eq_left this, max_eq_left hφ]
  have hf : flr ε u Pb φ p = ε ^ (u * (p : ℝ)) := by rw [flr, hmax]
  have hΓp : Γ ^ p ≤ ε ^ (u * (p : ℝ)) := by
    rw [Real.rpow_mul hε.le, Real.rpow_natCast]; exact pow_le_pow_left₀ hΓ0 hΓ p
  rw [hf]
  have h0 : 0 ≤ ε ^ (u * (p : ℝ)) := Real.rpow_nonneg hε.le _
  calc 2 * M ≤ 2 * (|α| * Γ ^ p) := by linarith
    _ ≤ 2 * (|α| * ε ^ (u * (p : ℝ))) := by gcongr
    _ ≤ W * |α| * ε ^ (u * (p : ℝ)) := by
        have := mul_nonneg (abs_nonneg α) h0
        nlinarith

/-- **Below the floor the injection breaks the envelope**: at the extremal majorant `M = |α| Γ^p`,
`Γ = ε^u`, a record of grade `p < P_b` with `|α| > 0` violates the envelope as soon as
`ε^{u (P_b − p)} < 2 / W` (here with `φ ≤ P_b`). -/
theorem inj_needs_floor {ε u W α : ℝ} {p Pb : ℕ} {φ : ℝ} (hε : 0 < ε) (hW : 0 < W)
    (hα : 0 < |α|) (hp : p < Pb) (hφ : φ ≤ Pb)
    (hsmall : ε ^ (u * ((Pb : ℝ) - p)) < 2 / W) :
    env W ε u α p Pb φ < 2 * (|α| * (ε ^ u) ^ p) := by
  rw [env_eq_flr]
  have hmax : max (max (p : ℝ) (Pb : ℝ)) φ = Pb := by
    have : (p : ℝ) ≤ Pb := by exact_mod_cast hp.le
    rw [max_eq_right this, max_eq_left hφ]
  have hf : flr ε u Pb φ p = ε ^ (u * ((Pb : ℝ) - p)) * ε ^ (u * (p : ℝ)) := by
    rw [flr, hmax, ← Real.rpow_add hε]; ring_nf
  have hp' : (ε ^ u) ^ p = ε ^ (u * (p : ℝ)) := by rw [Real.rpow_mul hε.le, Real.rpow_natCast]
  rw [hf, hp']
  have hpos : 0 < ε ^ (u * (p : ℝ)) := Real.rpow_pos_of_pos hε _
  have h1 : W * ε ^ (u * ((Pb : ℝ) - p)) < 2 := by
    rw [lt_div_iff₀ hW] at hsmall; linarith
  have : W * |α| * (ε ^ (u * ((Pb : ℝ) - p)) * ε ^ (u * (p : ℝ))) =
      (W * ε ^ (u * ((Pb : ℝ) - p))) * (|α| * ε ^ (u * (p : ℝ))) := by ring
  rw [this]
  have hαp : 0 < |α| * ε ^ (u * (p : ℝ)) := mul_pos hα hpos
  nlinarith

/-- **The injection's sector** (for one frozen birth, over the records `s` it reaches): with
`M_q ≤ |α_q| Γ^{p_q}` the injected coefficients sum to at most `2 Σ_q |α_q| Γ^{p_q}`; this is
`≤ W ε^{u P_b}` under the weighted inventory bound `hinv`. -/
theorem inj_sector {ι' : Type*} (s : Finset ι') (M α : ι' → ℝ) (p : ι' → ℕ) {Γ W ε u : ℝ} {Pb : ℕ}
    (hM : ∀ q ∈ s, M q ≤ |α q| * Γ ^ p q)
    (hinv : 2 * ∑ q ∈ s, |α q| * Γ ^ p q ≤ W * ε ^ (u * (Pb : ℝ))) :
    ∑ q ∈ s, 2 * M q ≤ W * ε ^ (u * (Pb : ℝ)) := by
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hM) zero_le_two).trans hinv

/-! ## 4. The constants against `ledSp` -/

/-- **P5 from the run fits `ledSp`**: at `u = 160`, the run's weights `2 W_N ε^{160 P}` are at most the
ledger's `16 W₀ ε^{160 P}` as soon as `W_N ≤ 8 W₀`. -/
theorem jinv_le_ledSp {WN W₀ ε : ℝ} (hε : 0 ≤ ε) (hW : WN ≤ 8 * W₀) (P : ℕ) :
    2 * WN * ε ^ ((160 : ℝ) * (P : ℝ)) ≤ 16 * W₀ * ε ^ ((160 : ℝ) * (P : ℝ)) := by
  have := Real.rpow_nonneg hε ((160 : ℝ) * (P : ℝ))
  nlinarith

/-- **Room in `ledSp`**: the previous round's paper constant `W₀′ = 3983 (1 + C)` times the run's factor `2`
is below `8 · 1813 (1 + C)`. -/
theorem ledSp_room {C : ℝ} (hC : 0 ≤ C) : 2 * (3983 * (1 + C)) ≤ 8 * (1813 * (1 + C)) := by
  nlinarith

/-- The two together: with `Σ θ ≤ 1/2` and a start constant `W₀′ = 3983 (1 + C)`, the run's P5 weights are
below `ledSp`'s at every floor. -/
theorem run_fits_ledSp {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (θ : ℕ → ℝ) (hθ : ∀ k, 0 ≤ θ k) (N : ℕ)
    (hs : ∑ k ∈ range N, θ k ≤ 1 / 2) (P : ℕ) :
    2 * Wrun (3983 * (1 + C)) θ N * ε ^ ((160 : ℝ) * (P : ℝ)) ≤
      16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (P : ℝ)) := by
  refine jinv_le_ledSp hε ?_ P
  have h2 := prod_le_two θ hθ N hs
  have h0 : 0 ≤ 3983 * (1 + C) := by positivity
  calc Wrun (3983 * (1 + C)) θ N ≤ 3983 * (1 + C) * 2 := mul_le_mul_of_nonneg_left h2 h0
    _ ≤ 8 * (1813 * (1 + C)) := by nlinarith

end QPS2
