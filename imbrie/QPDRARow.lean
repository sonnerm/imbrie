import imbrie.I1BRun
import imbrie.QPDRALine
import imbrie.QPRLT1
import imbrie.QPT1Price

/-! # QPDRARow · the product domain and constants for Type I rows (package DR2)

Round QA, package DR2; log `QP_DR2_log.md`. Paper source: `CP_Derivative_Radial.md` (DR) §0, (8.3),
§10 ((10.1)–(10.4)); CP2-P (4.1), (4.4)–(4.5).

**The product domain of a row (proved).** RL's `Dr` lies in the product `Prod (Ar τ₀ e r)`: every
coordinate in `[-1, 1]`; the transverse coordinate of a site of `Q` in `{τ₀ ≤ |Γ| ≤ 1}` if the
row's mask `μ_Q` marks it hard, in `{|Γ| < τ₀, |Γ| ≤ 1}` otherwise (`Dr_sub`). Each section is
ray-convex (`Ar_ray`), so `QPDRA.radLip_of_lineReg` applies.

**The constants** (`DRConsts`): `0 < b̃ ≤ 1/6`, `b̃ ≤ ε^{β_B/2}`, DR (10.3) at `a₀ = 1`, `η₀ = 1/5`:
`δ log(1/ε) ≥ 1`, `3 C_Q ε^δ ≤ 1/5`, `δ = β_B τ/2 − κ_B`, `τ = min(1, d_*/C_♯)`. `cut_DR`: both
(10.3) conditions hold for `ε ≤ eDR δ C_Q` (an explicit `ε` cut).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Set ImbrieModel QPT1Price QPRLT1

namespace QPDRA

/-! ## The product domain of a row -/

/-- The sections of the product domain of the row `r` of the key `e` (DR §0: unit box, hard
conditions; the mask on `Q` is the row's `μ_Q = r.2.1`). -/
def Ar (τ : ℝ) (e : CD.Key) (r : RowKey) (k : coords e) : Set ℝ :=
  if k.1.2 = 1 ∧ k.1.1 ∈ QPT1Def.resBox e then
    (if k.1.1 ∈ r.2.1 then {s | τ ≤ |s| ∧ |s| ≤ 1} else {s | |s| < τ ∧ |s| ≤ 1})
  else {s | |s| ≤ 1}

theorem rd_ofBox (e : CD.Key) (x : coords e → ℝ) (k : coords e) :
    QPT2Moment.rd (ofBox e x) k.1 = x k := by
  obtain ⟨⟨y, a⟩, hk⟩ := k
  have hy : y ∈ CD.box e := (Finset.mem_product.mp hk).1
  unfold QPT2Moment.rd ofBox QPT2Cat.ofSample
  fin_cases a <;> simp [field, transverse, bond, hy] <;> rfl

/-- **RL's domain lies in the product domain** (proved). -/
theorem Dr_sub (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (r : RowKey) : Dr F par' γ L e r ⊆ QPDR.Prod (Ar (F.n γ).τ0 e r) := by
  intro x hx k
  have hy : k.1.1 ∈ CD.box e := (Finset.mem_product.mp k.2).1
  obtain ⟨h0, h1, h2⟩ := hx.1 k.1.1 hy
  have hv := rd_ofBox e x k
  unfold Ar
  by_cases hc : k.1.2 = 1 ∧ k.1.1 ∈ QPT1Def.resBox e
  · have hmask := hx.2.1 k.1.1 hc.2
    have ht : transverse (ofBox e x) k.1.1 = x k := by
      rw [← hv]; simp [QPT2Moment.rd, hc.1]
    rw [ht] at hmask h1
    simp only [hc, and_self, ↓reduceIte]
    by_cases hr : k.1.1 ∈ r.2.1
    · simp only [hr, ↓reduceIte]
      exact ⟨hmask.mp hr, h1⟩
    · simp only [hr, ↓reduceIte]
      exact ⟨lt_of_not_ge fun h => hr (hmask.mpr h), h1⟩
  · simp only [hc, ↓reduceIte]
    show |x k| ≤ 1
    rw [← hv]
    unfold QPT2Moment.rd
    split_ifs
    · exact h0
    · exact h1
    · exact h2

theorem Ar_ray (τ : ℝ) (e : CD.Key) (r : RowKey) (k : coords e) : RayConv (Ar τ e r k) := by
  have hI : {s : ℝ | |s| ≤ 1} = Icc (-1) 1 := by ext s; simp [abs_le]
  have hS : {s : ℝ | |s| < τ ∧ |s| ≤ 1} = Ioo (-τ) τ ∩ Icc (-1) 1 := by
    ext s; simp [abs_lt, abs_le]
  unfold Ar
  split_ifs
  · exact rayConv_hard τ
  · rw [hS]; exact rayConv_of_ordConnected (ordConnected_Ioo.inter ordConnected_Icc)
  · rw [hI]; exact rayConv_of_ordConnected ordConnected_Icc

/-! ## The constants -/

/-- **DR's constants at `η₀ = 1/5`** (DR (8.3), (10.1)–(10.3), CP2-P (4.5); `a₀ = 1`, every birth tag
`m ≥ 1`). `C` carries `b̃ = C.bt` and `C_♯ = C.Cbox`; `τ = min(1, d_*/C_♯)`. -/
structure DRConsts (C : I1BRun.Consts) (ε βB dstar CQ κB : ℝ) : Prop where
  bt_pos : 0 < C.bt
  /-- free label at `η₀ = 1/5`: `2b̃/(1 − b̃) ≤ 2/5` -/
  bt_free : C.bt ≤ 1 / 6
  bt_eps : C.bt ≤ ε ^ (βB / 2)
  eps_pos : 0 < ε
  dstar_nonneg : 0 ≤ dstar
  CQ_nonneg : 0 ≤ CQ
  /-- DR (10.3), first condition, `a₀ = 1` -/
  hlog : 1 ≤ (βB * min 1 (dstar / C.Cbox) / 2 - κB) * 1 * Real.log (1 / ε)
  /-- DR (10.3), second condition with `12 C_Q^{rad}` replaced by `3 C_Q` (`|S| ≤ C_Q m`), `η₀ = 1/5` -/
  hsmall : 3 * CQ * 1 * ε ^ ((βB * min 1 (dstar / C.Cbox) / 2 - κB) * 1) ≤ 1 / 5

/-- The explicit `ε` cut for DR (10.3) at `a₀ = 1`, `η₀ = 1/5`. -/
def eDR (δ CQ : ℝ) : ℝ := min (Real.exp (-(1 / δ))) ((15 * CQ + 1)⁻¹ ^ (1 / δ))

theorem eDR_pos (δ CQ : ℝ) (hC : 0 ≤ CQ) : 0 < eDR δ CQ :=
  lt_min (Real.exp_pos _) (Real.rpow_pos_of_pos (inv_pos.mpr (by linarith)) _)

/-- **The cut works**: for `δ > 0`, `C_Q ≥ 0`, `0 < ε ≤ eDR δ C_Q`, both conditions of DR (10.3). -/
theorem cut_DR {δ CQ ε : ℝ} (hδ : 0 < δ) (hC : 0 ≤ CQ) (hε : 0 < ε) (hcut : ε ≤ eDR δ CQ) :
    1 ≤ δ * 1 * Real.log (1 / ε) ∧ 3 * CQ * 1 * ε ^ (δ * 1) ≤ 1 / 5 := by
  have h1 : ε ≤ Real.exp (-(1 / δ)) := hcut.trans (min_le_left _ _)
  have h2 : ε ≤ (15 * CQ + 1)⁻¹ ^ (1 / δ) := hcut.trans (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · have hl : Real.log ε ≤ -(1 / δ) := by
      rw [← Real.log_exp (-(1 / δ))]
      exact Real.log_le_log hε h1
    rw [one_div, Real.log_inv, mul_one]
    have : 1 / δ ≤ -Real.log ε := by linarith
    rw [div_le_iff₀ hδ] at this
    linarith
  · have hpos : 0 < 15 * CQ + 1 := by linarith
    have h3 : ε ^ δ ≤ ((15 * CQ + 1)⁻¹ ^ (1 / δ)) ^ δ :=
      Real.rpow_le_rpow hε.le h2 hδ.le
    rw [← Real.rpow_mul (inv_pos.mpr hpos).le, one_div, inv_mul_cancel₀ hδ.ne',
      Real.rpow_one] at h3
    rw [mul_one, mul_one]
    have h4 : 3 * CQ * ε ^ δ ≤ 3 * CQ * (15 * CQ + 1)⁻¹ :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : 3 * CQ * (15 * CQ + 1)⁻¹ ≤ 1 / 5 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
    linarith

end QPDRA
