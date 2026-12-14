import imbrie.QULkBox
import imbrie.QULdF3
import imbrie.QULfPad
import imbrie.QPConstExGeom
import imbrie.QPConstExFam
import imbrie.QPConstExRule
import imbrie.QXFinal3

/-! # QULkF3 · the families with a gate margin at `F3`: the numbers (worker QULk; log `QU_LK_log.md`)

At `F3` (`aT = 22, 40, 72, 129, …`, `K_cmp = 12145`, `C_inv = 210`, `G = 216`,
`reach_{k+1} = 12358 S_k` with `S_k = Σ_{i<k} a_{i+1}`):

* `boxRad_F3`: `boxRad k = 12358 S_k + 12355 a_{k+1} + 3`; the gate depth `gdT (k+1) = boxRad k + g_k
  = 12358 S_k + 12571 a_{k+1} + 3` (`gdT_eq`), so `KgT … gdT` has `GateMarginF` (`gateMargin_F3`).
* The families `KT r0 (pF c_p) (gk par) gdT` (`QULkBox`) with `c_p ≤ 4000`, `r0 + D0 ≤ 481`:
  `dK_le_gdT` (from clock `1` on, `dKg = gdT`), **`hN_F3`** (the booking of the principal and its near
  atoms of diameter `DpT c_p D0 j` lie in `K j`: `D0` at clock `0`, `c_p a_{j+1}` after), **`hB_F3`** (the
  guard of a birth whose box lies in `Q` lies in `Km` at its clock).
* **`dKm_QULd_lt`** and **`no_gate_family_QULd`**: QULd's `KmT (k+1)` is strictly shallower than the
  gate depth at every clock, so at every key strictly inside `Λ` with room no family with
  `GateMarginF` contains it (QULf's route cannot be run on QULd's families). -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QULk

open ImbrieModel PX.RP QPConstEx QXFinal3

/-! ## 1. The schedule -/

/-- `S_k = Σ_{i<k} a_{i+1}` at `F3`. -/
def ST (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, aT (i + 1)

theorem ST_zero : ST 0 = 0 := rfl

theorem ST_succ (k : ℕ) : ST (k + 1) = ST k + aT (k + 1) := Finset.sum_range_succ _ _

theorem reach_F3 (ρ0 : ℝ≥0) (ε : ℝ) (k : ℕ) : reach (bpT ρ0) (PT ε) (k + 1) = 12358 * ST k :=
  QULd.reach_bpT ρ0 ε k

/-- **The gate depth at `F3`**: `0` at clock `0`, `12358 S_k + 12571 a_{k+1} + 3` at clock `k + 1`. -/
def gdT : ℕ → ℕ
  | 0 => 0
  | k + 1 => 12358 * ST k + 12571 * aT (k + 1) + 3

/-- The box radius at `F3`. -/
theorem boxRad_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) (k : ℕ) :
    QULfGate.boxRad (F3 P q) γ k = 12358 * ST k + 12355 * aT (k + 1) + 3 := by
  show (bpT P.densityBound).Kcmp * (PT (epsOf γ)).a (k + 1) +
      (reach (bpT P.densityBound) (PT (epsOf γ)) (k + 1) + (bpT P.densityBound).Cinv *
        (PT (epsOf γ)).a (k + 1) + 3) = _
  rw [reach_F3]
  show 12145 * aT (k + 1) + (12358 * ST k + 210 * aT (k + 1) + 3) = _
  ring

/-- **The gate depth of `F3` is `gdT`**: `boxRad k + g_k = gdT (k + 1)`. -/
theorem gdT_eq (P : DisorderLaw) (q : Par) (γ : ℝ) (k : ℕ) :
    QULfGate.boxRad (F3 P q) γ k + QUGSep.gk (F3 P q).par k = gdT (k + 1) := by
  rw [boxRad_F3, QULfPad.gk_F3]
  show _ = 12358 * ST k + 12571 * aT (k + 1) + 3
  ring

/-- **`GateMarginF` for the family `KgT` at `F3`.** -/
theorem gateMargin_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) (r0 : ℕ) (p g : ℕ → ℕ) (L : ℕ) (e : CD.Key)
    (j : ℕ) : QULfGate.GateMarginF (F3 P q) γ L e (KgT r0 p g gdT L e j) :=
  gateMargin r0 p g gdT L e j fun k => (gdT_eq P q γ k).le

theorem gk_parT' (k : ℕ) : QUGSep.gk parT k = 216 * aT (k + 1) := QULd.gk_parT k

/-! ## 2. The depths at `F3` -/

section Num
variable {cp r0 : ℕ}

/-- `dK 1 = r0 + (c_p + 432) a_1`. -/
theorem dK_one : dK r0 (QULd.pF cp) (QUGSep.gk parT) gdT 1 = r0 + cp * 40 + 2 * (216 * 40) := by
  show max r0 0 + QULd.pF cp 0 + 2 * QUGSep.gk parT 0 = _
  rw [gk_parT']
  simp [QULd.pF, aT]

/-- **From clock `1` on the gate depth dominates**: `dK (k+1) ≤ gdT (k+1)`. -/
theorem dK_le_gdT (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ k, dK r0 (QULd.pF cp) (QUGSep.gk parT) gdT (k + 1) ≤ gdT (k + 1)
  | 0 => by
    rw [dK_one]
    show r0 + cp * 40 + 2 * (216 * 40) ≤ 12358 * ST 0 + 12571 * aT 1 + 3
    rw [ST_zero]
    simp only [aT]
    omega
  | k + 1 => by
    have ih := dK_le_gdT hcp hr0 k
    have e1 : dK r0 (QULd.pF cp) (QUGSep.gk parT) gdT (k + 2) =
        gdT (k + 1) + cp * aT (k + 2) + 2 * (216 * aT (k + 2)) := by
      show max (dK r0 (QULd.pF cp) (QUGSep.gk parT) gdT (k + 1)) (gdT (k + 1)) + QULd.pF cp (k + 1) +
        2 * QUGSep.gk parT (k + 1) = _
      rw [max_eq_right ih, gk_parT']
      rfl
    rw [e1]
    show 12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 2) + 2 * (216 * aT (k + 2)) ≤
      12358 * ST (k + 1) + 12571 * aT (k + 2) + 3
    rw [ST_succ]
    have h1 : aT (k + 1) ≤ aT (k + 2) := (aT_lt_succ (k + 1)).le
    have hX : cp * aT (k + 2) ≤ 4000 * aT (k + 2) := Nat.mul_le_mul_right _ hcp
    generalize cp * aT (k + 2) = X at hX ⊢
    omega

/-- The closed form of `dK (k+2)`. -/
theorem dK_succ_succ (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    dK r0 (QULd.pF cp) (QUGSep.gk parT) gdT (k + 2) =
      12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 2) + 432 * aT (k + 2) := by
  show max (dK r0 (QULd.pF cp) (QUGSep.gk parT) gdT (k + 1)) (gdT (k + 1)) + QULd.pF cp (k + 1) +
    2 * QUGSep.gk parT (k + 1) = _
  rw [max_eq_right (dK_le_gdT hcp hr0 k), gk_parT']
  show 12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 1 + 1) + 2 * (216 * aT (k + 1 + 1)) = _
  ring

/-- The closed form of `dKm (k+1)`. -/
theorem dKm_succ (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    dKm r0 (QULd.pF cp) (QUGSep.gk parT) gdT (k + 1) =
      12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 2) := by
  show max (dK r0 (QULd.pF cp) (QUGSep.gk parT) gdT (k + 1)) (gdT (k + 1)) + QULd.pF cp (k + 1) = _
  rw [max_eq_right (dK_le_gdT hcp hr0 k)]
  rfl

/-- **The diameter of the atoms at the principal's clock**: `D0` at clock `0` (the start atoms,
QULd's `diam0`), the pass increment `c_p a_{j+1}` after. -/
def DpT (cp D0 : ℕ) : ℕ → ℕ
  | 0 => D0
  | j + 1 => QULd.pF cp (j + 1)

variable (ρ0 : ℝ≥0) (ε : ℝ)

/-- **`hN` at `F3`**: the depth of `K j` plus the diameter `DpT c_p D0 j` is at most the depth
`reach_{j+1} + 1 + 12 a_{j+1}` of the principal's booking. -/
theorem hN_F3 {D0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 + D0 ≤ 481) :
    ∀ j, dK r0 (QULd.pF cp) (QUGSep.gk parT) gdT j + DpT cp D0 j ≤
      reach (bpT ρ0) (PT ε) (j + 1) + 1 + 12 * (PT ε).a (j + 1)
  | 0 => by
    rw [reach_F3]
    show r0 + D0 ≤ 12358 * ST 0 + 1 + 12 * aT 1
    rw [ST_zero]
    simp only [aT]
    omega
  | 1 => by
    rw [dK_one, reach_F3]
    show r0 + cp * 40 + 2 * (216 * 40) + cp * aT 2 ≤ 12358 * ST 1 + 1 + 12 * aT 2
    have e2 : aT 2 = 72 := rfl
    have e1 : ST 1 = 40 := rfl
    rw [e2, e1]
    omega
  | k + 2 => by
    rw [dK_succ_succ hcp (by omega) k, reach_F3]
    show 12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 2) + 432 * aT (k + 2) + cp * aT (k + 3) ≤
      12358 * ST (k + 2) + 1 + 12 * aT (k + 3)
    have hS : ST (k + 2) = ST k + aT (k + 1) + aT (k + 2) := by
      have h1 := ST_succ (k + 1)
      rw [ST_succ k] at h1
      exact h1
    rw [hS]
    have h1 : aT (k + 1) ≤ aT (k + 2) := (aT_lt_succ (k + 1)).le
    have h40 : 40 ≤ aT (k + 2) := aT_ge (k + 1)
    have hr : 10 * aT (k + 3) ≤ 19 * aT (k + 2) := (aT_ratio_nat (k + 2)).2
    have hX : cp * aT (k + 2) ≤ 4000 * aT (k + 2) := Nat.mul_le_mul_right _ hcp
    have hY : 10 * (cp * aT (k + 3)) ≤ 19 * (cp * aT (k + 2)) := by
      have := Nat.mul_le_mul_left cp hr
      calc 10 * (cp * aT (k + 3)) = cp * (10 * aT (k + 3)) := by ring
        _ ≤ cp * (19 * aT (k + 2)) := this
        _ = 19 * (cp * aT (k + 2)) := by ring
    generalize cp * aT (k + 2) = X at hX hY ⊢
    generalize cp * aT (k + 3) = Y at hY ⊢
    omega

/-- **`hB` at `F3`**: the guard of a birth of clock `k` whose box lies in `Q` lies in `Km k`. -/
theorem hB_F3 (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ k, dKm r0 (QULd.pF cp) (QUGSep.gk parT) gdT k ≤ (bpT ρ0).Kcmp * (PT ε).a (k + 1) +
      (reach (bpT ρ0) (PT ε) (k + 1) + (bpT ρ0).Cinv * (PT ε).a (k + 1) + 3)
  | 0 => by
    rw [reach_F3]
    show max r0 0 + cp * aT 1 ≤ 12145 * aT 1 + (12358 * ST 0 + 210 * aT 1 + 3)
    rw [ST_zero]
    simp only [aT]
    omega
  | k + 1 => by
    rw [dKm_succ hcp hr0 k, reach_F3]
    show 12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 2) ≤
      12145 * aT (k + 2) + (12358 * ST (k + 1) + 210 * aT (k + 2) + 3)
    rw [ST_succ]
    have h1 : aT (k + 1) ≤ aT (k + 2) := (aT_lt_succ (k + 1)).le
    have hX : cp * aT (k + 2) ≤ 4000 * aT (k + 2) := Nat.mul_le_mul_right _ hcp
    generalize cp * aT (k + 2) = X at hX ⊢
    omega

end Num

/-! ## 3. QULd's `KmT` is too shallow for a gate margin -/

/-- **QULd's `Km (k+1)` is strictly shallower than the gate depth** at every clock (`c_p ≤ 4000`,
`r0 ≤ 481`). -/
theorem dKm_QULd_lt {cp r0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    QULd.dKm r0 (QULd.pF cp) (QUGSep.gk parT) (k + 1) < gdT (k + 1) := by
  rw [QULd.dKm_F3]
  show r0 + (cp + 432) * ST (k + 1) + cp * aT (k + 1 + 1) < 12358 * ST k + 12571 * aT (k + 1) + 3
  rw [ST_succ]
  have h40 := aT_ge k
  have hS : aT (k + 1) ≤ ST k + aT (k + 1) := Nat.le_add_left _ _
  have hr := (aT_ratio_nat (k + 1)).2
  have hX : cp * aT (k + 1 + 1) ≤ 4000 * aT (k + 1 + 1) := Nat.mul_le_mul_right _ hcp
  have hZ : (cp + 432) * (ST k + aT (k + 1)) ≤ 4432 * (ST k + aT (k + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  generalize cp * aT (k + 1 + 1) = X at hX ⊢
  generalize (cp + 432) * (ST k + aT (k + 1)) = Z at hZ ⊢
  omega

/-- **No family with the gate margin contains QULd's `Km (k+1)`**, at `F3`, at every key `e` with
`0 ≤ lo e` and room (the inner box of QULd's depth is nonempty and `lo e ∈ Λ ∖ Q`). So QULf's
`cclockC_runT` (which needs `Km ⊆ Kg` with `GateMarginF` on `Kg`) cannot be instantiated at QULd's
families. -/
theorem no_gate_family_QULd (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000)
    (hr0 : r0 ≤ 481) {L : ℕ} {e : CD.Key} (k j : ℕ) (hlo : 0 ≤ CD.lo e)
    (hroom : CD.lo e + 1 + 2 * ((QULd.dKm r0 (QULd.pF cp) (QUGSep.gk parT) (k + 1) : ℕ) : ℤ) ≤ CD.hi e)
    (hL : CD.lo e + 1 + ((QULd.dKm r0 (QULd.pF cp) (QUGSep.gk parT) (k + 1) : ℕ) : ℤ) < L)
    {Kg : ℕ → Finset (Fin L)} (hm : QULfGate.GateMarginF (F3 P q) γ L e Kg) :
    ¬ QULd.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j (k + 1) ⊆ Kg (k + 1) := by
  intro h
  have h2 := h.trans (gate_forces_depth hm k)
  rw [gdT_eq] at h2
  exact inner_not_sub hlo (dKm_QULd_lt hcp hr0 k) hroom hL h2

end QULk

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QULk
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX.RP QPConstEx QXFinal3

theorem boxRad_F3g (P : DisorderLaw) (q : Par) (γ : ℝ) (k : ℕ) :
    QULfGate.boxRad (F3g Crec P q) γ k = 12358 * ST k + 12355 * aT (k + 1) + 3 := by
  show (bpT P.densityBound).Kcmp * (PT (epsOf γ)).a (k + 1) +
      (reach (bpT P.densityBound) (PT (epsOf γ)) (k + 1) + (bpT P.densityBound).Cinv *
        (PT (epsOf γ)).a (k + 1) + 3) = _
  rw [reach_F3]
  show 12145 * aT (k + 1) + (12358 * ST k + 210 * aT (k + 1) + 3) = _
  ring

theorem gdT_eqg (P : DisorderLaw) (q : Par) (γ : ℝ) (k : ℕ) :
    QULfGate.boxRad (F3g Crec P q) γ k + QUGSep.gk (F3g Crec P q).par k = gdT (k + 1) := by
  rw [(boxRad_F3g (Crec := Crec)), (QULfPad.gk_F3g (Crec := Crec))]
  show _ = 12358 * ST k + 12571 * aT (k + 1) + 3
  ring

end QULk
