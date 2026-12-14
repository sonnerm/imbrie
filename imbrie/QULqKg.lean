import imbrie.QULqWin
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPConstExGeom
import imbrie.QPConstExRule
import imbrie.QPConstExFam
import imbrie.QXFinal3

/-! # QULqKg · the WIDE windows at `Kg` (QULh's agreement box `A = Kg`): not covered at `gdA`; the gate
depth `gdB = gdA + 186 a_{k+1}` covers them, QULk's margin list re-checked (worker QULq)

Round of 2026-12-07 21:00, item 3, row `QULq`. Log: `QU_LQ_log.md` (finding F5).

QULh's local step (`QULh.hl_of`, form (α) of LH1 with `A = Kg`, QULk) needs `WidePass.val`, i.e. RLV's `ValSt`
at `(Kg k, K k)`, whose window clause asks the windows of the records booked in `Kg k` (QUFinP's residual
field `lrq`). At QULk's gate depth `gdA` the room left in `Kg (k+1)` after the padding is only
`213 a_{k+1} + 2` sites (`dKg_A_room`), while (A5) allows a stored cell of up to `216 a_{k+1}` sites in the
collar: a record booked at the inner edge of `Kg (k+1)` next to a stored cell of `≥ 213 a_{k+1} + 4 −
12 a_{k+2}` sites has its window box at or left of `lo e` (`winBox_leaves_Kg_A`; mechanism on partitions,
whether such a state occurs at a row witness is not decided here). So `lrq` at `gdA` is NOT implied by any
bound proved so far.

The gate depth `gdB` (`gdA` plus `186 a_{k+1}` from clock `1` on) covers the windows at `Kg` and at `Km`
(`rqT1s_Kg_F3B`, `rqT1_F3B`), and QULk's whole margin list survives at `F3` for `617 ≤ c_p ≤ 4000`,
`r0 + D0 ≤ 481` (`gateMargin_F3B`, `dK_le_gdB`, `hN_F3B` (principal; now with the ratio `17 a_k ≤ 10 a_{k+1}`),
`hB_F3B` (`GateRest`), `wide_F3B`; pass, guard, reach margins are QULk's generic ones). The witness's clocks at
`gdB` are QULk's `w_F3g`; `t1RunsKLp_F3B` (from `LocStepR`), `nW_wit_B`, `closW_wit_B` (the witness's half of
`WidePass` at `A = Kg`), `t1LocWRp_F3B`, `Remaining3LQB`, `qaStatement_of_remaining3LQB`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QULq

open ImbrieModel PX PX.PW PX.RP PX.FH QPT1Def QPT1Price QPRLT1 QPConstEx QXFinal3

variable {L : ℕ}

/-! ## 1. At `gdA`: the room at `Kg`, and the mechanism -/

/-- **The depth of `Kg (k+1)` at `gdA`** is the reach of PX clock `k + 2` plus `213 a_{k+1} + 3`. -/
theorem dKg_A_room (ρ0 : ℝ≥0) (ε : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    QULk.dKg r0 (QULd.pF cp) (QUGSep.gk parT) QULk.gdA (k + 1) =
      reach (bpT ρ0) (PT ε) (k + 1 + 1) + 213 * aT (k + 1) + 3 := by
  rw [QULk.dKg_succ_A hcp hr0 k, QULk.reach_F3, QULk.ST_succ]
  ring

/-- **A stored cell ending just left of the snap stretches the collar**: the `(n + 1)`-cell collar reaches
`c.lo − n` or further. -/
theorem collar_lo_le_of_cell {cells : List PP.Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    {I c : PP.Iv} (hc : c ∈ cells) (hci : c.hi = (PP.snap cells I).lo - 1) (n : ℕ) :
    (PP.preimage cells I (n + 1)).lo ≤ c.lo - n := by
  have hcle := c.le
  have hs : PP.stepL cells (PP.snap cells I).lo = c.lo :=
    PX.RT.stepL_eq cells _ _ ⟨c, hc, by omega, by omega⟩ fun c' hc' h1 h2 => by
      have := PP.disj_of_mem hd hc' hc ⟨by omega, by omega⟩
      rw [this]
  show PP.iterL cells n (PP.stepL cells (PP.snap cells I).lo) ≤ c.lo - n
  rw [hs]
  exact QULd.iterL_le_sub cells n c.lo

/-- **The mechanism at `gdA`** (partitions and registers only): at PX clock `k + 2`, if the snap of a
booking starts within `dKg (k+1)` of `lo e + 1` (the inner edge of `Kg (k+1)`) and a stored cell `c` of
`≥ 213 a_{k+1} + 4 − 12 a_{k+2}` sites ends just left of it, the window box starts at or left of `lo e`
(`0 ≤ lo e`): the clause `lo e + 1 ≤ box.lo` of `WinBoxAt` at `Kg` fails. (A5) allows cells of up to
`216 a_{k+1}` sites at this clock (`QULq.cell_len_F3`). -/
theorem winBox_leaves_Kg_A (ρ0 : ℝ≥0) (ε : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ)
    {e : CD.Key} (he : 0 ≤ CD.lo e) {cells : List PP.Iv} (hd : cells.Pairwise (fun c c' => ¬ c.Meets c'))
    {I c : PP.Iv} (hc : c ∈ cells) (hci : c.hi = (PP.snap cells I).lo - 1)
    (hlen : 213 * aT (k + 1) + 4 ≤ c.len + 12 * aT (k + 2))
    (hz : (PP.snap cells I).lo ≤
      CD.lo e + 1 + (QULk.dKg r0 (QULd.pF cp) (QUGSep.gk parT) QULk.gdA (k + 1) : ℤ)) :
    ¬ CD.lo e + 1 ≤ (boxOf 0 L (PP.preimage cells I (12 * (PT ε).a (k + 1 + 1)))
      (reach (bpT ρ0) (PT ε) (k + 1 + 1) + 1)).lo := by
  intro hlo
  rw [QPKeys.boxOf_lo] at hlo
  have ha : (PT ε).a (k + 1 + 1) = aT (k + 2) := rfl
  have h40 : 40 ≤ aT (k + 2) := aT_ge (k + 1)
  have hn : 12 * (PT ε).a (k + 1 + 1) = (12 * aT (k + 2) - 1) + 1 := by rw [ha]; omega
  have hcol := collar_lo_le_of_cell hd hc hci (12 * aT (k + 2) - 1)
  rw [← hn] at hcol
  rw [dKg_A_room ρ0 ε hcp hr0 k] at hz
  have hcl : ((c.len : ℕ) : ℤ) = c.hi - c.lo + 1 := by
    have := c.le
    unfold PP.Iv.len
    omega
  have hlen' : (213 * (aT (k + 1) : ℤ) + 4) ≤ (c.len : ℤ) + 12 * (aT (k + 2) : ℤ) := by exact_mod_cast hlen
  have hsub : (((12 * aT (k + 2) - 1 : ℕ)) : ℤ) = 12 * (aT (k + 2) : ℤ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 12 * aT (k + 2) by omega)]
    push_cast
    ring
  rw [hsub] at hcol
  generalize (PP.preimage cells I (12 * (PT ε).a (k + 1 + 1))).lo = J at hcol hlo
  generalize reach (bpT ρ0) (PT ε) (k + 1 + 1) = R at hz hlo
  push_cast at hz hlo
  omega

/-! ## 2. The gate depth `gdB` and QULk's margin list at `F3` -/

/-- **The gate depth `gdB`**: QULk's `gdA` (`25161` at clock `0`, `gdT` after) plus `186 a_{k+1}` from
clock `1` on. -/
def gdB : ℕ → ℕ
  | 0 => 25161
  | k + 1 => QULk.gdT (k + 1) + 186 * aT (k + 2)

/-- **The gate margin at `gdB`** (`gdT ≤ gdB`). -/
theorem gateMargin_F3B (P : DisorderLaw) (q : Par) (γ : ℝ) (r0 : ℕ) (p g : ℕ → ℕ) (L : ℕ) (e : CD.Key)
    (j : ℕ) : QULfGate.GateMarginF (F3 P q) γ L e (QULk.KgT r0 p g gdB L e j) :=
  QULk.gateMargin r0 p g gdB L e j fun k => by
    rw [QULk.gdT_eq P q γ k]
    show QULk.gdT (k + 1) ≤ QULk.gdT (k + 1) + 186 * aT (k + 2)
    omega

theorem gd_le_gdB (P : DisorderLaw) (q : Par) (γ : ℝ) (k : ℕ) :
    QULfGate.boxRad (F3 P q) γ k + QUGSep.gk (F3 P q).par k ≤ gdB (k + 1) := by
  rw [QULk.gdT_eq P q γ k]
  show QULk.gdT (k + 1) ≤ QULk.gdT (k + 1) + 186 * aT (k + 2)
  omega

section Num
variable {cp r0 : ℕ}

theorem dK_one_B :
    QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) gdB 1 = max r0 25161 + cp * 40 + 2 * (216 * 40) := by
  show max r0 25161 + QULd.pF cp 0 + 2 * QUGSep.gk parT 0 = _
  rw [QULk.gk_parT']
  simp [QULd.pF, aT]

/-- **From clock `1` on the gate depth `gdB` dominates `dK`.** -/
theorem dK_le_gdB (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ k, QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) gdB (k + 1) ≤ gdB (k + 1)
  | 0 => by
    rw [dK_one_B]
    show max r0 25161 + cp * 40 + 2 * (216 * 40) ≤ 12358 * QULk.ST 0 + 12571 * aT 1 + 3 + 186 * aT 2
    rw [QULk.ST_zero, max_eq_right (by omega : r0 ≤ 25161)]
    have e1 : aT 1 = 40 := rfl
    have e2 : aT 2 = 72 := rfl
    rw [e1, e2]
    omega
  | k + 1 => by
    have ih := dK_le_gdB hcp hr0 k
    have e1 : QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) gdB (k + 2) =
        gdB (k + 1) + cp * aT (k + 2) + 2 * (216 * aT (k + 2)) := by
      show max (QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) gdB (k + 1)) (gdB (k + 1)) + QULd.pF cp (k + 1) +
        2 * QUGSep.gk parT (k + 1) = _
      rw [max_eq_right ih, QULk.gk_parT']
      rfl
    rw [e1]
    show 12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) + cp * aT (k + 2) +
        2 * (216 * aT (k + 2)) ≤ 12358 * QULk.ST (k + 1) + 12571 * aT (k + 2) + 3 + 186 * aT (k + 3)
    rw [QULk.ST_succ]
    have h1 : aT (k + 1) ≤ aT (k + 2) := (aT_lt_succ (k + 1)).le
    have h2 : aT (k + 2) ≤ aT (k + 3) := (aT_lt_succ (k + 2)).le
    have hX : cp * aT (k + 2) ≤ 4000 * aT (k + 2) := Nat.mul_le_mul_right _ hcp
    generalize cp * aT (k + 2) = X at hX ⊢
    omega

theorem dK_succ_succ_B (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) gdB (k + 2) =
      12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) + cp * aT (k + 2) + 432 * aT (k + 2) := by
  show max (QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) gdB (k + 1)) (gdB (k + 1)) + QULd.pF cp (k + 1) +
    2 * QUGSep.gk parT (k + 1) = _
  rw [max_eq_right (dK_le_gdB hcp hr0 k), QULk.gk_parT']
  show 12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) + cp * aT (k + 1 + 1) +
    2 * (216 * aT (k + 1 + 1)) = _
  ring

theorem dKm_succ_B (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    QULk.dKm r0 (QULd.pF cp) (QUGSep.gk parT) gdB (k + 1) =
      12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) + cp * aT (k + 2) := by
  show max (QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) gdB (k + 1)) (gdB (k + 1)) + QULd.pF cp (k + 1) = _
  rw [max_eq_right (dK_le_gdB hcp hr0 k)]
  rfl

theorem dKg_succ_B (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    QULk.dKg r0 (QULd.pF cp) (QUGSep.gk parT) gdB (k + 1) =
      12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) := by
  show max (QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) gdB (k + 1)) (gdB (k + 1)) = _
  rw [max_eq_right (dK_le_gdB hcp hr0 k)]
  rfl

variable (ρ0 : ℝ≥0) (ε : ℝ)

/-- **`hN` (principal) at `gdB`.** -/
theorem hN_F3B {D0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 + D0 ≤ 481) :
    ∀ j, QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) gdB j + QULk.DpT cp D0 j ≤
      reach (bpT ρ0) (PT ε) (j + 1) + 1 + 12 * (PT ε).a (j + 1)
  | 0 => by
    rw [QULk.reach_F3]
    show r0 + D0 ≤ 12358 * QULk.ST 0 + 1 + 12 * aT 1
    rw [QULk.ST_zero]
    simp only [aT]
    omega
  | 1 => by
    rw [dK_one_B, QULk.reach_F3, max_eq_right (by omega : r0 ≤ 25161)]
    show 25161 + cp * 40 + 2 * (216 * 40) + cp * aT 2 ≤ 12358 * QULk.ST 1 + 1 + 12 * aT 2
    have e2 : aT 2 = 72 := rfl
    have e1 : QULk.ST 1 = 40 := rfl
    rw [e2, e1]
    omega
  | k + 2 => by
    rw [dK_succ_succ_B hcp (by omega) k, QULk.reach_F3]
    show 12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) + cp * aT (k + 2) + 432 * aT (k + 2) +
        cp * aT (k + 3) ≤ 12358 * QULk.ST (k + 2) + 1 + 12 * aT (k + 3)
    have hS : QULk.ST (k + 2) = QULk.ST k + aT (k + 1) + aT (k + 2) := by
      have h1 := QULk.ST_succ (k + 1)
      rw [QULk.ST_succ k] at h1
      exact h1
    rw [hS]
    have h17 : 17 * aT (k + 1) ≤ 10 * aT (k + 2) := (aT_ratio_nat (k + 1)).1
    have h40 : 40 ≤ aT (k + 2) := aT_ge (k + 1)
    have h23 : aT (k + 2) ≤ aT (k + 3) := (aT_lt_succ (k + 2)).le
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

/-- **`hB` (`GateRest`) at `gdB`.** -/
theorem hB_F3B (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ k, QULk.dKm r0 (QULd.pF cp) (QUGSep.gk parT) gdB k ≤ (bpT ρ0).Kcmp * (PT ε).a (k + 1) +
      (reach (bpT ρ0) (PT ε) (k + 1) + (bpT ρ0).Cinv * (PT ε).a (k + 1) + 3)
  | 0 => by
    rw [QULk.reach_F3]
    show max r0 25161 + cp * aT 1 ≤ 12145 * aT 1 + (12358 * QULk.ST 0 + 210 * aT 1 + 3)
    rw [QULk.ST_zero, max_eq_right (by omega : r0 ≤ 25161)]
    simp only [aT]
    omega
  | k + 1 => by
    rw [dKm_succ_B hcp hr0 k, QULk.reach_F3]
    show 12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) + cp * aT (k + 2) ≤
      12145 * aT (k + 2) + (12358 * QULk.ST (k + 1) + 210 * aT (k + 2) + 3)
    rw [QULk.ST_succ]
    have h1 : aT (k + 1) ≤ aT (k + 2) := (aT_lt_succ (k + 1)).le
    have hX : cp * aT (k + 2) ≤ 4000 * aT (k + 2) := Nat.mul_le_mul_right _ hcp
    generalize cp * aT (k + 2) = X at hX ⊢
    omega

/-- **The wide margin at `gdB`**: `dK k + 617 a_{k+1} ≤ dKg k` at every clock. -/
theorem wide_F3B (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ k, QULk.dK r0 (QULd.pF cp) (QUGSep.gk parT) gdB k + 617 * aT (k + 1) ≤
      QULk.dKg r0 (QULd.pF cp) (QUGSep.gk parT) gdB k
  | 0 => by
    show r0 + 617 * aT 1 ≤ max r0 25161
    rw [max_eq_right (by omega : r0 ≤ 25161)]
    simp only [aT]
    omega
  | 1 => by
    rw [dKg_succ_B hcp hr0 0, dK_one_B, max_eq_right (by omega : r0 ≤ 25161)]
    show 25161 + cp * 40 + 2 * (216 * 40) + 617 * aT 2 ≤ 12358 * QULk.ST 0 + 12571 * aT 1 + 3 + 186 * aT 2
    rw [QULk.ST_zero]
    have e1 : aT 1 = 40 := rfl
    have e2 : aT 2 = 72 := rfl
    rw [e1, e2]
    omega
  | k + 2 => by
    rw [dKg_succ_B hcp hr0 (k + 1), dK_succ_succ_B hcp hr0 k]
    show 12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) + cp * aT (k + 2) +
        432 * aT (k + 2) + 617 * aT (k + 3) ≤
      12358 * QULk.ST (k + 1) + 12571 * aT (k + 2) + 3 + 186 * aT (k + 3)
    rw [QULk.ST_succ]
    have h1 : aT (k + 1) ≤ aT (k + 2) := (aT_lt_succ (k + 1)).le
    have hr : 10 * aT (k + 3) ≤ 19 * aT (k + 2) := (aT_ratio_nat (k + 2)).2
    have hX : cp * aT (k + 2) ≤ 4000 * aT (k + 2) := Nat.mul_le_mul_right _ hcp
    generalize cp * aT (k + 2) = X at hX ⊢
    omega

end Num

/-! ## 3. The windows at `Kg` and at `Km`, gate depth `gdB` -/

/-- A window statement for a value box holds for every smaller value box. -/
theorem winBoxAt_mono {F : QPRun.RuleFam} {γ : ℝ} {e : CD.Key} {A Km K : Finset (Fin L)} {Y Y' : GState L}
    (h : QULi.WinBoxAt F γ e A K Y Y') (hA : Km ⊆ A) : QULi.WinBoxAt F γ e Km K Y Y' :=
  fun ei g hg => h ei g (hg.trans hA)

/-- **The depth at `Kg (k+1)`, `gdB`**: the collar bound of (U) plus the padding fits. -/
theorem depthKg_F3B (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (k : ℕ) :
    4 / 3 * (((12 * ((F3 P q).P γ).a (k + 1 + 1) : ℕ) : ℝ) + 1 +
        (F3 P q).par.G * (F3 P q).par.a (k + 1 + 1) / (F3 P q).par.qm) +
      ((reach (F3 P q).bp ((F3 P q).P γ) (k + 1 + 1) + 1 : ℕ) : ℝ) ≤
    ((QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB (k + 1) : ℕ) : ℝ) + 1 := by
  have e1 : ((F3 P q).P γ).a (k + 1 + 1) = aT (k + 2) := rfl
  have e2 : (F3 P q).par.G = 216 := rfl
  have e3 : (F3 P q).par.a (k + 1 + 1) = aT (k + 2) := rfl
  have e4 : (F3 P q).par.qm = 17 / 10 := rfl
  have e5 : reach (F3 P q).bp ((F3 P q).P γ) (k + 1 + 1) = 12358 * QULk.ST (k + 1) :=
    QULk.reach_F3 P.densityBound (epsOf γ) (k + 1)
  have e6 : QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB (k + 1) =
      12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) := dKg_succ_B hcp' hr0 k
  rw [e1, e2, e3, e4, e5, e6, QULk.ST_succ]
  have ha1 : (0 : ℝ) ≤ (aT (k + 1) : ℝ) := Nat.cast_nonneg _
  have ha2 : (0 : ℝ) ≤ (aT (k + 2) : ℝ) := Nat.cast_nonneg _
  push_cast
  have e7 : (216 : ℝ) * (aT (k + 2) : ℝ) / (17 / 10) = 2160 / 17 * (aT (k + 2) : ℝ) := by ring
  rw [e7]
  linarith

/-- **The windows at `Kg (k+1)`, gate depth `gdB`, `F3`** (any `c_p ≤ 4000`, `r0 ≤ 481`). -/
theorem winBoxAt_Kg_F3B (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (k : ℕ) (hk : k + 1 < j + 1) :
    QULi.WinBoxAt (F3 P q) γ e
      (QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB L e j (k + 1))
      (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB L e j (k + 1))
      (LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H
        (k + 1))
      (LR.fRun ((F3 P q).Pr γ (QPLR.wL e ω)) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) (maskL e r)
        (QPLR.wL e ω) 0 ((F3 P q).plus L) (decH r.1) (k + 1)) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hA := QUGSep.admG_wit hW
  have hd := QUGSep.cells_disjoint_adm hA (k + 1)
  have hd' := QULh.cells_loc hW (t := k + 1) (by omega)
  have hk1 := k_fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L)
    H (k + 1)
  refine winBoxAt_of (R := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty H (k + 1)).toReg)
    (R' := (fRegFrom (FPar.ofReg (F3 P q).par).a CC.empty (decH r.1) (k + 1)).toReg)
    hd hd' (pcoh_fRun _ _ _ _ _ _ _ _ _ k hd) (pcoh_fRun _ _ _ _ _ _ _ _ _ k hd')
    (QULi.cellsN (QULi.hist_wit hW) _ CC.empty (by omega)) (formalU_cells hA (k + 1))
    (D := QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB (k + 1)) (fun _ hx => hx) ?_
    (book_ne_wit hL hW (k + 1))
  rw [hk1]
  exact depthKg_F3B P q γ hcp' hr0 k

/-- **QUFinP's `lrq` at the gate depth `gdB`**: the windows at `(Kg k, K k)`, clocks `1 ≤ k ≤ j`, every row
witness on positive volume, `F3`. -/
theorem rqT1s_Kg_F3B (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ L e r ω H μ j, RowWit (F3 P q) par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1, 1 ≤ k →
      QULi.RqAt ((F3 P q).Pr γ ω) ((F3 P q).Pr γ (QPLR.wL e ω))
        (QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB L e j k)
        (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB L e j k)
        (QULi.fW (F3 P q) γ L ω μ H k) (QULi.fL (F3 P q) γ L e r ω k) := by
  intro L e r ω H μ j hW _ k hk hk1
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact QULi.rqAt_of_winBox ω (winBoxAt_Kg_F3B P q hγ hcp' hr0 hW k' hk)

/-- `Km 0` and `Kg 0` at `gdB` are `≥ 25161 ≥ 481` sites deep. -/
theorem deep0_F3B (P : DisorderLaw) (q : Par) (γ : ℝ) (r0 cp : ℕ) :
    QULi.Deep0 (F3 P q) γ (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB) := by
  intro L e j x hx y h1 h2
  have hd : 12 * ((F3 P q).P γ).a 1 + (reach (F3 P q).bp ((F3 P q).P γ) 1 + 1) ≤
      QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB 0 := by
    have e : reach (bpT P.densityBound) (PT (epsOf γ)) 1 = 0 := by
      have := QULd.reach_bpT P.densityBound (epsOf γ) 0
      simpa using this
    have h25 : gdB 0 ≤ QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB 0 :=
      (QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB 0).trans
        (QULk.dKg_le_dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB 0)
    have h0 : gdB 0 = 25161 := rfl
    show 12 * (PT (epsOf γ)).a 1 + (reach (bpT P.densityBound) (PT (epsOf γ)) 1 + 1) ≤ _
    rw [e]
    show 12 * 40 + (0 + 1) ≤ _
    omega
  have hx' : x ∈ QULd.inner L (resBox e)
      (12 * ((F3 P q).P γ).a 1 + (reach (F3 P q).bp ((F3 P q).P γ) 1 + 1)) := QULd.inner_anti hd hx
  exact QULd.mem_inner.1 hx' y h1 h2

/-- **`QULi.WinBoxT1` at the gate depth `gdB`** (value box `Km`, every clock). -/
theorem winBoxT1_F3B (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    QULi.WinBoxT1 (F3 P q) par' γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB) := by
  intro L e r ω H μ j hW _ k hk
  rcases k with _ | k'
  · exact QULi.winBoxAt_zero (QULi.book_wit (QXFinal.legal_X P.densityBound hγ) hW)
      (deep0_F3B P q γ r0 cp L e j)
  · exact winBoxAt_mono (winBoxAt_Kg_F3B P q hγ hcp' hr0 hW k' hk)
      (QULk.KmT_sub_KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB L e j (k' + 1))

/-- **`QULi.RqT1` at the gate depth `gdB`.** -/
theorem rqT1_F3B (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} (hγ : (F3 P q).InRange γ)
    {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    QULi.RqT1 (F3 P q) par' γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB) :=
  QULi.rqT1_of_winBox (winBoxT1_F3B P q hγ hcp' hr0)

/-! ## 4. The consumers at `gdB` -/

/-- **QULk's `T1RunsKLp` at `gdB` from the local step alone.** -/
theorem t1RunsKLp_F3B (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hl : QULi.LocStepR (F3 P q) q.par1 γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB)) :
    QULk.T1RunsKLp (F3 P q) q.par1 γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hT := QULi.t1RunsPos_F3_fam P q hγ (QULi.famOK_QULk (F3 P q) r0 (QULd.pF cp) gdB)
    (fun L e r ω H μ j hW _ => QULk.w_F3g P q hcp hL r0 (gd_le_gdB P q γ) L e r ω H μ j hW) hl
    (rqT1_F3B P q hγ hcp' hr0)
  exact ⟨hT.l, hT.iv, hT.mid⟩

/-- **The witness's `NearOK` at `(Kg k, K k)`, `gdB`** (the field `nW` of QULh's `WidePass`). -/
theorem nW_wit_B (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} {cp : ℕ} (hcp' : cp ≤ 4000)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {r0 : ℕ} (hr0 : r0 ≤ 481) (k : ℕ) :
    I1RPPass.NearOK ((F3 P q).Pr γ ω) (QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB L e j k)
      (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB L e j k)
      (PX.LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L)
        H k) := by
  have hA : PX.FH.Adm (PX.FH.FPar.ofReg (F3 P q).par) _ _ PX.FH.CC.empty H := hW.2.1
  have hM := (PX.LR.minv_run_core (QULk.lrParHyp_F3 P q γ hL ω) ((F3 P q).D L) μ ω 0 ((F3 P q).plus L)
    hA k).1
  exact I1RPRun.NearOK.of hM.nearInv
    (QULk.widePos r0 _ _ gdB L e j (wide_F3B hcp' hr0 k) (QULk.allDiam_wit P q hL hW k).1)

/-- **The witness's closure at `(Kg k, K k)`, `gdB`** (`ValSt.clos` of QULh's `WidePass.val`). -/
theorem closW_wit_B (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} {cp : ℕ} (hcp' : cp ≤ 4000)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) {r0 : ℕ} (hr0 : r0 ≤ 481) (k : ℕ) :
    QLShell.AllClos (QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB L e j k)
      (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB L e j k)
      (PX.LR.fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L)
        H k) :=
  QULk.wideClos r0 _ _ gdB L e j (wide_F3B hcp' hr0 k) (QULk.allDiam_wit P q hL hW k).1

/-- **`QULm.T1LocWRp` at `F3`, gate depth `gdB`.** -/
theorem t1LocWRp_F3B (P : DisorderLaw) (q : Par) (γ : ℝ) {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    {cp r0 D0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 + D0 ≤ 481)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hT : QULk.T1RunsKLp (F3 P q) q.par1 γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB))
    (R : QULk.PrinRestKF3p (F3 P q) q.par1 γ cp D0) (G : QULm.GateRestDp (F3 P q) q.par1 γ) :
    QULm.T1LocWRp (F3 P q) q.par1 γ :=
  ⟨QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB, QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB,
    ⟨fun L e r ω H μ j hW _ => ⟨QULk.KmT_sub_KT r0 _ _ gdB L e j, QULk.KT_succ_sub_KmT r0 _ _ gdB L e j,
        QULk.w_F3g P q hcp hL r0 (gd_le_gdB P q γ) L e r ω H μ j hW⟩,
      fun L e r ω H μ j hW hL0 => ⟨QULk.KmT_sub_KT r0 _ _ gdB L e j, QULk.KT_succ_sub_KmT r0 _ _ gdB L e j,
        hT.l L e r ω H μ j hW hL0⟩,
      hT.iv, hT.mid, fun L e r ω H μ j _ _ k _ => QULk.margin r0 _ _ gdB L e j k⟩,
    QULk.prinRestp_ofK hL (fun _ => rfl) (hN_F3B P.densityBound (epsOf γ) hcp' hr0)
      (QULk.prinRestKp_F3 P q hcp hL R),
    QULk.gateRestp_ofK (hB_F3B P.densityBound (epsOf γ) hcp' (by omega)) G⟩

/-- **The final structure at the gate depth `gdB`**: QULk's `Remaining3LKAp` with the families at `gdB` and
the Type I runs reduced to the local step `loc`. -/
structure Remaining3LQB (P : DisorderLaw) (q : Par) (cp r0 D0 : ℕ) : Prop where
  hcp : 617 ≤ cp
  hcp' : cp ≤ 4000
  hr0 : r0 + D0 ≤ 481
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  loc : ∀ γ, (F3 P q).InRange γ → QULi.LocStepR (F3 P q) q.par1 γ
    (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB)
    (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdB)
  prin : ∀ γ, (F3 P q).InRange γ → QULk.PrinRestKF3p (F3 P q) q.par1 γ cp D0
  gate : ∀ γ, (F3 P q).InRange γ → QULm.GateRestDp (F3 P q) q.par1 γ
  t2runs : ∀ γ, (F3 P q).InRange γ → QULd.T2RunsDR (T3 P q) (F3 P q) γ r0 (QULd.pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    QULd.RowRestD (T3 P q) (F3 P q) γ (QULd.pF cp) (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → QULd.TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LQB.toRemaining3LSRp {P : DisorderLaw} {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LQB P q cp r0 D0) : QULm.Remaining3LSRp P q :=
  ⟨h.S_pos, h.bx,
    fun γ hγ => QULd.t2LocGR_F3 P q γ h.hcp' (by have := h.hr0; omega) (h.t2runs γ hγ) (h.row γ hγ)
      (h.test γ hγ),
    h.iso,
    fun γ hγ => t1LocWRp_F3B P q γ h.hcp h.hcp' h.hr0 (QXFinal.legal_X P.densityBound hγ)
      (t1RunsKLp_F3B P q hγ h.hcp h.hcp' (by have := h.hr0; omega) (h.loc γ hγ)) (h.prin γ hγ) (h.gate γ hγ),
    h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LQB`** (gate depth `gdB`; Type I runs from the local step alone). -/
theorem qaStatement_of_remaining3LQB (P : DisorderLaw) {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LQB P q cp r0 D0) : ImbrieModel.QAStatement P :=
  QULm.qaStatement_of_remaining3LSRp P h.toRemaining3LSRp

end QULq

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULq
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX PX.RP PX.FH QPT1Def QPT1Price QPRLT1 QPConstEx QXFinal3
variable {L : ℕ}

theorem gateMargin_F3Bg (P : DisorderLaw) (q : Par) (γ : ℝ) (r0 : ℕ) (p g : ℕ → ℕ) (L : ℕ) (e : CD.Key)
    (j : ℕ) : QULfGate.GateMarginF (F3g Crec P q) γ L e (QULk.KgT r0 p g gdB L e j) :=
  QULk.gateMargin r0 p g gdB L e j fun k => by
    rw [(QULk.gdT_eqg (Crec := Crec)) P q γ k]
    show QULk.gdT (k + 1) ≤ QULk.gdT (k + 1) + 186 * aT (k + 2)
    omega

theorem gd_le_gdBg (P : DisorderLaw) (q : Par) (γ : ℝ) (k : ℕ) :
    QULfGate.boxRad (F3g Crec P q) γ k + QUGSep.gk (F3g Crec P q).par k ≤ gdB (k + 1) := by
  rw [(QULk.gdT_eqg (Crec := Crec)) P q γ k]
  show QULk.gdT (k + 1) ≤ QULk.gdT (k + 1) + 186 * aT (k + 2)
  omega

set_option linter.unusedSectionVars false in
theorem depthKg_F3Bg (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (k : ℕ) :
    4 / 3 * (((12 * ((F3g Crec P q).P γ).a (k + 1 + 1) : ℕ) : ℝ) + 1 +
        (F3g Crec P q).par.G * (F3g Crec P q).par.a (k + 1 + 1) / (F3g Crec P q).par.qm) +
      ((reach (F3g Crec P q).bp ((F3g Crec P q).P γ) (k + 1 + 1) + 1 : ℕ) : ℝ) ≤
    ((QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB (k + 1) : ℕ) : ℝ) + 1 := by
  have e1 : ((F3g Crec P q).P γ).a (k + 1 + 1) = aT (k + 2) := rfl
  have e2 : (F3g Crec P q).par.G = 216 := rfl
  have e3 : (F3g Crec P q).par.a (k + 1 + 1) = aT (k + 2) := rfl
  have e4 : (F3g Crec P q).par.qm = 17 / 10 := rfl
  have e5 : reach (F3g Crec P q).bp ((F3g Crec P q).P γ) (k + 1 + 1) = 12358 * QULk.ST (k + 1) :=
    QULk.reach_F3 P.densityBound (epsOf γ) (k + 1)
  have e6 : QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB (k + 1) =
      12358 * QULk.ST k + 12571 * aT (k + 1) + 3 + 186 * aT (k + 2) := dKg_succ_B hcp' hr0 k
  rw [e1, e2, e3, e4, e5, e6, QULk.ST_succ]
  have ha1 : (0 : ℝ) ≤ (aT (k + 1) : ℝ) := Nat.cast_nonneg _
  have ha2 : (0 : ℝ) ≤ (aT (k + 2) : ℝ) := Nat.cast_nonneg _
  push_cast
  have e7 : (216 : ℝ) * (aT (k + 2) : ℝ) / (17 / 10) = 2160 / 17 * (aT (k + 2) : ℝ) := by ring
  rw [e7]
  linarith

theorem winBoxAt_Kg_F3Bg (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (k : ℕ) (hk : k + 1 < j + 1) :
    QULi.WinBoxAt (F3g Crec P q) γ e
      (QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB L e j (k + 1))
      (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB L e j (k + 1))
      (LR.fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω 0 ((F3g Crec P q).plus L) H
        (k + 1))
      (LR.fRun ((F3g Crec P q).Pr γ (QPLR.wL e ω)) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) (maskL e r)
        (QPLR.wL e ω) 0 ((F3g Crec P q).plus L) (decH r.1) (k + 1)) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hA := QUGSep.admG_wit hW
  have hd := QUGSep.cells_disjoint_adm hA (k + 1)
  have hd' := QULh.cells_loc hW (t := k + 1) (by omega)
  have hk1 := k_fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω 0 ((F3g Crec P q).plus L)
    H (k + 1)
  refine winBoxAt_of (R := (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty H (k + 1)).toReg)
    (R' := (fRegFrom (FPar.ofReg (F3g Crec P q).par).a CC.empty (decH r.1) (k + 1)).toReg)
    hd hd' (pcoh_fRun _ _ _ _ _ _ _ _ _ k hd) (pcoh_fRun _ _ _ _ _ _ _ _ _ k hd')
    (QULi.cellsN (QULi.hist_wit hW) _ CC.empty (by omega)) (formalU_cells hA (k + 1))
    (D := QULk.dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB (k + 1)) (fun _ hx => hx) ?_
    (book_ne_wit hL hW (k + 1))
  rw [hk1]
  exact (depthKg_F3Bg (Crec := Crec)) P q γ hcp' hr0 k

theorem rqT1s_Kg_F3Bg (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ L e r ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1, 1 ≤ k →
      QULi.RqAt ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).Pr γ (QPLR.wL e ω))
        (QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB L e j k)
        (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB L e j k)
        (QULi.fW (F3g Crec P q) γ L ω μ H k) (QULi.fL (F3g Crec P q) γ L e r ω k) := by
  intro L e r ω H μ j hW _ k hk hk1
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact QULi.rqAt_of_winBox ω (winBoxAt_Kg_F3Bg P q hγ hcp' hr0 hW k' hk)

set_option linter.unusedSectionVars false in
theorem deep0_F3Bg (P : DisorderLaw) (q : Par) (γ : ℝ) (r0 cp : ℕ) :
    QULi.Deep0 (F3g Crec P q) γ (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB) := by
  intro L e j x hx y h1 h2
  have hd : 12 * ((F3g Crec P q).P γ).a 1 + (reach (F3g Crec P q).bp ((F3g Crec P q).P γ) 1 + 1) ≤
      QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB 0 := by
    have e : reach (bpT P.densityBound) (PT (epsOf γ)) 1 = 0 := by
      have := QULd.reach_bpT P.densityBound (epsOf γ) 0
      simpa using this
    have h25 : gdB 0 ≤ QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB 0 :=
      (QULk.gd_le_dKg r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB 0).trans
        (QULk.dKg_le_dKm r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB 0)
    have h0 : gdB 0 = 25161 := rfl
    show 12 * (PT (epsOf γ)).a 1 + (reach (bpT P.densityBound) (PT (epsOf γ)) 1 + 1) ≤ _
    rw [e]
    show 12 * 40 + (0 + 1) ≤ _
    omega
  have hx' : x ∈ QULd.inner L (resBox e)
      (12 * ((F3g Crec P q).P γ).a 1 + (reach (F3g Crec P q).bp ((F3g Crec P q).P γ) 1 + 1)) := QULd.inner_anti hd hx
  exact QULd.mem_inner.1 hx' y h1 h2

theorem winBoxT1_F3Bg (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    QULi.WinBoxT1 (F3g Crec P q) par' γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB) := by
  intro L e r ω H μ j hW _ k hk
  rcases k with _ | k'
  · exact QULi.winBoxAt_zero (QULi.book_wit (QXFinal.legal_X P.densityBound hγ) hW)
      (deep0_F3Bg (Crec := Crec) P q γ r0 cp L e j)
  · exact winBoxAt_mono (winBoxAt_Kg_F3Bg P q hγ hcp' hr0 hW k' hk)
      (QULk.KmT_sub_KgT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB L e j (k' + 1))

theorem rqT1_F3Bg (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    QULi.RqT1 (F3g Crec P q) par' γ (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB)
      (QULk.KmT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB) :=
  QULi.rqT1_of_winBox (winBoxT1_F3Bg P q hγ hcp' hr0)

theorem nW_wit_Bg (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} {cp : ℕ} (hcp' : cp ≤ 4000)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {r0 : ℕ} (hr0 : r0 ≤ 481) (k : ℕ) :
    I1RPPass.NearOK ((F3g Crec P q).Pr γ ω) (QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB L e j k)
      (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB L e j k)
      (PX.LR.fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω 0 ((F3g Crec P q).plus L)
        H k) := by
  have hA : PX.FH.Adm (PX.FH.FPar.ofReg (F3g Crec P q).par) _ _ PX.FH.CC.empty H := hW.2.1
  have hM := (PX.LR.minv_run_core (QULk.lrParHyp_F3g P q γ hL ω) ((F3g Crec P q).D L) μ ω 0 ((F3g Crec P q).plus L)
    hA k).1
  exact I1RPRun.NearOK.of hM.nearInv
    (QULk.widePos r0 _ _ gdB L e j (wide_F3B hcp' hr0 k) (QULk.allDiam_witg P q hL hW k).1)

theorem closW_wit_Bg (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} {cp : ℕ} (hcp' : cp ≤ 4000)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) {r0 : ℕ} (hr0 : r0 ≤ 481) (k : ℕ) :
    QLShell.AllClos (QULk.KgT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB L e j k)
      (QULk.KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gdB L e j k)
      (PX.LR.fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω 0 ((F3g Crec P q).plus L)
        H k) :=
  QULk.wideClos r0 _ _ gdB L e j (wide_F3B hcp' hr0 k) (QULk.allDiam_witg P q hL hW k).1

end QULq
