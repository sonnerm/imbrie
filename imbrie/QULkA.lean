import imbrie.QULkP
import imbrie.QULhAsg
import imbrie.QPT1Def
import imbrie.QPRLT1
import imbrie.QPConstExGeom
import imbrie.QPConstExFam
import imbrie.QPConstExRule
import imbrie.QXFinal3

/-! # QULkA · the fourth margin (QULh's LH1): `Kg` is the agreement box; the final families (worker QULk)

Round of 2026-12-07 20:00; log `QU_LK_log.md` §4. QULh's LH1 (`QU_LH_log.md`): the local step needs an
agreement box `A k` with `A k ⊆ K k`, the WIDE pass data at `(A k, K k)` (`QULh.WidePass`: `NearOK` and
`ValSt` of both formal states, i.e. pre-pass atoms meeting `A k` lie in `K k`), and the reach
`QULh.Reach (Km k) (A k)` of the local formal state after the pass. QULk's families take `A = Kg`:

* the reach `Km → Kg` has margin `dKm − dKg = p k = c_p a_{k+1}` (`reachA`: any post-pass item diameter
  `≤ c_p a_{k+1}`);
* the wide margin `Kg → K` is `dKg k − dK k ≥ 617 a_{k+1}` (any pre-pass atom diameter `≤ 617 a_{k+1}`,
  the bound proved on the witness's formal state, `QULkDiam.allDiam_wit`), at every clock: from clock `1`
  on it comes from the gate depth (`≥ 7926 a_k`); at clock `0` it needs the gate depth `gdA 0 = 25161`
  (`= 481 + 617·40`; no gate below one at clock `0`, so `gd 0` is free).

Final families at `F3` (form (α) of LH1, no structure change): `KT/KgT/KmT r0 (pF c_p) (gk par) gdA`,
`617 ≤ c_p ≤ 4000`, `r0 + D0 ≤ 481`; `gdA (k+1) = gdT (k+1)`. Here: `gateMargin_F3A`, the numbers
(`dK_le_gdA`, `hN_F3A`, `hB_F3A`, **`wide_F3A`**), `wideMargin`, `wideClos`, `widePos`, `reachA`, the
witness's clocks at any gate depth dominating `boxRad + g` (`w_F3g`, `w_F3A`, `wRun_F3A_pos`), and
the positive-volume assembly (`t1LocWRp_F3A`, `Remaining3LKAp`, **`qaStatement_of_remaining3LKAp`**). -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QULk

open ImbrieModel PX PX.PW PX.RP QPT1Def QPRLT1 QPConstEx QXFinal3

/-! ## 1. The gate depth with the clock-`0` slack -/

/-- **The gate depth of the final families**: `25161 = 481 + 617·40` at clock `0`, `gdT` after. -/
def gdA : ℕ → ℕ
  | 0 => 25161
  | k + 1 => gdT (k + 1)

theorem gateMargin_F3A (P : DisorderLaw) (q : Par) (γ : ℝ) (r0 : ℕ) (p g : ℕ → ℕ) (L : ℕ)
    (e : CD.Key) (j : ℕ) : QULfGate.GateMarginF (F3 P q) γ L e (KgT r0 p g gdA L e j) :=
  gateMargin r0 p g gdA L e j fun k => (gdT_eq P q γ k).le

section Num
variable {cp r0 : ℕ}

theorem dK_one_A : dK r0 (QULd.pF cp) (QUGSep.gk parT) gdA 1 = max r0 25161 + cp * 40 + 2 * (216 * 40) := by
  show max r0 25161 + QULd.pF cp 0 + 2 * QUGSep.gk parT 0 = _
  rw [gk_parT']
  simp [QULd.pF, aT]

theorem dK_le_gdA (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ k, dK r0 (QULd.pF cp) (QUGSep.gk parT) gdA (k + 1) ≤ gdA (k + 1)
  | 0 => by
    rw [dK_one_A]
    show max r0 25161 + cp * 40 + 2 * (216 * 40) ≤ 12358 * ST 0 + 12571 * aT 1 + 3
    rw [ST_zero, max_eq_right (by omega : r0 ≤ 25161)]
    simp only [aT]
    omega
  | k + 1 => by
    have ih := dK_le_gdA hcp hr0 k
    have e1 : dK r0 (QULd.pF cp) (QUGSep.gk parT) gdA (k + 2) =
        gdT (k + 1) + cp * aT (k + 2) + 2 * (216 * aT (k + 2)) := by
      show max (dK r0 (QULd.pF cp) (QUGSep.gk parT) gdA (k + 1)) (gdA (k + 1)) + QULd.pF cp (k + 1) +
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

theorem dK_succ_succ_A (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    dK r0 (QULd.pF cp) (QUGSep.gk parT) gdA (k + 2) =
      12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 2) + 432 * aT (k + 2) := by
  show max (dK r0 (QULd.pF cp) (QUGSep.gk parT) gdA (k + 1)) (gdA (k + 1)) + QULd.pF cp (k + 1) +
    2 * QUGSep.gk parT (k + 1) = _
  rw [max_eq_right (dK_le_gdA hcp hr0 k), gk_parT']
  show 12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 1 + 1) + 2 * (216 * aT (k + 1 + 1)) = _
  ring

theorem dKm_succ_A (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    dKm r0 (QULd.pF cp) (QUGSep.gk parT) gdA (k + 1) =
      12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 2) := by
  show max (dK r0 (QULd.pF cp) (QUGSep.gk parT) gdA (k + 1)) (gdA (k + 1)) + QULd.pF cp (k + 1) = _
  rw [max_eq_right (dK_le_gdA hcp hr0 k)]
  rfl

theorem dKg_succ_A (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    dKg r0 (QULd.pF cp) (QUGSep.gk parT) gdA (k + 1) = 12358 * ST k + 12571 * aT (k + 1) + 3 := by
  show max (dK r0 (QULd.pF cp) (QUGSep.gk parT) gdA (k + 1)) (gdA (k + 1)) = _
  rw [max_eq_right (dK_le_gdA hcp hr0 k)]
  rfl

variable (ρ0 : ℝ≥0) (ε : ℝ)

/-- **`hN` at `F3` for the final families.** -/
theorem hN_F3A {D0 : ℕ} (hcp : cp ≤ 4000) (hr0 : r0 + D0 ≤ 481) :
    ∀ j, dK r0 (QULd.pF cp) (QUGSep.gk parT) gdA j + DpT cp D0 j ≤
      reach (bpT ρ0) (PT ε) (j + 1) + 1 + 12 * (PT ε).a (j + 1)
  | 0 => by
    rw [reach_F3]
    show r0 + D0 ≤ 12358 * ST 0 + 1 + 12 * aT 1
    rw [ST_zero]
    simp only [aT]
    omega
  | 1 => by
    rw [dK_one_A, reach_F3, max_eq_right (by omega : r0 ≤ 25161)]
    show 25161 + cp * 40 + 2 * (216 * 40) + cp * aT 2 ≤ 12358 * ST 1 + 1 + 12 * aT 2
    have e2 : aT 2 = 72 := rfl
    have e1 : ST 1 = 40 := rfl
    rw [e2, e1]
    omega
  | k + 2 => by
    rw [dK_succ_succ_A hcp (by omega) k, reach_F3]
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

/-- **`hB` at `F3` for the final families.** -/
theorem hB_F3A (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ k, dKm r0 (QULd.pF cp) (QUGSep.gk parT) gdA k ≤ (bpT ρ0).Kcmp * (PT ε).a (k + 1) +
      (reach (bpT ρ0) (PT ε) (k + 1) + (bpT ρ0).Cinv * (PT ε).a (k + 1) + 3)
  | 0 => by
    rw [reach_F3]
    show max r0 25161 + cp * aT 1 ≤ 12145 * aT 1 + (12358 * ST 0 + 210 * aT 1 + 3)
    rw [ST_zero, max_eq_right (by omega : r0 ≤ 25161)]
    simp only [aT]
    omega
  | k + 1 => by
    rw [dKm_succ_A hcp hr0 k, reach_F3]
    show 12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 2) ≤
      12145 * aT (k + 2) + (12358 * ST (k + 1) + 210 * aT (k + 2) + 3)
    rw [ST_succ]
    have h1 : aT (k + 1) ≤ aT (k + 2) := (aT_lt_succ (k + 1)).le
    have hX : cp * aT (k + 2) ≤ 4000 * aT (k + 2) := Nat.mul_le_mul_right _ hcp
    generalize cp * aT (k + 2) = X at hX ⊢
    omega

/-- **The wide margin** (QULh's LH1, form (α) with `A = Kg`): `dK k + 617 a_{k+1} ≤ dKg k` at every
clock. -/
theorem wide_F3A (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    ∀ k, dK r0 (QULd.pF cp) (QUGSep.gk parT) gdA k + 617 * aT (k + 1) ≤
      dKg r0 (QULd.pF cp) (QUGSep.gk parT) gdA k
  | 0 => by
    show r0 + 617 * aT 1 ≤ max r0 25161
    rw [max_eq_right (by omega : r0 ≤ 25161)]
    simp only [aT]
    omega
  | 1 => by
    rw [dKg_succ_A hcp hr0 0, dK_one_A, max_eq_right (by omega : r0 ≤ 25161)]
    show 25161 + cp * 40 + 2 * (216 * 40) + 617 * aT 2 ≤ 12358 * ST 0 + 12571 * aT 1 + 3
    rw [ST_zero]
    simp only [aT]
    omega
  | k + 2 => by
    rw [dKg_succ_A hcp hr0 (k + 1), dK_succ_succ_A hcp hr0 k]
    show 12358 * ST k + 12571 * aT (k + 1) + 3 + cp * aT (k + 2) + 432 * aT (k + 2) + 617 * aT (k + 3) ≤
      12358 * ST (k + 1) + 12571 * aT (k + 2) + 3
    rw [ST_succ]
    have h1 : aT (k + 1) ≤ aT (k + 2) := (aT_lt_succ (k + 1)).le
    have hr : 10 * aT (k + 3) ≤ 19 * aT (k + 2) := (aT_ratio_nat (k + 2)).2
    have hX : cp * aT (k + 2) ≤ 4000 * aT (k + 2) := Nat.mul_le_mul_right _ hcp
    generalize cp * aT (k + 2) = X at hX ⊢
    omega

end Num

/-! ## 2. The margins as box statements -/

section Box
variable (r0 : ℕ) (p g gd : ℕ → ℕ) (L : ℕ) (e : CD.Key) (j : ℕ)

/-- **The wide margin as a box statement**: every site within `D` of `Kg k` lies in `K k` once
`dK k + D ≤ dKg k`. -/
theorem wideMargin {k D : ℕ} (hD : dK r0 p g gd k + D ≤ dKg r0 p g gd k) :
    ∀ x ∈ KgT r0 p g gd L e j k, ∀ y : Fin L, y.val ≤ x.val + D → x.val ≤ y.val + D →
      y ∈ KT r0 p g gd L e j k := by
  intro x hx y h1 h2
  have hx' : x ∈ QULd.inner L (resBox e) (dK r0 p g gd k + D) := QULd.inner_anti hD hx
  exact QULd.inner_nbhd hx' (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- The closure part of the wide pass (`ValSt.clos`/`clos'` at `(Kg k, K k)`) from an atom diameter. -/
theorem wideClos {k D : ℕ} (hD : dK r0 p g gd k + D ≤ dKg r0 p g gd k) {Z : GState L}
    (hd : QLPass.AllDiam D Z) : QLShell.AllClos (KgT r0 p g gd L e j k) (KT r0 p g gd L e j k) Z :=
  QLPass.allClos_of_diam hd (wideMargin r0 p g gd L e j hD)

/-- The positive-atom part of the wide pass (`NearOK.clos` at `(Kg k, K k)`). -/
theorem widePos {k D : ℕ} (hD : dK r0 p g gd k + D ≤ dKg r0 p g gd k) {Z : GState L}
    (hd : QLPass.AllDiam D Z) : I1RPShell.PosClos (KgT r0 p g gd L e j k) (KT r0 p g gd L e j k) Z :=
  I1RPRun.posClos_of_diam (posDiam_of_allDiam hd) (wideMargin r0 p g gd L e j hD)

/-- **QULh's reach with `A = Kg`** (`QULh.Reach (Km k) (Kg k)`) from a post-pass diameter `≤ p k` of the
atoms and the pending records. -/
theorem reachA (k : ℕ) {Z : GState L}
    (ha : ∀ i, ∀ x ∈ I1RLDefs.aSupp Z i, ∀ y ∈ I1RLDefs.aSupp Z i, y.val ≤ x.val + p k)
    (hp : ∀ q, ∀ x ∈ I1RLDefs.pSupp Z q, ∀ y ∈ I1RLDefs.pSupp Z q, y.val ≤ x.val + p k) :
    QULh.Reach (KmT r0 p g gd L e j k) (KgT r0 p g gd L e j k) Z :=
  QULh.Reach.of_diam (reachMargin r0 p g gd L e j k) ha hp

end Box

/-! ## 3. The witness's clocks at any dominating gate depth -/

section Wit
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {cp : ℕ}

/-- **`w_F3` at any gate depth `gd` with `boxRad k + g_k ≤ gd (k+1)`.** -/
theorem w_F3g (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) (r0 : ℕ) {gd : ℕ → ℕ}
    (hgd : ∀ k, QULfGate.boxRad (F3 P q) γ k + QUGSep.gk (F3 P q).par k ≤ gd (k + 1)) :
    ∀ L e r ω H μ j, RowWit (F3 P q) par' γ L e r ω H μ j → ∀ k < j + 1,
      QULb.CClockFR par' (WT (F3 P q) par' γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j)
        (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j) k := by
  intro L e r ω H μ j hW k hk
  have hc := QULfAsm.cRunCF_wit hL hW
    (KmT_sub_KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j)
    (KgT_sub_KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j)
    (KgT_succ_sub r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j)
    (KT_succ_sub_KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j)
    (gateMargin r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gd L e j hgd) (N := j + 1)
    (fun k _ => witRest P q hcp hL hW r0 (QUGSep.gk (F3 P q).par) gd k)
  exact (QULb.CRunCFR.of hc).clock k hk

/-- **The witness's clocks at the final families** (`gdA`), every `L`. -/
theorem w_F3A (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) (r0 : ℕ) :
    ∀ L e r ω H μ j, RowWit (F3 P q) par' γ L e r ω H μ j → ∀ k < j + 1,
      QULb.CClockFR par' (WT (F3 P q) par' γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdA L e j)
        (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdA L e j) k :=
  w_F3g P q hcp hL r0 fun k => (gdT_eq P q γ k).le

/-- The positive-volume run form (QULm's `T1RunsWRp.w`) at the final families. -/
theorem wRun_F3A_pos (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) (r0 : ℕ) :
    ∀ L e r ω H μ j, RowWit (F3 P q) par' γ L e r ω H μ j → 0 < L →
      QULb.CRunCFR par' (WT (F3 P q) par' γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdA L e j)
        (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdA L e j) (j + 1) :=
  fun L e r ω H μ j hW _ => ⟨KmT_sub_KT r0 _ _ gdA L e j, KT_succ_sub_KmT r0 _ _ gdA L e j,
    w_F3A P q hcp hL r0 L e r ω H μ j hW⟩

end Wit

/-! ## 4. The positive-volume assembly at the final families -/

/-- **`QULm.T1LocWRp` at `F3`** at the final families (`gdA`). -/
theorem t1LocWRp_F3A (P : DisorderLaw) (q : Par) (γ : ℝ) {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    {cp r0 D0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 + D0 ≤ 481)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hT : T1RunsKLp (F3 P q) q.par1 γ (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdA)
      (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdA))
    (R : PrinRestKF3p (F3 P q) q.par1 γ cp D0) (G : QULm.GateRestDp (F3 P q) q.par1 γ) :
    QULm.T1LocWRp (F3 P q) q.par1 γ :=
  ⟨KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdA, KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdA,
    ⟨wRun_F3A_pos P q hcp hL r0,
      fun L e r ω H μ j hW hL0 => ⟨KmT_sub_KT r0 _ _ gdA L e j, KT_succ_sub_KmT r0 _ _ gdA L e j,
        hT.l L e r ω H μ j hW hL0⟩,
      hT.iv, hT.mid, fun L e r ω H μ j _ _ k _ => margin r0 _ _ gdA L e j k⟩,
    prinRestp_ofK hL (fun _ => rfl) (hN_F3A P.densityBound (epsOf γ) hcp' hr0)
      (prinRestKp_F3 P q hcp hL R),
    gateRestp_ofK (hB_F3A P.densityBound (epsOf γ) hcp' (by omega)) G⟩

/-- **The final structure (positive volume, final families)**: Type I left = `T1RunsKLp` (`l`, `iv`,
`mid`; QULh, QULi with `A = Kg`), `PrinRestKF3p` (QULj + the local diameter), `GateRestDp` (QULj); Type II
as `QULdR.Remaining3LDR`. -/
structure Remaining3LKAp (P : DisorderLaw) (q : Par) (cp r0 D0 : ℕ) : Prop where
  hcp : 617 ≤ cp
  hcp' : cp ≤ 4000
  hr0 : r0 + D0 ≤ 481
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  t1runs : ∀ γ, (F3 P q).InRange γ → T1RunsKLp (F3 P q) q.par1 γ
    (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdA) (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdA)
  prin : ∀ γ, (F3 P q).InRange γ → PrinRestKF3p (F3 P q) q.par1 γ cp D0
  gate : ∀ γ, (F3 P q).InRange γ → QULm.GateRestDp (F3 P q) q.par1 γ
  t2runs : ∀ γ, (F3 P q).InRange γ → QULd.T2RunsDR (T3 P q) (F3 P q) γ r0 (QULd.pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    QULd.RowRestD (T3 P q) (F3 P q) γ (QULd.pF cp) (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → QULd.TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LKAp.toRemaining3LSRp {P : DisorderLaw} {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LKAp P q cp r0 D0) : QULm.Remaining3LSRp P q :=
  ⟨h.S_pos, h.bx,
    fun γ hγ => QULd.t2LocGR_F3 P q γ h.hcp' (by have := h.hr0; omega) (h.t2runs γ hγ) (h.row γ hγ)
      (h.test γ hγ),
    h.iso,
    fun γ hγ => t1LocWRp_F3A P q γ h.hcp h.hcp' h.hr0 (QXFinal.legal_X P.densityBound hγ)
      (h.t1runs γ hγ) (h.prin γ hγ) (h.gate γ hγ),
    h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LKAp`** (QULm's positive-volume route, final families). -/
theorem qaStatement_of_remaining3LKAp (P : DisorderLaw) {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LKAp P q cp r0 D0) : ImbrieModel.QAStatement P :=
  QULm.qaStatement_of_remaining3LSRp P h.toRemaining3LSRp

end QULk

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULk
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX QPT1Def QPRLT1 QXFinal3
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {cp : ℕ}

theorem w_F3gg (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc) (r0 : ℕ) {gd : ℕ → ℕ}
    (hgd : ∀ k, QULfGate.boxRad (F3g Crec P q) γ k + QUGSep.gk (F3g Crec P q).par k ≤ gd (k + 1)) :
    ∀ L e r ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → ∀ k < j + 1,
      QULb.CClockFR par' (WT (F3g Crec P q) par' γ ω) ((F3g Crec P q).D L) ω 0
        (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)) H
        (KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j)
        (KmT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j) k := by
  intro L e r ω H μ j hW k hk
  have hc := QULfAsm.cRunCF_wit hL hW
    (KmT_sub_KgT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j)
    (KgT_sub_KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j)
    (KgT_succ_sub r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j)
    (KT_succ_sub_KmT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j)
    (gateMargin r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) gd L e j hgd) (N := j + 1)
    (fun k _ => witRestg P q hcp hL hW r0 (QUGSep.gk (F3g Crec P q).par) gd k)
  exact (QULb.CRunCFR.of hc).clock k hk

end QULk
