import imbrie.QULdT2
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QULdF3 · the box families at `F3`: the numeric conditions, and the assembly (worker QULd)

Round of 2026-12-07 19:00, Item 3, row `QULd`. Log: `QU_LD_log.md`.

At `F3` the schedule is `aT` (`22, 40, 72, 129, 232, …`, `10 a_{k+1} ≤ 19 a_k`), `G = 216`
(`QUGSep.gk parT k = 216 a_{k+1}`), `K_cmp = 12145`, `C_inv = 210`, `k_0 = 1`
(`reach_{k+1} = 12358 Σ_{i<k} a_{i+1}`). The families of `QULdT1`/`QULdT2` with the pass increment
`p k = c_p a_{k+1}` (`pF c_p`; RLV's `hbox` with a script of `s.c = c_p`) have the depths
`dK k = r0 + (c_p + 432) Σ_{i<k} a_{i+1}` (`dK_F3`).

* `hP_F3`, `hN_F3`, `hB_F3`, `hW_F3`, `hD0_F3`: every numeric condition of `QULdT1`/`QULdT2` holds for
  `c_p ≤ 4000` and `r0 + D0 ≤ 481` (`481 = reach_1 + 1 + 12 a_1`).
* `t1LocW_F3`, `t2LocG_F3`: `QUGSep.T1LocW`, `QUGSep.T2LocG` at `F3` from the non-box residuals.
* `Remaining3LD`, `qaStatement_of_remaining3LD`: `QUGSep.Remaining3LS` with `t1locW`, `t2locG` replaced
  by the residuals at the explicit families.
* `no_fit_12358`: with RLV's script at the box constants (`s.c = C_inv + K_cmp + 3 = 12358`, the script
  of `QPConstChk.hb_eq_reach`), ANY families with the pass margin, the guard margin and `Km 0 ⊆ Q`
  have `K 6` at depth `> reach_7 + 1 + 12 a_7`, the only depth guaranteed for the booking of a
  principal of step `6`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QULd

open ImbrieModel PX.RP QPConstEx QXFinal3

/-! ## 1. The schedule at `F3` -/

/-- **The pass increment** of a script with `s.c = cp` at the schedule of `F3` (`s.a k = a_{k+1}`). -/
def pF (cp : ℕ) (k : ℕ) : ℕ := cp * aT (k + 1)

/-- `⌊G a_{k+1}⌋ = 216 a_{k+1}` at `parT`. -/
theorem gk_parT (k : ℕ) : QUGSep.gk parT k = 216 * aT (k + 1) := by
  show ⌊(216 : ℝ) * ((aT (k + 1) : ℕ) : ℝ)⌋₊ = 216 * aT (k + 1)
  rw [show (216 : ℝ) * ((aT (k + 1) : ℕ) : ℝ) = ((216 * aT (k + 1) : ℕ) : ℝ) by push_cast; ring]
  exact Nat.floor_natCast _

/-- `reach_{k+1} = 12358 Σ_{i<k} a_{i+1}` at `bpT`. -/
theorem reach_bpT (ρ0 : ℝ≥0) (ε : ℝ) (k : ℕ) :
    reach (bpT ρ0) (PT ε) (k + 1) = 12358 * ∑ i ∈ Finset.range k, aT (i + 1) := by
  show ∑ i ∈ Finset.Ico 1 (k + 1), (210 + 12145 + 3) * aT i =
    12358 * ∑ i ∈ Finset.range k, aT (i + 1)
  rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [show (210 + 12145 + 3 : ℕ) = 12358 from rfl, Nat.add_comm 1 i]

/-- **The depths at `F3`**: `dK k = r0 + (c_p + 432) Σ_{i<k} a_{i+1}`. -/
theorem dK_F3 (cp r0 k : ℕ) :
    dK r0 (pF cp) (QUGSep.gk parT) k = r0 + (cp + 432) * ∑ i ∈ Finset.range k, aT (i + 1) := by
  rw [dK_eq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gk_parT]
  unfold pF
  ring

theorem dKm_F3 (cp r0 k : ℕ) :
    dKm r0 (pF cp) (QUGSep.gk parT) k =
      r0 + (cp + 432) * ∑ i ∈ Finset.range k, aT (i + 1) + cp * aT (k + 1) := by
  simp only [dKm, dK_F3, pF]

theorem aT_le_sum {j : ℕ} (hj : 1 ≤ j) : aT j ≤ ∑ i ∈ Finset.range j, aT (i + 1) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Finset.sum_range_succ]
  exact Nat.le_add_left _ _

theorem dKm_mono {cp r0 t j : ℕ} (h : t ≤ j) :
    dKm r0 (pF cp) (QUGSep.gk parT) t ≤ dKm r0 (pF cp) (QUGSep.gk parT) j := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact (dKm_le_dK_succ r0 _ _ t).trans ((dK_mono r0 _ _ h).trans (dK_le_dKm r0 _ _ j))
  · exact le_rfl

/-! ## 2. The numeric conditions -/

section Num
variable {cp r0 : ℕ} (ρ0 : ℝ≥0) (ε : ℝ)

/-- **`hP`**: the booking of the principal lies in `K j`. -/
theorem hP_F3 (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (j : ℕ) :
    dK r0 (pF cp) (QUGSep.gk parT) j ≤ reach (bpT ρ0) (PT ε) (j + 1) + 1 + 12 * (PT ε).a (j + 1) := by
  rw [dK_F3, reach_bpT]
  have h40 := aT_ge j
  have hm : (cp + 432) * ∑ i ∈ Finset.range j, aT (i + 1) ≤
      12358 * ∑ i ∈ Finset.range j, aT (i + 1) := Nat.mul_le_mul_right _ (by omega)
  show _ ≤ _ + 1 + 12 * aT (j + 1)
  generalize (cp + 432) * ∑ i ∈ Finset.range j, aT (i + 1) = X at hm ⊢
  omega

/-- **`hN`**: for `j ≥ 1` the booking of the principal lies in `Km j`. -/
theorem hN_F3 (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (j : ℕ) (hj : 1 ≤ j) :
    dKm r0 (pF cp) (QUGSep.gk parT) j ≤ reach (bpT ρ0) (PT ε) (j + 1) + 1 + 12 * (PT ε).a (j + 1) := by
  rw [dKm_F3, reach_bpT]
  have h40 := aT_ge j
  have hS := aT_le_sum hj
  have hr := (aT_ratio_nat j).2
  have hm1 : (cp + 432) * ∑ i ∈ Finset.range j, aT (i + 1) ≤
      4432 * ∑ i ∈ Finset.range j, aT (i + 1) := Nat.mul_le_mul_right _ (by omega)
  have hm2 : cp * aT (j + 1) ≤ 4000 * aT (j + 1) := Nat.mul_le_mul_right _ hcp
  show _ ≤ _ + 1 + 12 * aT (j + 1)
  generalize (cp + 432) * ∑ i ∈ Finset.range j, aT (i + 1) = X at hm1 ⊢
  generalize cp * aT (j + 1) = Y at hm2 ⊢
  generalize ∑ i ∈ Finset.range j, aT (i + 1) = S at hm1 hS ⊢
  omega

/-- **`hB`**: the guard of a birth of clock `k` whose box lies in `Q` lies in `Km k`. -/
theorem hB_F3 (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (k : ℕ) :
    dKm r0 (pF cp) (QUGSep.gk parT) k ≤ (bpT ρ0).Kcmp * (PT ε).a (k + 1) +
      (reach (bpT ρ0) (PT ε) (k + 1) + (bpT ρ0).Cinv * (PT ε).a (k + 1) + 3) := by
  rw [dKm_F3, reach_bpT]
  have h40 := aT_ge k
  have hm1 : (cp + 432) * ∑ i ∈ Finset.range k, aT (i + 1) ≤
      12358 * ∑ i ∈ Finset.range k, aT (i + 1) := Nat.mul_le_mul_right _ (by omega)
  have hm2 : cp * aT (k + 1) ≤ 4000 * aT (k + 1) := Nat.mul_le_mul_right _ hcp
  show _ ≤ 12145 * aT (k + 1) + (_ + 210 * aT (k + 1) + 3)
  generalize (cp + 432) * ∑ i ∈ Finset.range k, aT (i + 1) = X at hm1 ⊢
  generalize cp * aT (k + 1) = Y at hm2 ⊢
  omega

/-- **`hW`** (Type II rows): for `j ≥ 1` and `t ≤ j`, an atom of diameter `c_p a_{t+1}` meeting a window
inside the context of step `j` lies in `K t`. -/
theorem hW_F3 (hcp : cp ≤ 4000) (hr0 : r0 ≤ 481) (j t : ℕ) (hj : 1 ≤ j) (ht : t ≤ j) :
    dK r0 (pF cp) (QUGSep.gk parT) t + pF cp t ≤ reach (bpT ρ0) (PT ε) (j + 1) + 1 := by
  have e : dK r0 (pF cp) (QUGSep.gk parT) t + pF cp t = dKm r0 (pF cp) (QUGSep.gk parT) t := rfl
  rw [e]
  refine (dKm_mono ht).trans ?_
  rw [dKm_F3, reach_bpT]
  have h40 := aT_ge j
  have hS := aT_le_sum hj
  have hr := (aT_ratio_nat j).2
  have hm1 : (cp + 432) * ∑ i ∈ Finset.range j, aT (i + 1) ≤
      4432 * ∑ i ∈ Finset.range j, aT (i + 1) := Nat.mul_le_mul_right _ (by omega)
  have hm2 : cp * aT (j + 1) ≤ 4000 * aT (j + 1) := Nat.mul_le_mul_right _ hcp
  generalize (cp + 432) * ∑ i ∈ Finset.range j, aT (i + 1) = X at hm1 ⊢
  generalize cp * aT (j + 1) = Y at hm2 ⊢
  generalize ∑ i ∈ Finset.range j, aT (i + 1) = S at hm1 hS ⊢
  omega

/-- **`hD0`** (clock `0`): `reach_1 + 1 + 12 a_1 = 481`. -/
theorem hD0_F3 {D0 : ℕ} (h : r0 + D0 ≤ 481) :
    r0 + D0 ≤ reach (bpT ρ0) (PT ε) 1 + 1 + 12 * (PT ε).a 1 := by
  have e : reach (bpT ρ0) (PT ε) 1 = 0 := by
    have := reach_bpT ρ0 ε 0
    simpa using this
  rw [e]
  show r0 + D0 ≤ 0 + 1 + 12 * 40
  omega

end Num

/-! ## 3. The assembly at `F3` -/

/-- **`QUGSep.T1LocW` at `F3`** from the non-box residuals at the explicit families (`c_p ≤ 4000`,
`r0 + D0 ≤ 481`). -/
theorem t1LocW_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 D0 : ℕ} (hcp : cp ≤ 4000)
    (hr0 : r0 + D0 ≤ 481) (hT : T1RunsD (F3 P q) q.par1 γ r0 (pF cp))
    (R : PrinRestD (F3 P q) q.par1 γ D0) (G : GateRestD (F3 P q) q.par1 γ) :
    QUGSep.T1LocW (F3 P q) q.par1 γ :=
  t1LocW_of (fun _ => rfl) (hP_F3 P.densityBound (epsOf γ) hcp (by omega))
    (hN_F3 P.densityBound (epsOf γ) hcp (by omega)) (hD0_F3 P.densityBound (epsOf γ) hr0)
    (hB_F3 P.densityBound (epsOf γ) hcp (by omega)) hT R G

/-- **`QUGSep.T2LocG` at `F3`** from the non-box residuals at the explicit families (`c_p ≤ 4000`,
`r0 ≤ 481`; the diameter of the atoms at clock `t` is `c_p a_{t+1}`, the pass increment). -/
theorem t2LocG_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hT : T2RunsD (T3 P q) (F3 P q) γ r0 (pF cp))
    (R : RowRestD (T3 P q) (F3 P q) γ (pF cp) (KT2 r0 (pF cp) (QUGSep.gk (F3 P q).par)))
    (G : TestRestD (T3 P q) (F3 P q) γ) : QUGSep.T2LocG (T3 P q) (F3 P q) γ :=
  t2LocG_of (hW_F3 P.densityBound (epsOf γ) hcp hr0) (hB_F3 P.densityBound (epsOf γ) hcp hr0) hT R G

/-- **`QUGSep.Remaining3LS` with `t1locW`, `t2locG` replaced by the residuals at the explicit families**
(start depth `r0`, pass constant `cp`, start-atom diameter `D0`). -/
structure Remaining3LD (P : DisorderLaw) (q : Par) (cp r0 D0 : ℕ) : Prop where
  hcp : cp ≤ 4000
  hr0 : r0 + D0 ≤ 481
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  t1runs : ∀ γ, (F3 P q).InRange γ → T1RunsD (F3 P q) q.par1 γ r0 (pF cp)
  prin : ∀ γ, (F3 P q).InRange γ → PrinRestD (F3 P q) q.par1 γ D0
  gate : ∀ γ, (F3 P q).InRange γ → GateRestD (F3 P q) q.par1 γ
  t2runs : ∀ γ, (F3 P q).InRange γ → T2RunsD (T3 P q) (F3 P q) γ r0 (pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    RowRestD (T3 P q) (F3 P q) γ (pF cp) (KT2 r0 (pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LD.toRemaining3LS {P : DisorderLaw} {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LD P q cp r0 D0) : QUGSep.Remaining3LS P q :=
  ⟨h.S_pos, h.bx,
    fun γ hγ => t2LocG_F3 P q γ h.hcp (by have := h.hr0; omega) (h.t2runs γ hγ) (h.row γ hγ) (h.test γ hγ),
    h.iso,
    fun γ hγ => t1LocW_F3 P q γ h.hcp h.hr0 (h.t1runs γ hγ) (h.prin γ hγ) (h.gate γ hγ),
    h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LD`.** -/
theorem qaStatement_of_remaining3LD (P : DisorderLaw) {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LD P q cp r0 D0) : ImbrieModel.QAStatement P :=
  QUGSep.qaStatement_of_remaining3LS P h.toRemaining3LS

/-! ## 4. No family with the script at the box constants -/

/-- `Σ_{i<6} a_{i+1} = 40 + 72 + 129 + 232 + 417 + 750 = 1640`, `a_7 = 1350`. -/
theorem sum6 : ∑ i ∈ Finset.range 6, aT (i + 1) = 1640 := by decide

theorem sum6' : ∑ i ∈ Finset.range (5 + 1), aT (i + 1) = 1640 := by decide

theorem aT7 : aT 7 = 1350 := by decide

/-- **With the pass margin `12358 a_{k+1}` (RLV's script at the box constants) no family fits at
step `6`**: any families with that pass margin, the guard margin `2⌊G a_{k+1}⌋` and `Km 0` inside `Q`
have `K 6` inside the inner box of depth `reach_7 + 1 + 12 a_7 + 1`, i.e. strictly deeper than the
depth `reach_7 + 1 + 12 a_7` at which the booking of a principal of step `6` is guaranteed to lie
(`book_inner` is sharp when the snap and the `12 a` collar steps are single sites). -/
theorem no_fit_12358 {L : ℕ} {Q : Finset ℤ} {K Km : ℕ → Finset (Fin L)}
    (h0 : ∀ x ∈ Km 0, (x.val : ℤ) ∈ Q)
    (hpass : ∀ k, ∀ x ∈ Km k, ∀ y : Fin L, y.val ≤ x.val + pF 12358 k →
      x.val ≤ y.val + pF 12358 k → y ∈ K k)
    (hmarg : ∀ k, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk parT k)) (ρ0 : ℝ≥0) (ε : ℝ) :
    K 6 ⊆ inner L Q (reach (bpT ρ0) (PT ε) 7 + 1 + 12 * aT 7 + 1) := by
  refine (shrink h0 hpass hmarg 5).2.trans (inner_anti ?_)
  have hr7 : reach (bpT ρ0) (PT ε) 7 = 12358 * 1640 := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, reach_bpT, sum6]
  have hd6 : dK 0 (pF 12358) (QUGSep.gk parT) (5 + 1) = 0 + (12358 + 432) * 1640 := by
    rw [dK_F3, sum6']
  have hp0 : pF 12358 0 = 12358 * 40 := by decide
  rw [hr7, hd6, hp0, aT7]
  omega

end QULd
