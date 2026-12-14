import imbrie.RPDefs

/-! # QRYSh · the Y-shadow question: why ring births sit outside the root's context (arithmetic layer)

Round of 2026-12-09 (Y-shadow). Log: `QR_YS_log.md`. New file; no existing file edited.

The paper argument (log §1): a birth `b` of the local history of the root key with `b.k + 2 ≤ j + 1` whose
guard `S` lies in the root's context `I_g` (a union of register cells: `PP.preimage`) has its birth box inside
`Q_g = I_g` padded by the reach `h_{j}` (`RP.boxG`), i.e. is `BoxOK`. The guard lies in one register cell
((G1), `I1Geom.guard_in_cell`), so a ring (non-`BoxOK`) birth has its guard DISJOINT from `I_g`, hence at
least `12 a_{j+1}` register cells away from the root's booking hull.

**Proved here** (the radius comparison): `birthPad_le_reach`: the pad of a birth box at PX clock `k`,
`K_cmp a_k + (h_{k−1} + C_inv a_k + 3)` (`I1WRun.boxS`), is at most the reach `h_{m−1}` (`RP.reach`) of
any later clock `m ≥ k + 1`, provided `k₀ ≤ k` and `a_k ≥ 1`. -/

set_option autoImplicit false

noncomputable section
open PX PX.RP

namespace QRYSh

/-- The reach is monotone in the clock. -/
theorem reach_mono (bp : BoxPar) (P : PX.Params) {k m : ℕ} (h : k ≤ m) :
    reach bp P k ≤ reach bp P m := by
  unfold reach
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)

/-- One step of the reach: `h_k = h_{k−1} + (C_inv + K_cmp + 3) a_k` above `k₀`. -/
theorem reach_succ (bp : BoxPar) (P : PX.Params) {k : ℕ} (hk : bp.k0 ≤ k) :
    reach bp P (k + 1) = reach bp P k + (bp.Cinv + bp.Kcmp + 3) * P.a k := by
  unfold reach
  rw [Finset.sum_Ico_succ_top hk]

/-- **The pad of a birth box is at most the reach of every later clock** (the `BoxOK` half of the
ring-birth argument, log §1). -/
theorem birthPad_le_reach (bp : BoxPar) (P : PX.Params) {k m : ℕ} (hk : bp.k0 ≤ k) (ha : 1 ≤ P.a k)
    (hm : k + 1 ≤ m) :
    bp.Kcmp * P.a k + (reach bp P k + bp.Cinv * P.a k + 3) ≤ reach bp P m := by
  have h1 := reach_succ bp P hk
  have h2 := reach_mono bp P hm
  have h3 : 3 ≤ 3 * P.a k := by omega
  nlinarith

end QRYSh
