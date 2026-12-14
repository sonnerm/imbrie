import imbrie.QUGCeSpan
import imbrie.QUGCeZone
import imbrie.QPRun
import imbrie.QPT1Price

/-! # QUGCeLeak · the zone with an overhang allowance (QUGCd's F3)

Round of 2026-12-07 20:00, row `QUGCe`. Log: `imbrie/QU_GCE_log.md` §1 (F5).

`QU_GCD_log.md` F3: at later clocks a ring birth may be assigned a local item booked across the collar, whose
operator acts beyond the ring guard by up to one width of a positive atom. In the induction this is the
clause `GuardSepR.out` (assigned items inside `clip S ∪ (Km j)ᶜ`) of `QUGCeZone.ClockA.gs`, `gs'`: an
overhang is harmless iff it stays outside the value box. Here the zone radius grows at clock `j` by
`3 a_{j+1} + ov j` (`ov j` = the overhang allowance of the births of clock `j`) instead of `3 a_{j+1}`:

* `rhoO`, `KzO` (zone boxes with allowance), `rhoO_succ`;
* `CountOv` (`3 Σ_{1≤k≤K} a_k + Σ_{j<jOf} ov j ≤ 12 a_K`);
* **`countOv_F3`**: at `F3` every allowance of total `≤ 4 a_K` fits (`7 · 3 Σ ≤ 51 a_K`,
  `QUGCbBudget.chain_le_aT`; QUGCd's single overhang `3 a_K` is inside it, an overhang of `3 a_{j+2}` at
  EVERY clock is not).

Removed as unused (now in the attic): `posClos_anti`, `allClos_anti`, `ZoneInO`, `ringClockHyp_zoneO`,
`ringInertStmt_zoneO`, `ringInertStmt_F3_ov`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open ImbrieModel

namespace QUGCeLeak

open QUGCeZone
open QPRun QPT1Price

variable {L : ℕ}

section Zone
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)

/-- **The zone radius with an overhang allowance**: `3 a_{k}` per pass of PX clock `k ≤ j`, plus `ov i`
for the births of the history clocks `i < j`. -/
def rhoO (ov : ℕ → ℕ) (x : coords e → ℝ) (j : ℕ) : ℕ :=
  3 * ∑ k ∈ Finset.Ico 1 (j + 1), aR F γ e x k + ∑ i ∈ Finset.range j, ov i

theorem rhoO_succ (ov : ℕ → ℕ) (x : coords e → ℝ) (j : ℕ) :
    rhoO F γ e ov x (j + 1) = rhoO F γ e ov x j + 3 * aR F γ e x (j + 1) + ov j := by
  unfold rhoO
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1), Finset.sum_range_succ]
  ring

/-- The comparison boxes with an overhang allowance. -/
def KzO (ov : ℕ → ℕ) (r : RowKey) (x : coords e → ℝ) (j : ℕ) : Finset (Fin L) :=
  boxZ (partF F par' γ L e r x) (ringCells F par' γ L e r x) (rhoO F γ e ov x j)

end Zone

/-- **The count with the allowance**: `3 Σ_{1 ≤ k ≤ K} a_k + Σ_{j < jOf} ov j ≤ 12 a_K`, `K = jOf + 1`. -/
def CountOv (F : RuleFam) (γ : ℝ) (e : CD.Key) (x : coords e → ℝ) (ov : ℕ → ℕ) : Prop :=
  3 * ∑ k ∈ Finset.Ico 1 (jOf F.par e + 2), aR F γ e x k + ∑ i ∈ Finset.range (jOf F.par e), ov i ≤
    12 * aR F γ e x (jOf F.par e + 1)

/-- **The count at `F3` with an allowance of total at most `4 a_K`** (`7 · 3 Σ_{1≤k≤K} a_k ≤ 51 a_K`,
`QUGCbBudget.chain_le_aT`; `51 + 28 ≤ 84`). -/
theorem countOv_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) (e : CD.Key) (x : coords e → ℝ)
    (ov : ℕ → ℕ) (hov : ∑ i ∈ Finset.range (jOf (QXFinal3.F3 P q).par e), ov i ≤
      4 * QPConstEx.aT (jOf (QXFinal3.F3 P q).par e + 1)) :
    CountOv (QXFinal3.F3 P q) γ e x ov := by
  have h : 7 * (3 * ∑ k ∈ Finset.Ico 1 (jOf (QXFinal3.F3 P q).par e + 2), QPConstEx.aT k) ≤
      51 * QPConstEx.aT (jOf (QXFinal3.F3 P q).par e + 1) :=
    QUGCbBudget.chain_le_aT 1 (jOf (QXFinal3.F3 P q).par e + 1)
  unfold CountOv aR
  show 3 * ∑ k ∈ Finset.Ico 1 (jOf (QXFinal3.F3 P q).par e + 2), QPConstEx.aT k +
      ∑ i ∈ Finset.range (jOf (QXFinal3.F3 P q).par e), ov i ≤
    12 * QPConstEx.aT (jOf (QXFinal3.F3 P q).par e + 1)
  omega

end QUGCeLeak
