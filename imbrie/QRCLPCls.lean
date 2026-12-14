import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QRCL
import imbrie.QRD3R

/-! # QRCLPCls · class EdgeReads inside D3's class clock induction (item 12 restated)

Round of 2026-12-09, item `QRCLP`. Log: `QR_CL_log.md`, section "PassDiag restructuring".

`QRCL.ClsEdgeReads` has the same defect as the local `PassDiag`: the non-table atoms of the class states `ZC k`
(completed filtered pass) and `ZF k` (formal pass) are diagonal only through the class run's `SInv`, i.e.
through `QPS6eLgR.ClockLocNDS` of the class run at the clocks `< k`, whose `opIn` clause is the class collar
(`QPD3.OpInS`, `OpInZ`), itself fed by `ClsFarPos` = `ClsEdgeReads` ∩ `ClsStrip`. D3's own class induction
(`QRD3R.opIn_loc`) already runs clock by clock; its collar input `QRD3R.CollarIn` at clock `k` receives only
the zone at `k`. Here the input is widened to receive `opIn` at the clocks `< k` as well (`CollarInL`), which
the induction has (it is its own hypothesis), and the class EdgeReads leaf is restated with that hypothesis:

* `ClsEdgeReadsLow` (the restated item 12: `ClsEdgeReads`' body at `k`, given `OpInAt` below `k`; weaker than
  `ClsEdgeReads`);
* `CollarInL`, `collarInL_of_far` (clock `0` from `QRCC0.clsCollar0_F3`).

The F3 induction built on them (`opIn_locL`, `clsStepF_RL`, `clsFarPos_of'`, `clsStepF_far'`, `clsRest_far'`) was
removed as unused (restructure 2026-12-12; the `F3g` versions are in `QRCLPClsG`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCLP

open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPRLT2
open QRCov (ZC ZF)
open QRD3R (OpInAt ZoneAt AtCls)

/-! ## 1. The restated class leaf -/

/-- **(Item 12') Class EdgeReads at clock `k`, given the class `opIn` (completed filtered and formal) at the
clocks below `k`.** Same body as `QRCL.ClsEdgeReads`. Paper: the diagonality of the atoms of `ZC k` / `ZF k`
is the class run's `SInv` at `k`, which reads `ClockLocNDS` of the class run at the clocks `< k`
(`QPD3.clockLocNDS_R2F`: from `OpInS` alone) and DT2 at `k` (no clause of clock `k`); flip invariance is
`QRCLEdge`'s run invariant through `flC` and `gpassF`. -/
def ClsEdgeReadsLow (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) →
      (∀ a : (ZC T F γ L ω j i c k).st.aIdx, ¬ ((ZC T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn (QRCov.freeDec (ZC T F γ L ω j i c k) (key F γ ω L j i))ᶜ
          ((ZC T F γ L ω j i c k).st.atom a).op) ∧
      (∀ a : (ZF T F γ L ω j i c k).st.aIdx, ¬ ((ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn (QRCov.freeDec (ZF T F γ L ω j i c k) (key F γ ω L j i))ᶜ
          ((ZF T F γ L ω j i c k).st.atom a).op)

/-! ## 2. D3's class induction with the widened collar input -/

/-- **The collar input at clock `k`, given the zone at `k` AND `opIn` at the clocks below `k`.** Weaker than
`QRD3R.CollarIn`. -/
def CollarInL (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  AtCls F γ fun L ω j i c k =>
    (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k → OpInAt T F γ L ω j i c k

/-- `CollarInL` from the clock-0 clause and, at clocks `≥ 1`, the restated class EdgeReads and the class
strip (local zone, as `QRD3R.collarIn_of_far`). -/
theorem collarInL_of_far {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} (h0 : QRColP.ClsCollar0 T F γ r0 cp)
    (he : ClsEdgeReadsLow T F γ) (hs : QRCL.ClsStrip T F γ r0 cp) : CollarInL T F γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hlow hz
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact ⟨QRD3.opInS_of_zone_collar hz.1.1 hz.1.2 (h0 L ω j i t hj hf c hc).1,
      QRD3.opInZ_of_zone_collar hz.2.1 hz.2.2 (h0 L ω j i t hj hf c hc).2⟩
  · obtain ⟨e1, e2⟩ := he L ω j i t hj hf c hc k hk hk1 hlow
    obtain ⟨s1, s2⟩ := hs L ω j i t hj hf c hc k hk hk1
    refine ⟨QRD3.opInS_of_zone_collar hz.1.1 hz.1.2 fun τ hτ a ha hnt => ?_,
      QRD3.opInZ_of_zone_collar hz.2.1 hz.2.2 fun τ hτ a ha hnt => ?_⟩
    · have f1 := QRCov.supp_of_compl ((e1 a hnt).mono Finset.subset_union_right) (s1 τ hτ a ha hnt)
      exact QRCov.supp_of_compl (QUZi.opIn_zone_out hz.1.1 hz.1.2 τ a ha) f1
    · have f2 := QRCov.supp_of_compl ((e2 a hnt).mono Finset.subset_union_right) (s2 τ hτ a ha hnt)
      exact QRCov.supp_of_compl (QUZi.opIn_zone_out hz.2.1 hz.2.2 τ a ha) f2

end QRCLP
