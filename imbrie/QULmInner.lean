import imbrie.QULmGhost
import imbrie.QPRun
import imbrie.QPT1Def

/-! # QULmInner · the guard margin `GateMarginp` for every inner-box family (worker QULm)

Round of 2026-12-07 20:00 (extra worker), item 3. Log: `QU_LM_log.md`.

`gateMargin_inner`: for every family of Λ-relative inner boxes `QULd.inner L (resBox e) (d k)` (QULd's
`KmT`, QULk's `KmT`, …) whose depth at clock `k` is at most the padding of a birth box of clock `k`, the
margin `GateMarginp` holds (no `bvol`; ghost births are handled in the consumer, `gateLocT1_ofM`). This is
the replacement for `GateRestp`/`GateRestDp` (refuted by QULj's ghost birth) at any such family. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QULm

open QPT1Def

/-- **`GateMarginp` at every inner-box family of `resBox e`** whose depth `d k` is at most the padding
`K_cmp a_{k+1} + reach_{k+1} + C_inv a_{k+1} + 3` of a birth box of clock `k`. -/
theorem gateMargin_inner {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} (d : ℕ → ℕ)
    (hB : ∀ k, d k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3)) :
    GateMarginp F par' γ (fun L e _ k => QULd.inner L (resBox e) (d k)) :=
  ⟨fun _ _ _ _ _ _ _ _ _ β _ hbox _ => (QULd.clip_inner_of_boxS hbox).trans (QULd.inner_anti (hB β.k))⟩

end QULm
