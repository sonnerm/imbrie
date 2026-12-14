import imbrie.QUZpSplit

/-! # QUZfExact · the zone-form frame hypotheses at an exact state (non-vacuity; the start)

Round of 2026-12-08 00:25, worker QUZ. Log: `imbrie/QU_Z_log.md` §5.

* **`FrS.of_exact`**: upstream's global (F-a), Hermiticity and `TabLoc` (with the register clauses) give
  the support-level frame clauses `QUZp.FrS` at EVERY zone. In particular at the start of a run (no core:
  the table clauses are void), which is the input `h0f` of `QUZf.zfrs_run`;
* `zeroF_univ_S`, **`FrZ.of_exact`**: at the zone `univ` the frame surrogate has the gates of the state,
  and upstream's global frame invariants (`FrameInv`, (F-a), (F-b), (F-c), `TabLoc`, `GapInv`,
  Hermiticity, the register clauses) give `QUZf.FrZ univ`. So `FrZ` is satisfiable exactly where upstream's
  DT applies, and `QUZf.splitT_localZ` at `Z = univ` is then `QULfSplit.splitT_local`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZf

open MBL PX PX.RS PX.DT QUZp

variable {L : ℕ}

/-- **Exact frame supports give the zone form at every zone.** -/
theorem _root_.QUZp.FrS.of_exact {X : State L} {F : PP.Reg} (hA : I1VFrame.FA X)
    (hH : I1WHerm.HermSt X) (hTL : TabLoc X F)
    (hgc : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ X.part.cell c)
    (hk3 : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard) (Z : Finset (Fin L)) : FrS Z X F :=
  ⟨FAZ.of_FA hA Z, hH, fun Pc hPc _ => hTL Pc hPc,
    fun Pc hPc _ hc => I1FTens.Loc.mono (hTL Pc hPc) (hc.trans subset_union_left), hgc, hk3⟩

/-- At the zone `univ` the frame surrogate has the frame of the state. -/
theorem zeroF_univ_S (X : State L) : ((zeroF Finset.univ X).S : Op L) = (X.S : Op L) := by
  rw [I1VCompose.S_eq_prod (zeroF Finset.univ X), I1VCompose.S_eq_prod X]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [zeroF_gate, ite_eq_left (Finset.subset_univ _)]

/-- **Upstream's global frame invariants give `FrZ` at the zone `univ`** (non-vacuity of the zone-form
frame hypotheses). -/
theorem FrZ.of_exact {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    (hfi : I1H5Frame.FrameInv X F) (hR : I1TCover.RegDisj F) (hO : RegOrd F) (hB : I1VFrame.FBf X F)
    (hC : I1VFrame.FC X) (hH : I1WHerm.HermSt X) (hA : I1VFrame.FA X) (hTL : TabLoc X F)
    (hG : GapInv X F gt)
    (hgc : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ X.part.cell c)
    (hk3 : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard) : FrZ Finset.univ X F gt := by
  refine ⟨FAZ.of_FA hA _, hH, hB, fun j _ _ _ _ => hC j, fun Pc hPc _ => hTL Pc hPc,
    fun Pc hPc _ hc => I1FTens.Loc.mono (hTL Pc hPc) (hc.trans subset_union_left),
    fun Pc hPc _ hχ => hG Pc hPc hχ, ?_, hR, hO, hgc, hk3⟩
  show I1H5Core.FrameInvOp ((zeroF Finset.univ X).S : Op L) F
  rw [zeroF_univ_S]
  exact hfi

end QUZf
