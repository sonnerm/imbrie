import imbrie.QPRLVGate
import imbrie.QXFinal
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2

/-! # QPRLVFX · package RL2 at CONST's family `QXFinal.FX`

The only parameter conditions RL2's reductions take are `FC.LegalRunHyp` and `0 < τ_0` (plus the
event's own `ϑ = 1` on `(−∞, 1/4]`, a choice of `T`). Both hold at `QXFinal.FX` on its range
(`QXFinal.legal_X`, `QPConstEx.τT_pos`). Here: `tests_loc_FX`. Unused `rlT2Hyp_FX` was archived
to `imbrie_attic/_removed_decls/QPRLVFX.lean`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open ImbrieModel PX

namespace QPRLVFX
open QPT2Cat QPT2Cover QPRLT2

/-- **`RLT2Hyp.tests_loc` at `FX`** from the spectra field `GateLocT2`. -/
theorem tests_loc_FX {ρ0 : ℝ≥0} {εx γ : ℝ} (hγ : (QXFinal.FX ρ0 εx).InRange γ) {T : T2Par}
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (G : QPRLVGate.GateLocT2 T (QXFinal.FX ρ0 εx) γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal.FX ρ0 εx) γ ω L j).ord.idx)
      (t : ShellIx (St (QXFinal.FX ρ0 εx) γ ω L j).aIdx), CapFail (QXFinal.FX ρ0 εx) γ L ω j i t →
      ∀ c : T2Class, LocData (QXFinal.FX ρ0 εx) γ L ω j (key (QXFinal.FX ρ0 εx) γ ω L j i) c →
        ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
          locBox T (QXFinal.FX ρ0 εx) γ L (QuC (key (QXFinal.FX ρ0 εx) γ ω L j i))
              (Qu (key (QXFinal.FX ρ0 εx) γ ω L j i)) c ω k q ⊆
              Qu (key (QXFinal.FX ρ0 εx) γ ω L j i) →
            I1WAgree.GapOK (wpar T (QXFinal.FX ρ0 εx) γ (ext (QuC (key (QXFinal.FX ρ0 εx) γ ω L j i)) ω))
              (ext (QuC (key (QXFinal.FX ρ0 εx) γ ω L j i)) ω) 0
              (FC.wPassC T.fp
                (wpar T (QXFinal.FX ρ0 εx) γ (ext (QuC (key (QXFinal.FX ρ0 εx) γ ω L j i)) ω))
                (frun T (QXFinal.FX ρ0 εx) γ L (Qu (key (QXFinal.FX ρ0 εx) γ ω L j i)) c
                  (ext (QuC (key (QXFinal.FX ρ0 εx) γ ω L j i)) ω) k)) q :=
  QPRLVGate.tests_loc_of (QXFinal.legal_X ρ0 hγ) hϑ (QPConstEx.τT_pos ρ0) G

end QPRLVFX
