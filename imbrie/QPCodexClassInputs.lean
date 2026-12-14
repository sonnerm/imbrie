import imbrie.QPCodexPivBox
import imbrie.QPSpineSel
import imbrie.QXFinal3
import imbrie.QPBXTCCertP
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPClsWinAsm
import imbrie.QPGeoFzNum

/-! # The remaining class assumptions at the frozen spine parameters -/

set_option autoImplicit false
noncomputable section
open MBL ImbrieModel QXFinal3 QPBXTCCertP
  QPBXTCLink QPBXTCCls QPClsWin QPGeoFz QPSpine

namespace QPCodex

/-- On the F3 range the original class package is equivalent to the same
package with window containment and pivot-box admissibility discharged.
The radius, exponent and two classification oracles are shared as before. -/
theorem clsInputsW_iff_remaining {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (G : DRGeoP) :
    ClsInputsW P γ G ↔
      let F := F3 P QUConst.qStar
      let cut := cutYO F γ (2 / 3)
      ∃ KA p' : ℝ, 0 ≤ KA ∧ BoxGdR F γ (prPaper KA p') ∧
        ActWinR F γ cut ∧ TagNodupR F γ cut ∧
        ∃ zs ps : ZsO F γ,
          ClsBudgetsW F γ cut QPBXY.kT (prPaper KA p') zs ps ∧
          PivSafeW F γ cut G QPBXY.kT (prPaper KA p') zs ps ∧
          HallSlotsW F γ cut (T3 P QUConst.qStar) G QPBXY.kT (prPaper KA p') zs ps
            (uFz P γ) (vFz P γ) (KFz P γ) (δFz P γ) := by
  constructor
  · rintro ⟨KA, p', hK, hb, ha, _, ht, zs, ps, hc, _, hs, hh⟩
    exact ⟨KA, p', hK, hb, ha, ht, zs, ps, hc, hs, hh⟩
  · rintro ⟨KA, p', hK, hb, ha, ht, zs, ps, hc, hs, hh⟩
    exact ⟨KA, p', hK, hb, ha, footRoot_F3 hγ _, ht, zs, ps, hc,
      pivBoxW_F3 hγ _ _ _ _ _, hs, hh⟩

end QPCodex
