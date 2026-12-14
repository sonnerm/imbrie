import imbrie.QRCLP
import imbrie.QRCLPCompA
import imbrie.QRCLPCompGd

/-!
# `CompPrimFlipS` (collar item 5, restated)

Combines the two halves: `QRCLP.flipInv_gd` (the `gd` part, `QRCLPCompGd`) and
`QRCLPCompA.compPrimFlipSA` (the `A` part, `QRCLPCompA`). With this, the collar roots of
`QRCLP` (`collarOpIn_F3_of'`, `collarOpInJ_F3_of'`, `opInSrcO_of'`, `collarOpIn_F3g_of'`) rest on the
strip alone.
-/

namespace QRCLP

theorem compPrimFlipS : CompPrimFlipS :=
  fun par' P L Fr gt X z hS hH hF hFree hc =>
    ⟨flipInv_gd par' P L Fr gt X z hF,
      QRCLPCompA.compPrimFlipSA par' P L Fr gt X z hS hH hF hFree hc⟩

end QRCLP
