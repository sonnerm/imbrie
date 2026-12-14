import imbrie.QFTyITop
import imbrie.QFTyIWit

/-! # QFTyIWitLeaf · the leaf `QFTyITop.WitAgreeLeaf` from `QFTyIWit.witAgreeC_F3g` (task W1-wit, Step 2) -/

set_option autoImplicit false

namespace QFTyIWitLeaf

theorem witAgreeLeaf (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : ImbrieModel.DisorderLaw) :
    QFTyITop.WitAgreeLeaf Crec P :=
  fun _γ hγ _L _e _n _r hL => QFTyIWit.witAgreeC_F3g hγ hL

end QFTyIWitLeaf
