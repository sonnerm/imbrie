import imbrie.QFClsBk0
import imbrie.QFClsBkE

/-! # QFClsBk · node facts and bridges at the cls leaf (round 3, worker `cls-r3-bk`)

New file. The five frozen statements of `QFClsR3S` §3, verbatim:
`nodeBDOff`, `nodeActAll`, `quietOfFrames`, `seesOfKill` (from `QFClsBk0`) and `nodeOK_F3g` (from `QFClsBkE`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QFClsBk

theorem nodeBDOff : QFClsR3S.NodeBDOffStmt := QFClsBk0.nodeBDOff

theorem nodeActAll : QFClsR3S.NodeActAllStmt := QFClsBk0.nodeActAll

theorem quietOfFrames (F : RuleFam) (γ : ℝ) : QFClsR3S.QuietOfFramesStmt F γ := QFClsBk0.quietOfFrames F γ

theorem seesOfKill (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) : QFClsR3S.SeesOfKillStmt F γ cut :=
  QFClsBk0.seesOfKill F γ cut

theorem nodeOK_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) :
    QFClsR3S.NodeOKStmt (F3g Crec P q) γ cut :=
  QFClsBkE.nodeOK_F3g P q hγ cut

end QFClsBk
