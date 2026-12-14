import imbrie.QRLEScl
import imbrie.QRGLSclOri
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QUO2aRun
import imbrie.QPFRowRing

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QPT2Cat

namespace QRLE
open QRGLScl QUO2aRun QPFRowRing

theorem ninv_zeroBad {L : ℕ} (P : PX.Params) (bs : List Trip) (Z : GState L)
    (h : QRGLScl.OriAux.NInv Z) : QRGLScl.OriAux.NInv (zeroBad P bs Z) :=
  ⟨h.ord, h.base, h.ori⟩

theorem ninv_wPassC {L : ℕ} (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L)
    (h : QRGLScl.OriAux.NInv x.Y) : QRGLScl.OriAux.NInv (FC.wPassC par W x) :=
  QRGLScl.OriAux.ninv_cpassC _ _ _ _ h

theorem ninv_runDF (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) :
    ∀ k, QRGLScl.OriAux.NInv (runDF T F γ L e c ω k).Y
  | 0 => by
    have := QRGLScl.OriAux.ninv_fstartY (WT F T.fp γ ω).P (F.n γ) (maskFn (Qu e) c) ω 0 (F.plus L)
    exact this
  | k + 1 => by
    have ih := ninv_runDF T F γ L e c ω k
    rw [runDF_succ]
    have h1 := ninv_zeroBad (WT F T.fp γ ω).P (QPGhE.tstCls c k) _
      (ninv_wPassC T.fp (WT F T.fp γ ω) (runDF T F γ L e c ω k) ih)
    unfold wStepF
    simp only [ownProv]
    rw [opStepT_own]
    exact QRGLScl.OriAux.ninv_opStep _ _ _ _ _ _ h1

theorem pendOriF (T : T2Par) (F : RuleFam) (γ : ℝ) : PendOriFStmt T F γ := by
  intro L e c ω k q _
  exact (ninv_zeroBad (WT F T.fp γ ω).P (QPGhE.tstCls c k) _ (ninv_wPassC T.fp (WT F T.fp γ ω) _ (ninv_runDF T F γ L e c ω k))).ori q

end QRLE
