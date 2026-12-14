import imbrie.QPD3Ros
import imbrie.QPS6eLgRAsm
import imbrie.QLRun
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QXFinal3
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QULtBox
import imbrie.QULtIv

/-! # QPD3Lg · `ClsStepF.pass.lg` with the residual `hcl` reduced to `opIn` (roadmap D3)

Log: `QP_D3_log.md`. **`lg_C2F_D3`**: `QPS6eLgR.lg_C2F_R` with its residual `hcl` (`ClockLocNDS` of the filtered
class run at the clocks `≤ k`) replaced by `OpInS` at those clocks (`clockLocNDS_R2F`). The other residual,
`hb'`, and the `ClsStepF` inputs below `k` are unchanged. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QPD3

open MBL ImbrieModel PX PX.PW PX.RS PX.FH PX.LR QLRun I1OpRun I1WRun
open QXFinal3 QPT2Cat QPT2Cover QPRLT2
open QULt (Z2 KT2 KmT2 KgT2)

variable {L : ℕ}

variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **`(C2F … flC … k).pass.lg` at `F3` from `opIn`, `hb'` and the `ClsStepF` inputs below `k`.** -/
theorem lg_C2F_D3 (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k : ℕ)
    (hop : ∀ j' ≤ k, OpInS (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) j') (birthsAt c.hist j'))
    (hb' : ∀ k' < k, ∀ b ∈ birthsAt c.hist k',
      (∀ p, AsgPend (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
          (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')) b.1 p →
        QPFRowPend.Bad (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
          (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')) (QPGhE.tstCls c k') p →
        ((FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')).st.pend.entry p).op = 0) →
      (birthGate (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
          (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
          (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')) b).1 ≠ 1 →
        Disjoint (RS.clip L b.2.1)
          (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k))
    (hpass : ∀ k' < k, QPS6eIv.C2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k')
    (hloc : ∀ k' < k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k').Y
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k'))
    (hmid : ∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k'))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k'))) :
    LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
        (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k).Y) :=
  QPS6eLgR.lg_C2F_R P q hγ hcp hf hc k
    (fun j' hj' => clockLocNDS_R2F P q hγ hf hc
      (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) j' (hop j' hj'))
    hb' hpass hloc hmid

end QPD3

/-! ## Generic siblings at F3g Crec -/

open scoped BigOperators Classical
namespace QPD3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.FH PX.LR QLRun I1OpRun I1WRun
open QXFinal3 QPT2Cat QPT2Cover QPRLT2
open QULt (Z2 KT2 KmT2 KgT2)
variable {L : ℕ}
variable (P : DisorderLaw) (q : Par) {γ : ℝ}
/-- Generic sibling at `F3g Crec` of `lg_C2F_D3`. -/
theorem lg_C2F_D3g (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ)
    (hop : ∀ j' ≤ k, OpInS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) j') (birthsAt c.hist j'))
    (hb' : ∀ k' < k, ∀ b ∈ birthsAt c.hist k',
      (∀ p, AsgPend (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
          (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')) b.1 p →
        QPFRowPend.Bad (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
          (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')) (QPGhE.tstCls c k') p →
        ((FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')).st.pend.entry p).op = 0) →
      (birthGate (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
          (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
          (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')) b).1 ≠ 1 →
        Disjoint (RS.clip L b.2.1)
          (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k))
    (hpass : ∀ k' < k, QPS6eIv.C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hloc : ∀ k' < k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k').Y
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k'))
    (hmid : ∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k'))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k'))) :
    LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
        (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).Y) :=
  QPS6eLgR.lg_C2F_Rg P q hγ hcp hf hc k
    (fun j' hj' => clockLocNDS_R2Fg P q hγ hf hc
      (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) j' (hop j' hj'))
    hb' hpass hloc hmid

end QPD3

