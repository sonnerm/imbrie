import imbrie.QULtSplit
import imbrie.QUFinPB
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QLRun
import imbrie.QXFinal3
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QULtFin · Type II root locality in the final assembly (worker QULt)

Round of 2026-12-07 22:25 (extra worker); log `QU_LT_log.md`.

* `T2RunsNDc`, **`T2RunsNDc.toND`**: QULn's residual `T2RunsND` (QUFinPB's field `t2`) at QULd's families reduced
  to its fields `cls`, `iv1`, `mid`: `diamF`, `diamC` are theorems (`diamF_F3`, `diamC_F3`: `617 a_{k+1} ≤
  c_p a_{k+1}`), `asupC` follows from `cls` (the pass's `val.asup`). (At QULd's families the three remaining
  fields are expected false: `QU_LT_log.md` §0.)
* **`RemainingNowPT`**: QUFinPB's `RemainingNowPB` with the field `t2` replaced by `t2s`, the class STEP at
  QULk's families with gate depth `gdB` (`ClsStepB … 0 4000`); every other field verbatim.
  **`qaStatement_of_remainingNowPT`**, `toRemaining3T`; the split form `RemainingNowPTs` (`t2p`, `t2r`: the
  class pass and the class rest) and `RemainingNowPTs.toPT`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULt

open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPRLT2
open QLRun QXFinal3 QPT1Price QPRLT1

/-! ## 1. QULn's residual at QULd's families: three of its six fields are theorems -/

/-- **QULn's `T2RunsND` without `diamF`, `diamC`, `asupC`** (QULd's families). -/
structure T2RunsNDc (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop where
  cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QULb.CClockGR T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          c.hist
          (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) L ω j (key F γ ω L j i) c)
          (QULd.KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) L ω j (key F γ ω L j i) c) k
  iv1 : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, 1 ≤ k → k ≤ j + 1 →
        LocEq (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) L ω j (key F γ ω L j i) c k)
          (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k)
          (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
            (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
              (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
            I1Geom.reg0 c.hist k)
  mid : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        LocEq (QULd.KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) L ω j (key F γ ω L j i) c k)
          (I1JPass.gpassF (wpar T F γ ω).P
            (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k))
          (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k))

/-- **QULn's `T2RunsND` from its three run fields** (`617 ≤ c_p`): `diamF`, `diamC` by `diamF_F3`,
`diamC_F3`; `asupC` from the pass of `cls`. -/
theorem T2RunsNDc.toND (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (h : T2RunsNDc (T3 P q) (F3 P q) γ r0 cp) :
    QULn.T2RunsND (T3 P q) (F3 P q) γ r0 cp :=
  ⟨h.cls,
    fun _ _ _ _ _ _ hf _ _ k _ _ =>
      QULn.allDiam_mono (diamF_F3 P q hγ hf k) (Nat.mul_le_mul_right _ hcp),
    fun _ _ _ _ _ _ hf _ hc k _ _ =>
      QULn.allDiam_mono (diamC_F3 P q hγ hf hc k) (Nat.mul_le_mul_right _ hcp),
    fun L ω j i t hj hf c hc s hs a =>
      QLPass.supp_mono ((h.cls L ω j i t hj hf c hc s (Nat.lt_succ_of_le hs)).pass.val.asup a)
        Finset.subset_union_left,
    h.iv1, h.mid⟩

/-! ## 2. The final assembly with Type II at QULk's families -/

section Fin
open QUFinP

/-- **QUFinPB's `RemainingNowPB` with Type II root locality at QULk's families, gate depth `gdB`**: the field
`t2` (QULn's six residuals at QULd's families) is replaced by `t2s`, the class step `ClsStepB … 0 4000`
(the Type II twin of `QULi.LocStepR`); every other field is QUFinPB's, verbatim. -/
structure RemainingNowPT (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  reach : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QUFinP.ReachR (F3 P QUConst.qStar) QUConst.qStar.par1 γ (KB P QUConst.qStar 4000 0)
      (KmB P QUConst.qStar 4000 0) (KgB P QUConst.qStar 4000 0)
  /-- Type II root locality: the class STEP at QULk's families with gate depth `gdB` -/
  t2s : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    ClsStepB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  dr_route : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ), ∃ (Rt : QUO2a.Route (F3 P QUConst.qStar)) (βf : ℝ)
    (Jf : QUO2a.WtFam) (Mf : QUO2a.EndFam) (Nf : QUO2a.SumFam), FrozenRoute P γ hγ Rt βf Jf Mf Nf
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

variable {P : DisorderLaw}

/-- **`QXFinal3.Remaining3 P qStar` from `RemainingNowPT`** (QUFinPB's assembly with QULt's `t2_rl`). -/
theorem toRemaining3T (h : RemainingNowPT P) : Remaining3 P QUConst.qStar :=
  have ht1 : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLK.PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧
        QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
    t1Cons_of_resB P QUConst.qStar (by norm_num) (by norm_num) (by norm_num)
      fun γ hγ => t1ResB_of_opIn hγ (h.opIn γ hγ) (h.opInF γ hγ) (h.reach γ hγ)
  ⟨(QUConst.condQ_qStar P).S_pos, h.bx,
    t2_rl_F3L P QUConst.qStar (by norm_num) (by norm_num) (by norm_num) h.t2s,
    QUFin.iso_now P,
    fun γ hγ => (ht1 γ hγ).1,
    fun γ hγ => (ht1 γ hγ).2,
    QPMRStar.meas_qStar P,
    fun γ hγ => by
      obtain ⟨Rt, βf, Jf, Mf, Nf, hd⟩ := h.dr_route γ hγ
      exact QUFin.dr_now hγ (ext_of_opInR hγ (h.opIn γ hγ)) (late_of_frozenRoute hd).1
        (late_of_frozenRoute hd).2⟩

/-- **`QAStatement P` from `RemainingNowPT P`.** -/
theorem qaStatement_of_remainingNowPT (P : DisorderLaw) (h : RemainingNowPT P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P (toRemaining3T h)

/-- **The split form**: Type II through the class PASS (`t2p`) and the class REST (`t2r`). -/
structure RemainingNowPTs (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  reach : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QUFinP.ReachR (F3 P QUConst.qStar) QUConst.qStar.par1 γ (KB P QUConst.qStar 4000 0)
      (KmB P QUConst.qStar 4000 0) (KgB P QUConst.qStar 4000 0)
  t2p : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    ClsPassB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  t2r : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    ClsRestB (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  dr_route : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ), ∃ (Rt : QUO2a.Route (F3 P QUConst.qStar)) (βf : ℝ)
    (Jf : QUO2a.WtFam) (Mf : QUO2a.EndFam) (Nf : QUO2a.SumFam), FrozenRoute P γ hγ Rt βf Jf Mf Nf
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

theorem RemainingNowPTs.toPT (h : RemainingNowPTs P) : RemainingNowPT P :=
  ⟨h.opIn, h.opInF, h.reach,
    fun γ hγ => clsStepB_of_split P QUConst.qStar hγ (by norm_num) (by norm_num) (by norm_num)
      (h.t2p γ hγ) (h.t2r γ hγ),
    h.dr_route, h.bx⟩

theorem qaStatement_of_remainingNowPTs (P : DisorderLaw) (h : RemainingNowPTs P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowPT P h.toPT

end Fin

end QULt
