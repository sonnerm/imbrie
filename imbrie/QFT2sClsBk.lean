import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QFT2sAuditR1Step
import imbrie.QPRLT2
import imbrie.QPRLV2
import imbrie.QPRun
import imbrie.QPS6eIvT2
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QRCSDGate
import imbrie.QRD3B
import imbrie.QRD3R
import imbrie.QULtBox
import imbrie.QULtIv
import imbrie.QXFinal3

/-! # QFT2sClsBk · the class strip at booking level (round 2, worker t2s-r2-clsbk)

Log: `QF_T2S_t2s-r2-clsbk.md`. New file; nothing existing is edited.

Part 1 (wiring). The class analogue of `QFT2sStepF` section 3 (`InBookS`, `PadBookFullS`, and the former `collarStripPadS_of_book`, removed as unused, now in the attic):

* `ClsInBookB`: non-table atoms of each of the two class states act inside their physical bookings;
* `ClsPadBookB s`: the booking-level pad leaf of side `s` (nonzero non-table atoms assigned to a pad birth have
  their physical booking inside `(clip S_τ ∪ KmC) ∪ freeDec`);
* `ClsCoreB`: the core leaf in operator form (births with neither pad side);
* `clsStripGB_of_book`: these four give `QFT2sAuditR1Step.ClsStripGB`;
* `t2s_of_book`: the top field `t2s` from them.

All binder lists and hypotheses (`1 ≤ j`, `CapFail`, `LocData`, `k < j + 1`, `1 ≤ k`, `∀ m < k, OpInAt … m`,
`ZoneAt … k`) are those of `ClsStripGB`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFT2sClsBk

open ImbrieModel PX PX.PW PX.RS PX.FH I1RPRun I1JPass QPRun I1OpRun
  QXFinal3 QPT2Cat QPT2Cover QPRLT2 I1OpStep
open QULt (Z2 KT2 KmT2 KgT2)
open QPS6eIv (R2F Z2F C2F)
open QRD3B (OpInAt ZoneAt Ctx LGate LAsg LStepC LGSC ZCg flId ClsStripG)
open QRD3R (AtCls AsgK LStepF LGSF)

/-- **Non-table atoms of the two class states act inside their physical bookings** (step form: at clock `k`,
given `OpInAt` at every earlier clock and the zone bundle at `k`). The conjuncts are in the order of
`ClsStripGB`: first the filtered completed class state `ZCg … flId`, then the formal class state `QRCov.ZF`. -/
def ClsInBookB (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      (∀ a : (ZCg T F γ flId L ω j i c k).st.aIdx,
        ¬ ((ZCg T F γ flId L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn
          ((ZCg T F γ flId L ω j i c k).st.part.phys ((ZCg T F γ flId L ω j i c k).st.atom a).book)
          ((ZCg T F γ flId L ω j i c k).st.atom a).op) ∧
      (∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx,
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn
          ((QRCov.ZF T F γ L ω j i c k).st.part.phys ((QRCov.ZF T F γ L ω j i c k).st.atom a).book)
          ((QRCov.ZF T F γ L ω j i c k).st.atom a).op)

/-- **The class pad leaf of side `s` at booking level** (step form), at both class states: the physical booking of
a nonzero non-table atom assigned to a pad birth `τ` lies in `(clip S_τ ∪ KmC) ∪ freeDec`. -/
def ClsPadBookB (s : QRCSD.Side) (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      (∀ τ : TIx L (birthsAt c.hist k), QRCSD.padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZCg T F γ flId L ω j i c k).st.aIdx, AsgAtom (ZCg T F γ flId L ω j i c k) (tB τ) a →
        ¬ ((ZCg T F γ flId L ω j i c k).st.atom a).IsTable →
        ((ZCg T F γ flId L ω j i c k).st.atom a).op ≠ 0 →
        (ZCg T F γ flId L ω j i c k).st.part.phys ((ZCg T F γ flId L ω j i c k).st.atom a).book ⊆
          (clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZCg T F γ flId L ω j i c k) (key F γ ω L j i)) ∧
      (∀ τ : TIx L (birthsAt c.hist k), QRCSD.padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, AsgAtom (QRCov.ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        ((QRCov.ZF T F γ L ω j i c k).st.atom a).op ≠ 0 →
        (QRCov.ZF T F γ L ω j i c k).st.part.phys ((QRCov.ZF T F γ L ω j i c k).st.atom a).book ⊆
          (clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i))

/-- **The class core leaf, operator form** (step form): the class strip's core leaf at `flId` (`StripAt` unfolded; `QRCSD.ClsStripCoreG` was removed as unused) plus
the two step hypotheses. -/
def ClsCoreB (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      (∀ τ : TIx L (birthsAt c.hist k), ¬ QRCSD.padBeyond .L (key F γ ω L j i) (tB τ) →
        ¬ QRCSD.padBeyond .R (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZCg T F γ flId L ω j i c k).st.aIdx, AsgAtom (ZCg T F γ flId L ω j i c k) (tB τ) a →
        ¬ ((ZCg T F γ flId L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZCg T F γ flId L ω j i c k) (key F γ ω L j i))
          ((ZCg T F γ flId L ω j i c k).st.atom a).op) ∧
      (∀ τ : TIx L (birthsAt c.hist k), ¬ QRCSD.padBeyond .L (key F γ ω L j i) (tB τ) →
        ¬ QRCSD.padBeyond .R (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, AsgAtom (QRCov.ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i))
          ((QRCov.ZF T F γ L ω j i c k).st.atom a).op)

/-- **WIRING (class strip, step form).** `ClsStripGB` from "atoms act inside their bookings", the core leaf and the
two booking-level pad leaves. -/
theorem clsStripGB_of_book {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ}
    (hin : ClsInBookB T F γ r0 cp) (hC : ClsCoreB T F γ r0 cp)
    (hL : ClsPadBookB .L T F γ r0 cp) (hR : ClsPadBookB .R T F γ r0 cp) :
    QFT2sAuditR1Step.ClsStripGB T F γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hk1 hop hz
  obtain ⟨b1, b2⟩ := hin L ω j i t hj hf c hc k hk hk1 hop hz
  obtain ⟨c1, c2⟩ := hC L ω j i t hj hf c hc k hk hk1 hop hz
  obtain ⟨l1, l2⟩ := hL L ω j i t hj hf c hc k hk hk1 hop hz
  obtain ⟨r1, r2⟩ := hR L ω j i t hj hf c hc k hk hk1 hop hz
  refine ⟨fun τ hτ a ha hnt => ?_, fun τ hτ a ha hnt => ?_⟩
  · by_cases h0 : ((ZCg T F γ flId L ω j i c k).st.atom a).op = 0
    · rw [h0]; exact QPRLV2.supp_zero' _
    · exact QRCSD.split3 _ (tB τ)
        (fun h => QRCSD.supp_mono (b1 a hnt) (l1 τ h hτ a ha hnt h0))
        (fun h => QRCSD.supp_mono (b1 a hnt) (r1 τ h hτ a ha hnt h0))
        (fun h1 h2 => c1 τ h1 h2 hτ a ha hnt)
  · by_cases h0 : ((QRCov.ZF T F γ L ω j i c k).st.atom a).op = 0
    · rw [h0]; exact QPRLV2.supp_zero' _
    · exact QRCSD.split3 _ (tB τ)
        (fun h => QRCSD.supp_mono (b2 a hnt) (l2 τ h hτ a ha hnt h0))
        (fun h => QRCSD.supp_mono (b2 a hnt) (r2 τ h hτ a ha hnt h0))
        (fun h1 h2 => c2 τ h1 h2 hτ a ha hnt)

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par)

/-- **CONSUMER CHECK. The top field `t2s` at `F3g Crec`** (the statement `QFT2sAuditR1Step.t2s_stripgB` proves,
verbatim) from the four booking-level class leaves at the identity filter. -/
theorem t2s_of_book
    (hin : ∀ γ, (F3g Crec P q).InRange γ → ClsInBookB (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hC : ∀ γ, (F3g Crec P q).InRange γ → ClsCoreB (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hL : ∀ γ, (F3g Crec P q).InRange γ → ClsPadBookB .L (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hR : ∀ γ, (F3g Crec P q).InRange γ → ClsPadBookB .R (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    ∀ γ, (F3g Crec P q).InRange γ → QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  QFT2sAuditR1Step.t2s_stripgB P q fun γ hγ => clsStripGB_of_book (hin γ hγ) (hC γ hγ) (hL γ hγ) (hR γ hγ)

end F3g

end QFT2sClsBk
