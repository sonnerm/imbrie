import imbrie.QRCLFB

/-! # QFT2sAuditR1Step · the class strip as an induction STEP: a weaker leaf the `t2s` consumer accepts

Log: `QF_T2S_log_r1F.md` §4 (decision D-F2). New file; nothing existing is edited.

The consumer of the class strip at the identity filter is `QRCLF.collarInLB_of_far`, which proves
`QRCLF.CollarInLB`: at clock `k` it HAS the hypotheses `∀ m < k, OpInAt … m` (the `opIn` pair of the completed and
the formal class run at every earlier clock) and `ZoneAt … k`, and it applies the strip `ClsStripG … flId` without
passing them on. So the frozen strip is asked unconditionally although its only consumer is a clock induction.

* `ClsStripGB`: `ClsStripG … flId` with the two hypotheses of the consumer added (FROZEN proposal; weaker);
* **`collarInLB_of_farB`**, **`clsStepB_stripgB`**, **`t2s_stripgB`**: the consumer accepts it: the top's `t2s`
  field follows from `ClsStripGB … 0 4000` alone.

Why it matters: every route to the strip at clock `k` reads run invariants of the class runs at the clocks `< k`
(records act inside their bookings, the frame clauses of the split, both from `ClockLoc` below `k`), which are
consequences of `OpInAt` below `k`. With the step form they are hypotheses, not obligations.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical

namespace QFT2sAuditR1Step

open ImbrieModel PX PX.RS QPRun I1OpRun QXFinal3 QPT2Cat QPT2Cover QPRLT2 I1OpStep
open QULt (Z2 KT2 KmT2 KgT2)
open QPS6eIv (R2F Z2F C2F)
open QRD3B (OpInAt ZoneAt Ctx LGate LAsg LStepC LGSC ZCg flId ClsStripG)
open QRD3R (AtCls AsgK LStepF LGSF)

/-- **The class strip at the identity filter as an induction step (FROZEN proposal).** `ClsStripG … flId` with the
hypotheses its consumer has at clock `k`: `OpInAt` at every clock `m < k` and `ZoneAt` at `k`. -/
def ClsStripGB (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      (∀ τ : TIx L (birthsAt c.hist k), ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZCg T F γ flId L ω j i c k).st.aIdx, AsgAtom (ZCg T F γ flId L ω j i c k) (tB τ) a →
        ¬ ((ZCg T F γ flId L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZCg T F γ flId L ω j i c k) (key F γ ω L j i))
          ((ZCg T F γ flId L ω j i c k).st.atom a).op) ∧
      (∀ τ : TIx L (birthsAt c.hist k), ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, AsgAtom (QRCov.ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i))
          ((QRCov.ZF T F γ L ω j i c k).st.atom a).op)

/-- **The consumer accepts the step form**: `QRCLF.CollarInLB` from the clock-0 clause, the restated class
EdgeReads and `ClsStripGB` (`QRCLF.collarInLB_of_far` with the consumer's own hypotheses passed to the strip). -/
theorem collarInLB_of_farB {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} (h0 : QRColP.ClsCollar0 T F γ r0 cp)
    (he : QRCLF.ClsEdgeReadsLowB T F γ) (hs : ClsStripGB T F γ r0 cp) : QRCLF.CollarInLB T F γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hlow hz
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact ⟨QRD3.opInS_of_zone_collar hz.1.1 hz.1.2 (h0 L ω j i t hj hf c hc).1,
      QRD3.opInZ_of_zone_collar hz.2.1 hz.2.2 (h0 L ω j i t hj hf c hc).2⟩
  · obtain ⟨e1, e2⟩ := he L ω j i t hj hf c hc k hk hk1 hlow
    obtain ⟨s1, s2⟩ := hs L ω j i t hj hf c hc k hk hk1 hlow hz
    refine ⟨QRD3.opInS_of_zone_collar hz.1.1 hz.1.2 fun τ hτ a ha hnt => ?_,
      QRD3.opInZ_of_zone_collar hz.2.1 hz.2.2 fun τ hτ a ha hnt => ?_⟩
    · have f1 := QRCov.supp_of_compl ((e1 a hnt).mono Finset.subset_union_right) (s1 τ hτ a ha hnt)
      exact QRCov.supp_of_compl (QUZi.opIn_zone_out hz.1.1 hz.1.2 τ a ha) f1
    · have f2 := QRCov.supp_of_compl ((e2 a hnt).mono Finset.subset_union_right) (s2 τ hτ a ha hnt)
      exact QRCov.supp_of_compl (QUZi.opIn_zone_out hz.2.1 hz.2.2 τ a ha) f2

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **`QULt.ClsStepB … γ 0 4000` at `F3g Crec` from the step form of the class strip alone.** -/
theorem clsStepB_stripgB (hγ : (F3g Crec P q).InRange γ)
    (hs : ClsStripGB (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  QRCLF.clsStepB_RLBg P q hγ (by norm_num) le_rfl (by norm_num)
    (collarInLB_of_farB (QRCC0.clsCollar0_F3g P q hγ 0 4000) (QRCLF.clsEdgeReadsLowB_F3g P q hγ) hs)

/-- **CONSUMER CHECK. The top field `t2s` at `F3g Crec`** (the statement of `QRCLF.t2s_stripg`'s conclusion) from
the step form of the class strip at the identity filter alone. -/
theorem t2s_stripgB (hs : ∀ γ, (F3g Crec P q).InRange γ → ClsStripGB (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    ∀ γ, (F3g Crec P q).InRange γ → QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  fun γ hγ => clsStepB_stripgB P q hγ (hs γ hγ)

end F3g

end QFT2sAuditR1Step
