import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QFT2sAuditR2
import imbrie.QFT2sCG
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPS6eIvT2
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QRD3B
import imbrie.QRD3R
import imbrie.QRM12ZL
import imbrie.QULtBox
import imbrie.QULtIv
import imbrie.QXFinal3

/-! # QFT2sR3Frz · round-3 freeze (t2s / collar strip): the class pad leaf at atom level, per class state, and the
class state as a point state

Log: `QF_T2S_log_r3F.md` (Fable lead, round 3, planning call). New file; nothing existing is edited.

Decisions frozen here (lead):

* **D-R3-1 (class pad leaf at atom level, one statement per class state).** `QFT2sClsBk.ClsPadBookB s` is the whole
  pad leaf at booking level, for both class states at once. Here it is split by state (`ClsPadBookC` completed,
  `ClsPadBookF` formal; `clsPadBookB_of_CF`), and each half gets the class analogue of the point comparison
  `QFT2sStepF.PadBookS`: `ClsPadCmpC s`, `ClsPadCmpF s` (a nonzero non-table atom of the class state assigned to a
  pad birth and booked on the pad site has its physical booking inside `DomSet W ∪ ExtSet`, `W` the witness sites
  of the birth in the ACTUAL run of `ω`, which is the canonical row witness `QPD4.rowWit_canon`).
  `ClsPadGeoCStmt s`, `ClsPadGeoFStmt s`: the geometric step (statement; assigned to a worker; the class form of
  `QFT2sStepF.PadGeoStmt`, to be proved with `QFT2sPadGeoAbs.padGeo_abs`).
  `t2s_of_cmp`: the top field `t2s` from `ClsCoreB`, the two geometric steps and the two comparisons per side.
* **D-R3-2 (the completed class state is a point state).** `ZCg … flId … k` is the completed pass state of the
  local run of the canonical row key at the class point `clsPt e ω = sample (coords e) (ext (QuC e) ω)`
  (`QRCC0.ofBox_sample_ext`, `QRCC0.maskFn_eq_maskL`, `QPS6eLgRRun.runF_id_eq`, `QRM12ZL.birthsAt_restrict_le`):
  `ClsStateIdStmt` (statement; assigned). With it the completed comparison `ClsPadCmpC s` is the point comparison
  of record `QFT2sAuditR2.PadBookSK KQ s` at that point, up to the gap tests of the local run below the clock
  (`ClsTestsStmt`): `ClsPadCmpOfPtStmt s` (statement; assigned). So the completed halves of the class leaves are
  not separate mathematical questions; the point leaves carry them.

Nothing in this file is a claim about the open comparisons themselves.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QFT2sR3Frz

open ImbrieModel PX PX.RS QPRun I1OpRun QXFinal3 QPT1Def QPT2Cat QPT2Cover QPRLT2 I1OpStep
open QRD3B (OpInAt ZoneAt ZCg flId)

/-! ## 1. The witness sites of a birth in the actual run, and the class point -/

/-- **The witness sites of the birth interval `B` at clock `k` in the actual run of `ω`** (the canonical row
witness: mask `SB.mask (F.n γ) ω`, history `QPD4.hR F γ ω L j`). The `W` of `QFT2sStepF.PadBookS` at that
witness. -/
abbrev clsW (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j k : ℕ) (B : PP.Iv) : Finset (Fin L) :=
  QRCLS.wSites
    (FC.wPassC T.fp (WT F T.fp γ ω) (runT F T.fp γ L ω (SB.mask (F.n γ) ω) (QPD4.hR F γ ω L j) k))
    (runT F T.fp γ L ω (SB.mask (F.n γ) ω) (QPD4.hR F γ ω L j) k).F B

/-- **The class point** of the key `e` at `ω`: the box coordinates of the class sample `ext (QuC e) ω`
(`QRCC0.ofBox_sample_ext`: `ofBox e (clsPt e ω) = ext (QuC e) ω`). -/
abbrev clsPt (e : CD.Key) (ω : Disorder) : QPT1Price.coords e → ℝ :=
  QPT2Moment.sample (QPT1Price.coords e) (ext (QuC e) ω)

/-! ## 2. The class pad leaf, per class state -/

/-- **The completed half of `QFT2sClsBk.ClsPadBookB s`** (the first conjunct, state `ZCg … flId`). -/
def ClsPadBookC (s : QRCSD.Side) (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      ∀ τ : TIx L (birthsAt c.hist k), QRCSD.padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZCg T F γ flId L ω j i c k).st.aIdx, AsgAtom (ZCg T F γ flId L ω j i c k) (tB τ) a →
        ¬ ((ZCg T F γ flId L ω j i c k).st.atom a).IsTable →
        ((ZCg T F γ flId L ω j i c k).st.atom a).op ≠ 0 →
        (ZCg T F γ flId L ω j i c k).st.part.phys ((ZCg T F γ flId L ω j i c k).st.atom a).book ⊆
          (clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZCg T F γ flId L ω j i c k) (key F γ ω L j i)

/-- **The formal half of `QFT2sClsBk.ClsPadBookB s`** (the second conjunct, state `QRCov.ZF`). -/
def ClsPadBookF (s : QRCSD.Side) (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      ∀ τ : TIx L (birthsAt c.hist k), QRCSD.padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, AsgAtom (QRCov.ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        ((QRCov.ZF T F γ L ω j i c k).st.atom a).op ≠ 0 →
        (QRCov.ZF T F γ L ω j i c k).st.part.phys ((QRCov.ZF T F γ L ω j i c k).st.atom a).book ⊆
          (clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i)

/-- The two halves give `QFT2sClsBk.ClsPadBookB s`. -/
theorem clsPadBookB_of_CF {s : QRCSD.Side} {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ}
    (hC : ClsPadBookC s T F γ r0 cp) (hF : ClsPadBookF s T F γ r0 cp) :
    QFT2sClsBk.ClsPadBookB s T F γ r0 cp :=
  fun L ω j i t hj hf c hc k hk hk1 hop hz =>
    ⟨hC L ω j i t hj hf c hc k hk hk1 hop hz, hF L ω j i t hj hf c hc k hk hk1 hop hz⟩

/-! ## 3. The class comparison at atom level (FROZEN, round 3; OPEN) -/

/-- **FROZEN (round 3; OPEN): the collar comparison at atom level at the completed class state.** At a pad birth
`τ` of side `s` (step form of `QFT2sAuditR1Step.ClsStripGB`), every nonzero non-table atom of `ZCg … flId … k`
assigned to `B_τ` and booked on the pad site has its physical booking inside `DomSet W ∪ ExtSet`, `W = clsW` the
witness sites of `B_τ` in the actual run of `ω` at clock `k`. The class form of `QFT2sStepF.PadBookS`. -/
def ClsPadCmpC (s : QRCSD.Side) (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      ∀ τ : TIx L (birthsAt c.hist k), QRCSD.padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZCg T F γ flId L ω j i c k).st.aIdx, AsgAtom (ZCg T F γ flId L ω j i c k) (tB τ) a →
        ¬ ((ZCg T F γ flId L ω j i c k).st.atom a).IsTable →
        ((ZCg T F γ flId L ω j i c k).st.atom a).op ≠ 0 →
        QRCSD.PadIn s (key F γ ω L j i) (ZCg T F γ flId L ω j i c k)
          ((ZCg T F γ flId L ω j i c k).st.atom a).book →
        (ZCg T F γ flId L ω j i c k).st.part.phys ((ZCg T F γ flId L ω j i c k).st.atom a).book ⊆
          QRCSD.DomSet s (key F γ ω L j i) (clsW T F γ L ω j k (tB τ)) ∪ QRCSD.ExtSet s (key F γ ω L j i)

/-- **FROZEN (round 3; OPEN): the collar comparison at atom level at the formal class state** `QRCov.ZF`. -/
def ClsPadCmpF (s : QRCSD.Side) (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      ∀ τ : TIx L (birthsAt c.hist k), QRCSD.padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, AsgAtom (QRCov.ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        ((QRCov.ZF T F γ L ω j i c k).st.atom a).op ≠ 0 →
        QRCSD.PadIn s (key F γ ω L j i) (QRCov.ZF T F γ L ω j i c k)
          ((QRCov.ZF T F γ L ω j i c k).st.atom a).book →
        (QRCov.ZF T F γ L ω j i c k).st.part.phys ((QRCov.ZF T F γ L ω j i c k).st.atom a).book ⊆
          QRCSD.DomSet s (key F γ ω L j i) (clsW T F γ L ω j k (tB τ)) ∪ QRCSD.ExtSet s (key F γ ω L j i)

section F3g
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **The class geometric step, completed state (statement; assigned in round 3).** The class form of
`QFT2sStepF.PadGeoStmt`: the atom-level comparison gives the completed half of the booking-level pad leaf. -/
def ClsPadGeoCStmt (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (γ : ℝ) : Prop :=
  (F3g Crec P q).InRange γ → ClsPadCmpC s (T3g Crec P q) (F3g Crec P q) γ 0 4000 →
    ClsPadBookC s (T3g Crec P q) (F3g Crec P q) γ 0 4000

/-- **The class geometric step, formal state (statement; assigned in round 3).** -/
def ClsPadGeoFStmt (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (γ : ℝ) : Prop :=
  (F3g Crec P q).InRange γ → ClsPadCmpF s (T3g Crec P q) (F3g Crec P q) γ 0 4000 →
    ClsPadBookF s (T3g Crec P q) (F3g Crec P q) γ 0 4000

/-- **CONSUMER CHECK. The top field `t2s`** from the class core leaf and, per side, the two geometric steps and
the two atom-level comparisons. -/
theorem t2s_of_cmp (P : DisorderLaw) (q : Par)
    (hC : ∀ γ, (F3g Crec P q).InRange γ → QFT2sClsBk.ClsCoreB (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hgC : ∀ s γ, ClsPadGeoCStmt Crec s P q γ) (hgF : ∀ s γ, ClsPadGeoFStmt Crec s P q γ)
    (hcC : ∀ s γ, (F3g Crec P q).InRange γ → ClsPadCmpC s (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hcF : ∀ s γ, (F3g Crec P q).InRange γ → ClsPadCmpF s (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    ∀ γ, (F3g Crec P q).InRange γ → QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  QFT2sAuditR2.t2s_of_three Crec P q hC
    (fun γ hγ => clsPadBookB_of_CF (hgC .L γ hγ (hcC .L γ hγ)) (hgF .L γ hγ (hcF .L γ hγ)))
    (fun γ hγ => clsPadBookB_of_CF (hgC .R γ hγ (hcC .R γ hγ)) (hgF .R γ hγ (hcF .R γ hγ)))

/-! ## 4. The completed class state as a point state (statements; assigned in round 3) -/

/-- **The completed class state is the local pass state of the canonical row key at the class point**
(statement; assigned). Clocks `k ≤ j` (the class history and the canonical local history have the same births
there, `QRM12ZL.birthsAt_restrict_le`). -/
def ClsStateIdStmt (P : DisorderLaw) (q : Par) (γ : ℝ) : Prop :=
  (F3g Crec P q).InRange γ →
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx) (c : T2Class),
    LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c → ∀ k ≤ j,
      ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k =
        QUGCdStmt.passD (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
          (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ((F3g Crec P q).D L)
          (clsPt (key (F3g Crec P q) γ ω L j i) ω) k

/-- **The gap tests of the canonical local run at the class point, below the clock `k`** (the third clause of
`QFTyIPC.PtDLt` at `clsPt`; `QRM12ZL.ClsTestsIn` restricted to the births of clocks `< k`), in the step context
of the class strip. -/
def ClsTestsStmt (P : DisorderLaw) (q : Par) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx),
    1 ≤ j → CapFail (F3g Crec P q) γ L ω j i t → ∀ c : T2Class,
    LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m) →
      QFTyIPC.TestsLt (F3g Crec P q) (T3g Crec P q).fp γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (QPRLT1.maskL (key (F3g Crec P q) γ ω L j i)
          (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)))
        (QPRLT1.decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1)
        (key (F3g Crec P q) γ ω L j i) k

/-- **The completed class comparison is an instance of the point comparison of record** (statement; assigned):
from `QFT2sAuditR2.PadBookSK KQ s` at `par' = (T3g …).fp` and the gap tests below the clock. -/
def ClsPadCmpOfPtStmt (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (γ : ℝ) : Prop :=
  (F3g Crec P q).InRange γ →
  QFT2sAuditR2.PadBookSK Crec QFT2sAuditR2.KQ s P q (T3g Crec P q).fp γ →
  ClsTestsStmt Crec P q γ →
  ClsPadCmpC s (T3g Crec P q) (F3g Crec P q) γ 0 4000

end F3g

end QFT2sR3Frz
