import imbrie.QFTyIAudit3
import imbrie.QFT2sAuditR3Core

/-! # QFStFrz · the collar strip repair: the pad leaves in OPERATOR form, and the three consumer checks

Log: `QF_ST_log_r5.md` (Fable agent `strip`, round 5). New file; nothing existing is edited.

**Why.** `QR_TOP_paper2_log.md` (configuration C5) attacks the BOOKING-level pad comparison
`QFT2sAuditR2.PadBookSK KQ s` (`phys book ⊆ DomSet s e W ∪ ExtSet s e`) at a soft free witness collar: the local
atom's booking reaches one final cell (the buffer cell of its last visit) further than every witness booking.
The three consumers of the strip (geo, t2s, Type I) never use the booking comparison itself: they use the
OPERATOR clause `MFI.SupportedOn ((clip S_τ ∪ Km) ∪ freeDec) op` (`PtSK`, `ClsStripGB`, `StripNeedC`).
This file states the pad leaves in that form and checks the consumers. NOTHING here is a proof of a leaf.

* `PadOp K cp s` : `QFT2sAuditR2.PadSK K s` with the zone constant as a parameter, antitone in `cp`
  (`padOp_mono`). (The case-datum variants `PadOpD`, `PadBookD`, `HardCol`, `SoftCol` and `padOp_833` were
  removed unused in the restructure.)
* `ClsPadOpC s`, `ClsPadOpF s`: the pad part of `QFT2sAuditR1Step.ClsStripGB` at the completed / formal class
  state (operator form). `clsStripGB_of_op`, `t2s_of_op`: the `t2s` field from `ClsCoreB` and these.
* Consumer checks at `QRPC.ConstRec.new`, `qStar`: `stripSQ_of_op` (the point strip of record), `geoStrip_of_op`
  (geo's form), `stripNeedC_of_op` (Type I's need), `t2s_of_opLeaves` (t2s), and the common target
  **`qaStatement_of_leavesR5S`**: `QFTyIAudit3.qaStatement_of_leavesR3T` with `hL hR` (booking comparisons
  `PadLeafKQ`) replaced by the operator pad leaves `PadOpLeaf P s` (zone constant 4000), and `hT`, `hmF` (gap
  tests and formal booking comparisons `ClsPadCmpF`) replaced by `ClsPadOpCLeaf P s`, `ClsPadOpFLeaf P s`.
  (`QFStCls`: the completed class leaf `ClsPadOpC` is an instance of the point leaf `PadOp KQ 4000` given
  `ClsTestsStmt`, as for the core in `QFT2sAuditR3Core.clsCoreC_of_pt`.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFStFrz

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 I1RLDefs QLRun QUZ QPConstEx QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2
open QRD3B (OpInAt ZoneAt ZCg flId)

/-! ## 1. The point pad leaf in operator form -/

section Pt
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **THE REPAIRED PAD LEAF (operator form), zone constant `cp`** (OPEN). `QFT2sAuditR2.PadSK` with
`KmBg … cp 0`. -/
def PadOp (K : ℕ → CD.Key → Prop) (cp : ℕ) (s : QRCSD.Side) (P : DisorderLaw) (q : Par)
    (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j → K L e →
    ∀ y : coords e → ℝ, ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
    QFTyIPC.PtDLt (F3g Crec P q) par' γ L e r y t → QFT2sStepF.OpBelow Crec P q par' γ L e r y t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        QRCSD.padBeyond s e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QUFinP.KmBg Crec P q cp 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- **The operator pad leaf is antitone in the zone constant** (the larger constant is the stronger leaf). -/
theorem padOp_mono {K : ℕ → CD.Key → Prop} {s : QRCSD.Side} {P : DisorderLaw} {q : Par} {par' : I1FRun.Params}
    {γ : ℝ} {cp cp' : ℕ} (h : cp ≤ cp') (H : PadOp Crec K cp' s P q par' γ) : PadOp Crec K cp s P q par' γ :=
  fun L e r ω Hh μ j hW hK y t ht ht1 hy hop τ i hpad hb ha hnt =>
    QRCSD.supp_mono (H L e r ω Hh μ j hW hK y t ht ht1 hy hop τ i hpad hb ha hnt)
      (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
        (QFT2sAuditR3Core.kmBg_anti Crec P q h L e j t)) (Finset.Subset.refl _))

/-- **CONSUMER CHECK (point strip).** The point strip at the keys with `K` from the core leaf and the two
operator pad leaves at any zone constant `cp ≥ 833`. -/
theorem ptSK_of_core_padOp {K : ℕ → CD.Key → Prop} {cp : ℕ} (hcp : 833 ≤ cp) {P : DisorderLaw} {q : Par}
    {par' : I1FRun.Params} {γ : ℝ} (hC : QFT2sAuditR2.CoreSK Crec K P q par' γ)
    (hL : PadOp Crec K cp .L P q par' γ) (hR : PadOp Crec K cp .R P q par' γ) :
    QFT2sAuditR2.PtSK Crec K P q par' γ :=
  QFT2sAuditR2.ptSK_of_parts Crec hC (padOp_mono Crec hcp hL) (padOp_mono Crec hcp hR)

end Pt

/-! ## 2. The class pad leaves in operator form -/

section Cls

/-- **The pad part of `ClsStripGB` at the completed class state** (operator form). -/
def ClsPadOpC (s : QRCSD.Side) (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      ∀ τ : TIx L (birthsAt c.hist k), QRCSD.padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZCg T F γ flId L ω j i c k).st.aIdx, AsgAtom (ZCg T F γ flId L ω j i c k) (tB τ) a →
        ¬ ((ZCg T F γ flId L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZCg T F γ flId L ω j i c k) (key F γ ω L j i))
          ((ZCg T F γ flId L ω j i c k).st.atom a).op

/-- **The pad part of `ClsStripGB` at the formal class state** (operator form; OPEN). -/
def ClsPadOpF (s : QRCSD.Side) (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k →
      ∀ τ : TIx L (birthsAt c.hist k), QRCSD.padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, AsgAtom (QRCov.ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i))
          ((QRCov.ZF T F γ L ω j i c k).st.atom a).op

/-- **CONSUMER CHECK (class strip).** `ClsStripGB` from the class core leaf and the operator pad leaves at both
class states; "atoms act inside their bookings" is not used. -/
theorem clsStripGB_of_op {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ}
    (hC : QFT2sClsBk.ClsCoreB T F γ r0 cp)
    (hLC : ClsPadOpC .L T F γ r0 cp) (hLF : ClsPadOpF .L T F γ r0 cp)
    (hRC : ClsPadOpC .R T F γ r0 cp) (hRF : ClsPadOpF .R T F γ r0 cp) :
    QFT2sAuditR1Step.ClsStripGB T F γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hk1 hop hz
  obtain ⟨c1, c2⟩ := hC L ω j i t hj hf c hc k hk hk1 hop hz
  refine ⟨fun τ hτ a ha hnt => ?_, fun τ hτ a ha hnt => ?_⟩
  · exact QRCSD.split3 _ (tB τ)
      (fun h => hLC L ω j i t hj hf c hc k hk hk1 hop hz τ h hτ a ha hnt)
      (fun h => hRC L ω j i t hj hf c hc k hk hk1 hop hz τ h hτ a ha hnt)
      (fun h1 h2 => c1 τ h1 h2 hτ a ha hnt)
  · exact QRCSD.split3 _ (tB τ)
      (fun h => hLF L ω j i t hj hf c hc k hk hk1 hop hz τ h hτ a ha hnt)
      (fun h => hRF L ω j i t hj hf c hc k hk hk1 hop hz τ h hτ a ha hnt)
      (fun h1 h2 => c2 τ h1 h2 hτ a ha hnt)

/-- **CONSUMER CHECK (t2s).** The top field `t2s` at `F3g Crec` from `ClsCoreB` and the operator pad leaves. -/
theorem t2s_of_op {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par)
    (hC : ∀ γ, (F3g Crec P q).InRange γ → QFT2sClsBk.ClsCoreB (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hoC : ∀ s γ, (F3g Crec P q).InRange γ → ClsPadOpC s (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hoF : ∀ s γ, (F3g Crec P q).InRange γ → ClsPadOpF s (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    ∀ γ, (F3g Crec P q).InRange γ → QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  QFT2sAuditR1Step.t2s_stripgB P q fun γ hγ =>
    clsStripGB_of_op (hC γ hγ) (hoC .L γ hγ) (hoF .L γ hγ) (hoC .R γ hγ) (hoF .R γ hγ)

end Cls

/-! ## 3. The leaves at `QRPC.ConstRec.new`, `qStar`, and the consumers -/

section Leaves
variable (P : DisorderLaw)

/-- **REPAIRED POINT PAD LEAF of side `s`** (operator form, keys `KQ`, zone constant 4000, `par' = (T3g …).fp`). -/
abbrev PadOpLeaf (s : QRCSD.Side) : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    PadOp QRPC.ConstRec.new QFT2sAuditR2.KQ 4000 s P QUConst.qStar
      (T3g QRPC.ConstRec.new P QUConst.qStar).fp γ

/-- The completed class pad leaf of side `s` in operator form at `0 4000`. -/
abbrev ClsPadOpCLeaf (s : QRCSD.Side) : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    ClsPadOpC s (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000

/-- **REPAIRED FORMAL CLASS PAD LEAF of side `s`** (operator form) at `0 4000`. -/
abbrev ClsPadOpFLeaf (s : QRCSD.Side) : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    ClsPadOpF s (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000

/-- **CONSUMER CHECK. The point strip of record from the core leaf and the operator pad leaves.** -/
theorem stripSQ_of_op (hC : QFT2sGoal.CoreLeafKQ P) (hL : PadOpLeaf P .L) (hR : PadOpLeaf P .R) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sAuditR2.CollarStripPtSQ QRPC.ConstRec.new P QUConst.qStar
        (T3g QRPC.ConstRec.new P QUConst.qStar).fp γ :=
  fun γ hγ => ptSK_of_core_padOp QRPC.ConstRec.new (by norm_num) (hC γ hγ) (hL γ hγ) (hR γ hγ)

/-- **CONSUMER CHECK (geo).** geo's step-form strip. -/
theorem geoStrip_of_op (hC : QFT2sGoal.CoreLeafKQ P) (hL : PadOpLeaf P .L) (hR : PadOpLeaf P .R) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sStepF.CollarStripPtS QRPC.ConstRec.new P QUConst.qStar
        (T3g QRPC.ConstRec.new P QUConst.qStar).fp γ :=
  fun γ hγ => QFT2sAuditR2.collarStripPtS_of_SQ QRPC.ConstRec.new (stripSQ_of_op P hC hL hR γ hγ)

/-- **CONSUMER CHECK (Type I).** Type I's strip need. -/
theorem stripNeedC_of_op (hC : QFT2sGoal.CoreLeafKQ P) (hL : PadOpLeaf P .L) (hR : PadOpLeaf P .R) :
    QFTyIR3.StripNeedC QRPC.ConstRec.new P :=
  QFTyIR3.stripNeedC_of_SQ (stripSQ_of_op P hC hL hR)

/-- **CONSUMER CHECK (t2s).** The `t2s` field from the class core leaf and the class operator pad leaves. -/
theorem t2s_of_opLeaves (hcC : QFT2sGoal.ClsCoreLeaf P)
    (hoC : ∀ s, ClsPadOpCLeaf P s) (hoF : ∀ s, ClsPadOpFLeaf P s) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000 :=
  t2s_of_op P QUConst.qStar hcC (fun s γ hγ => hoC s γ hγ) (fun s γ hγ => hoF s γ hγ)

/-- `QFT2sGoal.topInputsGPPr_of_leaves` with the strip as an input (geo's step form). -/
theorem topInputs_of_strip (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
    (hTail : QFInrTopGoalR1.TailCoverLeaf P)
    (hInert : QFInrTopGoal.InertLeaf P ι)
    (hRest : QFInrTopGoal.RestLeafs P ι sp)
    (hs : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sStepF.CollarStripPtS QRPC.ConstRec.new P QUConst.qStar
        (T3g QRPC.ConstRec.new P QUConst.qStar).fp γ)
    (ht : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000)
    (hprice : QFTyIAudit2Q.PriceIg QRPC.ConstRec.new P) :
    QFTyIAudit2Q.TopInputsGPPr QRPC.ConstRec.new P ι :=
  ⟨QFClsW9C.cls_field_of_cover P ι hTail, hInert,
    QFT2sKeyCGeoTop.geoField_of_t2s_S P ι sp hs ht hRest, ht, hprice⟩

/-- **COMMON TARGET with the pad leaves in operator form.** `QFTyIAudit3.qaStatement_of_leavesR3T` with
`hL hR : PadLeafKQ` (booking comparisons) replaced by `hL hR : PadOpLeaf` (operator form, zone constant 4000), and
the t2s inputs `hT` (gap tests), `hmF` (formal booking comparisons) replaced by the class operator pad leaves
`hoC`, `hoF`; every other hypothesis verbatim. -/
theorem qaStatement_of_leavesR5S (sp : ℕ → ℝ) (Ld : ℝ → QPGeoFz.Ledg)
    {Ka Kj Kl Kr : ℕ} (hK : Ka + Kj + Kl + Kr ≤ 122716)
    (ha : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.AncBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Ka)
    (hj : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.JmpBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kj)
    (hl : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.LeafBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kl)
    (hr : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.RotBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) Kr)
    (hops : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.OpsBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) 20000)
    (window : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QR3P.Gen.LabelBoundMg QRPC.ConstRec.new P γ (QR3P.cm3Q _ γ) 35000)
    -- cls
    (hTail : QFInrTopGoalR1.TailCoverLeaf P)
    -- geo
    (hLd : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QFGeoAuditR3Top.LedS (Ld γ) (QUFin.Csg QRPC.ConstRec.new hγ) 2)
    (hG : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QPBXTCCertP.AllRec (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
        fun L e n c => QFGeoAuditR3.GaugeFactsC (T3g QRPC.ConstRec.new P QUConst.qStar)
          (F3g QRPC.ConstRec.new P QUConst.qStar) γ sp
          (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ QRCI.iTop)
          (QUFin.Csg QRPC.ConstRec.new hγ) 2 L e n c)
    (hRow : ∀ γ (hγ : (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ),
      QFGeoAuditR3Top.RowRecP (Crec := QRPC.ConstRec.new) P QUConst.qStar γ
        (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
        (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ QRCI.iTop)
        (QUFin.Csg QRPC.ConstRec.new hγ) 2 (Ld γ) sp)
    -- collar strip: the core leaf and the pad leaves in operator form
    (hC : QFT2sGoal.CoreLeafKQ P) (hL : PadOpLeaf P .L) (hR : PadOpLeaf P .R)
    -- t2s: class core, class pad leaves in operator form at both class states
    (hcC : QFT2sGoal.ClsCoreLeaf P)
    (hoC : ∀ s, ClsPadOpCLeaf P s) (hoF : ∀ s, ClsPadOpFLeaf P s)
    -- typeI
    (hf : QFTyIR3.FormLeafC QRPC.ConstRec.new P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  have ht := t2s_of_opLeaves P hcC hoC hoF
  QFTyIAudit2Q.qaStatement_3Q_topKP_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    (topInputs_of_strip P (fun _ => QRCI.iTop) (fun _ => (-1 : ℝ)) hTail
      (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ)
      (QFGeoGoalR3.restLeafs_neg_of_rowRecP P (fun _ => QRCI.iTop) sp Ld
        (geoStrip_of_op P hC hL hR) ht hLd hG hRow)
      (geoStrip_of_op P hC hL hR) ht
      (QFTyIAudit3.priceIg_of_leavesR3 (stripNeedC_of_op P hC hL hR) hf hrad))

end Leaves

end QFStFrz
