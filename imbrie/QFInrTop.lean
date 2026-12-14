import imbrie.QRGFTop
import imbrie.QPBXTCCertP
import imbrie.QPRun
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QR3PEncD
import imbrie.QRGenTopKP
import imbrie.QRGeoKP
import imbrie.QXFinal3

/-! # QFInrTop · M10 at `ι = ⊤`: the two tops with the `inert` field discharged

QA workflow 2026-12-10, inert lead (M10 + final assembly), round 1. Log: `imbrie/QF_INR_log.md`.
New file; nothing existing edited.

`QR3P.Gen.qaStatement_3Q_topKP` and `QRGF.qaStatement_3Q_topKPF` take the inert predicate `ι` as a free parameter.
At `ι = fun _ => QRCI.iTop` (constant `True`) the `inert` field holds outright, so it is dropped here:

* `inertSelWg_geoIP_top`: `QRYS.InertSelWg` at `QRGeoKP.geoIP F γ QRCI.iTop` (the `geoIP` twin of
  `QRCI.inertSelWg_top`, which is stated at `QPSpine.geoI`, the old `safeK` geometry);
* `readCov_geoIP_top`: at `ι = ⊤`, `ReadCov` is trivial;
* `TopInputsGPTg` and **`qaStatement_3Q_topKP_top`**: `qaStatement_3Q_topKP` at `ι = ⊤` with the four fields
  `cls`, `geo`, `t2s`, `typeI` (types verbatim those of `TopInputsGPg` at `ι γ = QRCI.iTop`);
* `TopInputsGPFTg` and **`qaStatement_3Q_topKPF_top`**: the same for the ghost-free fork (fields `cls`, `geo`,
  `measRow`, `strip`, `typeI`).

What `ι = ⊤` costs: the open `geo` statements take `AdmP G P` as a HYPOTHESIS (through `RestRec`, `HLFCtx`,
`HomGaugeStmt`, `FrozenRowsJD*`), so they are antitone in `ι` (`QRM12.admP_anti`) and hardest at `⊤`. Whether they
stay true at `⊤` is the question of `QF_INR_log.md` §2 (not settled by this file).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel QPRun QPT2Cat QPBXTC
open QPSpine QPBXTCCertP QXFinal3
open QRGeoKP

namespace QFInrTop

/-! ## 1. The inert field at `ι = ⊤`, at `geoIP` -/

section Inert

/-- At `ι = ⊤`, `ReadCov` holds at every `geoIP`. -/
theorem readCov_geoIP_top (F : RuleFam) (γ : ℝ) (c : T2Class) : ReadCov (geoIP F γ QRCI.iTop) c :=
  fun _ _ _ _ _ => Or.inr trivial

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **M10 at `ι = ⊤`, at the `safeK⁺` geometry `geoIP`** (twin of `QRCI.inertSelWg_top`). -/
theorem inertSelWg_geoIP_top (P : DisorderLaw) (γ : ℝ) :
    (QRYS.InertSelWg Crec) P γ (geoIP (F3g Crec P QUConst.qStar) γ QRCI.iTop) := by
  unfold QRYS.InertSelWg QRNV.YInertSel
  intros
  exact trivial

end Inert

/-! ## 2. Route C: `qaStatement_3Q_topKP` at `ι = ⊤` -/

section TopKP
open QR3P.Gen

/-- **`TopInputsGPg` at `ι = ⊤`, without the `inert` field.** -/
structure TopInputsGPTg (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) : Prop where
  cls : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ QRCI.iTop)
  geo : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
    (GeoOpenRg Crec) P (geoIP (F3g Crec P QUConst.qStar) γ QRCI.iTop) hγ (ledSpg Crec P γ)
  t2s : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QULt.ClsStepB (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000
  typeI : (QRSM.TypeISrcg Crec) P

abbrev TopInputsGPT (P : DisorderLaw) : Prop := TopInputsGPTg QRPC.ConstRec.new P

/-- The four fields at `ι = ⊤` give `TopInputsGPg` at `ι = fun _ => ⊤` (`inert` by `inertSelWg_geoIP_top`). -/
theorem topInputsGPg_top {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}
    (h : TopInputsGPTg Crec P) : TopInputsGPg Crec P (fun _ => QRCI.iTop) :=
  ⟨h.cls, fun γ _ => inertSelWg_geoIP_top P γ, h.geo, h.t2s, h.typeI⟩

/-- **The 3Q top at `ι = ⊤`**: `QR3P.Gen.qaStatement_3Q_topKP` with the `inert` field discharged; the encoder
bounds are verbatim those of `qaStatement_3Q_topKP`. -/
theorem qaStatement_3Q_topKP_top (P : DisorderLaw) {Ka Kj Kl Kr : ℕ} (hK : Ka + Kj + Kl + Kr ≤ 122716)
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
    (h : TopInputsGPT P) : ImbrieModel.QAStatement P :=
  QR3P.Gen.qaStatement_3Q_topKP P (fun _ => QRCI.iTop) hK ha hj hl hr hops window (topInputsGPg_top h)

end TopKP

/-! ## 3. The ghost-free fork: `qaStatement_3Q_topKPF` at `ι = ⊤` -/

section TopKPF

/-- **`QRGF.TopInputsGPFg` at `ι = ⊤`, without the `inert` field.** -/
structure TopInputsGPFTg (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) : Prop where
  cls : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QRYC.ClsSlotsg Crec P γ (geoIP (F3g Crec P QUConst.qStar) γ QRCI.iTop)
  geo : ∀ γ (hγ : (F3g Crec P QUConst.qStar).InRange γ),
    QRGF.GeoOpenRgF P (geoIP (F3g Crec P QUConst.qStar) γ QRCI.iTop) hγ (QPSpine.ledSpg Crec P γ)
      (QPGhE.zeroClsF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ)
  measRow : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e c h,
    Measurable ((QPGhE.semF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ
      (QPGhE.zeroClsF (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ)).row L e c h)
  strip : ∀ γ, (F3g Crec P QUConst.qStar).InRange γ →
    QRCL.ClsStrip (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ 0 4000
  typeI : (QRSM.TypeISrcg Crec) P

abbrev TopInputsGPFT (P : DisorderLaw) : Prop := TopInputsGPFTg QRPC.ConstRec.new P

/-- The five fields at `ι = ⊤` give `QRGF.TopInputsGPFg` at `ι = fun _ => ⊤`. -/
theorem topInputsGPFg_top {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw}
    (h : TopInputsGPFTg Crec P) : QRGF.TopInputsGPFg Crec P (fun _ => QRCI.iTop) :=
  ⟨h.cls, fun γ _ => inertSelWg_geoIP_top P γ, h.geo, h.measRow, h.strip, h.typeI⟩

/-- **The fork's 3Q top at `ι = ⊤`**: `QRGF.qaStatement_3Q_topKPF` with the `inert` field discharged. -/
theorem qaStatement_3Q_topKPF_top (P : DisorderLaw) {Ka Kj Kl Kr : ℕ} (hK : Ka + Kj + Kl + Kr ≤ 122716)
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
    (h : TopInputsGPFT P) : ImbrieModel.QAStatement P :=
  QRGF.qaStatement_3Q_topKPF P (fun _ => QRCI.iTop) hK ha hj hl hr hops window (topInputsGPFg_top h)

end TopKPF

end QFInrTop
