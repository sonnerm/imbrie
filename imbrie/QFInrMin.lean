import imbrie.QFInrTopGoal
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTCStopRule
import imbrie.QPBXTermsC
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QRGeoKP
import imbrie.QXFinal3

/-! # QFInrMin · M10 at the least inert predicate `ιY` ("the record is one of Y's")

QA workflow 2026-12-10, inert lead (M10 + final assembly), round 1. Log: `imbrie/QF_INR_log.md` §9.
New file; nothing existing edited.

The inert predicate `ι` of the two tops is read in two places only:
* positively, in the `inert` field `QRYS.InertSelWg`: `G.inert c h b` is ASKED at Y's records only (pivot rule
  `fun _ => true`, keep `selY cls`, at a nonzero surviving term of a capped shell), for their rows `h` and the
  non-`BoxOK` births `b` before `h.t` (`QRNV.YInertSel`);
* negatively, through `ReadCov ⊆ AdmP`, a HYPOTHESIS of every `ι`-dependent `geo` leaf, which are `AllRec`
  statements over EVERY pivot rule `pv` and EVERY `keep`.

So the predicate `ιY` below ("the record is Y's record at some capped shell"; it reads neither the row nor the
birth) makes the `inert` field hold by its witness (`inertSelWg_iY`), and the `geo` leaves at `ιY` are WEAKER than at
`⊤`: `ReadCov` at `ιY` says that every non-pivot birth read below a row's clock sits in one of Y's records, so a leaf
at `ιY` is vacuous at every other record that has such a birth. Proved here:
* `admP_top_of`: `AdmP (geoIP F γ ι) → AdmP (geoIP F γ ⊤)` (any `ι`);
* `zoneJ5Leaf_anti`, `guardAsgLeaf_anti`, `restLeafs_anti`: each `ι`-dependent open leaf of the
  common target at `⊤` gives the same leaf at every `ι`;
* **`qaStatement_of_leaves_iY`**, **`qaStatement_of_leavesF_iY`**: the common target at `ιY`, no inert hypothesis;
  by the lemmas above its hypotheses follow from those of `QFInrTopGoal.qaStatement_of_leaves_top` (the fork form takes `GeoFLeaf` at `ιY` as a hypothesis).

`ιY` is the least predicate the `inert` field can be proved for, up to the classes `cls` that fail `YSlotsR` (it
quantifies over every `cls`). It does not make the open `geo` leaves true; it only removes the records Y never
produces (other `pv`, other `keep`) from what they must cover.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXTC CLEx
open QPBXTCLink QPBXTCStop QPBXTCCertP QXFinal3
open QPBXTCCert QPBXTCCertYC
open QRGeoKP

namespace QFInrMin

/-! ## 1. `ιY` and the inert field -/

section IY
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)

/-- **`ιY`**: the record is Y's record (pivot rule `true`, keep `selY cls`) at a nonzero surviving term of a capped
shell of `F3g Crec P qStar`, for some Y class `cls`. It reads neither the row nor the birth. -/
def iY (γ : ℝ) : T2Class → KRow → PX.FH.BirthRec → Prop := fun c _ _ =>
  ∃ (cls : YClassR (F3g Crec P QUConst.qStar) γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx),
    CapFail (F3g Crec P QUConst.qStar) γ L ω j i t ∧
    ∃ τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t,
      lEvalC τ ≠ 0 ∧
      c = recC (F3g Crec P QUConst.qStar) γ L ω j i (fun _ => true)
        (selY (F3g Crec P QUConst.qStar) γ (QPBXY.kTg Crec) cls L ω j i t τ) τ

/-- **M10 at `ιY`**: the `inert` field of both tops holds at `ι = ιY` (the witness is the record itself). -/
theorem inertSelWg_iY (γ : ℝ) :
    (QRYS.InertSelWg Crec) P γ (geoIP (F3g Crec P QUConst.qStar) γ (iY Crec P γ)) := by
  unfold QRYS.InertSelWg QRNV.YInertSel
  intro cls _ L ω j i t hf τ hτ hne _ _ _ _ _ _
  exact ⟨cls, L, ω, j, i, t, hf, τ, hτ, hne, rfl⟩

end IY

/-! ## 2. The `ι`-dependent leaves are antitone: `⊤` gives every `ι` -/

/-- `AdmP` at any `ι` gives `AdmP` at `⊤` (`geoIP` changes only the `inert` field). -/
theorem admP_top_of {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    {C : I1BRun.Consts} {dstar : ℝ} (ι : T2Class → KRow → PX.FH.BirthRec → Prop)
    {Pl : Plan T F γ L e n c C dstar} (h : AdmP (geoIP F γ ι) Pl) : AdmP (geoIP F γ QRCI.iTop) Pl :=
  ⟨h.1, QFInrTop.readCov_geoIP_top F γ c⟩

section Anti
variable {P : DisorderLaw}

theorem zoneJ5Leaf_anti (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (h : QFInrTopGoal.ZoneJ5Leaf P (fun _ => QRCI.iTop)) : QFInrTopGoal.ZoneJ5Leaf P ι :=
  fun γ hγ L ω j i t hf pv τ hτ hne keep Pl hA v bv hv b hb hbt hsub =>
    h γ hγ L ω j i t hf pv τ hτ hne keep Pl (admP_top_of (ι γ) hA) v bv hv b hb hbt hsub

theorem guardAsgLeaf_anti (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (h : QFInrTopGoal.GuardAsgLeaf P (fun _ => QRCI.iTop)) : QFInrTopGoal.GuardAsgLeaf P ι :=
  fun γ hγ L ω j i t hf pv τ hτ hne keep Pl hA v bv hv b hb hbt hsub =>
    h γ hγ L ω j i t hf pv τ hτ hne keep Pl (admP_top_of (ι γ) hA) v bv hv b hb hbt hsub

theorem restLeafs_anti (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (sp : ℕ → ℝ)
    (h : QFInrTopGoal.RestLeafs P (fun _ => QRCI.iTop) sp) : QFInrTopGoal.RestLeafs P ι sp :=
  fun γ hγ L ω j i t hf pv τ hτ hne keep Pl hA v o ho =>
    h γ hγ L ω j i t hf pv τ hτ hne keep Pl (admP_top_of (ι γ) hA) v o ho

end Anti

/-! ## 3. The common target at `ιY` -/

/-- **The common target at `ιY`** (route C): no inert hypothesis; the three `ι`-dependent geo leaves at `ιY`
(implied by the same leaves at `⊤`: `zoneJ5Leaf_anti`, `guardAsgLeaf_anti`, `restLeafs_anti`). -/
theorem qaStatement_of_leaves_iY (P : DisorderLaw) (sp : ℕ → ℝ)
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
    (hTail : QFInrTopGoal.TailLeaf P)
    (hCollar : QFInrTopGoal.CollarPtLeaf P)
    (hZoneJ5 : QFInrTopGoal.ZoneJ5Leaf P (iY QRPC.ConstRec.new P))
    (hGuardAsg : QFInrTopGoal.GuardAsgLeaf P (iY QRPC.ConstRec.new P))
    (hRest : QFInrTopGoal.RestLeafs P (iY QRPC.ConstRec.new P) sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hTypeI : QFInrTopGoal.TypeILeaf P) :
    ImbrieModel.QAStatement P :=
  QFInrTopGoal.qaStatement_of_leaves P (iY QRPC.ConstRec.new P) sp hK ha hj hl hr hops window hTail
    (fun γ _ => inertSelWg_iY QRPC.ConstRec.new P γ) hCollar hZoneJ5 hGuardAsg hRest hStrip hTypeI

/-- **The common target on the fork at `ιY`**: no inert hypothesis; `GeoFLeaf` at `ιY`. -/
theorem qaStatement_of_leavesF_iY (P : DisorderLaw)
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
    (hTail : QFInrTopGoal.TailLeaf P)
    (hGeoF : QFInrTopGoal.GeoFLeaf P (iY QRPC.ConstRec.new P)) (hMeas : QFInrTopGoal.MeasRowLeaf P)
    (hStripF : QFInrTopGoal.ClsStripLeaf P) (hTypeI : QFInrTopGoal.TypeILeaf P) :
    ImbrieModel.QAStatement P :=
  QFInrTopGoal.qaStatement_of_leavesF P (iY QRPC.ConstRec.new P) hK ha hj hl hr hops window hTail
    (fun γ _ => inertSelWg_iY QRPC.ConstRec.new P γ) hGeoF hMeas hStripF hTypeI

/-- **Consumer check**: the `_iY` target is implied by the `_top` target's leaf hypotheses (route C). -/
theorem qaStatement_of_leaves_iY_of_top (P : DisorderLaw) (sp : ℕ → ℝ)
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
    (hTail : QFInrTopGoal.TailLeaf P)
    (hCollar : QFInrTopGoal.CollarPtLeaf P)
    (hZoneJ5 : QFInrTopGoal.ZoneJ5Leaf P (fun _ => QRCI.iTop))
    (hGuardAsg : QFInrTopGoal.GuardAsgLeaf P (fun _ => QRCI.iTop))
    (hRest : QFInrTopGoal.RestLeafs P (fun _ => QRCI.iTop) sp)
    (hStrip : QFInrTopGoal.StripLeaf P)
    (hTypeI : QFInrTopGoal.TypeILeaf P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_leaves_iY P sp hK ha hj hl hr hops window hTail hCollar
    (zoneJ5Leaf_anti _ hZoneJ5) (guardAsgLeaf_anti _ hGuardAsg) (restLeafs_anti _ sp hRest) hStrip hTypeI

end QFInrMin
