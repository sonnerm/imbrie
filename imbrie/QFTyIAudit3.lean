import imbrie.QFTyICns
import imbrie.QFTyIChn
import imbrie.QFTyIClk
import imbrie.QFTyIDr
import imbrie.QFTyIS2
import imbrie.QFTyIFre
import imbrie.QFTyIFreEnd
import imbrie.QFTyICore
import imbrie.QFGeoGoalR3
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QFGeoS2TDef
import imbrie.QPD4Wit
import imbrie.QPFRow
import imbrie.QPFRowGenSens
import imbrie.QPFRowI
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPS2JRun
import imbrie.QPT1Price
import imbrie.QRS4F
import imbrie.QUGCbStmt
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QXFinal3

/-! # QFTyIAudit3 · Type I, round 3 (lead audit): consumer checks of the workers' results

Log: `imbrie/QF_TYI_log_r3.md` (§8 onwards). New file; nothing existing is edited.

* §1 **`priceIg_of_leavesR3`**: the top's field `PriceIg` from Type I's T1 leaves, targets A, B, C being closed
  (`QFTyICns.priceOfT1W`, `QFTyIChn.t1WOfAt`, `QFTyIClk.atOfLeaves` plugged into `QFTyIR3.priceIg_of_targets`).
  (Its variants with geo's strip and with round 2's formal leaf, and `extC_of_stripNeed` / `extC_of_three` (M3 on
  `Dr''` from the strip need), were unused and moved to `imbrie_attic/_removed_decls/QFTyIAudit3.lean`.)
* §2 at `QRPC.ConstRec.new`: `stripNeedC_of_three` (the strip need from the three point leaves of the common target)
  and **`qaStatement_of_leavesR3T`**: the common target of record `QFGeoGoalR3.qaStatement_of_leavesR3G` with Type I's
  hypothesis `ht1 : QFT2sGoal.T1PairLeaf P` replaced by `hf : QFTyIR3.FormLeafC QRPC.ConstRec.new P` (every other
  hypothesis verbatim).
* §3 **`freeDisjunct_R3`**: the free-row disjunct of `RadDLeaf` at one canonical later-clock row with `ext` from the
  strip need (D), `hsens` from `S2ResT` at the radial pairs of `D*` (E, `QFTyIS2.hsens_free_radial`), `hend` from
  `CollarOpIng` and `RelModGC` (F2, `QFTyIFreEnd.hend_of_collar`), `hJ0` proved; the three pieces meet at ONE call of
  `QFTyIFre.freeDisjunct_of_leaves` with `Jf = 16·1813(1+C) ε^{160 P_b}` and `Mf = QRRA.MfAC θ`.
* §4 `coreDisjunct_R3`: the core-row disjunct (`QFTyICore.coreDisjunct_of_own`) with its input `hF` discharged by
  the strip need (D, `QFTyIR3b.hF_of_extC`); every other input verbatim.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFTyIAudit3

open MBL ImbrieModel QPT1Price QPRLK QXFinal3 QPD4

/-! ## 1. The T1 side of Type I after round 3 -/

section T1
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **Type I's price from its T1 leaves** (targets A, B, C closed): the strip need, the formal leaf and `RadDLeaf`. -/
theorem priceIg_of_leavesR3 {P : DisorderLaw} (hs : QFTyIR3.StripNeedC Crec P) (hf : QFTyIR3.FormLeafC Crec P)
    (hrad : QFTyITop.RadDLeaf Crec P) : QFTyIAudit2Q.PriceIg Crec P :=
  QFTyIR3.priceIg_of_targets (QFTyICns.priceOfT1W P) (QFTyIChn.t1WOfAt P) (QFTyIClk.atOfLeaves P) hs hf hrad

end T1

/-! ## 2. The common target with Type I's leaves of round 3 -/

section Goal
variable (P : DisorderLaw)

/-- **Type I's strip need from the three point leaves of the common target** (keys `KQ`; `(T3g …).fp` is
`qStar.par1` by `rfl`). -/
theorem stripNeedC_of_three (hC : QFT2sGoal.CoreLeafKQ P) (hL : QFT2sGoal.PadLeafKQ P .L)
    (hR : QFT2sGoal.PadLeafKQ P .R) : QFTyIR3.StripNeedC QRPC.ConstRec.new P :=
  QFTyIR3.stripNeedC_of_SQ fun γ hγ =>
    QFT2sAuditR2.collarStripPtSQ_of_three QRPC.ConstRec.new hγ (hC γ hγ) (hL γ hγ) (hR γ hγ)

/-- **COMMON TARGET with Type I's leaves of round 3.** `QFGeoGoalR3.qaStatement_of_leavesR3G` with Type I's
hypothesis `ht1 : QFT2sGoal.T1PairLeaf P` replaced by the formal leaf `hf : QFTyIR3.FormLeafC QRPC.ConstRec.new P`
(the strip Type I needs comes from the three point leaves `hC`, `hL`, `hR` already named); every other hypothesis
verbatim. Type I's leaves here: `FormLeafC` and `RadDLeaf`. -/
theorem qaStatement_of_leavesR3T (sp : ℕ → ℝ) (Ld : ℝ → QPGeoFz.Ledg)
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
    -- geo: the clocked gauge-side facts and the row leaves, at the spread `sp` and the ledger `Ld`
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
    -- collar strip (geo, t2s completed half, Type I): the three point leaves at the keys `KQ`
    (hC : QFT2sGoal.CoreLeafKQ P) (hL : QFT2sGoal.PadLeafKQ P .L) (hR : QFT2sGoal.PadLeafKQ P .R)
    -- t2s: class core, gap tests below the clock at the class point, formal comparisons
    (hcC : QFT2sGoal.ClsCoreLeaf P)
    (hT : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsTestsStmt QRPC.ConstRec.new P QUConst.qStar γ)
    (hmF : ∀ s γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsPadCmpF s (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ
        0 4000)
    -- typeI: the formal collar leaf at canonical principal witnesses, and the row radii
    (hf : QFTyIR3.FormLeafC QRPC.ConstRec.new P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  have ht : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QULt.ClsStepB (T3g QRPC.ConstRec.new P QUConst.qStar) (F3g QRPC.ConstRec.new P QUConst.qStar) γ 0 4000 :=
    QFT2sAuditR3.t2s_of_pt QRPC.ConstRec.new P QUConst.qStar hcC
      (fun s γ hγ => match s with
        | .L => hL γ hγ
        | .R => hR γ hγ) hT hmF
  QFTyIAudit2Q.qaStatement_3Q_topKP_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    (QFT2sGoal.topInputsGPPr_of_leaves P (fun _ => QRCI.iTop) (fun _ => (-1 : ℝ)) hTail
      (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ)
      (QFGeoGoalR3.restLeafs_neg_of_rowRecP P (fun _ => QRCI.iTop) sp Ld
        (fun γ hγ => QFT2sAuditR2.collarStripPtS_of_SQ QRPC.ConstRec.new
          (QFT2sAuditR2.collarStripPtSQ_of_three QRPC.ConstRec.new hγ (hC γ hγ) (hL γ hγ) (hR γ hγ)))
        ht hLd hG hRow) hC hL hR ht
      (priceIg_of_leavesR3 (stripNeedC_of_three P hC hL hR) hf hrad))

end Goal

/-! ## 3. The free-row disjunct: D, E and F2 at one call -/

section Free
open QUO2aRun QUO2a QPFRow QPFRowGen QPS2 QFGeoS2TDef QRS4F
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The free-row disjunct of `RadDLeaf` at one canonical later-clock row, with the round-3 pieces plugged in**:
`ext` from the strip need (target D), `hsens` from `S2ResT` at the radial pairs of `D*` (task E), `hend` from
`QRD7.CollarOpIng` and `RelModGC` (task F2), `hJ0` proved. The weights are forced: `Jf = 16·1813(1+C) ε^{160 P_b}`
(E) and `Mf = QRRA.MfAC θ` (F2), and `hprod` is stated with exactly these. -/
theorem freeDisjunct_R3 {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (h0 : jOf (F3g Crec P QUConst.qStar).par e ≠ 0)
    -- M3 (target D): Type I's strip need
    (hs : QFTyIR3.StripNeedC Crec P)
    -- the step lemma and the site
    (hS : ExcStepLemma) {d : Fin L} (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (ha : |QUPreAe.aOf r.1 d| = 2) {βf : ℝ}
    -- P5 (task E): the repaired S2 residual at the radial pairs of `D*`
    {C ε Γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ))
    (Pf : Bix → ℕ) (φ : Bix → Fin L → ℝ) (θP θS : ℕ → ℝ) (hθP : ∀ k, 0 ≤ θP k) (hθS : ∀ k, 0 ≤ θS k)
    (hsum : ∑ k ∈ Finset.range (rowI (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).clock,
      thetaPS θP θS k ≤ 1 / 2)
    (hS2 : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ, 0 < u →
      SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      S2ResT (QRRA.routeAC (rowI (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) (fun _ _ => id) x
        (SLPolar.dil {QUT1Zero.kOf e d hd} u x) C ε Γ Pf φ θP θS)
    -- P6 (task F2): the completed collar clause and the relative modulus of the gauge run
    (hcol : (QRD7.CollarOpIng Crec) P QUConst.qStar QUConst.qStar.par1 γ)
    (θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → (e : CD.Key) → coords e → ℝ)
    (hrel : AtRows (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ fun L e n r => ∀ S,
      QRRA.RelModGC (rowI (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (relP (rowI (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S) S (θ L e n r · e))
    -- products (P7) at the forced weights, gauge, pair, closure
    (Nf : Bix → coords e → ℝ)
    (hprod : ∀ b ∈ Ix (F3g Crec P QUConst.qStar)
        (routeB (F3g Crec P QUConst.qStar) γ
          (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r,
      ∀ y ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ ({QUT1Zero.kOf e d hd} : Finset (coords e)),
      16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ)) * QRRA.MfAC θ L e n r b y c ≤ Nf b c)
    (hgy : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ, 0 < u →
      SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈
        QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      QUT1Ref.Fe (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
          (SLPolar.dil {QUT1Zero.kOf e d hd} u x) =
        PhiRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
          (routeB (F3g Crec P QUConst.qStar) γ
            (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r
          (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x
            (SLPolar.dil {QUT1Zero.kOf e d hd} u x)))
    (hgx : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QUT1Ref.Fe (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 x =
        PhiRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
          (routeB (F3g Crec P QUConst.qStar) γ
            (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r x
          (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x x))
    (hpair : ∀ x ∈ QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r, ∀ u : ℝ, 0 < u →
      SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈
        QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r →
      PhiRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
          (routeB (F3g Crec P QUConst.qStar) γ
            (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r
          (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
            (routeB (F3g Crec P QUConst.qStar) γ
              (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e n r x x) =
        QUP4.Psi (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
          (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) L e n r x
          (SLPolar.dil {QUT1Zero.kOf e d hd} u x) ∧
      ExcIn (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
        (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) L e n r d (QUT1Zero.kOf e d hd) βf x
        (SLPolar.dil {QUT1Zero.kOf e d hd} u x))
    (hclos : βf + ∑ b ∈ Ix (F3g Crec P QUConst.qStar)
        (routeB (F3g Crec P QUConst.qStar) γ
          (QUO2b.pvA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)) L e r,
      Nf b (QUT1Zero.kOf e d hd) ≤ 2 / 5) :
    Nonempty (QCPair.FreeRowRad e
      (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) :=
  QFTyIFre.freeDisjunct_of_leaves hγ hr h0 (QFTyIDr.extC_of_strip P hs) hS hd ha
    (fun b _ => 16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ))) (QRRA.MfAC θ L e n r) Nf
    (fun b _ y _ => mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith)))
      (Real.rpow_nonneg hε.le _))
    hprod hgy hgx hpair
    (QFTyIS2.hsens_free_radial (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ hC hε hε1 hΓ0 hΓ hd Pf φ θP θS
      hθP hθS hsum hS2)
    (QFTyIFreEnd.hend_of_collar hγ hcol θ hrel (hr.mono (rowBaseC_sub _ _ _ _ _ _ _)) h0 hd
      (QCDom.dStar_sub _ _ _ _ _ _ _))
    hclos

end Free

/-! ## 4. The core-row disjunct with `hF` from the strip need -/

section Core
open PX.RS
open QPRLT1 QUO2aRun I1OpStep I1OpRun
open QUGCbStmt
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **The core-row disjunct of `RadDLeaf` with `hF` from the strip need** (target D; `QFTyIR3b.hF_of_extC` on
`D* ⊆ Dr''`): `QFTyICore.coreDisjunct_of_own` with every other input verbatim. -/
theorem coreDisjunct_R3 {P : DisorderLaw} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hγ : (QXFinal3.F3g Crec P QUConst.qStar).InRange γ)
    (hneC : (QPD4.rowBaseC'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty)
    (hs : QFTyIR3.StripNeedC Crec P)
    (M : QUDRBirth.CoreM4 (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))
    (T : Bix → Prop) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m : ℕ) (βF β₁ βFT β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N N₂ : Bix → coords e → ℝ} {wL : Bix → ℝ} (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hk : k < jOf (QXFinal3.F3g Crec P QUConst.qStar).par e)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.1.2.2.1 : Config L) i = labL r.1.2.2.2 i)
    (hBS : clip L (tB τ₀) ⊆ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2)
    (huv' : (labL r.1.2.2.1 : Config L) ≠ labL r.1.2.2.2)
    (hTT : ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ j q', Tested (QXFinal3.F3g Crec P QUConst.qStar) γ L e r.1 y j q' → T (j, q'))
    (hlam : ∀ x ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      QPDR.eigΛ M.K M.ia M.ib x =
      QUCore.lamD (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1
        (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e x) (fun _ _ => false) x k τ₀)
    (hHP : QRS4C.SampHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) m βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hTR : QRS4C.SampTR (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ m βFT)
    (hlamS : QRRR.LamSensHP (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 T
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) M.S
      (ownAt (QXFinal3.F3g Crec P QUConst.qStar) γ L e) (fun _ _ => false) τ₀ I d wL)
    (hwL : ∀ b ∈ I, 0 ≤ wL b)
    (hprod₂ : ∀ b ∈ I, ∀ y ∈ QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ c ∈ M.S, (4 * W * ε ^ (us * (Pf b : ℝ)) + wL b) * Me b y c ≤ N₂ b c)
    (hclos₂ : ∀ c ∈ M.S, βFT c + ∑ b ∈ I, N₂ b c ≤ β₂ c)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3g Crec P QUConst.qStar).P γ).ε ^
        ((QXFinal3.F3g Crec P QUConst.qStar).bp.κB * M.m)) :
    Nonempty (QCPair.CoreRowRad (QXFinal3.F3g Crec P QUConst.qStar) γ e n
      (QCDom.DStar (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (Fr'' (QXFinal3.F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) :=
  QFTyICore.coreDisjunct_of_own hγ hneC M T τ₀ m βF β₁ βFT β₂ hW hε hk huv hBS huv' hTT
    (QFTyIR3b.hF_of_extC (QFTyIDr.extC_of_strip P hs) hγ hneC (QCDom.dStar_sub _ _ _ _ _ _ _))
    hlam hHP hinv hd hend hprod hclos hTR hlamS hwL hprod₂ hclos₂ β_nonneg budget

end Core

end QFTyIAudit3
