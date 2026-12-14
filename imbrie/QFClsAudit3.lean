import imbrie.QFClsAsm
import imbrie.QFClsHP
import imbrie.QFClsB4
import imbrie.QFGeoGoalR3
import imbrie.QFInrTopGoalR3

/-! # QFClsAudit3 · cls round 3: the lead's audit (consumer checks of the round-3 leaf; probes at F3g)

QA workflow, lead `cls`, round 3 (2026-12-10), audit call. Log: `QF_CLS_log_r3.md` §6–§8. New file; nothing
existing edited.

**1. Consumer checks.** With the assembly `QFClsAsm.asm` (worker `cls-r3-asm`), the round-3 leaf
`QFClsR3S.SeesQuietStmt` alone gives
* `tailCoverLeaf_of_seesQuietLeaf`: the cls leaf `QFInrTopGoalR1.TailCoverLeaf P` of the common target;
* `cls_field_of_seesQuietLeaf`: the field `cls` of `TopInputsGP` (at `geoIP … (ι γ)`, every `ι`);
* `qaStatement_of_leavesR3GS`: the common target of record `QFGeoGoalR3.qaStatement_of_leavesR3G` (SYNC 04:27) with
  its cls hypothesis `hTail` replaced by `SeesQuietLeaf P`; every other hypothesis verbatim;
* `qaStatement_of_leavesFR3_topS`: the fork's common target `QFInrTopGoalR3.qaStatement_of_leavesFR3_top` (inert
  round 3, pushed 05:10) with `hTail` replaced by `SeesQuietLeaf P`; and three constructor checks (`example`s, §3)
  that the `cls` fields of `QFInrTopGoalR3.TopInputsGPFPr` (input of the fork top with the price field,
  `qaStatement_3Q_topKPF_pr`, every `ι`), `TopInputsGPPrT` and `TopInputsGPFPrT` (at `ι = ⊤`) are exactly what
  `cls_field_of_seesQuietLeaf` gives.

**2. Probe results at the consumer's instance.**
* `host_group_ineq` (probe `cls-r3-hp`): the host principal of a node nested in a connector carries the group-anchor
  inequality in the exact form of `QFClsW9.TailOrGroup15`'s third disjunct, `grade ≤ (78/19)·gMass`, with the group
  `below rootT (q₁ ++ [0])`.
* `blkD_tall_F3g` (probe `cls-r3-b4`): at `F3g`, the run hypotheses of `QFClsB4.blkD_tall_of_not_psProj'`
  (`LegalRunHyp`: `QXFinal.legal_X`; `UnitBox`: first component of `CapFail`) are discharged; what remains for a
  conjugation frame `Tall_n` to be block-diagonal on `K` is `¬psProj` and the two geometric facts `hKQ`, `hhull`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFClsAudit3

/-! ## 1. The cls leaf of round 3 at its consumers -/

section Consumer
open MBL ImbrieModel PX QPT2Cat QXFinal3

/-- **The cls leaf of round 3** at the consumer's instance: `SeesQuietStmt` at `F3g ConstRec.new P qStar`,
`cutYO (2/3)`, `zsQ₀`, for every `γ` in range. -/
abbrev SeesQuietLeaf (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
    QFClsR3S.SeesQuietStmt (F3g QRPC.ConstRec.new P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g QRPC.ConstRec.new P QUConst.qStar) γ (2 / 3))
      (QRL6V2.zsQ₀ QRPC.ConstRec.new P γ)

/-- **The cls leaf of the common target from `SeesQuietStmt` alone** (`AsmStmt` discharged by `QFClsAsm.asm`). -/
theorem tailCoverLeaf_of_seesQuietLeaf (P : DisorderLaw) (hb : SeesQuietLeaf P) :
    QFInrTopGoalR1.TailCoverLeaf P :=
  QFClsR3S.tailCoverLeaf_of_seesQuiet P (QFClsAsm.asm QRPC.ConstRec.new P) hb

/-- **The field `cls` of `TopInputsGP` from `SeesQuietStmt` alone.** -/
theorem cls_field_of_seesQuietLeaf (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hb : SeesQuietLeaf P) :
    ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QRYC.ClsSlotsg QRPC.ConstRec.new P γ (QRGeoKP.geoIP (F3g QRPC.ConstRec.new P QUConst.qStar) γ (ι γ)) :=
  QFClsR3S.cls_field_of_seesQuiet P ι (QFClsAsm.asm QRPC.ConstRec.new P) hb

/-- **The common target of record with the cls leaf of round 3**: `QFGeoGoalR3.qaStatement_of_leavesR3G` with
`hTail : QFInrTopGoalR1.TailCoverLeaf P` replaced by `hSQ : SeesQuietLeaf P`; every other hypothesis verbatim. -/
theorem qaStatement_of_leavesR3GS (P : DisorderLaw) (sp : ℕ → ℝ) (Ld : ℝ → QPGeoFz.Ledg)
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
    -- cls (round 3)
    (hSQ : SeesQuietLeaf P)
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
    -- typeI
    (ht1 : QFT2sGoal.T1PairLeaf P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  QFGeoGoalR3.qaStatement_of_leavesR3G P sp Ld hK ha hj hl hr hops window
    (tailCoverLeaf_of_seesQuietLeaf P hSQ) hLd hG hRow hC hL hR hcC hT hmF ht1 hrad

end Consumer

/-! ## 2. Probe results at the consumer's instance -/

section HostPort
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3
open PP PX.FH CLEx QUCovWeight QPBXTCSel QPBXTCCert QPBXTCCertB QPBXTCCertP QPBXTCCertY QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6 QRM7

/-- **Host port, mass side (probe `cls-r3-hp`), in the consumer's form**: for a non-root node `e₂` strictly inside
a non-root host `e₁` at `[0,0] ++ q₁` whose principal position has a leaf, the group `below rootT (q₁ ++ [0])` carries
the group-anchor inequality of `QFClsW9.TailOrGroup15`: `grade e₂ ≤ (78/19)·gMass`. -/
theorem host_group_ineq {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t)
    (hne : lEvalC τ ≠ 0) {e₁ e₂ : List ℕ × SInfo L × KRow}
    (h₁ : e₁ ∈ tagPF (F3g Crec P QUConst.qStar) γ ω τ) (h₂ : e₂ ∈ tagPF (F3g Crec P QUConst.qStar) γ ω τ)
    (hr₁ : rootInfo τ ≠ some e₁.2.1) (hr₂ : rootInfo τ ≠ some e₂.2.1) (hin : NodeIn e₁.1 e₂.1)
    {q₁ : List ℕ} (hq₁ : e₁.1 = [0, 0] ++ q₁)
    (hleaf : (QUY1Tree.below (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q₁ ++ [0])).Nonempty) :
    (e₂.2.1.grade : ℝ) ≤ 78 / 19 *
      (QFClsW9.gMass (F3g Crec P QUConst.qStar) γ L ω j i
        (QUY1Tree.below (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q₁ ++ [0])) : ℝ) := by
  obtain ⟨⟨y, hy⟩, hlt⟩ := QFClsHP.host_mass_floor (Crec := Crec) P hγ hf hτ hne h₁ h₂ hr₁ hr₂ hin hq₁ hleaf
  rw [QFClsHP.gMass_below_sub (F3g Crec P QUConst.qStar) γ hy]
  have h2 : ((e₂.2.1.grade : ℕ) : ℝ) <
      2 * ((QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q₁ ++ [0]) : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have h0 : (0 : ℝ) ≤
      ((QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q₁ ++ [0]) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  linarith

end HostPort

section Conj
open MBL ImbrieModel PX PX.RS PX.RP PX.PW QPBXW QPBXT QPBXTC QFClsPin QPRun QPT2Cover QPT2Code QRM7
  QXFinal3

/-- **Conjugation frames at F3g (probe `cls-r3-b4`), run hypotheses discharged**: on a capped shell, if the node
`σ` is not projected-prebirth, the conjugating unitary `Tall_n` of every step `n` with `σ.clock ≤ n < j` is
block-diagonal on every site set `K` inside the key box whose sites project into the node's projected hull (slack
`s`). `LegalRunHyp` is `QXFinal.legal_X`; `UnitBox` is the first component of `CapFail`. -/
theorem blkD_tall_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx)
    (hf : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) (τ : CLEx L) (σ : SInfo L) (K : Finset (Fin L))
    (hKQ : ∀ y ∈ K, QPBXTCCls.InIv (QIv (key (F3g Crec P QUConst.qStar) γ ω L j i)) ((y : ℕ) : ℤ))
    (hhull : ∀ y ∈ K, ∃ x₁ x₂ : ℤ, QPBXTCCls.FootN σ x₁ ∧ QPBXTCCls.FootN σ x₂ ∧
      piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) x₁ ≤
        piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((y : ℕ) : ℤ) + ((F3g Crec P QUConst.qStar).P γ).s ∧
      piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) ((y : ℕ) : ℤ) ≤
        piS (QUY1Tree.rootCell (St (F3g Crec P QUConst.qStar) γ ω L j))
          (repF (F3g Crec P QUConst.qStar) γ L ω j i) x₂ + ((F3g Crec P QUConst.qStar).P γ).s)
    (hnp : ¬ psProj (F3g Crec P QUConst.qStar) γ L ω j i t τ σ) :
    ∀ n, σ.clock ≤ n → n < j →
      BlkD K (((safeDataZ ((F3g Crec P QUConst.qStar).Pr γ ω) (F3g Crec P QUConst.qStar).par
        ((F3g Crec P QUConst.qStar).D L) ((F3g Crec P QUConst.qStar).gate γ ω L)
        ((F3g Crec P QUConst.qStar).runAt γ ω L n).1 ((F3g Crec P QUConst.qStar).runAt γ ω L n).2).Tall :
          Matrix.unitaryGroup (Config L) ℂ) : Op L) :=
  QFClsB4.blkD_tall_of_not_psProj' (F3g Crec P QUConst.qStar) γ (QXFinal.legal_X P.densityBound hγ) L ω hf.1 j i
    t τ σ K hKQ hhull hnp

end Conj

/-! ## 3. The fork tops of the inert lead's round 3 (`QFInrTopGoalR3`, pushed 05:10) -/

section ForkTops
open MBL ImbrieModel PX QPT2Cat QXFinal3

/-- **The fork's common target with the cls leaf of round 3**: `QFInrTopGoalR3.qaStatement_of_leavesFR3_top` with
`hTail : QFInrTopGoalR1.TailCoverLeaf P` replaced by `hSQ : SeesQuietLeaf P`; every other hypothesis verbatim. -/
theorem qaStatement_of_leavesFR3_topS (P : DisorderLaw)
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
    (hSQ : SeesQuietLeaf P)
    (hGeoF : QFInrTopGoal.GeoFLeaf P (fun _ => QRCI.iTop)) (hStripF : QFInrTopGoal.ClsStripLeaf P)
    (ht1 : QFT2sGoal.T1PairLeaf P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  QFInrTopGoalR3.qaStatement_of_leavesFR3_top P hK ha hj hl hr hops window (tailCoverLeaf_of_seesQuietLeaf P hSQ)
    hGeoF hStripF ht1 hrad

/-- Check: the `cls` field of `QFInrTopGoalR3.TopInputsGPFPr ConstRec.new P ι` (the input of the fork top with the
price field, `QFInrTopGoalR3.qaStatement_3Q_topKPF_pr`) is exactly `cls_field_of_seesQuietLeaf P ι hb`: the
constructor accepts it, the other five fields left abstract. -/
example (P : DisorderLaw) (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) (hb : SeesQuietLeaf P) :=
  QFInrTopGoalR3.TopInputsGPFPr.mk (Crec := QRPC.ConstRec.new) (P := P) (ι := ι) (cls_field_of_seesQuietLeaf P ι hb)

/-- Check: the same for the two price structures at `ι = ⊤` (`TopInputsGPPrT`, `TopInputsGPFPrT`). -/
example (P : DisorderLaw) (hb : SeesQuietLeaf P) :=
  QFInrTopGoalR3.TopInputsGPPrT.mk (P := P) (cls_field_of_seesQuietLeaf P (fun _ => QRCI.iTop) hb)

example (P : DisorderLaw) (hb : SeesQuietLeaf P) :=
  QFInrTopGoalR3.TopInputsGPFPrT.mk (P := P) (cls_field_of_seesQuietLeaf P (fun _ => QRCI.iTop) hb)

end ForkTops

end QFClsAudit3
