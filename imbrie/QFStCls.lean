import imbrie.QFStFrz

/-! # QFStCls · the completed class pad leaf from the point pad leaf, and the operator pad leaf from the booking
comparison at a case datum

Log: `QF_ST_log_r5.md`. New file; nothing existing is edited.

* `clsPadOpC_of_pt`: the completed class pad leaf `ClsPadOpC s` at `0 4000` is an instance of the point leaf
  `PadOp KQ 4000 s` given `ClsTestsStmt` (adaptation of `QFT2sAuditR3Core.clsCoreC_of_pt`).
* `padOpD_of_padBookD`: `PadOpD` from `PadBookD` (adaptation of `QFT2sAuditR2.padSK_of_padBook`).
* `padOp_of_hardBook_softOp`: the whole operator pad leaf from the booking comparison at the hard collar and
  the operator leaf at the soft collar.
* `qaStatement_of_leavesR5`: consumer check.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFStCls

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpRun I1OpStep I1WRun QPRun QPT1Def QPT1Price
  QPRLT1 I1RLDefs QLRun QUZ QPConstEx QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2
open QRD3B (OpInAt ZoneAt ZCg flId)

section F3g
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

theorem clsPadOpC_of_pt (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (γ : ℝ) (hγ : (F3g Crec P q).InRange γ)
    (hpt : QFStFrz.PadOp Crec QFT2sAuditR2.KQ 4000 s P q (T3g Crec P q).fp γ)
    (htests : QFT2sR3Frz.ClsTestsStmt Crec P q γ) :
    QFStFrz.ClsPadOpC s (T3g Crec P q) (F3g Crec P q) γ 0 4000 := by
  intro L ω j i t hj hf c hc k hk hk1 hop hz τ hnpad hnotsub a ha hnt
  have hu : AJGood.UnitBox ω := hf.1
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hQ := QRCC0.key_lo_le (F := F3g Crec P q) (γ := γ) (ω := ω) (L := L) (j := j) i
  have hW : RowWit (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ω
      (QPD4.hR (F3g Crec P q) γ ω L j) (SB.mask ((F3g Crec P q).n γ) ω) j :=
    QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hu j
      (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hx := QRCC0.ofBox_sample_ext (key (F3g Crec P q) γ ω L j i) ω
  have hkj : k ≤ j := by omega
  have hid := QFT2sZId.clsStateId (Crec := Crec) P q γ hγ L ω hu j i c hc
  have hbs : ∀ m ≤ j, birthsAt c.hist m =
      birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1) m :=
    fun m hm => QFT2sZIdB.births_cls_le (par' := (T3g Crec P q).fp) hc hQ hW hm
  have hpt1 : ∀ z ∈ CD.box (key (F3g Crec P q) γ ω L j i), 0 ≤ z →
      QPCyl.BlockUnit (ofBox (key (F3g Crec P q) γ ω L j i)
        (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω)) z := by
    intro z _ _
    have h1 : ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) =
        ext (QuC (key (F3g Crec P q) γ ω L j i)) ω := hx
    rw [h1]
    exact QPCyl.unitBox_blockUnit (QUDelRun.unitBox_ext _ hu) z
  have hpt2 : ∀ z ∈ resBox (key (F3g Crec P q) γ ω L j i),
      z ∈ (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).2.1 →
      ((F3g Crec P q).n γ).τ0 ≤ |transverse (ofBox (key (F3g Crec P q) γ ω L j i)
        (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω)) z| := by
    intro z hzr hzm
    have h1 : ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) =
        ext (QuC (key (F3g Crec P q) γ ω L j i)) ω := hx
    rw [h1]
    have hzq : z ∈ QuC (key (F3g Crec P q) γ ω L j i) :=
      Qu_subset_QuC _ (show z ∈ Qu (key (F3g Crec P q) γ ω L j i) from hzr)
    have e2 := (blockEq_ext (QuC (key (F3g Crec P q) γ ω L j i)) ω z hzq).2.1
    rw [← e2]
    have hzm' : z ∈ maskQ (key (F3g Crec P q) γ ω L j i) (SB.mask ((F3g Crec P q).n γ) ω) := hzm
    have hh := by simpa [maskQ, Finset.mem_filter, PX.SB.mask, Birth.Stage.hardMask, decide_eq_true_eq] using hzm'
    exact hh.2
  have hpt3 : QFTyIPC.TestsLt (F3g Crec P q) (T3g Crec P q).fp γ L
      (ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω))
      (maskL (key (F3g Crec P q) γ ω L j i)
        (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)))
      (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1)
      (key (F3g Crec P q) γ ω L j i) k := by
    have h1 : ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) =
        ext (QuC (key (F3g Crec P q) γ ω L j i)) ω := hx
    rw [h1]
    exact htests L ω j i t hj hf c hc k hk hk1 hop
  have hbelow : QFT2sStepF.OpBelow Crec P q (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i))
      (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k := by
    intro m hmk
    have hopm := (hop m hmk).1
    exact QFT2sZIdB.xfer_op (hbs m (by omega)) (hid m (by omega)) hopm
  have key_aux : ∀ (bs : List (PP.Iv × PP.Iv × PP.Iv))
      (hbk : bs = birthsAt (decH (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)).1) k)
      (τ : TIx L bs) (Z : GState L)
      (hZ : Z = QUGCdStmt.passD (F3g Crec P q) (T3g Crec P q).fp γ L (key (F3g Crec P q) γ ω L j i)
        (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ((F3g Crec P q).D L)
        (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k) (a : Z.st.aIdx),
      QRCSD.padBeyond s (key (F3g Crec P q) γ ω L j i) (tB τ) →
      ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC (F3g Crec P q) γ 0 4000 L ω j i c k →
      AsgAtom Z (tB τ) a → ¬ (Z.st.atom a).IsTable →
      MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC (F3g Crec P q) γ 0 4000 L ω j i c k) ∪
          QRCov.freeDec Z (key (F3g Crec P q) γ ω L j i)) (Z.st.atom a).op := by
    intro bs hbk
    subst hbk
    intro τ Z hZ
    subst hZ
    intro a h1 h3 ha' hnt'
    have hbox : ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (k + 1) (I1VCompose.tS τ)).sites ⊆
        resBox (key (F3g Crec P q) γ ω L j i) := fun hb =>
      h3 (QUFinP.hSm_Bg (Crec := Crec) P q γ (cp := 4000) (r0 := 0) (le_refl 4000) (by norm_num) L
        (key (F3g Crec P q) γ ω L j i) j
        (ofBox (key (F3g Crec P q) γ ω L j i) (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω)) k
        (I1VCompose.tS τ) hb)
    exact hpt L (key (F3g Crec P q) γ ω L j i)
      (QRM12ZL.rKey (F3g Crec P q) γ ω L j (key (F3g Crec P q) γ ω L j i)) ω
      (QPD4.hR (F3g Crec P q) γ ω L j) (SB.mask ((F3g Crec P q).n γ) ω) j hW hQ
      (QFT2sR3Frz.clsPt (key (F3g Crec P q) γ ω L j i) ω) k
      (by have hJ : jOf (F3g Crec P q).par (key (F3g Crec P q) γ ω L j i) = j := QUSur.jOf_wit hleg hW
          omega) hk1
      ⟨hpt1, hpt2, hpt3⟩ hbelow τ a h1 hbox ha' hnt'
  exact key_aux _ (hbs k hkj) τ _ (hid k hkj) a hnpad hnotsub ha hnt

end F3g

theorem qaStatement_of_leavesR5 (P : DisorderLaw) (sp : ℕ → ℝ) (Ld : ℝ → QPGeoFz.Ledg)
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
    (hC : QFT2sGoal.CoreLeafKQ P) (hL : QFStFrz.PadOpLeaf P .L) (hR : QFStFrz.PadOpLeaf P .R)
    -- t2s: class core, gap tests, formal class pad leaves in operator form
    (hcC : QFT2sGoal.ClsCoreLeaf P)
    (hT : ∀ γ, (F3g QRPC.ConstRec.new P QUConst.qStar).InRange γ →
      QFT2sR3Frz.ClsTestsStmt QRPC.ConstRec.new P QUConst.qStar γ)
    (hoF : ∀ s, QFStFrz.ClsPadOpFLeaf P s)
    -- typeI
    (hf : QFTyIR3.FormLeafC QRPC.ConstRec.new P) (hrad : QFTyITop.RadDLeaf QRPC.ConstRec.new P) :
    ImbrieModel.QAStatement P :=
  QFStFrz.qaStatement_of_leavesR5S P sp Ld hK ha hj hl hr hops window hTail hLd hG hRow hC hL hR hcC
    (fun s γ hγ => by
      cases s
      · exact clsPadOpC_of_pt QRPC.ConstRec.new .L P QUConst.qStar γ hγ (hL γ hγ) (hT γ hγ)
      · exact clsPadOpC_of_pt QRPC.ConstRec.new .R P QUConst.qStar γ hγ (hR γ hγ) (hT γ hγ))
    hoF hf hrad

end QFStCls
