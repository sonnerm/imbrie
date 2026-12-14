import imbrie.QFT2sZIdB
import imbrie.QFT2sZGeo
import imbrie.QFT2sZForm
import imbrie.QFT2sGoal
import imbrie.I1OpStep
import imbrie.QPT2Cover
import imbrie.QRD3B
import imbrie.QXFinal3

/-! # QFT2sAuditR3 · lead's audit of round 3 (t2s / collar strip): the class geometric steps closed, the `t2s`
field from the comparisons alone, the common target re-issued

Log: `QF_T2S_log_r3F.md` §§7-12 (Fable lead, round 3 audit). New file; nothing existing is edited.

What the workers left conditional and what is repaired here:

* worker ZGeo proved `ClsPadGeoCStmt` from `QFT2sR3Frz.ClsStateIdStmt`, the state identity WITHOUT `UnitBox ω`;
  worker ZId proved the identity only WITH `UnitBox ω` (`QFT2sZId.ClsStateIdStmtU`). The two do not compose as
  delivered. `clsPadGeoC` composes them at the place where `UnitBox ω` is available (`CapFail.1`):
  **`ClsPadGeoCStmt` is a theorem**.
* the formal geometric step `ClsPadGeoFStmt` was not assigned. It follows from the completed one along the
  roster isomorphism `QFT2sZForm.rIso_cls` (the geometric step is a roster statement: `padGeo_rIso`):
  **`ClsPadGeoFStmt` is a theorem** (`clsPadGeoF`).
* consequently `t2s_of_cmpR3`: the top field `t2s` from `ClsCoreB` and the four atom-level comparisons
  (`ClsPadCmpC s`, `ClsPadCmpF s`) ALONE; and `t2s_of_pt`: the completed comparisons replaced by the point
  comparison of record `PadBookSK KQ s` (which geo and Type I need anyway) and the gap tests `ClsTestsStmt`.
* `qaStatement_of_leavesR3`: the common target with these reductions made (it replaces
  `QFT2sGoal.qaStatement_of_leavesR3_cmp`, whose hypotheses `hgC`, `hgF`, `hmC` are no longer needed).

`ClsStateIdStmtU` is the state identity of record (the frozen `ClsStateIdStmt` implies it; the converse is not
known and not needed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sAuditR3

open ImbrieModel PX PX.RS I1OpStep QXFinal3 QPT2Cover
open QRD3B (OpInAt ZoneAt ZCg flId)

/-! ## 1. The geometric step is a roster statement -/

/-- **The geometric step moves along a renaming of rosters.** If at `Z` every non-table atom assigned to `B`
whose pad comparison holds (`PadIn → phys book ⊆ X`) has its physical booking inside `Y`, the same holds at
every `Z'` with `Nonempty (RIso Z Z')`. No operator is read. -/
theorem padGeo_rIso {L : ℕ} {Z Z' : PW.GState L} (h : Nonempty (I1QRel.RIso Z Z')) (B : PP.Iv)
    (s : QRCSD.Side) (e : CD.Key) (X Y : Finset (Fin L))
    (H : ∀ a : Z.st.aIdx, AsgAtom Z B a → ¬ (Z.st.atom a).IsTable →
      (QRCSD.PadIn s e Z (Z.st.atom a).book → Z.st.part.phys (Z.st.atom a).book ⊆ X) →
      Z.st.part.phys (Z.st.atom a).book ⊆ Y) :
    ∀ a' : Z'.st.aIdx, AsgAtom Z' B a' → ¬ (Z'.st.atom a').IsTable →
      (QRCSD.PadIn s e Z' (Z'.st.atom a').book → Z'.st.part.phys (Z'.st.atom a').book ⊆ X) →
      Z'.st.part.phys (Z'.st.atom a').book ⊆ Y := by
  obtain ⟨r⟩ := h
  intro a' ha hnt hpad
  obtain ⟨a, rfl⟩ := r.ea.surjective a'
  have hm := I1RLDefs.rAtomMeta r a
  have hpadZ : QRCSD.PadIn s e Z (Z.st.atom a).book → Z.st.part.phys (Z.st.atom a).book ⊆ X := by
    intro hp
    have hp' : QRCSD.PadIn s e Z' (Z'.st.atom (r.ea a)).book := by
      unfold QRCSD.PadIn at hp ⊢
      rwa [hm.2]
    have h2 := hpad hp'
    rwa [hm.2] at h2
  have h1 := H a ((QULe.asgAtom_rIso r B a).1 ha) (fun ht => hnt ((QULe.isTable_rIso r a).2 ht)) hpadZ
  rw [hm.2]
  exact h1

section F3g
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-! ## 2. The two class geometric steps (theorems) -/

/-- **`QFT2sR3Frz.ClsPadGeoCStmt` is a theorem** (the class geometric step at the completed state): worker
ZGeo's `padGeoC_aux` at the state identity with `UnitBox ω` from `CapFail`. -/
theorem clsPadGeoC (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (γ : ℝ) :
    QFT2sR3Frz.ClsPadGeoCStmt Crec s P q γ := by
  intro hγ hcmp L ω j i t hj hf c hc k hk hk1 hop hz τ hpad hKm a ha hnt h0
  have hPad := hcmp L ω j i t hj hf c hc k hk hk1 hop hz τ hpad hKm a ha hnt h0
  have hkey := QFT2sZGeo.padGeoC_aux Crec s P q hγ hf.1 hc hk τ hpad
    (ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k)
    (QFT2sZId.clsStateId (Crec := Crec) P q γ hγ L ω hf.1 j i c hc k (Nat.lt_succ_iff.1 hk)) a ha hnt hPad
  intro z hz'
  have hz'' := hkey hz'
  simp only [Finset.mem_union] at hz'' ⊢
  tauto

/-- **`QFT2sR3Frz.ClsPadGeoFStmt` is a theorem** (the class geometric step at the formal state): the completed
step along the roster isomorphism of the two class states (`QFT2sZForm.rIso_cls`, `padGeo_rIso`,
`QFT2sZForm.freeDec_rIso`). -/
theorem clsPadGeoF (s : QRCSD.Side) (P : DisorderLaw) (q : Par) (γ : ℝ) :
    QFT2sR3Frz.ClsPadGeoFStmt Crec s P q γ := by
  intro hγ hcmp L ω j i t hj hf c hc k hk hk1 hop hz τ hpad hKm a' ha' hnt' h0'
  have hPad' := hcmp L ω j i t hj hf c hc k hk hk1 hop hz τ hpad hKm a' ha' hnt' h0'
  have hr := QFT2sZForm.rIso_cls (Crec := Crec) P q hγ hf.1 i c hc k
  have hkey := padGeo_rIso hr (tB τ) s (key (F3g Crec P q) γ ω L j i)
    (QRCSD.DomSet s (key (F3g Crec P q) γ ω L j i)
        (QFT2sR3Frz.clsW (T3g Crec P q) (F3g Crec P q) γ L ω j k (tB τ)) ∪
      QRCSD.ExtSet s (key (F3g Crec P q) γ ω L j i))
    (clip L (I1VCompose.tS τ) ∪
      QRCov.freeDec (ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k) (key (F3g Crec P q) γ ω L j i))
    (fun a ha hnt hP => QFT2sZGeo.padGeoC_aux Crec s P q hγ hf.1 hc hk τ hpad
      (ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k)
      (QFT2sZId.clsStateId (Crec := Crec) P q γ hγ L ω hf.1 j i c hc k (Nat.lt_succ_iff.1 hk)) a ha hnt hP)
    a' ha' hnt' hPad'
  have hfd := QFT2sZForm.freeDec_rIso hr (key (F3g Crec P q) γ ω L j i)
  intro z hz'
  have hz'' := hkey hz'
  rw [← hfd] at hz''
  simp only [Finset.mem_union] at hz'' ⊢
  tauto

/-! ## 3. Consumer checks -/

/-- **CONSUMER CHECK. The top field `t2s` from the class core leaf and the four atom-level comparisons ALONE**
(the geometric steps are theorems). -/
theorem t2s_of_cmpR3 (P : DisorderLaw) (q : Par)
    (hC : ∀ γ, (F3g Crec P q).InRange γ → QFT2sClsBk.ClsCoreB (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hcC : ∀ s γ, (F3g Crec P q).InRange γ →
      QFT2sR3Frz.ClsPadCmpC s (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hcF : ∀ s γ, (F3g Crec P q).InRange γ →
      QFT2sR3Frz.ClsPadCmpF s (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    ∀ γ, (F3g Crec P q).InRange γ → QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  QFT2sR3Frz.t2s_of_cmp Crec P q hC (fun s γ => clsPadGeoC Crec s P q γ) (fun s γ => clsPadGeoF Crec s P q γ)
    hcC hcF

/-- **CONSUMER CHECK. The top field `t2s` with the completed comparisons taken from the point comparison of
record**: from `ClsCoreB`, the point pad comparison `PadBookSK KQ s` at `par' = (T3g …).fp` (geo's and Type I's
leaf), the gap tests of the local run below the clock at the class point (`ClsTestsStmt`), and the formal
comparisons `ClsPadCmpF s`. -/
theorem t2s_of_pt (P : DisorderLaw) (q : Par)
    (hC : ∀ γ, (F3g Crec P q).InRange γ → QFT2sClsBk.ClsCoreB (T3g Crec P q) (F3g Crec P q) γ 0 4000)
    (hpt : ∀ s γ, (F3g Crec P q).InRange γ →
      QFT2sAuditR2.PadBookSK Crec QFT2sAuditR2.KQ s P q (T3g Crec P q).fp γ)
    (htests : ∀ γ, (F3g Crec P q).InRange γ → QFT2sR3Frz.ClsTestsStmt Crec P q γ)
    (hcF : ∀ s γ, (F3g Crec P q).InRange γ →
      QFT2sR3Frz.ClsPadCmpF s (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    ∀ γ, (F3g Crec P q).InRange γ → QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  t2s_of_cmpR3 Crec P q hC
    (fun s γ hγ => QFT2sZIdB.clsPadCmpC_of_pt (Crec := Crec) s P q γ hγ (hpt s γ hγ) (htests γ hγ)) hcF

end F3g

/-! ## 4. The common target, re-issued -/

/-- **COMMON TARGET of record after round 3.** `QAStatement P` at `ι = ⊤` through
`QFTyIAudit2Q.qaStatement_3Q_topKP_pr`. Against `QFT2sGoal.qaStatement_of_leavesR3_cmp`: the geometric steps
`hgC`, `hgF` are gone (theorems), and the completed class comparisons `hmC` are replaced by the point pad
leaves `hL`, `hR` (already hypotheses, for geo) and the gap tests `hT`. Open leaves of t2s here:
`ClsCoreLeaf`, `ClsTestsStmt`, `ClsPadCmpF .L / .R`; of the collar strip: `CoreLeafKQ`, `PadLeafKQ .L / .R`. -/
theorem qaStatement_of_leavesR3 (P : DisorderLaw) (sp : ℕ → ℝ)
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
    -- geo: (SEP) from inert, W4-W7 ring-frozen from geo
    (hSep : QFInrTopGoalR2S.SepLeafs P (fun _ => QRCI.iTop) sp)
    (hRestR : QFInrTopGoalR2S.RestRingLeafs P (fun _ => QRCI.iTop) sp)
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
  QFTyIAudit2Q.qaStatement_3Q_topKP_pr P (fun _ => QRCI.iTop) hK ha hj hl hr hops window
    (QFT2sGoal.topInputsGPPr_of_leaves P (fun _ => QRCI.iTop) sp hTail
      (fun γ _ => QFInrTop.inertSelWg_geoIP_top (Crec := QRPC.ConstRec.new) P γ)
      (QFInrTopGoalR2S.restLeafs_of_sep P _ sp hSep hRestR) hC hL hR
      (t2s_of_pt QRPC.ConstRec.new P QUConst.qStar hcC
        (fun s γ hγ => match s with
          | .L => hL γ hγ
          | .R => hR γ hγ) hT hmF)
      (QFTyIAudit2Q.priceIg_of_t1 ht1 hrad))

end QFT2sAuditR3
