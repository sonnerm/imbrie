import imbrie.QR3PEncC
import imbrie.QPBXTCLinkF3
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPCodexCellAsmFlow
import imbrie.QPCodexCellRuleRun
import imbrie.QPGateCAsm
import imbrie.QPPiv9bSpine
import imbrie.QPRun
import imbrie.QPSpineSel
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QREBAnc
import imbrie.QREBRot
import imbrie.QREBRotCAsm
import imbrie.QREBRotCW2
import imbrie.QREBAncAFin
import imbrie.QXFinal3
import imbrie.QRSM

/-! # QR3PEncD · the merged encoder generic in a cell map: flow constants and the top theorem

Copy of `QREBRotCTop` (`HardResidualBoundQCg`, `hardResidualQC_of_partsg`, `allRowsQC_of_hardg`, `flowQCg`,
`qaStatement_topQCg`, `qaStatement_WCg`) along a cell map `cm`.  The four encoder parts, the operation budget
`20000` and the window `35000` of the merged code along `cm` are **hypotheses**; the interface hypothesis
`CellInv` is needed for decoding. Choosing the revised cells for `cm` recovers `qaStatement_WCg` except that the
operation budget is a hypothesis rather than `opsR_le_gradeg`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open QPBXTC.CLEx
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBXT QPBXTC
open QPGateC QPBXTCLink QPSpine QPPiv9b QXFinal3
open QPCodex.CellRule QPCodex.CellAsm

namespace QR3P.Gen
open QREBRot QREBAnc QREBRotC

section Star
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw)
local notation "F" => (F3g Crec) P QUConst.qStar
local notation "Yref" γ => YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ
local notation "Ysel" γ => YRuleF3COGg Crec (P := P) (q := QUConst.qStar) γ

/-- **M5a along `cm`**: `4 · ancM ≤ K n`. -/
def AncBoundMg (γ : ℝ) (cm : CellMap F γ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      4 * ancM cm (Yref γ) L ω j i t τ ≤ K * grade F γ ω L j i

/-- **M5b along `cm`**: jumps. -/
def JmpBoundMg (γ : ℝ) (cm : CellMap F γ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      4 * (partsM cm (Yref γ) L ω j i t τ).jmp ≤ K * grade F γ ω L j i

/-- **M5c along `cm`**: opaque leaves. -/
def LeafBoundMg (γ : ℝ) (cm : CellMap F γ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      4 * (partsM cm (Yref γ) L ω j i t τ).leaf ≤ K * grade F γ ω L j i

/-- **M5d along `cm`**: gap-chain bits of every rotation side. -/
def RotBoundMg (γ : ℝ) (cm : CellMap F γ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      4 * rotM cm (Yref γ) L ω j i t τ ≤ K * grade F γ ω L j i

/-- The window along `cm`: the label functional is at most `w n`. -/
def LabelBoundMg (γ : ℝ) (cm : CellMap F γ) (w : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      termLabelsM cm (Yref γ) L ω j i t τ ≤ w * grade F γ ω L j i

/-- The operation budget of the merged code along `cm`, for every row selection, cursor and pivot flags. -/
def OpsBoundMg (γ : ℝ) (cm : CellMap F γ) (K : ℕ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      ∀ (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (c : ℤ)
        (piv : PX.FH.BirthRec → Bool),
        (QPT2Code.compile (toTermPC chainP (cm L ω j i t (YRuleC.cut (Yref γ) L ω j i t) τ)
          plusAt val keep c piv (toL τ)).flow).length ≤ K * grade F γ ω L j i

/-- The hard residual of the merged code along `cm`. -/
def HardResidualBoundMg (γ : ℝ) (cm : CellMap F γ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      4 * hardBitsM cm (Yref γ) L ω j i t τ ≤ 122716 * grade F γ ω L j i

/-- The all-rows numeric hypothesis of the merged code along `cm`. -/
def AllRowsBitsBoundMg (γ : ℝ) (cm : CellMap F γ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t,
      allRowBitsQM cm (Yref γ) L ω j i t τ ≤ 50000 * grade F γ ω L j i

variable {Crec}

/-- **M5 on the merged code along `cm` from its four parts.** -/
theorem hardResidualM_of_partsg {γ : ℝ} {cm : CellMap F γ} {Ka Kj Kl Kr : ℕ}
    (ha : AncBoundMg Crec P γ cm Ka) (hj : JmpBoundMg Crec P γ cm Kj)
    (hl : LeafBoundMg Crec P γ cm Kl) (hr : RotBoundMg Crec P γ cm Kr)
    (hK : Ka + Kj + Kl + Kr ≤ 122716) : HardResidualBoundMg Crec P γ cm := by
  intro L ω j i t hf τ hτ
  have h1 := ha L ω j i t hf τ hτ
  have h2 := hj L ω j i t hf τ hτ
  have h3 := hl L ω j i t hf τ hτ
  have h4 := hr L ω j i t hf τ hτ
  have h5 := Nat.mul_le_mul_right (grade F γ ω L j i) hK
  simp only [hardBitsM]
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h5
  omega

theorem allRowsM_of_hardg (hC : CostEqStmt) (hB : BitsCEqStmt) {γ : ℝ} (cm : CellMap F γ)
    (hγ : (F).InRange γ) (hh : HardResidualBoundMg Crec P γ cm) : AllRowsBitsBoundMg Crec P γ cm := by
  intro L ω j i t hf τ hτ
  have he := easyBitsM_le_gradeg (Crec := Crec) (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ cm
  obtain ⟨fl, hs, hfl⟩ := allRowBitsQM_splitg (Crec := Crec) (P := P) (q := QUConst.qStar) (i := i)
    (t := t) hγ hf hτ cm hC hB
  have h := hh L ω j i t hf τ hτ
  omega

/-- **FLOW along `cm`**: the merged selected code fits the three count constants of `qStar`. -/
theorem flowMg (hC : CostEqStmt) (hB : BitsCEqStmt) {γ : ℝ} (cm : CellMap F γ)
    (hops : OpsBoundMg Crec P γ cm 20000) (hb : AllRowsBitsBoundMg Crec P γ cm)
    (hw : LabelBoundMg Crec P γ cm 35000) :
    FlowBC (toLExpM cm chainP (Ysel γ)) (cBXg Crec QUConst.qStar) := by
  intro L ω j i t hf τ hτ
  let n := grade F γ ω L j i
  let T := (toLExpM cm chainP (Ysel γ)).code L ω j i t τ
  have hcut := yRuleF3COG_cutg (Crec := Crec) (P := P) (q := QUConst.qStar) γ
  have href : τ ∈ ltsC (toLExpC (Yref γ)) L ω j i t := by
    have h := survivors_of_cut (Yref γ) L ω j i t (Ysel γ) hcut
    rw [ltsC_F3, ltsC_F3] at h
    rw [ltsC_M cm chainP] at hτ
    rw [← h]
    exact hτ
  have hop : (QPT2Code.compile T.flow).length ≤ 20000 * n := by
    show (QPT2Code.compile (toTermPC chainP (cm L ω j i t (YRuleC.cut (Ysel γ) L ω j i t) τ) _ _ _ _ _
      (toL τ)).flow).length ≤ _
    rw [hcut]
    exact hops L ω j i t hf τ href _ _ _ _ _
  have hbit : ((QPT2Code.compile T.flow).map fbits).sum ≤ 50000 * n :=
    (term_writtenBits_le_chainM cm (Yref γ) L ω j i t τ hC hB chainP (Ysel γ) rfl hcut).trans
      (hb L ω j i t hf τ href)
  have hwin : ((QPT2Code.compile T.flow).map wlen).sum = 2 * termLabelsM cm (Ysel γ) L ω j i t τ :=
    win_chain_labM cm (Ysel γ) L ω j i t τ hC
  rw [termLabelsM_of_cut cm (Yref γ) L ω j i t τ (Ysel γ) hcut] at hwin
  have hlab := hw L ω j i t hf τ href
  obtain ⟨hcO, hcB, hcW⟩ := (QUConst.condQ_qStarg (Crec := Crec) P).flow_eq
  change ((QPT2Code.compile T.flow).length : ℝ) ≤ QUConst.qStar.cO * n ∧
    (((QPT2Code.compile T.flow).map fbits).sum : ℝ) ≤ QUConst.qStar.cB * n ∧
    (((QPT2Code.compile T.flow).map wlen).sum : ℝ) ≤ QUConst.qStar.cW * n
  rw [hcO, hcB, hcW]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hop
  · exact_mod_cast hbit
  · have h : ((QPT2Code.compile T.flow).map wlen).sum ≤ 70000 * n := by
      change _ ≤ _ * grade F γ ω L j i
      omega
    exact_mod_cast h

/-- **The top theorem along a cell-map family, merged code**: the encoder part (`hard`, operation budget,
window) is given for the cells `cm γ`; decoding needs `CellInv`. The other inputs are those of
`QREBRotC.qaStatement_topQCg`. -/
theorem qaStatement_topMg (cm : ∀ γ, CellMap F γ) (hinv : ∀ γ, (F).InRange γ → CellInv (cm γ))
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (hard : ∀ γ, (F).InRange γ → HardResidualBoundMg Crec P γ (cm γ))
    (hops : ∀ γ, (F).InRange γ → OpsBoundMg Crec P γ (cm γ) 20000)
    (window : ∀ γ, (F).InRange γ → LabelBoundMg Crec P γ (cm γ) 35000)
    (cls : ∀ γ, (F).InRange γ → (ClsInputsEg Crec) P γ (geoI F γ (ι γ)))
    (inert : ∀ γ, (F).InRange γ → (QRYS.InertSelWg Crec) P γ (geoI F γ (ι γ)))
    (geo : ∀ γ (hγ : (F).InRange γ), (GeoOpenRg Crec) P (geoI F γ (ι γ)) hγ (ledSpg Crec P γ))
    (t2s : ∀ γ, (F).InRange γ → QULt.ClsStepB (T3g Crec P QUConst.qStar) F γ 0 4000)
    (typeI : (QRSM.TypeISrcg Crec) P) : ImbrieModel.QAStatement P :=
  have hC : CostEqStmt := QREBRotCW2.costEq QREBAnc.flLocal QREBAnc.spineReorder
  have hB : BitsCEqStmt := QREBRotCW2.bitsCEq QREBAnc.flLocal QREBAnc.spineReorder
  QRSM.qaStatement_of_bxg P (fun γ hγ => bx_of_flowMg P (cm γ) chainP wrOK_chain (hinv γ hγ) hγ
    (flowMg P hC hB (cm γ) (hops γ hγ) (allRowsM_of_hardg P hC hB (cm γ) hγ (hard γ hγ)) (window γ hγ))
    (QRYS.selCertG_spineIESg hγ (ι γ) (QPCodex.ledgOK_spg P hγ) (cls γ hγ) (inert γ hγ) (geo γ hγ)))
    t2s typeI

/-- **The four-part form along a cell-map family** (generic `qaStatement_WCg`). -/
theorem qaStatement_WMg (cm : ∀ γ, CellMap F γ) (hinv : ∀ γ, (F).InRange γ → CellInv (cm γ))
    (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop) {Ka Kj Kl Kr : ℕ}
    (hK : Ka + Kj + Kl + Kr ≤ 122716)
    (ha : ∀ γ, (F).InRange γ → AncBoundMg Crec P γ (cm γ) Ka)
    (hj : ∀ γ, (F).InRange γ → JmpBoundMg Crec P γ (cm γ) Kj)
    (hl : ∀ γ, (F).InRange γ → LeafBoundMg Crec P γ (cm γ) Kl)
    (hr : ∀ γ, (F).InRange γ → RotBoundMg Crec P γ (cm γ) Kr)
    (hops : ∀ γ, (F).InRange γ → OpsBoundMg Crec P γ (cm γ) 20000)
    (window : ∀ γ, (F).InRange γ → LabelBoundMg Crec P γ (cm γ) 35000)
    (cls : ∀ γ, (F).InRange γ → (ClsInputsEg Crec) P γ (geoI F γ (ι γ)))
    (inert : ∀ γ, (F).InRange γ → (QRYS.InertSelWg Crec) P γ (geoI F γ (ι γ)))
    (geo : ∀ γ (hγ : (F).InRange γ), (GeoOpenRg Crec) P (geoI F γ (ι γ)) hγ (ledSpg Crec P γ))
    (t2s : ∀ γ, (F).InRange γ → QULt.ClsStepB (T3g Crec P QUConst.qStar) F γ 0 4000)
    (typeI : (QRSM.TypeISrcg Crec) P) : ImbrieModel.QAStatement P :=
  qaStatement_topMg P cm hinv ι (fun γ hγ => hardResidualM_of_partsg P (ha γ hγ) (hj γ hγ) (hl γ hγ)
    (hr γ hγ) hK) hops window cls inert geo t2s typeI

end Star

end QR3P.Gen
