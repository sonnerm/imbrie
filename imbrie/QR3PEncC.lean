import imbrie.QR3PEncB
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXEncF
import imbrie.QPBXTCLinkF3
import imbrie.QXFinal3
import imbrie.QPCodexCellRule
import imbrie.QPCodexShellAddressF3
import imbrie.QPCodexShellAddressBudget
import imbrie.QREBAnc

/-! # QR3PEncC · the bit split of the all-rows cost along a cell map

Copies of `QREnc.residualR_eq`, `easyBitsR_le_gradeg`, `allRowBitsR_splitg` (`QREncAsm`) and
`QREBRotC.allRowBitsQC_splitg` along a cell map `cm`. None of the proofs reads the cells except through
`written_split`, `QRM5.*` and `orientationBits_le`, all of which are generic in the cells and the guide
(the physical inputs `principalSlots_placedg`, `shellSlots_at_capg`, `opsRun_F3O_Kg`, `bitsRun_F3Og` concern
`toL τ` only). So the bit split holds for every cell map: nothing is frozen here. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX QPRun QPT2Cover QPBXT QPBXTC CLEx
open QPBXEncF QPBXTCLink QXFinal3
open QPCodex.CellRule QPCodex.CellAsm QPCodex.ShellAddress

namespace QR3P.Gen
open QREBAnc

section Term
variable {F : RuleFam} {γ : ℝ} (cm : CellMap F γ) (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L)

theorem residualM_eq :
    residualBits (cm L ω j i t (Y.cut L ω j i t) τ) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) (CD.lo (key F γ ω L j i) + 1) (toL τ) =
      hardBitsOldM cm Y L ω j i t τ + easyBitsM cm Y L ω j i t τ := by
  have h := QRM5.cost_residualPass (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideM cm Y L ω j i t τ) (toL τ) [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)
  unfold residualBits
  rw [show restrictGuide (cm L ω j i t (Y.cut L ω j i t) τ) (usubF (toL τ)) (toL τ)
    (gOpt3 (cm L ω j i t (Y.cut L ω j i t) τ) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
      (CD.lo (key F γ ω L j i) + 1) (toL τ)) = guideM cm Y L ω j i t τ from rfl, h]
  simp only [QRM5.Parts.total, hardBitsOldM, easyBitsM, partsM]
  omega

end Term

section Run
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
variable {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hf : CapFail (F3g Crec P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpC (YRuleF3COg Crec (P := P) (q := q) γ)) L ω j i t)
local notation "F" => (F3g Crec) P q
local notation "Yref" => YRuleF3COg Crec (P := P) (q := q) γ

include hγ hf hτ in
theorem easyBitsM_le_gradeg (cm : CellMap F γ) :
    3 * (4 * easyBitsM cm Yref L ω j i t τ) ≤ 116227 * grade F γ ω L j i := by
  have ha : τ ∈ labelingsC (stdPlanC (YRuleC.cut Yref L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have hnp := QRM5.npSlots_labelingsC _ _ τ ha
  have hh := QRM5.hdr_le_opsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideM cm Yref L ω j i t τ) (toL τ) [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)
  have hm := QRM5.mark_le_opsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideM cm Yref L ω j i t τ) (toL τ) [] (CD.lo (key F γ ω L j i) + 1) (fun _ => false)
  have hs := QRM5.slot_le_bitsB (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (usubF (toL τ)) (guideM cm Yref L ω j i t τ) (toL τ) hnp [] (CD.lo (key F γ ω L j i) + 1)
    (fun _ => false) (CD.lo (key F γ ω L j i) + 1)
  have hb := QPBXRun.opsRun_F3O_Kg (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3g hγ)
    (QPBXTCCresFin.coinc_F3g hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  have hn : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * grade F γ ω L j i := by exact_mod_cast hb
  have hB := QPBXBitsInv.bitsRun_F3Og (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ hτ
  have hN : QPBXFlow.bitsB (toL τ) (CD.lo (key F γ ω L j i) + 1) ≤ 7217 * grade F γ ω L j i := by
    exact_mod_cast hB
  simp only [easyBitsM, partsM]
  omega

include hγ hf hτ in
theorem allRowBitsM_splitg (cm : CellMap F γ) :
    ∃ fields, allRowBitsM cm Yref L ω j i t τ = hardBitsOldM cm Yref L ω j i t τ +
      easyBitsM cm Yref L ω j i t τ + fields ∧ 4 * fields ≤ 38541 * grade F γ ω L j i := by
  let cut := YRuleC.cut Yref L ω j i t
  have ha : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t) := (List.mem_filter.mp hτ).1
  let c := CD.lo (key F γ ω L j i) + 1
  have hp : Placed (toL τ) c :=
    principalSlots_placedg (Crec := Crec) (P := P) (q := q) (i := i) (t := t) hγ hf hτ c
  obtain ⟨he, hu⟩ := written_split (cm L ω j i t cut τ) (plusRun F γ ω L)
    (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (fun _ => false) (toL τ) hp
  have hs := QPCodex.PhysicalRowBits.shellSlots_at_capg (P := P) (q := q) (i := i) (t := t) (τ := τ) hγ hf cut ha
  have hb := addresses_rows_le_bitsB (toL τ) hs c
  have hB := QPBXBitsInv.bitsRun_F3Og (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ hτ
  have hN : QPBXFlow.bitsB (toL τ) c ≤ 7217 * grade F γ ω L j i := by exact_mod_cast hB
  have hm := orientationBits_le (guideM cm Yref L ω j i t τ) (toL τ) []
  have ht := QPBXTCStruct.clt_root F γ ω L cut j i t τ ha
  have hsc := shellCount_le_opsB τ ht
  have ho := QPBXRun.opsRun_F3O_Kg (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3g hγ)
    (QPBXTCCresFin.coinc_F3g hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  have hn : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * grade F γ ω L j i := by exact_mod_cast ho
  have hr := residualM_eq cm Yref L ω j i t τ
  refine ⟨markerBits (cm L ω j i t cut τ) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) c (toL τ) +
    (allRowBitsM cm Yref L ω j i t τ - (residualBits (cm L ω j i t cut τ) (plusRun F γ ω L)
      (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (toL τ) + markerBits (cm L ω j i t cut τ)
        (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (toL τ))), ?_, ?_⟩
  · change allRowBitsM cm Yref L ω j i t τ = _ at he
    change residualBits (cm L ω j i t cut τ) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) c (toL τ) = _ at hr
    omega
  · change markerBits (cm L ω j i t cut τ) (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) c (toL τ) ≤ _ at hm
    change allRowBitsM cm Yref L ω j i t τ - _ ≤ addressAllowance (toL τ) at hu
    omega

include hγ hf hτ in
theorem allRowBitsQM_splitg (cm : CellMap F γ) (hC : CostEqStmt) (hB : BitsCEqStmt) :
    ∃ fields, allRowBitsQM cm Yref L ω j i t τ = hardBitsM cm Yref L ω j i t τ +
      easyBitsM cm Yref L ω j i t τ + fields ∧ 4 * fields ≤ 38541 * grade F γ ω L j i := by
  obtain ⟨fl, hs, hfl⟩ := allRowBitsM_splitg (Crec := Crec) (P := P) (q := q) (i := i) (t := t) hγ hf hτ cm
  have he := allRowBitsQM_eq cm Yref L ω j i t τ hC hB
  refine ⟨fl, ?_, hfl⟩
  simp only [hardBitsM, hardBitsOldM] at hs ⊢
  omega

end Run

end QR3P.Gen
