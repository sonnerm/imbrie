import imbrie.QAEncoderFlatSoft
import imbrie.QAEncoderFlatDigit
import imbrie.QR3PEncC

/-! Numeric cost decomposition of the packed code. Only the slot
locations, markers and header counts enter these estimates. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAEncoder.Flat

section Run
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
variable {L : ℕ} {ω : Disorder} {j : ℕ} {i : (QPT2Cover.St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St (QXFinal3.F3g Crec P q) γ ω L j).aIdx}
    (hf : QPT2Cover.CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) {τ : QPBXTC.CLEx L}
    (hτ : τ ∈ QPBXTC.ltsC (QPBXTC.toLExpC (QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ)) L ω j i t)
local notation "F" => (QXFinal3.F3g Crec) P q
local notation "Yref" => QPBXTCLink.YRuleF3COg Crec (P := P) (q := q) γ

include hγ hf hτ in
theorem soft_bound (cm : QR3P.Gen.CellMap F γ) :
    3 * (4 * QR3P.Gen.easyBitsM cm Yref L ω j i t (slim τ)) ≤ 116227 * QPT2Cover.grade F γ ω L j i := by
  have ha : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTC.YRuleC.cut Yref L ω j i t))
      (QPBXTC.texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  have hnp := (guard τ).np (QRM5.npSlots_labelingsC _ _ τ ha)
  have hh := QRM5.hdr_le_opsB (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (QPBXEncF.usubF (slim τ).toL) (QR3P.Gen.guideM cm Yref L ω j i t (slim τ)) (slim τ).toL []
    (CD.lo (QPT2Cover.key F γ ω L j i) + 1) (fun _ => false)
  have hm := QRM5.mark_le_opsB (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (QPBXEncF.usubF (slim τ).toL) (QR3P.Gen.guideM cm Yref L ω j i t (slim τ)) (slim τ).toL []
    (CD.lo (QPT2Cover.key F γ ω L j i) + 1) (fun _ => false)
  have hs := QRM5.slot_le_bitsB (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true)
    (QPBXEncF.usubF (slim τ).toL) (QR3P.Gen.guideM cm Yref L ω j i t (slim τ)) (slim τ).toL hnp []
    (CD.lo (QPT2Cover.key F γ ω L j i) + 1) (fun _ => false) (CD.lo (QPT2Cover.key F γ ω L j i) + 1)
  have hb := QPBXRun.opsRun_F3O_Kg (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3g hγ)
    (QPBXTCCresFin.coinc_F3g hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  have hop := operations τ
  have hn : 4 + QPBXFlow.opsB τ.toL ≤ 151 * QPT2Cover.grade F γ ω L j i := by exact_mod_cast hb
  have hB := QPBXBitsInv.bitsRun_F3Og (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ hτ
  have hbits := (guard τ).bits (CD.lo (QPT2Cover.key F γ ω L j i) + 1)
  have hN : QPBXFlow.bitsB τ.toL (CD.lo (QPT2Cover.key F γ ω L j i) + 1) ≤ 7217 * QPT2Cover.grade F γ ω L j i := by
    exact_mod_cast hB
  simp only [QR3P.Gen.easyBitsM, QR3P.Gen.partsM]
  omega

include hγ hf hτ in
theorem legacy_split (cm : QR3P.Gen.CellMap F γ) :
    ∃ fields, QR3P.Gen.allRowBitsM cm Yref L ω j i t (slim τ) =
      QR3P.Gen.hardBitsOldM cm Yref L ω j i t (slim τ) +
      QR3P.Gen.easyBitsM cm Yref L ω j i t (slim τ) + fields ∧
      4 * fields ≤ 38541 * QPT2Cover.grade F γ ω L j i := by
  let cut := QPBXTC.YRuleC.cut Yref L ω j i t
  have ha : τ ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC cut) (QPBXTC.texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ).1
  let c := CD.lo (QPT2Cover.key F γ ω L j i) + 1
  have hp : QPCodex.ShellAddress.Placed (slim τ).toL c :=
    (guard τ).placed c <| QPCodex.CellAsm.principalSlots_placedg (Crec := Crec) (P := P) (q := q) (i := i) (t := t) hγ hf hτ c
  obtain ⟨he, hu⟩ := QPCodex.ShellAddress.written_split (cm L ω j i t cut (slim τ)) (QPBXT.plusRun F γ ω L)
    (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (fun _ => false) (slim τ).toL hp
  have hs := QPCodex.PhysicalRowBits.shellSlots_at_capg (P := P) (q := q) (i := i) (t := t) (τ := τ) hγ hf cut ha
  have hb := QPCodex.ShellAddress.addresses_rows_le_bitsB (slim τ).toL ((guard τ).shells hs) c
  have hB := QPBXBitsInv.bitsRun_F3Og (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ hτ
  have hbits := (guard τ).bits c
  have hN : QPBXFlow.bitsB τ.toL c ≤ 7217 * QPT2Cover.grade F γ ω L j i := by exact_mod_cast hB
  have hm := QPCodex.ShellAddress.orientationBits_le (QR3P.Gen.guideM cm Yref L ω j i t (slim τ)) (slim τ).toL []
  have ht := QPBXTCStruct.clt_root F γ ω L cut j i t τ ha
  have hsc := QPCodex.ShellAddress.shellCount_le_opsB (slim τ) (clt ht)
  have ho := QPBXRun.opsRun_F3O_Kg (P := P) (q := q) γ hγ (QPBXTCCresFin.spine_F3g hγ)
    (QPBXTCCresFin.coinc_F3g hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  have hop := operations τ
  have hn : 4 + QPBXFlow.opsB τ.toL ≤ 151 * QPT2Cover.grade F γ ω L j i := by exact_mod_cast ho
  have hr := QR3P.Gen.residualM_eq cm Yref L ω j i t (slim τ)
  refine ⟨QPCodex.ShellAddress.markerBits (cm L ω j i t cut (slim τ)) (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) c (slim τ).toL +
    (QR3P.Gen.allRowBitsM cm Yref L ω j i t (slim τ) - (QPCodex.ShellAddress.residualBits (cm L ω j i t cut (slim τ))
      (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (slim τ).toL +
      QPCodex.ShellAddress.markerBits (cm L ω j i t cut (slim τ)) (QPBXT.plusRun F γ ω L)
        (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (slim τ).toL)), ?_, ?_⟩
  · change QR3P.Gen.allRowBitsM cm Yref L ω j i t (slim τ) = _ at he
    change QPCodex.ShellAddress.residualBits (cm L ω j i t cut (slim τ)) (QPBXT.plusRun F γ ω L)
      (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (slim τ).toL = _ at hr
    omega
  · change QPCodex.ShellAddress.markerBits (cm L ω j i t cut (slim τ)) (QPBXT.plusRun F γ ω L)
      (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (slim τ).toL ≤ _ at hm
    change QR3P.Gen.allRowBitsM cm Yref L ω j i t (slim τ) - _ ≤ QPCodex.ShellAddress.addressAllowance (slim τ).toL at hu
    omega

include hγ hf hτ in
theorem split_fields (cm : QR3P.Gen.CellMap F γ) (hC : QREBAnc.CostEqStmt) (hB : QREBAnc.BitsCEqStmt) :
    ∃ fields, QR3P.Gen.allRowBitsQM cm Yref L ω j i t (slim τ) =
      QR3P.Gen.hardBitsM cm Yref L ω j i t (slim τ) +
      QR3P.Gen.easyBitsM cm Yref L ω j i t (slim τ) + fields ∧
      4 * fields ≤ 38541 * QPT2Cover.grade F γ ω L j i := by
  obtain ⟨fl, hs, hfl⟩ := legacy_split (Crec := Crec) (P := P) (q := q) (i := i) (t := t) hγ hf hτ cm
  have he := QR3P.Gen.allRowBitsQM_eq cm Yref L ω j i t (slim τ) hC hB
  refine ⟨fl, ?_, hfl⟩
  simp only [QR3P.Gen.hardBitsM, QR3P.Gen.hardBitsOldM] at hs ⊢
  omega

end Run

end QAEncoder.Flat
