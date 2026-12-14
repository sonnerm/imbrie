import imbrie.QAEncoderFlatRotation
import imbrie.QAEncoderFlatFields

/-! Hard numeric fields and the total all-rows numeric estimate
for the packed code. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAEncoder.Flat
variable {L : ℕ} {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
local notation "F" => (QXFinal3.F3g Crec) P QUConst.qStar
local notation "Y" => QPBXTCLink.YRuleF3COg Crec (P := P) (q := QUConst.qStar) γ
variable {ω : Disorder} {j : ℕ}

theorem hard (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {a : QPBXTC.CLEx L}
    (ha : a ∈ QPBXTC.labelingsC (QPBXTC.stdPlanC (QPBXTCLink.cutYO F γ (2/3) L ω j i t)) (QPBXTC.texShellAtC F γ ω L j i t))
    (cm : QR3P.Gen.CellMap F γ) (he : cm L ω j i t (QPBXTC.YRuleC.cut Y L ω j i t) (slim a) = cells a) :
    4 * QR3P.Gen.hardBitsM cm Y L ω j i t (slim a) ≤ 89088 * QPT2Cover.grade F γ ω L j i := by
  let cut := QPBXTCLink.cutYO F γ (2/3) L ω j i t
  let c := CD.lo (QPT2Cover.key F γ ω L j i)+1
  let g := QPCodex.CellRule.gOpt3 (cells a) (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) c (slim a).toL
  let f : Meter.Frame L := ⟨a, QPCodex.CellRule.physicalClock F γ L ω j i t cut, g.side, cut, QPBXEncF.newCells F γ ω L⟩
  have hanc : QR3P.Gen.ancM cm Y L ω j i t (slim a) ≤ 2048 * QPT2Cover.grade F γ ω L j i := by
    unfold QR3P.Gen.ancM
    rw [he]
    change f.cost (slim a) [] c ≤ _
    exact (Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Meter.budget hγ hf ha g.side))
  have hrot : QR3P.Gen.rotM cm Y L ω j i t (slim a) ≤ 2 * (7376 * QPT2Cover.grade F γ ω L j i) := by
    unfold QR3P.Gen.rotM QR3P.Gen.guideM
    rw [he]
    exact Nat.mul_le_mul_left 2 (Tariff.rotation hγ hf ha g)
  have hbits : Digits.load (QR3P.Gen.partsM cm Y L ω j i t (slim a)) ≤
      4 * (1368 * QPT2Cover.grade F γ ω L j i) := by
    unfold QR3P.Gen.partsM
    apply (Digits.load_le _ _ _ _ _ _ _ _ _).trans
    exact Nat.mul_le_mul_left 4 (jumps_le hγ hf ha _)
  unfold Digits.load at hbits
  unfold QR3P.Gen.hardBitsM
  omega

def fixedCells (rule : QPRun.RuleFam) (γ : ℝ) (C : QPCodex.CellRule.Cells L) : QR3P.Gen.CellMap rule γ :=
  fun n _ _ _ _ _ _ => if h : L = n then cast (congrArg QPCodex.CellRule.Cells h) C else fun _ => ∅

theorem all_rows (hγ : (F).InRange γ) {i : (QPT2Cover.St F γ ω L j).ord.idx}
    {t : ShellIx (QPT2Cover.St F γ ω L j).aIdx} (hf : QPT2Cover.CapFail F γ L ω j i t) {a : QPBXTC.CLEx L}
    (ha : a ∈ QPBXTC.ltsC (QPBXTC.toLExpC Y) L ω j i t) :
    ((QPT2Code.compile (QREBRotC.toTermPC QREBRot.chainP (cells a) (QPBXT.plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
      (fun _ _ => true) (CD.lo (QPT2Cover.key F γ ω L j i)+1) (fun _ => false) (slim a).toL).flow).map
        QPT2Code.fbits).sum ≤ 50000 * QPT2Cover.grade F γ ω L j i := by
  let cm := fixedCells F γ (cells a)
  have he : cm L ω j i t (QPBXTC.YRuleC.cut Y L ω j i t) (slim a) = cells a := by
    simp only [cm, fixedCells, ↓reduceDIte, cast_eq]
  have hh := hard hγ hf (a := a) (List.mem_filter.mp ha).1 cm he
  have hs := soft_bound hγ hf ha cm
  obtain ⟨fl,ht,hf'⟩ := split_fields hγ hf ha cm
    (QREBRotCW2.costEq QREBAnc.flLocal QREBAnc.spineReorder)
    (QREBRotCW2.bitsCEq QREBAnc.flLocal QREBAnc.spineReorder)
  unfold QR3P.Gen.allRowBitsQM at ht
  rw [he] at ht
  omega

end QAEncoder.Flat
