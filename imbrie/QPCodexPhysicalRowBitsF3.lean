import imbrie.QPCodexPhysicalRowBits
import imbrie.QPCodexWrittenBitsF3
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPCodexCellRuleRun
import imbrie.QPCodexCellRule
import imbrie.QXFinal3
import imbrie.QPGateCTop
import imbrie.QPT2CatCode
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel
import imbrie.QPBXTCCertPL
import imbrie.QPBXBitsGeo
import imbrie.QPBXTCRows
import imbrie.QPBXMEx

/-! # The row contribution at a surviving capped F3 labelling

The geometry of the physical run supplies a nonempty principal window for
every visible shell. The existing bit bound at the reference cut pays the
row sum. The remaining numeric estimate in the QA reduction concerns the
same two-pass code with its row fields omitted. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cover QPT2Code QPBXT QPBXTC QPBXTC.CLEx
open QPCodex.CellRule QPCodex.PhysicalRowBits
open QXFinal3 QPGateC QPT2Cat QPBXTCLink QPSpine QPBXTCCertP
open QPBXBitsGeo QPBXTCRows QPBXM

namespace QPCodex.PhysicalRowBits
variable {L : ℕ} {R : ℕ → ℕ}

private theorem windows_geo {Λ : Finset ℤ} {e : CEx L} (h : GeoC R Λ e) :
    CWin (fun σ => σ.S.Nonempty) e := by
  let W := CWin (fun σ : SInfo L => σ.S.Nonempty)
  refine GeoC.rec (motive_1 := fun _ e _ => W e)
    (motive_2 := fun _ _ es _ => ∀ e ∈ es, W e)
    (motive_3 := fun _ es _ => ∀ e ∈ es, W e)
    (fun {_ _} => trivial) (fun {_ _ _} => trivial) (fun {_ _ _ _ _ _} => trivial)
    (fun _ ih => ih) (fun _ ih => ih) (fun _ ih => ih) (fun _ ih => ih)
    (fun _ _ hs hcol => ⟨hs, fun i => hcol _ (List.mem_ofFn.2 ⟨i, rfl⟩)⟩)
    (fun _ he => False.elim (List.not_mem_nil he)) ?_
    (fun _ he => False.elim (List.not_mem_nil he)) ?_ h
  · intro m Λ σ c κ p n nums cs rest Λ' hs _ _ _ _ _ _ hp hc hr
    exact List.forall_mem_cons.2
      ⟨⟨hs.ne, hp, fun i => hc _ (List.mem_ofFn.2 ⟨i, rfl⟩)⟩, hr⟩
  · intro Λ e es _ _ he hr
    exact List.forall_mem_cons.2 ⟨he, hr⟩

private theorem slots_of_label : ∀ τ : CLEx L, CLOK τ → CAll (fun σ => σ.S.Nonempty) τ → ShellSlots (toL τ)
  | .opq _, _, _ => trivial
  | .un k _ _ _ a, h, ha => by
    refine ⟨?_, slots_of_label a h.2 ha.2⟩
    cases k with
    | shell σ _ _ _ _ => exact ⟨h.1.1, h.1.1.symm ▸ ha.1⟩
    | _ => trivial
  | .word _ _ _ _ a _ _ _ _ as, h, ha =>
    ⟨slots_of_label a h.1 ha.1, fun i => slots_of_label (as i) (h.2 i) (ha.2 i)⟩
  | .shell _ _ _ _ _ _ a _ _ _ _ _ as, h, ha =>
    ⟨⟨⟨h.1.1, h.1.1.symm ▸ ha.1⟩, slots_of_label a h.2.1 ha.2.1⟩,
      fun i => slots_of_label (as i) (h.2.2 i) (ha.2.2 i)⟩

/-- Each shell row is written at its nonempty physical window for every
standard-plan labelling of the capped root, for any cut. -/
theorem shellSlots_at_cap {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3 P q).InRange γ)
    {ω : Disorder} {j : ℕ} {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC (F3 P q) γ ω L j i t)) : ShellSlots (toL τ) := by
  obtain ⟨hW, _, hG⟩ := QPBXBitsInv.geo_F3 hγ
  obtain ⟨_, _, hpr⟩ := hG L ω j i t hf
  have hw : CWin (fun σ => σ.S.Nonempty) (texShellAtC (F3 P q) γ ω L j i t) :=
    ⟨(shOK_root hγ hW L ω j i t hf).ne, windows_geo (.offd hpr), fun _ => trivial⟩
  exact slots_of_label τ (clok_labelingsC_root cut _ γ ω j i t τ hτ)
    (labelingsC_all _ _ _ hw τ hτ)

end QPCodex.PhysicalRowBits

namespace QPCodex.CellAsm

/-- Numeric bits in the canonical two-pass code at the given cut with all rows omitted. -/
def rowFreeBits {F : RuleFam} {γ : ℝ} (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) : ℕ :=
  ((compile (toTermF3 (physicalCells F γ L ω j i t (Y.cut L ω j i t)) (plusRun F γ ω L)
    (QPT2RL.actRow F γ L ω) (fun _ _ => false) (CD.lo (key F γ ω L j i) + 1)
    (fun _ => false) (toL τ)).flow).map fbits).sum

section Run
variable {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3 P q).InRange γ)
local notation "F" => F3 P q
local notation "Yref" => YRuleF3CO (P := P) (q := q) γ
variable {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hf : CapFail (F3 P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpF3 (YRuleF3CO (P := P) (q := q) γ)) L ω j i t)

include hγ hf hτ in
/-- Each retained physical occurrence contributes exactly its row fields once. -/
theorem allRowBits_eq_rowFree_add :
    allRowBits Yref L ω j i t τ = rowFreeBits Yref L ω j i t τ +
      rowSum (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (toL τ) :=
  writtenBits_eq_rowFree_add (physicalCells F γ L ω j i t (YRuleC.cut Yref L ω j i t))
    (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (fun _ _ => true) (CD.lo (key F γ ω L j i) + 1)
    (fun _ => false) (toL τ) (shellSlots_at_cap (P := P) (q := q) (i := i) (t := t) (τ := τ)
      hγ hf (YRuleC.cut Yref L ω j i t) (List.mem_filter.mp hτ).1)

include hγ hf hτ in
/-- At every surviving capped reference labelling the row fields in both
passes together cost at most 7217 bits per unit of root grade. -/
theorem allRowBits_le_rowFree :
    allRowBits Yref L ω j i t τ ≤ rowFreeBits Yref L ω j i t τ + 7217 * grade F γ ω L j i := by
  have hs := shellSlots_at_cap (P := P) (q := q) (i := i) (t := t) (τ := τ) hγ hf
    (YRuleC.cut Yref L ω j i t) (List.mem_filter.mp hτ).1
  have hB := QPBXBitsInv.bitsRun_F3O (P := P) (q := q) γ hγ (Kb := 7217) le_rfl L ω j i t hf τ
    (show τ ∈ ltsC (toLExpC Yref) L ω j i t from hτ)
  have hN : QPBXFlow.bitsB (toL τ) (CD.lo (key F γ ω L j i) + 1) ≤ 7217 * grade F γ ω L j i := by
    exact_mod_cast hB
  rw [allRowBits_eq_rowFree_add (P := P) (q := q) (i := i) (t := t) hγ hf hτ]
  exact Nat.add_le_add_left ((rowSum_le_bitsB _ _ _ _ hs _).trans hN) _

end Run

section Star
variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar
local notation "Yref" γ => YRuleF3CO (P := P) (q := QUConst.qStar) γ

/-- The remaining numeric budget for the same code after omitting all rows. -/
def RowFreeBitsBound (γ : ℝ) : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 (Yref γ)) L ω j i t,
      rowFreeBits (Yref γ) L ω j i t τ ≤ 42783 * grade F γ ω L j i

theorem allRowsBitsBound_of_rowFree {γ : ℝ} (hγ : (F).InRange γ) (hb : RowFreeBitsBound P γ) :
    AllRowsBitsBound P γ := by
  intro L ω j i t hf τ hτ
  have ha := allRowBits_le_rowFree (P := P) (q := QUConst.qStar) (i := i) (t := t) hγ hf hτ
  have h := hb L ω j i t hf τ hτ
  omega

/-- The bounded-disorder QA reduction with a row-free numeric budget of 42783 per grade. -/
theorem qaStatement_spineI_of_rowFreeBits (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (he : ∀ γ, (F).InRange γ → EarlyOverlapBound P QUConst.qStar γ)
    (hb : ∀ γ, (F).InRange γ → RowFreeBitsBound P γ)
    (hw : ∀ γ, (F).InRange γ → LabelBound P QUConst.qStar γ 35000)
    (hCls : ∀ γ, (F).InRange γ → ClsInputsW P γ (geoI F γ (ι γ)))
    (hI : ∀ γ, (F).InRange γ → YInertR F γ (cutYO F γ (2 / 3)) (geoI F γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F).InRange γ), GeoOpenR P (geoI F γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_spineI_of_writtenBits P ι he (fun γ hγ => allRowsBitsBound_of_rowFree P hγ (hb γ hγ))
    hw hCls hI hGeo hD

end Star
end QPCodex.CellAsm

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPCodex.PhysicalRowBits
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable {L : ℕ} {R : ℕ → ℕ}

theorem shellSlots_at_capg {P : DisorderLaw} {q : Par} {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC (F3g Crec P q) γ ω L j i t)) : ShellSlots (toL τ) := by
  obtain ⟨hW, _, hG⟩ := QPBXBitsInv.geo_F3g hγ
  obtain ⟨_, _, hpr⟩ := hG L ω j i t hf
  have hw : CWin (fun σ => σ.S.Nonempty) (texShellAtC (F3g Crec P q) γ ω L j i t) :=
    ⟨(shOK_rootg hγ hW L ω j i t hf).ne, windows_geo (.offd hpr), fun _ => trivial⟩
  exact slots_of_label τ (clok_labelingsC_root cut _ γ ω j i t τ hτ)
    (labelingsC_all _ _ _ hw τ hτ)

end QPCodex.PhysicalRowBits
