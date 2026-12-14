import imbrie.QPCodexEarlyOverlap
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPLiveMRed
import imbrie.QPCodexCellRule
import imbrie.QPCodexRotationMask
import imbrie.QPCodexRotationSpineRun
import imbrie.QXFinal3
import imbrie.QPGateCTop
import imbrie.QPT2CatCode
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel
import imbrie.QPBXTCCertPL

/-! # QRM1 · early overlap against the number of rotation occurrences

Round QR (2026-12-09), roadmap item M1, log `QR_M1_log.md`.

The repeat count `earlyOverlap` of `QPCodexEarlyOverlap` charges, at each early clock `s`
and newborn root-window site `x`, every full mask containing `x` after the first. A site is
charged by at most the number of exposed rotation occurrences whose physical clock is `s`
(`occAt`), whatever the masks are. This file proves

* `maskCount_le_occAt`: the per-site count is at most the occurrence count at that clock;
* `earlyOverlap_le_occ`: `E ≤ Σ_{s < k} (occ_s − 1) · |W ∩ N_s|`, with `k` the last
  word-formation clock;
* `earlyOverlap_eq_zero_of_single`: one occurrence per early clock gives `E = 0`;
* `earlyOverlapBound_of_occBirth`, `qaStatement_spineI_of_occBirth`: the QA reduction of
  `QPCodexEarlyOverlap` with the M1 hypothesis replaced by the occurrence form `OccBirthBound`.

`OccBirthBound` implies `EarlyOverlapBound` and does not read the masks; it is the form in
which the obstruction recorded in the log is visible (the masks at one early clock share
their globally tracked part, so `hits` is typically the occurrence count itself). It is NOT
claimed to be easier than `EarlyOverlapBound`; it is stronger. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX QPRun QPBXM QPT2Cover QPBXT QPBXTC CLEx QPBXEncF QPLiveM
open QPCodex.CellRule QPCodex.RotationMask QPCodex.RotationSpine QPCodex.CellAsm
open QXFinal3 QPGateC QPT2Cat QPBXTCLink QPSpine QPBXTCCertP

namespace QRM1

variable {L : ℕ}

/-- The rotation-occurrence fold is monotone in the price. -/
theorem rotationCharge_mono (f g : List ℕ → Op L → Finset ℤ → ℕ)
    (h : ∀ p T R, f p T R ≤ g p T R) (U : Finset ℤ) :
    ∀ (a : LEx L) (p : List ℕ), rotationCharge f U a p ≤ rotationCharge g U a p
  | .opq _, _ => le_rfl
  | .un k S _ _ a, p => by
      refine Nat.add_le_add ?_ (rotationCharge_mono f g h U a (p ++ [0]))
      cases k with
      | conj T => exact h _ _ _
      | _ => exact le_rfl
  | .word _ _ _ _ a0 _ _ _ _ as, p =>
      Nat.add_le_add (rotationCharge_mono f g h U a0 _)
        (Finset.sum_le_sum fun k _ => rotationCharge_mono f g h U (as k) _)

/-- Number of exposed rotation occurrences whose physical clock is `s`. It reads only the
shape of the labelled term and the clock, not the cells, the masks or the labels. -/
def occAt (clk : Clocks) (U : Finset ℤ) (s : ℕ) : LEx L → List ℕ → ℕ :=
  rotationCharge (fun p _ _ => if clk p = some s then 1 else 0) U

/-- A site is charged at clock `s` by at most the occurrences at clock `s`. -/
theorem maskCount_le_occAt (clk : Clocks) (cells : Cells L) (U : Finset ℤ) (s : ℕ) (x : Fin L)
    (a : LEx L) (p : List ℕ) : maskCount clk cells U s x a p ≤ occAt clk U s a p := by
  apply rotationCharge_mono
  intro q T R
  by_cases hq : clk q = some s
  · simp only [hq, true_and, ↓reduceIte]
    split <;> omega
  · simp [hq]

section Physical
variable (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (cut : Note L → Bool) (τ : CLEx L)
local notation "formation" => RecordClocks.ord (historyClocks F γ ω L j) i
local notation "W" => rootS (texShellAtC F γ ω L j i t)
local notation "N" => newCells F γ ω L
local notation "clk" => physicalClock F γ L ω j i t cut
local notation "U" => usubF (toL τ)

/-- Occurrence form of the early repeat count: each newborn site at an early clock is
charged the number of occurrences at that clock, minus one. -/
def occOverlap : ℕ :=
  ∑ s ∈ range formation, (occAt clk U s (toL τ) [] - 1) * (W ∩ N s).card

/-- **`E ≤ Σ_{s<k} (occ_s − 1) · |W ∩ N_s|`** for every physical labelling and every cut. -/
theorem earlyOverlap_le_occ :
    earlyOverlap F γ ω L j i t cut τ ≤ occOverlap F γ ω L j i t cut τ := by
  unfold earlyOverlap occOverlap
  apply sum_le_sum
  intro s _
  calc
    _ ≤ ∑ _x ∈ W ∩ N s, (occAt clk U s (toL τ) [] - 1) := sum_le_sum fun x _ => by
        have := maskCount_le_occAt clk (physicalCells F γ L ω j i t cut) U s x (toL τ) []
        change maskCount clk (physicalCells F γ L ω j i t cut) U s x (toL τ) [] - 1 ≤ _
        omega
    _ = _ := by simp [Nat.mul_comm]

/-- If every early clock has at most one exposed rotation occurrence, the repeat count is zero. -/
theorem earlyOverlap_eq_zero_of_single
    (h : ∀ s < formation, occAt clk U s (toL τ) [] ≤ 1) :
    earlyOverlap F γ ω L j i t cut τ = 0 := by
  have hle := earlyOverlap_le_occ F γ ω L j i t cut τ
  have hz : occOverlap F γ ω L j i t cut τ = 0 := by
    apply sum_eq_zero
    intro s hs
    have := h s (mem_range.mp hs)
    simp [Nat.sub_eq_zero_of_le this]
  omega

end Physical

section Budget
variable {P : DisorderLaw} {q : Par} {γ : ℝ}
local notation "F" => F3 P q
local notation "Yref" => YRuleF3CO (P := P) (q := q) γ

variable (P q γ) in
/-- **Occurrence form of the M1 allowance** (label- and mask-free on the rotation side):
at every surviving capped term and the reference cut, sixteen times the occurrence repeat
count is at most `14301` per grade. -/
def OccBirthBound : Prop :=
  ∀ L ω j (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltsC (toLExpF3 Yref) L ω j i t,
      16 * occOverlap F γ ω L j i t (YRuleC.cut Yref L ω j i t) τ ≤ 14301 * grade F γ ω L j i

/-- The occurrence form implies the aggregate allowance of `QPCodexEarlyOverlap`. -/
theorem earlyOverlapBound_of_occBirth (h : OccBirthBound P q γ) : EarlyOverlapBound P q γ := by
  intro L ω j i t hf τ hτ
  have h1 := h L ω j i t hf τ hτ
  have h2 := earlyOverlap_le_occ F γ ω L j i t (YRuleC.cut Yref L ω j i t) τ
  omega

end Budget

section Star
variable (P : DisorderLaw)
local notation "F" => F3 P QUConst.qStar

/-- The QA theorem of `QPCodexEarlyOverlap` with the M1 hypothesis in occurrence form. -/
theorem qaStatement_spineI_of_occBirth (ι : ℝ → T2Class → KRow → PX.FH.BirthRec → Prop)
    (he : ∀ γ, (F).InRange γ → OccBirthBound P QUConst.qStar γ)
    (hb : ∀ γ, (F).InRange γ → TwiceBitsBound P QUConst.qStar γ 49849)
    (hw : ∀ γ, (F).InRange γ → LabelBound P QUConst.qStar γ 35000)
    (hCls : ∀ γ, (F).InRange γ → ClsInputsW P γ (geoI F γ (ι γ)))
    (hI : ∀ γ, (F).InRange γ → YInertR F γ (cutYO F γ (2 / 3)) (geoI F γ (ι γ)))
    (hGeo : ∀ γ (hγ : (F).InRange γ), GeoOpenR P (geoI F γ (ι γ)) hγ (ledSp P γ))
    (hD : DanFieldsQ P) : ImbrieModel.QAStatement P :=
  qaStatement_spineI_of_earlyOverlap P ι (fun γ hγ => earlyOverlapBound_of_occBirth (he γ hγ))
    hb hw hCls hI hGeo hD

end Star
end QRM1
