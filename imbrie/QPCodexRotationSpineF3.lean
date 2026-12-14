import imbrie.QPCodexRotationSpineRun
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXMEx
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFChkFix
import imbrie.QPLiveMRed
import imbrie.QPCodexCellRuleRun
import imbrie.QPCodexRotationMask
import imbrie.QPCodexRotationMaskF3

/-! # Physical mask mass after word formation

The time-site exchange splits the actual mask mass at the clock read from the
ledger history. On the suffix each site costs at most one per time. The
existing bound on newborn sites then gives 309 per unit of capped F3 grade. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX QPRun QPT2Cover QPBXM QPBXT QPBXTC CLEx
open QPBXEncF QPBXEncFChk QPLiveM QPCodex.CellRule QPCodex.RotationMask

namespace QPCodex.RotationSpine

section Physical
variable (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (cut : Note L → Bool) (τ : CLEx L)
local notation "clk" => physicalClock F γ L ω j i t cut
local notation "cells" => physicalCells F γ L ω j i t cut
local notation "W" => rootS (texShellAtC F γ ω L j i t)
local notation "N" => newCells F γ ω L
local notation "U" => usubF (toL τ)
local notation "formation" => RecordClocks.ord (historyClocks F γ ω L j) i

/-- Site sum at one clock in the physical mask-mass exchange. -/
def massAt (s : ℕ) : ℕ :=
  ∑ x ∈ W ∩ N s, maskCount clk cells U s x (toL τ) []

/-- Fold the original full mask prices over rotation occurrences whose
physical time is at or after the last word formation. -/
def suffixMaskMass : ℕ :=
  rotationCharge (fun p V R =>
    if (clk p).any (formation ≤ ·) then (mask V (cells p) U R).card else 0) U (toL τ) []

/-- The suffix in the time-site sum equals the direct occurrence fold with
the same physical masks and child reaches at every retained rotation. -/
theorem suffixMaskMass_eq {C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) (hω : AJGood.UnitBox ω)
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    suffixMaskMass F γ ω L j i t cut τ =
      ∑ s ∈ Ico formation j, massAt F γ ω L j i t cut τ s := by
  let late (s : ℕ) := if formation ≤ s then N s else ∅
  let lateCells (p : List ℕ) := ((clk p).map late).getD ∅
  have hmass : suffixMaskMass F γ ω L j i t cut τ = maskMass lateCells U (toL τ) [] := by
    apply congrArg (fun price => rotationCharge price U (toL τ) [])
    funext p V R
    cases hc : clk p with
    | none => simp [lateCells, hc, mask, keptSites, runsMeet, img]
    | some s =>
      by_cases hs : formation ≤ s <;>
        simp [lateCells, late, physicalCells, hc, hs, mask, keptSites, runsMeet, img]
  have hcount {s : ℕ} (hs : formation ≤ s) (x : Fin L) :
      maskCount clk lateCells U s x (toL τ) [] = maskCount clk cells U s x (toL τ) [] := by
    apply congrArg (fun price => rotationCharge price U (toL τ) [])
    funext p V R
    by_cases hc : clk p = some s <;> simp [lateCells, late, physicalCells, hc, hs]
  have hcut := ((historyClocks_le_pred F γ ω L j).1 i).trans (Nat.sub_le j 1)
  have he := maskMass_exchange clk late W j (clockAt_lt cut _ _) (toL τ) []
  have hU := tracked_eq_rootWindow h hω j i t cut hτ
  rw [← hU] at he
  rw [hmass, he, ← sum_range_add_sum_Ico _ hcut]
  have hz : (∑ s ∈ range formation, ∑ x ∈ W ∩ late s,
      maskCount clk lateCells U s x (toL τ) []) = 0 := by
    apply sum_eq_zero
    intro s hs
    simp [late, Nat.not_le.mpr (mem_range.mp hs)]
  rw [hz, Nat.zero_add]
  apply sum_congr rfl
  intro s hs
  have hsf := (mem_Ico.mp hs).1
  change (∑ x ∈ W ∩ late s, maskCount clk lateCells U s x (toL τ) []) = _
  simp only [late, hsf, ite_true, hcount hsf, massAt]

/-- Exact division of the physical full-mask mass at the last formation. -/
theorem physical_maskMass_split {C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) (hω : AJGood.UnitBox ω)
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    maskMass cells U (toL τ) [] =
      (∑ s ∈ range formation, massAt F γ ω L j i t cut τ s) +
        ∑ s ∈ Ico formation j, massAt F γ ω L j i t cut τ s := by
  rw [sum_range_add_sum_Ico _ (((historyClocks_le_pred F γ ω L j).1 i).trans (Nat.sub_le ..))]
  exact physical_maskMass_exchange F γ L ω j i t cut τ h hω hτ

/-- On the suffix each eligible newborn site pays for at most one full mask. -/
theorem suffix_mass_le_births :
    ∑ s ∈ Ico formation j, massAt F γ ω L j i t cut τ s ≤
      ∑ s ∈ Ico formation j, (W ∩ N s).card := by
  apply sum_le_sum
  intro s hs
  calc
    _ ≤ ∑ _x ∈ W ∩ N s, 1 := sum_le_sum fun x _ =>
      physical_maskCount_suffix F γ ω L j i t cut _ _ x (mem_Ico.mp hs).1
    _ = _ := by simp

end Physical

section Budget
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
local notation "F" => QXFinal3.F3 P q

/-- The suffix contribution to the exact full-mask exchange is at most 309
times the physical grade, for every cut of a capped F3 shell. -/
theorem suffix_mass_le_grade (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder} (j : ℕ)
    (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx) (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) (cut : Note L → Bool) (τ : CLEx L) :
    ∑ s ∈ Ico ((historyClocks F γ ω L j).ord i) j, massAt F γ ω L j i t cut τ s ≤
      309 * grade F γ ω L j i := by
  let W := rootS (texShellAtC F γ ω L j i t)
  let N := newCells F γ ω L
  have hb : ∑ s ∈ range j, (runsMeet (N s) W).card ≤ 309 * grade F γ ω L j i := by
    exact_mod_cast tracked_birth_mass_F3 hγ j i t hf
  refine (suffix_mass_le_births F γ ω L j i t cut τ).trans ?_
  calc
    _ ≤ ∑ s ∈ Ico ((historyClocks F γ ω L j).ord i) j, (runsMeet (N s) W).card :=
      sum_le_sum fun s _ => card_le_card (inter_sub_runsMeet (N s) W)
    _ ≤ ∑ s ∈ range j, (runsMeet (N s) W).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hs => mem_range.mpr (mem_Ico.mp hs).2)
        (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := hb

/-- Direct full-mask charge of the enclosing physical rotations in a capped
F3 shell, including the rotation at word formation itself. -/
theorem suffixMaskMass_le_grade (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder} (j : ℕ)
    (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx) (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t) (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    suffixMaskMass F γ ω L j i t cut τ ≤ 309 * grade F γ ω L j i :=
  (suffixMaskMass_eq F γ ω L j i t cut τ (QXFinal.legal_X P.densityBound hγ) hf.1 hτ).le.trans
    (suffix_mass_le_grade hγ j i t hf cut τ)

end Budget
end QPCodex.RotationSpine
