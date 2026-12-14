import imbrie.QPCodexRotationMask
import imbrie.QPCodexTrackedRoot
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFChkFix
import imbrie.QPLiveMRed
import imbrie.QPCodexCellRuleOps
import imbrie.QPCodexCellRuleRun

/-! # The occurrence count on the physical third encoder

The root window and the earlier clocks follow from the physical run. Its
total number of eligible newborn sites costs at most 309 per unit of grade
at F3. The bound by three on the occurrence multiplicity is an explicit
condition on the individual labelled term. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX QPRun QPBXM QPT2Cover
open QPBXTC CLEx QPBXEncF QPBXEncFChk QPLiveM QPCodex.CellRule

namespace QPCodex.RotationMask

section Physical
variable (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (cut : Note L → Bool) (τ : CLEx L)

local notation "W" => rootS (texShellAtC F γ ω L j i t)
local notation "N" => newCells F γ ω L
local notation "clk" => physicalClock F γ L ω j i t cut
local notation "cells" => physicalCells F γ L ω j i t cut
local notation "aτ" => toL τ
local notation "U" => usubF aτ

/-- Largest number of exposed rotation masks charging the same newborn site
at the same physical time in this labelling. -/
def physicalMultiplicity : ℕ := maxMaskCount clk cells N W U j aτ []

/-- Exact exchange of occurrence, time, and site sums for every physical
labelling and every cut of a legal run in the unit box. -/
theorem physical_maskMass_exchange {C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) (hω : AJGood.UnitBox ω)
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    maskMass cells U aτ [] =
      ∑ s ∈ range j, ∑ x ∈ W ∩ N s, maskCount clk cells U s x aτ [] := by
  rw [tracked_eq_rootWindow h hω j i t cut hτ]
  exact maskMass_exchange clk N W j (clockAt_lt cut _ _) aτ []

/-- The actual two-sided conjugation port budget is at most twice the
term's maximum multiplicity times the number of newborn root-window sites.
Sites in the same kept run but outside the window do not enter this sum. -/
theorem physical_cpF3_le_births {C θ β : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ β K) (hω : AJGood.UnitBox ω)
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    cpF3 cells U aτ [] ≤
      2 * physicalMultiplicity F γ L ω j i t cut τ * ∑ s ∈ range j, (W ∩ N s).card := by
  let D := physicalMultiplicity F γ L ω j i t cut τ
  have hmass : maskMass cells U aτ [] ≤ D * ∑ s ∈ range j, (W ∩ N s).card := by
    rw [physical_maskMass_exchange F γ L ω j i t cut τ h hω hτ, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    calc
      _ ≤ ∑ _x ∈ W ∩ N s, D := Finset.sum_le_sum fun x hx =>
        maskCount_le_max (Finset.mem_range.mp hs) hx
      _ = _ := by simp [Nat.mul_comm]
  exact (cpF3_le_maskMass cells U aτ []).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hmass)

end Physical

section Budget
variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
local notation "F" => QXFinal3.F3 P q

variable (hγ : (QXFinal3.F3 P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    (i : (St (QXFinal3.F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3 P q) γ ω L j).aIdx)
    (hf : CapFail (QXFinal3.F3 P q) γ L ω j i t)
include hγ hf

local notation "W" => rootS (texShellAtC F γ ω L j i t)
local notation "N" => newCells F γ ω L
local notation "n" => grade F γ ω L j i

/-- At every capped F3 root, the coefficient per unit of grade is
`618 * D`, with the actual term's maximum mask multiplicity `D`. -/
theorem cpF3_le_grade (cut : Note L → Bool) {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t)) :
    cpF3 (physicalCells F γ L ω j i t cut) (usubF (toL τ)) (toL τ) [] ≤
      618 * physicalMultiplicity F γ L ω j i t cut τ * n := by
  have hb : ∑ s ∈ range j, (runsMeet (N s) W).card ≤ 309 * n := by
    exact_mod_cast tracked_birth_mass_F3 hγ j i t hf
  have hb' : ∑ s ∈ range j, (W ∩ N s).card ≤ 309 * n :=
    (Finset.sum_le_sum fun s _ => Finset.card_le_card (inter_sub_runsMeet (N s) W)).trans hb
  calc
    _ ≤ _ := physical_cpF3_le_births F γ L ω j i t cut τ
      (QXFinal.legal_X P.densityBound hγ) hf.1 hτ
    _ ≤ 2 * physicalMultiplicity F γ L ω j i t cut τ * (309 * n) :=
      Nat.mul_le_mul_left _ hb'
    _ = _ := by ring

local notation "Y" => QPBXTCLink.YRuleF3CO (P := P) (q := q) γ
local notation "cutY" => YRuleC.cut Y L ω j i t
local notation "cellsY" => physicalCells F γ L ω j i t cutY

/-- The bound by three gives 1854 conjugation ports per grade. The actual
`portF3` also counts word and leaf ports. The final inequality bounds the
length of the compiled rule-3 code for the surviving physical term. -/
theorem portF3_and_ops_of_three {τ : CLEx L}
    (hτ : τ ∈ ltsC (toLExpF3 Y) L ω j i t)
    (hD : physicalMultiplicity F γ L ω j i t cutY τ ≤ 3) :
    cpF3 cellsY (usubF (toL τ)) (toL τ) [] ≤ 1854 * n ∧
    4 * portF3 cellsY (usubF (toL τ)) (toL τ) [] ≤ 7567 * n ∧
    (QPT2Code.compile ((toLExpF3 Y).code L ω j i t τ).flow).length ≤ 15587 * n := by
  have hc := cpF3_le_grade hγ i t hf cutY (List.mem_filter.mp hτ).1
  have h3 : 618 * physicalMultiplicity F γ L ω j i t cutY τ ≤ 1854 := by omega
  have hcp := hc.trans (Nat.mul_le_mul_right n h3)
  have ho : 4 + QPBXFlow.opsB (toL τ) ≤ 151 * n := by
    exact_mod_cast QPBXRun.opsRun_F3O_K γ hγ (QPBXTCCresFin.spine_F3 hγ)
      (QPBXTCCresFin.coinc_F3 hγ _) (Ko := 151) le_rfl L ω j i t hf τ hτ
  have hp := portF3_le_cpF3 cellsY (usubF (toL τ)) (toL τ) []
  have hlen : (QPT2Code.compile ((toLExpF3 Y).code L ω j i t τ).flow).length ≤
      4 + 3 * QPBXFlow.opsB (toL τ) + 8 * portF3 cellsY (usubF (toL τ)) (toL τ) [] :=
    opsCF3 cellsY _ _ _ _ _ (toL τ)
  exact ⟨hcp, by omega, by omega⟩

end Budget
end QPCodex.RotationMask
