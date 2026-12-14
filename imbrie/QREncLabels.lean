import imbrie.QREncAsm
import imbrie.QPEncL1Hull
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncG
import imbrie.QPCodexCellRule
import imbrie.QPCodexCellRuleRun
import imbrie.QPCodexCellAsmFlow
import imbrie.QXFinal3

/-! # QREnc · where the window hypothesis of the revised encoder sits

Round of 2026-12-09, encoder revision. New file only.

The revised encoder restricts the guides further than rule 3 (non-owner rotations charge
nothing), so its minimal window can only be larger. This file brackets the new window
hypothesis `LabelBoundR` between two term-side functionals:

* `labF3_le_labF3R`: `labF3 (physical cells) ≤ labF3 (revised cells)`, for every term and cut;
  hence `labelBound_of_R : LabelBoundR → LabelBound` (the new hypothesis is at least as strong as
  the old one; **this is a strengthening of an open statement, flagged in the spec**);
* `labF3_le_labHull`: `labF3 cells ≤ 2 · labHull` for every cell map (the charge-free guide is in
  every restricted class); hence `labelBoundR_of_hull`: a hull bound `2·labHull ≤ 35000 n` on
  surviving terms implies `LabelBoundR`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTC CLEx
open QPBXEncF QPBXEncFChk QPBXEncG QPCodex.CellRule QPCodex.CellAsm QXFinal3

namespace QREnc

variable {L : ℕ}

/-- A copy of the (private) per-position drop set of rule 3. -/
def dropAtR (cells : Cells L) (U : Finset ℤ) (τ : LEx L) (p : List ℕ) : Finset ℤ :=
  ((atP τ p).map (dropped (cells p) U)).getD ∅

theorem restrictGuide_eq (cells : Cells L) (U : Finset ℤ) (τ : LEx L) (g : Gd) :
    restrictGuide cells U τ g =
      ⟨g.ori, g.side, fun p => g.chI p \ dropAtR cells U τ p, fun p => g.chO p \ dropAtR cells U τ p⟩ :=
  rfl

/-- Emptying the cells of a node only enlarges its drop set. -/
theorem dropped_mono (N : Finset (Fin L)) (U : Finset ℤ) (a : LEx L) :
    dropped N U a ⊆ dropped ∅ U a := by
  cases a with
  | un k S z z' a =>
    cases k with
    | conj T =>
      simp only [dropped]
      apply Finset.sdiff_subset_sdiff le_rfl
      intro x hx
      simp [keptSites, runsMeet, img] at hx
    | _ => exact le_rfl
  | _ => exact le_rfl

/-- If every position of `cells'` has the cells of `cells` or none, restricting along `cells'`
and then along `cells` is restricting along `cells'`. -/
theorem restrictGuide_twice (cells cells' : Cells L) (h : ∀ p, cells' p = cells p ∨ cells' p = ∅)
    (U : Finset ℤ) (τ : LEx L) (g : Gd) :
    restrictGuide cells U τ (restrictGuide cells' U τ g) = restrictGuide cells' U τ g := by
  have hsub : ∀ p, dropAtR cells U τ p ⊆ dropAtR cells' U τ p := by
    intro p
    unfold dropAtR
    cases atP τ p with
    | none => exact le_rfl
    | some a =>
      simp only [Option.map_some, Option.getD_some]
      rcases h p with hp | hp
      · rw [hp]
      · rw [hp]
        exact dropped_mono _ U a
  simp only [restrictGuide_eq, Gd.mk.injEq, true_and]
  constructor
  · funext p
    ext x
    have := @hsub p x
    simp only [Finset.mem_sdiff]
    tauto
  · funext p
    ext x
    have := @hsub p x
    simp only [Finset.mem_sdiff]
    tauto

/-- **The revised window is at least the rule-3 window**, whenever the revised cells are the
rule-3 cells or empty at each position. -/
theorem labF3_le_of_sub (cells cells' : Cells L) (h : ∀ p, cells' p = cells p ∨ cells' p = ∅)
    (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L) :
    labF3 cells plusAt val keep q τ ≤ labF3 cells' plusAt val keep q τ := by
  rw [← costF3_gOpt3 cells' plusAt val keep q τ, costF3_eq]
  calc
    labF3 cells plusAt val keep q τ ≤
        costF3 cells plusAt val keep q τ (restrictGuide cells' (usubF τ) τ
          (gOpt3 cells' plusAt val keep q τ)) := labF3_le_costF3 _ _ _ _ _ _ _
    _ = _ := by rw [costF3_eq, restrictGuide_twice cells cells' h]

/-- The revised cells are the physical cells or empty at every position. -/
theorem cellsR_or (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : QPBXM.Note L → Bool)
    (p : List ℕ) :
    cellsR F γ L ω j i t cut p = physicalCells F γ L ω j i t cut p ∨ cellsR F γ L ω j i t cut p = ∅ := by
  unfold cellsR ownedCells physicalCells
  cases hc : physicalClock F γ L ω j i t cut p with
  | none =>
    left
    have : dedupClock (physicalClock F γ L ω j i t cut) p = none := by
      unfold dedupClock; rw [hc]
    simp [this]
  | some s =>
    by_cases ho : owner (physicalClock F γ L ω j i t cut) s = p
    · left
      have : dedupClock (physicalClock F γ L ω j i t cut) p = some s := by
        unfold dedupClock; rw [hc]; simp [ho]
      simp [this]
    · right
      simp [dedupClock_other hc ho]

theorem labF3_le_labF3R (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) (cut : QPBXM.Note L → Bool)
    (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L) :
    labF3 (physicalCells F γ L ω j i t cut) plusAt val keep q τ ≤
      labF3 (cellsR F γ L ω j i t cut) plusAt val keep q τ :=
  labF3_le_of_sub _ _ (cellsR_or F γ L ω j i t cut) plusAt val keep q τ

/-- **Flag**: the new window hypothesis implies the old one (it is at least as strong). -/
theorem labelBound_of_R (P : DisorderLaw) (q : Par) (γ : ℝ) (w : ℕ)
    (h : LabelBoundR P q γ w) : LabelBound P q γ w := by
  intro L ω j i t hf τ hτ
  have hR : τ ∈ ltsC (toLExpR (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ)) L ω j i t := by
    rw [ltsC_R, ← ltsC_F3]
    exact hτ
  have h1 := h L ω j i t hf τ hR
  unfold termLabelsR at h1
  unfold termLabels
  exact (labF3_le_labF3R (F3 P q) γ L ω j i t
    (YRuleC.cut (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ) L ω j i t) _ _ _ _ (toL τ)).trans h1

/-- Restricting the charge-free guide gives the charge-free guide. -/
theorem restrictGuide_default (cells : Cells L) (U : Finset ℤ) (τ : LEx L) :
    restrictGuide cells U τ default = default := by
  rw [restrictGuide_eq]
  have h1 : ∀ p, (default : Gd).chI p = ∅ := fun _ => rfl
  have h2 : ∀ p, (default : Gd).chO p = ∅ := fun _ => rfl
  simp only [h1, h2, Finset.empty_sdiff]
  rfl

theorem rstG_default (U : Finset ℤ) (τ : LEx L) : QPBXEncG.rstG U τ default = default := by
  have h1 : ∀ p, (default : Gd).chI p = ∅ := fun _ => rfl
  have h2 : ∀ p, (default : Gd).chO p = ∅ := fun _ => rfl
  unfold QPBXEncG.rstG
  simp only [h1, h2, Finset.empty_sdiff]
  rfl

/-- **Every restricted window is at most twice the label hull** (charge-free guide). -/
theorem labF3_le_labHull (cells : Cells L) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (τ : LEx L) :
    labF3 cells plusAt val keep q τ ≤ 2 * QPBXFlow.labHull τ := by
  refine (labF3_le_costF3 cells plusAt val keep q τ default).trans ?_
  rw [costF3_eq, restrictGuide_default]
  have h := QPEncL1.winL_flF2_noCh plusAt val keep (usubF τ) default QPEncL1.noCh_default τ [] q
    (fun _ => false)
  rw [QPBXEncG.flF2_eq, rstG_default] at h
  exact h

/-- A hull bound on surviving terms implies the new window hypothesis. -/
theorem labelBoundR_of_hull (P : DisorderLaw) (q : Par) (γ : ℝ) (w : ℕ)
    (h : ∀ L ω j (i : (St (F3 P q) γ ω L j).ord.idx) (t : ShellIx (St (F3 P q) γ ω L j).aIdx),
      CapFail (F3 P q) γ L ω j i t → ∀ τ ∈ ltsC (toLExpR (QPBXTCLink.YRuleF3CO (P := P) (q := q) γ)) L ω j i t,
        2 * QPBXFlow.labHull (toL τ) ≤ w * grade (F3 P q) γ ω L j i) :
    LabelBoundR P q γ w := by
  intro L ω j i t hf τ hτ
  exact (labF3_le_labHull _ _ _ _ _ _).trans (h L ω j i t hf τ hτ)

end QREnc
