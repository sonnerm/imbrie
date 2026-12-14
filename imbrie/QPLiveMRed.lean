import imbrie.QPLiveMSum
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFChkFix

/-! # QPLiveMRed · LIVE-MASS-R from five frozen pieces (reduction, proved)

Roadmap leaf M2, log `QP_LIVEM_log.md`. No existing file is edited.

At a capped shell write `e₀ = texShellAtC F γ ω L j i t`, `cut = Y.cut L ω j i t`,
`N = newCells F γ ω L`, `lst = liveList cut true (j+1) e₀` (the live shells by occurrence, as
`(σ.S, σ.clock, b)`), `U = rootS e₀` (the root window) and `n = grade F γ ω L j i`.

The frozen pieces (all `def … : Prop`):

* `LiveChronR Y`  (Dan's L3, weak form): every live entry has `b ≤ j`;
* `LiveInRootR Y` (Dan's L5 (d)): every live window lies in the root window `U`;
* `LivePlyR Y D`  (Dan's L4 + L5 (a)–(c), whole-run form): for every clock `s < j` and site `x`, at
  most `D` live entries active at `s` have `x` in the runs of `N s` meeting their window;
* `BornRunR F γ Cg Ci` (Dan's L1 + L2, whole-run form, unit box): for every set `U`,
  `Σ_{s<j} |runsMeet (N s) U| ≤ Cg · a_j + Ci · |hull U|` (`a_j = F.par.a j`);
* `RootWinR Y Cu`: `|hull U| ≤ Cu · n`;
* `ScaleR F γ c`: `a_j ≤ c · n` (proved at `F3` with `c = 10/17` in `QPLiveMF3`).

**`liveMassR_of_pieces`**: these give `LiveMassRStmt Y (D · (Cg · c + Ci · Cu))`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QPBXT

namespace QPLiveM

open QPBXTC QPBXEncF QPBXEncFChk

/-- The window of a root shell (`∅` for any other node). -/
def rootS {L : ℕ} : CEx L → Finset (Fin L)
  | .shell σ _ _ _ _ _ _ => σ.S
  | _ => ∅

variable {F : RuleFam} {γ : ℝ}

/-- The live list at a capped shell. -/
def lstAt (Y : YRuleC F γ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : List (Ent L) :=
  liveList (Y.cut L ω j i t) true (j + 1) (texShellAtC F γ ω L j i t)

/-- **L3 (weak form)**: every live entry ends by the clock `j` of the root. -/
def LiveChronR (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ e ∈ lstAt Y L ω j i t, e.2.2 ≤ j

/-- **L5 (d)**: every live window lies in the root window. -/
def LiveInRootR (Y : YRuleC F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ e ∈ lstAt Y L ω j i t, e.1 ⊆ rootS (texShellAtC F γ ω L j i t)

/-- **The ply of the live windows, whole-run form** (L4 with L5 (a)–(c), and: a run of new cells of
clock `s` lies in one root cell). Paper value `D = 2`. -/
def LivePlyR (Y : YRuleC F γ) (D : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (s : ℕ), s < j → ∀ x : Fin L,
        (lstAt Y L ω j i t).countP
          (fun e => decide (Act s e ∧ x ∈ runsMeet (newCells F γ ω L s) e.1)) ≤ D

/-- **BORN-MASS, whole-run form** (L1 + L2 with the unit box): the whole runs of the new cells of
the clocks `s < j` that meet a set `U`. Paper values `Cg = G q₋/(q₋ − 1) ≈ 524.6`, `Ci ≈ 10^{-13}`. -/
def BornRunR (F : RuleFam) (γ Cg Ci : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → F.HardIn L ω → ∀ (j : ℕ) (U : Finset (Fin L)),
    ((∑ s ∈ Finset.range j, (runsMeet (newCells F γ ω L s) U).card : ℕ) : ℝ) ≤
      Cg * (F.par.a j : ℝ) + Ci * ((QPBXT.ivOf U).len : ℝ)

/-- **The root window is linear** (hull form). -/
def RootWinR (F : RuleFam) (γ Cu : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ((QPBXT.ivOf (rootS (texShellAtC F γ ω L j i t))).len : ℝ) ≤ Cu * grade F γ ω L j i

/-- **The scale against the grade**: `a_j ≤ c · n` at a capped shell. -/
def ScaleR (F : RuleFam) (γ c : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      (F.par.a j : ℝ) ≤ c * grade F γ ω L j i

/-- **LIVE-MASS-R from the pieces.** -/
theorem liveMassR_of_pieces {Y : YRuleC F γ} {D : ℕ} {Cg Ci Cu c : ℝ} (hCg : 0 ≤ Cg)
    (hCi : 0 ≤ Ci) (hC : LiveChronR Y) (hR : LiveInRootR Y) (hP : LivePlyR Y D)
    (hB : BornRunR F γ Cg Ci) (hW : RootWinR F γ Cu) (hS : ScaleR F γ c) :
    LiveMassRStmt Y (D * (Cg * c + Ci * Cu)) := by
  intro L ω j i t hf
  set U := rootS (texShellAtC F γ ω L j i t)
  set N := newCells F γ ω L
  have h1 : liveMassR (Y.cut L ω j i t) N true (j + 1) (texShellAtC F γ ω L j i t) =
      ∑ s ∈ Finset.range j, actSum N s (lstAt Y L ω j i t) := by
    rw [liveMassR_eq_sum]
    exact liveSum_eq_sum_range N j _ (hC L ω j i t hf)
  have h2 : ∑ s ∈ Finset.range j, actSum N s (lstAt Y L ω j i t) ≤
      D * ∑ s ∈ Finset.range j, (runsMeet (N s) U).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s hs =>
      actSum_le_ply N s U _ (hR L ω j i t hf) D
        (hP L ω j i t hf s (Finset.mem_range.1 hs))
  have h3 := hB L ω hf.1 hf.2.1 j U
  have h4 := hW L ω j i t hf
  have h5 := hS L ω j i t hf
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h12 : (liveMassR (Y.cut L ω j i t) N true (j + 1) (texShellAtC F γ ω L j i t) : ℝ) ≤
      D * ((∑ s ∈ Finset.range j, (runsMeet (N s) U).card : ℕ) : ℝ) := by
    rw [h1]; exact_mod_cast h2
  calc _ ≤ _ := h12
    _ ≤ D * (Cg * (F.par.a j : ℝ) + Ci * ((QPBXT.ivOf U).len : ℝ)) := by gcongr
    _ ≤ D * (Cg * (c * grade F γ ω L j i) + Ci * (Cu * grade F γ ω L j i)) := by gcongr
    _ = D * (Cg * c + Ci * Cu) * grade F γ ω L j i := by ring

end QPLiveM
