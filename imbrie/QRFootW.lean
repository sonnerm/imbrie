import imbrie.QRL6V2C2
import imbrie.QRL6V2CP
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPClsWin
import imbrie.QRL6
import imbrie.QRL6V2
import imbrie.QUY1Tree
import imbrie.QRL6V2C

/-! # QRFootW · payoff of the window-only footprint `FootN` (re-frozen 2026-12-09, Michael)

With `FootN σ x ↔ ∃ I ∈ σ.wins, InIv I x`, `ProjHull` allows its two sites `x₁, x₂` in DIFFERENT windows of
the node (`wins.length ≤ 3`), whereas `QRL6E.ProjHullW` demands one window. So `ProjHull ⊆ ProjHullW` is
false in general (two separated windows, `u` in the gap) and `AntiChain2Z` does not follow from
`AntiChain2W` by pure logic. It follows instead from the same tree-side input: `CellIv` is stated per window
SITE, so `entry_nodeZ` (the `QRL6V2C.entry_node` proof) needs only `FootN`, not one window. We therefore
re-run the `antiChain2W_of_cellIv` argument with `ProjHull`, and get `L6cStmtV2`, `PointPlyStmtV2`
unconditionally. No ctx site is used anywhere. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop

namespace QRFootW

open QPClsWin QRL6 QRL6V2 QRL6V2C

open QUY1Tree

section Red
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ}

/-- `QRL6V2C.entry_node` with `ProjHull` (sites in possibly different windows) in place of `ProjHullW`. -/
theorem entry_nodeZ {θ : ℝ} (hθ : θ ≤ 1) (hCI : CellIvStmt F γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) {u : ℕ} {e : List ℕ × SInfo L × KRow}
    (he : e ∈ tagPF F γ ω τ) (hr : rootInfo τ ≠ some e.2.1) (hz : ¬ zsStop₀ F γ θ L ω j i t τ e.2.1)
    (hW : ProjHull (rootCell (St F γ ω L j)) (QRM7.repF F γ L ω j i) e.2.1 u) :
    ∃ q, e.1 = [0, 0] ++ q ∧ ∃ lo hi n, n ∈ (below (QPBXY.rootT F γ L ω j i) (q ++ [0])).biUnion
        (leafCells (QPBXY.rootT F γ L ω j i) (rootCell (St F γ ω L j))) ∧
      PNode (QRM7.repF F γ L ω j i) u
        (· ∈ nodeCells (QPBXY.rootT F γ L ω j i) (rootCell (St F γ ω L j)) q) lo hi n := by
  obtain ⟨q, hq, hsh⟩ := QRL6G.tagPF_shO hτ he hr
  have hns : ¬ QPBXY.StopAt F γ θ L ω j i (q ++ [0]) := fun hs => hz ⟨q, hsh, hs⟩
  have hnd := fun hd => hns (Or.inr (Or.inr hd))
  obtain ⟨n, hn, hnr⟩ := nrep_of_not_dense hθ hnd
  have hbne : (below (QPBXY.rootT F γ L ω j i) (q ++ [0])).Nonempty := by
    obtain ⟨l, hl, -⟩ := Finset.mem_biUnion.1 hn
    exact ⟨l, hl⟩
  obtain ⟨hiv, hwin⟩ := hCI L ω j i t hf q e.2.1 hsh hbne
  obtain ⟨x₁, x₂, ⟨I₁, hI₁, hx₁⟩, ⟨I₂, hI₂, hx₂⟩, hu₁, hu₂⟩ := hW
  obtain ⟨⟨c₁, hc₁, hc₁'⟩, -⟩ := hwin I₁ hI₁ x₁ hx₁
  obtain ⟨-, ⟨c₂, hc₂, hc₂'⟩⟩ := hwin I₂ hI₂ x₂ hx₂
  have hnm : n ∈ nodeCells (QPBXY.rootT F γ L ω j i) (rootCell (St F γ ω L j)) q := by
    obtain ⟨l, hl, hl'⟩ := Finset.mem_biUnion.1 hn
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_union_left _ hl, hl'⟩
  exact ⟨q, hq, _, _, n, hn, ⟨hiv, ⟨c₁, hc₁, hc₁'⟩, ⟨c₂, hc₂, hc₂'⟩, hu₁, hu₂, hnm, hnr⟩⟩

/-- **L6c v2 (`ProjHull` form) from the cell-interval property** (every `θ ≤ 1`). -/
theorem antiChain2Z_of_cellIv {θ : ℝ} (hθ : θ ≤ 1) (hCI : CellIvStmt F γ) :
    AntiChain2Z F γ cut (zsStop₀ F γ θ) := by
  intro L ω j i t hf τ hτ hne u e₁ e₂ e₃ h₁ h₂ h₃ d₁₂ d₁₃ d₂₃ hq
  have g₁ := hq e₁ (by simp)
  have g₂ := hq e₂ (by simp)
  have g₃ := hq e₃ (by simp)
  obtain ⟨q₁, p₁, l₁, k₁, n₁, m₁, a₁⟩ := entry_nodeZ hθ hCI hf hτ h₁ g₁.1 g₁.2.1 g₁.2.2
  obtain ⟨q₂, p₂, l₂, k₂, n₂, m₂, a₂⟩ := entry_nodeZ hθ hCI hf hτ h₂ g₂.1 g₂.2.1 g₂.2.2
  obtain ⟨q₃, p₃, l₃, k₃, n₃, m₃, a₃⟩ := entry_nodeZ hθ hCI hf hτ h₃ g₃.1 g₃.2.1 g₃.2.2
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨i12, i21, i13, i31, i23, i32⟩ := hno
  rw [p₁, p₂] at i12 i21
  rw [p₁, p₃] at i13 i31
  rw [p₂, p₃] at i23 i32
  have q12 : q₁ ≠ q₂ := fun h => d₁₂ (by rw [p₁, p₂, h])
  have q13 : q₁ ≠ q₃ := fun h => d₁₃ (by rw [p₁, p₃, h])
  have q23 : q₂ ≠ q₃ := fun h => d₂₃ (by rw [p₂, p₃, h])
  have j12 : ¬ NodeIn q₁ q₂ := fun h => i12 (nodeIn_lift h)
  have j21 : ¬ NodeIn q₂ q₁ := fun h => i21 (nodeIn_lift h)
  have j13 : ¬ NodeIn q₁ q₃ := fun h => i13 (nodeIn_lift h)
  have j31 : ¬ NodeIn q₃ q₁ := fun h => i31 (nodeIn_lift h)
  have j23 : ¬ NodeIn q₂ q₃ := fun h => i23 (nodeIn_lift h)
  have j32 : ¬ NodeIn q₃ q₂ := fun h => i32 (nodeIn_lift h)
  exact core3 a₁ a₂ a₃ (own_out q12 j12 j21 m₂ a₂.nrep) (own_out q13 j13 j31 m₃ a₃.nrep)
    (own_out q12.symm j21 j12 m₁ a₁.nrep) (own_out q23 j23 j32 m₃ a₃.nrep)
    (own_out q13.symm j31 j13 m₁ a₁.nrep) (own_out q23.symm j32 j23 m₂ a₂.nrep)

end Red

section Final
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **L6c v2 (frozen, `ProjHull` form), unconditional.** -/
theorem l6cV2_final (P : DisorderLaw) (γ : ℝ) : L6cStmtV2 Crec P γ :=
  fun hγ => antiChain2Z_of_cellIv (by norm_num) (cellIvStmt_F3q hγ)

/-- **`PointPlyStmtV2` (M7 W4), unconditional.** -/
theorem pointPlyV2_final (P : DisorderLaw) (γ : ℝ) : PointPlyStmtV2 Crec P γ :=
  QRL6V2CP.pointPly_ofV2 (QRL6V2CP.clockPly_of_cdV2 (l6cV2_final P γ) (QRL6D.l6d P γ))
    (QRL6A.l6a P γ 0 0)

end Final

end QRFootW
