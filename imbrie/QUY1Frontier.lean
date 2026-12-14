import imbrie.TAFrontier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-! # QUY1Frontier · CP2-B (3.1), the frontier inequality, on an abstract leaf system

Round QA, work against upstream (2026-12-07), target `QUY1` (Theorem Y, first part). Log:
`imbrie/QU_Y1_log.md`.

**Source.** `CP2_Actual_Budget.md` (CP2-B) §1.2 (1.3)–(1.4) and §3 (3.1):
`W ≤ (4 + 2/θ)Δ + (2/3)#𝒫`, where `W` is the mass of the weak stops of the principal tree (an
antichain: the maximal nodes of the union of four classes), `Δ = n − |I_root|` the defect and `𝒫`
the processed cells. Paper argument: (1.4) for an antichain, (53) for fully covered nodes, the
dense-frontier bound `D′/θ ≤ 2Δ/θ` (1.3), and the two classes "aggregate-origin leaves" and
"maximal interior roots", each inside the processed cells.

**What is defined/proved here**: abstract leaf-system definitions (`rep`, `defect`, `Covered`,
`plen`, `Dense`, `defectN`) and basic lemmas (`card_biUnion_le`, `plen_le`, `rep_subset`,
`defect_mul`), building on `TAFrontier.lean`. -/

set_option autoImplicit false

noncomputable section
open Finset

namespace QUY1Frontier

section Abstract
variable {ι : Type} [DecidableEq ι]

/-- The repeated cells: cells lying in at least two leaves (CP2-B §1.2's set `O`). -/
def rep (LP : Finset ι) (cl : ι → Finset ℕ) : Finset ℕ :=
  (LP.biUnion cl).filter fun x => 1 < (LP.filter fun l => x ∈ cl l).card

/-- The defect in cells, `Δ_c = Σ_l ml l − |⋃ cells|` (CP2-B's `Δ = n − |I_root|`, times `s`). -/
def defect (LP : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ) : ℕ :=
  ∑ l ∈ LP, ml l - (LP.biUnion cl).card

/-- **(C) Fully covered** (CP2-B §3): every cell of the node lies in a leaf outside the node. -/
def Covered (LP : Finset ι) (cl : ι → Finset ℕ) (G : Finset ι) : Prop :=
  ∀ l0 ∈ G, ∀ x ∈ cl l0, ∃ l ∈ LP, l ∉ G ∧ x ∈ cl l

/-- The projected length of a node: its cells outside the repeated cells of the whole tree
(`|π I_v|`, in cells). -/
def plen (LP : Finset ι) (cl : ι → Finset ℕ) (G : Finset ι) : ℕ :=
  (G.biUnion cl \ rep LP cl).card

/-- **(D) `θ`-dense** (CP2-B §1.2: `|π I_v| ≤ (1 − θ) m_v`, in cells). -/
def Dense (LP : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ) (θ : ℝ) (G : Finset ι) : Prop :=
  θ * ((∑ l ∈ G, ml l : ℕ) : ℝ) ≤ ((∑ l ∈ G, ml l : ℕ) : ℝ) - (plen LP cl G : ℝ)

theorem card_biUnion_le (G : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ)
    (hle : ∀ l ∈ G, (cl l).card ≤ ml l) : (G.biUnion cl).card ≤ ∑ l ∈ G, ml l :=
  TA.card_biUnion_le_sum G cl ml hle

theorem plen_le (LP G : Finset ι) (cl : ι → Finset ℕ) (ml : ι → ℕ)
    (hle : ∀ l ∈ G, (cl l).card ≤ ml l) : plen LP cl G ≤ ∑ l ∈ G, ml l :=
  (card_le_card sdiff_subset).trans (card_biUnion_le G cl ml hle)

omit [DecidableEq ι] in
theorem rep_subset (LP : Finset ι) (cl : ι → Finset ℕ) : rep LP cl ⊆ LP.biUnion cl :=
  filter_subset _ _

/-! ## Normalized masses (`s` cells per unit of mass) -/

/-- The defect in units of mass, `Δ = Σ m − |⋃ cells| / s` (CP2-B `Δ = n − |I_root|`). -/
def defectN (LP : Finset ι) (cl : ι → Finset ℕ) (m : ι → ℕ) (s : ℕ) : ℝ :=
  ((∑ l ∈ LP, m l : ℕ) : ℝ) - ((LP.biUnion cl).card : ℝ) / s

theorem defect_mul (LP : Finset ι) (cl : ι → Finset ℕ) (m : ι → ℕ) {s : ℕ} (hs : 0 < s)
    (hle : ∀ l ∈ LP, (cl l).card ≤ s * m l) :
    (defect LP cl (fun l => s * m l) : ℝ) = s * defectN LP cl m s := by
  have hLPc : (LP.biUnion cl).card ≤ ∑ l ∈ LP, s * m l := card_biUnion_le LP cl _ hle
  unfold defect defectN
  rw [Nat.cast_sub hLPc, Nat.cast_sum, Nat.cast_sum, mul_sub, mul_sum]
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  congr 1
  · refine sum_congr rfl fun l _ => ?_
    exact Nat.cast_mul s (m l)
  · exact (mul_div_cancel₀ _ hs').symm

end Abstract

end QUY1Frontier
