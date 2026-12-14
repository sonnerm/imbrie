import imbrie.QFEtEng
import imbrie.SLPolar
import imbrie.QUO2aRun
import imbrie.QPT1Price
import imbrie.QRS4CInv
import imbrie.QUNearDef
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.I1OpStep
import imbrie.ext.Definitions
import imbrie.QRD8Route
import imbrie.I1RLDefs
import imbrie.RSDefs
import imbrie.I1OpRun

/-! # QFEtRdr · reader tables' ledger on a core row: reduction to support disjointness

Task `et5-rdr` of round five (track `engtyi`). New file; nothing existing is edited.

`ReaderSupp` : at every pair, every correspondence `E`, every core table `j₀`, every other table atom `j`
has an operator supported on a set `K` disjoint from the core block `clip L (tB τ₀)` (and its image, at the
second point, on `K'` disjoint from it).  `readerLedg_of_supp` : with the labels of the row agreeing off the
core block, every such table is `Blind2`, so the filter of `QFEtEng.ReaderLedg` is empty.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX.RS QPRun

namespace QFEtRdr
open QPT1Price QPRLT1 QUO2aRun I1OpStep I1OpRun
open I1RLDefs QUNear QRD8 ImbrieModel.SLPolar QRS4C

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

variable (F par' γ L e) in
/-- **The support statement for the reader tables.** At every pair of `D` along the dilation of `S`, every
correspondence `E`, every core table `j₀`, every other table atom `j`: the operator of `j` at the first
state, and of its image `eaU E j` at the second, are supported off the core block. -/
def ReaderSupp (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ} (τ₀ : TIx L (birthsAt (decH r.1) k)) : Prop :=
  ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
    ∀ (E : LocIso (UL L)
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn x (jOf F.par e)).Y
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn (dil S u x) (jOf F.par e)).Y)
      (j₀ : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx),
      TabOf ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j₀) (clip L (tB τ₀)) →
      ∀ j : (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).aIdx, j ≠ j₀ →
        ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).IsTable →
        ∃ K K' : Finset (Fin L),
          MFI.SupportedOn K ((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).op ∧
          Disjoint K (clip L (tB τ₀)) ∧
          MFI.SupportedOn K'
            ((stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)).atom (eaU E j)).op ∧
          Disjoint K' (clip L (tB τ₀))

/-- **The reader tables' ledger from support disjointness.** If the row's two labels agree off the core
block, then every reader table is blind at both points, so the sum of `ReaderLedg` is empty and `0 ≤ βT`
closes it. -/
theorem readerLedg_of_supp (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ))
    (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1) k)) (W ε us : ℝ) (φ : coords e → Fin L → ℝ)
    (βT : coords e → ℝ)
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (h : ReaderSupp F par' γ L e r T D S Rx cn τ₀)
    (hβ : ∀ c ∈ S, 0 ≤ βT c) :
    QFEtEng.ReaderLedg F par' γ L e r T D S Rx cn τ₀ W ε us φ βT := by
  intro x hx u hu hux E j₀ hj₀ c hc
  have hemp : (Finset.univ.filter (fun j =>
      (((stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)).atom j).IsTable ∧ j ≠ j₀) ∧
        ¬ Blind2 E (labL r.2.2.1) (labL r.2.2.2) j)) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun j _ => ?_
    rintro ⟨⟨ht, hne⟩, hnb⟩
    obtain ⟨K, K', hK, hKd, hK', hKd'⟩ := h x hx u hu hux E j₀ hj₀ j hne ht
    apply hnb
    refine ⟨QUCore.dd_eq_zero_of_supp hK fun y hy => huv y fun hc' => ?_,
      QUCore.dd_eq_zero_of_supp hK' fun y hy => huv y fun hc' => ?_⟩
    · exact Finset.disjoint_left.mp hKd hy hc'
    · exact Finset.disjoint_left.mp hKd' hy hc'
  rw [hemp, Finset.sum_empty]
  exact hβ c hc

end QFEtRdr
