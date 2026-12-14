import imbrie.QFEtEng
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.I1ZDefs
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRD8Route
import imbrie.QRS4C
import imbrie.QRS4CInv
import imbrie.QUNearDef
import imbrie.QUO2aRun

/-! # QFEtBlind · round four, `engtyi`, worker `lowblind`

`QFEtEng.LowBlind` (the low non-table atoms are blind at both points) from the trichotomy `QUCore.Tri`
(`QUCoreRest.tri_row`), and the consumer check into `QFEtEng.trSecL_of_reader`. New file; nothing existing is edited. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QFEtBlind
open QPT1Price QPRLT1 QUO2aRun I1OpStep I1OpRun I1ZDefs
open I1RLDefs QUNear QRD8 ImbrieModel.SLPolar QRS4C

/-- Table kinds are detected by the erased kind. -/
theorem isTable_kind_iff {L : ℕ} {k k' : AtomKind L} (h : eraseρ k' = eraseρ k) :
    (∃ K ρ, k' = AtomKind.table K ρ) ↔ ∃ K ρ, k = AtomKind.table K ρ := by
  cases k <;> cases k' <;> simp_all [eraseρ]

/-- **`eaU` of a correspondence preserves tableness** (kinds correspond up to `eraseρ`). -/
theorem isTable_eaU {L : ℕ} {Y Y' : GState L} (E : LocIso (UL L) Y Y') (j : Y.st.aIdx) :
    (Y'.st.atom (eaU E j)).IsTable ↔ (Y.st.atom j).IsTable := by
  have hk := E.ea_kind ⟨j, Finset.subset_univ _⟩
  rw [eaU_apply]
  exact isTable_kind_iff hk

section Leaf
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-- **(1) Blindness of the low non-table atoms from `Tri` at both points.** -/
theorem lowBlind_of_tri (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ)
    (htri : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QUCore.Tri (stF F par' γ L e r cn x (piM F par' γ L e r T Rx cn x x)) m
        (labL r.2.2.1) (labL r.2.2.2) ∧
      QUCore.Tri (stF F par' γ L e r cn (dil S u x) (piM F par' γ L e r T Rx cn x x)) m
        (labL r.2.2.1) (labL r.2.2.2)) :
    QFEtEng.LowBlind F par' γ L e r T D S Rx cn m := by
  intro x hx u hu hux E j hjt hjh
  obtain ⟨hx1, hy1⟩ := htri x hx u hu hux
  refine ⟨?_, ?_⟩
  · rcases hx1 j with h | h | h
    · exact h
    · exact absurd h hjh
    · exact absurd h hjt
  · rcases hy1 (eaU E j) with h | h | h
    · exact h
    · exact absurd ((highPos_eaU E m j).1 h) hjh
    · exact absurd ((isTable_eaU E j).1 h) hjt

/-- **(2) Blindness from `tri_row` at both samples.** -/
theorem lowBlind_row (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hfl : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ z : coords e → ℝ, (z = x ∨ z = dil S u x) →
      QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z k).st ∧
      Monotone (WT F par' γ (ofBox e z)).P.a ∧
      (WT F par' γ (ofBox e z)).P.a
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z (k + 1)).Y.st.k = m) :
    QFEtEng.LowBlind F par' γ L e r T D S Rx cn m := by
  refine lowBlind_of_tri r T D S Rx cn m fun x hx u hu hux => ?_
  have go : ∀ z : coords e → ℝ, (z = x ∨ z = dil S u x) →
      QUCore.Tri (stF F par' γ L e r cn z (piM F par' γ L e r T Rx cn x x)) m
        (labL r.2.2.1) (labL r.2.2.2) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hfl x hx u hu hux z hz
    have := QUCore.tri_row F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z hk τ₀ h1 huv h2
    rw [h3] at this
    exact this
  exact ⟨go x (Or.inl rfl), go _ (Or.inr rfl)⟩

/-- **(3) Consumer check: the reader sector `TRSecL` from `hfl` and the reader ledger.** -/
theorem trSecL_row (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hfl : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ z : coords e → ℝ, (z = x ∨ z = dil S u x) →
      QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z k).st ∧
      Monotone (WT F par' γ (ofBox e z)).P.a ∧
      (WT F par' γ (ofBox e z)).P.a
        (runR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z (k + 1)).Y.st.k = m)
    {W ε us : ℝ} {φ : coords e → Fin L → ℝ} {βT : coords e → ℝ}
    (hread : QFEtEng.ReaderLedg F par' γ L e r T D S Rx cn τ₀ W ε us φ βT) :
    QFEtEng.TRSecL F par' γ L e r T D S Rx cn τ₀ m W ε us φ βT :=
  QFEtEng.trSecL_of_reader r T D S Rx cn τ₀ m
    (lowBlind_row r T D S Rx cn m hk τ₀ huv hfl) hread

/-! ## (4) The floor does not depend on the sample -/

/-- **The PX clock of every provider run is `j + 1`** (start clock `1`, one per history clock). [Lean] -/
theorem clock_runR_val (r : RowKey) (R : Prov L) (cn : TabMode) (z : coords e → ℝ) (j : ℕ) :
    (runR F par' γ L e r R cn z j).Y.st.k = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [QUCore.clock_runR, ih]

/-- **The floor of `tri_row` is sample-free:** `a_{k+2}` of the rule's parameters, at every input. [Lean] -/
theorem floor_indep (r : RowKey) (R : Prov L) (cn : TabMode) (z : coords e → ℝ) (k : ℕ) :
    (WT F par' γ (ofBox e z)).P.a (runR F par' γ L e r R cn z (k + 1)).Y.st.k = (F.P γ).a (k + 2) := by
  rw [clock_runR_val]
  rfl

/-- **`Monotone` of the schedule is sample-free.** [Lean] -/
theorem mono_indep (z : coords e → ℝ) :
    Monotone (WT F par' γ (ofBox e z)).P.a ↔ Monotone (F.P γ).a := Iff.rfl

/-- **(2') `lowBlind_row` with the floor equality and monotonicity asked at the base sample only.** [Lean] -/
theorem lowBlind_row' (r : RowKey) (T : Bix → Prop) (D : Set (coords e → ℝ)) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m : ℕ) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1) k))
    (huv : ∀ i, i ∉ clip L (tB τ₀) → (labL r.2.2.1 : Config L) i = labL r.2.2.2 i)
    (hfl : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → ∀ z : coords e → ℝ, (z = x ∨ z = dil S u x) →
      QUT1Ref.AtomSupp (QCRem.zR F par' γ L e r (frzProv (piM F par' γ L e r T Rx cn x x)) cn z k).st)
    (hmono : Monotone (F.P γ).a) (hm : (F.P γ).a (k + 2) = m) :
    QFEtEng.LowBlind F par' γ L e r T D S Rx cn m :=
  lowBlind_row r T D S Rx cn m hk τ₀ huv fun x hx u hu hux z hz =>
    ⟨hfl x hx u hu hux z hz, hmono, (floor_indep r _ cn z k).trans hm⟩

end Leaf
end QFEtBlind
