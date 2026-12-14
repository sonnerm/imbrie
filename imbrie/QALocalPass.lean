import imbrie.QAProtected
import imbrie.I1RLDefs
import imbrie.QUNearDef
import imbrie.QUNearStep
import imbrie.QUNvNF
import imbrie.QULocNF
import imbrie.QAExcessRun
import imbrie.QAExcessPass

/-! # Carrying shifts and charging only promotions in the interval of interest -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX.PW I1RLDefs QUNear QUNv QULocNF

namespace QAProtected.Local
variable {L : ℕ}

def Covers (H : Finset (Fin L)) (R : Finset (Fin L) → Prop)
    (S : Finset (Fin L)) (D : Op L) (A : ℝ) {Z Z' : GState L} (E : LocIso (UL L) Z Z') : Prop :=
  ∃ (c : Z.st.aIdx → Op L) (η : Z.st.aIdx → ℝ), (∀ j, Shift S (c j)) ∧ ∑ j, c j = D ∧
    (∀ j, MFI.SupportedOn (aSupp Z j ∪ Hᶜ) (c j)) ∧
    (∀ j, 0 ≤ η j) ∧
    (∀ j, R (aSupp Z j) → ∀ Ψ : QPGauge.Phase (Config L),
      ‖QPGauge.cj Ψ.U (Z'.st.atom (eaU E j)).op - (Z.st.atom j).op - c j‖ ≤ η j) ∧
    ∑ j, η j ≤ A

variable {Y Y' : GState L} {P P' : PX.Params}
    (C : PCtx P P' Y Y') (π : I1WPass.Prim Y.st) (π' : I1WPass.Prim Y'.st)
    {H S V : Finset (Fin L)} {D : Op L} {A M : ℝ}

theorem Covers.rematch {R : Finset (Fin L) → Prop}
    {a : LocIso (UL L) Y Y'} (h : Covers H R S D A a) (o : LocIso (UL L) Y Y') :
    Covers H R S D A (QAExcess.rematch a o) := h

theorem old (j : Y.st.aIdx) :
    aSuppN P Y (lF P Y) (.inl j) = aSupp Y j := by
  unfold aSuppN aSupp
  simp only [aBookN, aKindN, kindSupp_eraseρ]

theorem weak (h : Covers H (· ⊆ V) S D A C.e)
    (hd : ∀ i, (π'.gd i).IsDiag)
    (hp : (∑ i : QAExcess.Short P Y, if Y.st.part.phys (Y.st.ord.entry i.1).book ⊆ V then
      ‖π'.gd (eoU C.e i.1) - π.gd i.1‖ else 0) ≤ M) :
    Covers H (· ⊆ V) S D (A + M) (passIsoN C π π') := by
  obtain ⟨c, η, hl, hc, hsu, hn, ha, hs⟩ := h
  let E := atomE P Y (lF P Y) π
  let b := fun i : QAExcess.Short P Y => if Y.st.part.phys (Y.st.ord.entry i.1).book ⊆ V then
    ‖π'.gd (eoU C.e i.1) - π.gd i.1‖ else 0
  refine ⟨fun j => Sum.elim c (fun _ => 0) (E j), fun j => Sum.elim η b (E j),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change Shift S (Sum.elim c (fun _ => 0) (E j))
    cases E j with
    | inl i => exact hl i
    | inr _ => exact Shift.zero
  · rw [Equiv.sum_comp E (Sum.elim c (fun _ => 0)), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero, hc]
  · intro j
    rw [aSupp_atomE]
    change MFI.SupportedOn (aSuppN P Y (lF P Y) (E j) ∪ Hᶜ) (Sum.elim c (fun _ => 0) (E j))
    cases E j with
    | inl i => rw [old]; exact hsu i
    | inr _ => exact QPRLV2.supp_zero' _
  · intro j
    change 0 ≤ Sum.elim η b (E j)
    cases E j with
    | inl i => exact hn i
    | inr i => change 0 ≤ b i; unfold b; split <;> positivity
  · intro j hj Ψ
    rw [aSupp_atomE] at hj
    change aSuppN P Y (lF P Y) (E j) ⊆ V at hj
    rw [op_atomE, op_atomE, eaU_apply, passIsoN_ea]
    change ‖QPGauge.cj Ψ.U (aOpN P' Y'.st (lF P' Y') π' (cA C (E j))) -
      aOpN P Y.st (lF P Y) π (E j) - Sum.elim c (fun _ => 0) (E j)‖ ≤
      Sum.elim η b (E j)
    revert hj
    cases E j with
    | inl i =>
      intro hi
      rw [old] at hi
      exact ha i hi Ψ
    | inr i =>
      intro hi
      have hv : Y.st.part.phys (Y.st.ord.entry i.1).book ⊆ V :=
        Finset.subset_union_left.trans hi
      change ‖QPGauge.cj Ψ.U (π'.gd (eoU C.e i.1)) - π.gd i.1 - 0‖ ≤ b i
      unfold b
      rw [sub_zero, QPGauge.cj_of_isDiag Ψ (hd _), QUNear.ite_pos' hv]
  · rw [Equiv.sum_comp E (Sum.elim η b), Fintype.sum_sum_type]
    exact add_le_add hs hp

end QAProtected.Local
