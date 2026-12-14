import imbrie.PXState

/-! # PX · the generator term keeps supports (work order 3.2, `gen_term_supported`) -/

noncomputable section
open scoped Classical

namespace PX
open MBL Matrix ImbrieModel

/-- Conjugating by a product of gates, each supported inside `W` or off `W`, keeps support in `W`. -/
theorem conj_prod_supported {L : ℕ} (W : Finset (Fin L))
    (l : List (unitaryGroup (Config L) ℂ))
    (hl : ∀ g ∈ l, MFI.SupportedOn W (g : Op L) ∨
      ∃ V : Finset (Fin L), Disjoint V W ∧ MFI.SupportedOn V (g : Op L)) :
    ∀ A : Op L, MFI.SupportedOn W A →
      MFI.SupportedOn W (star (l.prod : Op L) * A * (l.prod : Op L)) := by
  induction l with
  | nil =>
    intro A hA
    simpa using hA
  | cons g l ih =>
    intro A hA
    have hg := hl g (List.mem_cons_self)
    have h1 : MFI.SupportedOn W (star (g : Op L) * A * (g : Op L)) := by
      rcases hg with hg | ⟨V, hV, hg⟩
      · exact ImbrieModel.IntervalAverage.SupportedOn.mul' (ImbrieModel.IntervalAverage.SupportedOn.mul' (ImbrieModel.IntervalAverage.SupportedOn.star' hg) hA) hg
      · have hc : Commute (g : Op L) A := BoundedMBL.commute_supported_disjoint hg hA hV
        have hu : star (g : Op L) * (g : Op L) = 1 := by
          simp [Unitary.star_mul_self_of_mem g.2]
        rw [mul_assoc, ← hc.eq, ← mul_assoc, hu, one_mul]
        exact hA
    have := ih (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) _ h1
    have e : star ((g :: l).prod : Op L) * A * ((g :: l).prod : Op L) =
        star (l.prod : Op L) * (star (g : Op L) * A * (g : Op L)) * (l.prod : Op L) := by
      simp only [List.prod_cons, Submonoid.coe_mul, star_mul, mul_assoc]
    rw [e]; exact this

variable {L : ℕ}

theorem gen_term_supported {X : State L} (hX : J1 X) {K : Finset (Fin X.part.n)} {A : Op L}
    (hA : MFI.SupportedOn (X.part.phys K) A) :
    MFI.SupportedOn (X.part.phys K) (star (X.S : Op L) * A * (X.S : Op L)) := by
  unfold State.S BHComponents.gates Partition.parts
  rw [List.map_ofFn]
  refine conj_prod_supported _ _ ?_ A hA
  intro g hg
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hg
  by_cases hc : c ∈ K
  · exact Or.inl ((hX.gate c).mono (X.part.cell_subset_phys hc))
  · refine Or.inr ⟨X.part.cell c, ?_, hX.gate c⟩
    rw [Finset.disjoint_left]
    intro i hi hi'
    rw [X.part.mem_phys] at hi'
    exact hc (by rwa [X.part.cellOf_eq hi] at hi')

end PX
