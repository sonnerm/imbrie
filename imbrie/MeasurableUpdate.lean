import imbrie.ext.bounded_mbl.MeasurableCoreBasis

/-! # A measurable choice of exact local diagonal updates -/

open MBL Matrix MBL.Imbrie BoundedMBL MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace ImbrieModel

/-- A compact unitary fiber gives a Borel gate even when the local eigenvalues
are degenerate. The chosen gate has the specified flip set and support, and
its diagonal increment has the same support. -/
theorem measurable_controlled_diagonal_update {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {L : ℕ} (F W : Finset (Fin L)) (D H : X → Op L)
    (hD : Continuous D) (hH : Continuous H)
    (existsUpdate : ∀ x, ∃ U : unitaryGroup (Config L) ℂ,
      ControlledOn F W U.val ∧ MFI.SupportedOn W (inEigenbasis U (H x) - D x) ∧
        (inEigenbasis U (H x) - D x).IsDiag) :
    ∃ f : X → unitaryGroup (Config L) ℂ, Measurable f ∧ ∀ x,
      ControlledOn F W (f x).val ∧ MFI.SupportedOn W (inEigenbasis (f x) (H x) - D x) ∧
        (inEigenbasis (f x) (H x) - D x).IsDiag := by
  let G := unitaryGroup (Config L) ℂ
  have compact : IsCompact (G : Set (Op L)) :=
    (isCompact_closedBall (0 : Op L) 1).of_isClosed_subset isClosed_unitary (by
      intro U hu
      simpa [Metric.mem_closedBall] using
        (CStarRing.norm_coe_unitary (⟨U,hu⟩ : unitary (Op L))).le)
  let : CompactSpace G := isCompact_iff_compactSpace.mp compact
  let gate (p : X × G) : Op L := p.2.val
  let update (p : X × G) := inEigenbasis p.2 (H p.1) - D p.1
  have gcont : Continuous gate := continuous_subtype_val.comp continuous_snd
  have ucont : Continuous update :=
    ((gcont.mul (hH.comp continuous_fst)).mul gcont.star).sub (hD.comp continuous_fst)
  have flips : IsClosed {p : X × G | FlipsIn F (gate p)} := by
    simp only [FlipsIn, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq (gcont.matrix_elem s t) continuous_const
  have supp (M : X × G → Op L) (mcont : Continuous M) :
      IsClosed {p : X × G | MFI.SupportedOn W (M p)} := by
    simp only [MFI.SupportedOn, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun P =>
      isClosed_eq (continuous_const.mul mcont) (mcont.mul continuous_const)
  have diag : IsClosed {p : X × G | (update p).IsDiag} := by
    simp only [Matrix.IsDiag, Pairwise, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq (ucont.matrix_elem s t) continuous_const
  let R : Set (X × G) := {p | ControlledOn F W (gate p) ∧
    MFI.SupportedOn W (update p) ∧ (update p).IsDiag}
  have eq : R = {p | FlipsIn F (gate p)} ∩
      ({p | MFI.SupportedOn W (gate p)} ∩
        ({p | MFI.SupportedOn W (update p)} ∩ {p | (update p).IsDiag})) := by
    ext p
    exact ⟨fun h => ⟨h.1.flips, h.1.support, h.2⟩, fun h => ⟨⟨h.1,h.2.1⟩, h.2.2⟩⟩
  have closed : IsClosed R := eq ▸ flips.inter ((supp gate gcont).inter ((supp update ucont).inter diag))
  exact compact_selector R closed existsUpdate

end ImbrieModel
