import imbrie.FrozenEpochStep
import imbrie.LogCubedEpochFootprintTrial

/-! # Canonical support coefficients of a frozen epoch -/

noncomputable section

open MBL Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FrozenEpoch

open Interaction LogCubedEpochFootprint

variable {L : ℕ} {ι κ χ ξ : Type} [Fintype ι] [Fintype κ] [Fintype χ] [Fintype ξ]

theorem accepted_piece (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) (S : Region L) :
    (accepted e g d old X.offPart).piece S =
      if Pass e g d old S then X.piece S-realDiag (X.piece S) else 0 := by
  have eq := regroup_same X (accepted e g d old X.offPart) (selectMap (Pass e g d old))
    (fun _ => rfl) (fun j => by
      by_cases h : Pass e g d old (X.region j) <;>
        simp [accepted, Interaction.select, selectMap, offMap, Interaction.offPart,
          Interaction.difference, Interaction.diagPart, h]) S
  by_cases h : Pass e g d old S <;> simpa [selectMap,offMap,h] using eq

theorem deferred_piece (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) (S : Region L) :
    (deferred e g d old X.offPart).piece S =
      if ¬ Pass e g d old S then X.piece S-realDiag (X.piece S) else 0 := by
  have eq := regroup_same X (deferred e g d old X.offPart) (selectMap fun T => ¬ Pass e g d old T)
    (fun _ => rfl) (fun j => by
      by_cases h : Pass e g d old (X.region j) <;>
        simp [deferred, Interaction.select, selectMap, offMap, Interaction.offPart,
          Interaction.difference, Interaction.diagPart, h]) S
  by_cases h : Pass e g d old S <;> simpa [selectMap,offMap,h] using eq

theorem generator_piece (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) (loc : ∀ F, LocalEnergyDifferences e F (pad d F)) (S : Region L) :
    (generator e g d old X.offPart loc).piece S =
      ∑ T : Region L, if pad d T = S then swGenerator e ((accepted e g d old X.offPart).piece T) else 0 :=
  regroup_map (accepted e g d old X.offPart) (generator e g d old X.offPart loc) (pad d)
    (fun _ => swMap e) (fun _ => rfl) (fun _ => rfl) S

theorem accepted_bySupport (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) :
    (accepted e g d old X.bySupport.offPart).bySupport = (accepted e g d old X.offPart).bySupport := by
  apply grouped_ext
  intro S
  rw [accepted_piece,accepted_piece,piece_grouped]

theorem deferred_bySupport (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) :
    (deferred e g d old X.bySupport.offPart).bySupport = (deferred e g d old X.offPart).bySupport := by
  apply grouped_ext
  intro S
  rw [deferred_piece,deferred_piece,piece_grouped]

theorem generator_bySupport (e : Config L → ℝ) (g : ℝ) (d : ℕ) (old : Region L)
    (X : Interaction L ι) (loc : ∀ F, LocalEnergyDifferences e F (pad d F)) :
    (generator e g d old X.bySupport.offPart loc).bySupport =
      (generator e g d old X.offPart loc).bySupport := by
  apply grouped_ext
  intro S
  simp_rw [generator_piece,accepted_piece,piece_grouped]

theorem long_piece (X : Interaction L ι) (W : ℕ) (S : Region L) :
    (X.long W).piece S = if W ≤ S.card then X.piece S else 0 := by
  let f (T : Region L) : Op L →+ Op L := if W ≤ T.card then AddMonoidHom.id _ else 0
  have eq := regroup_same X (X.long W) f (fun _ => rfl) (fun j => by
    by_cases h : W ≤ (X.region j).card <;> simp [f,Interaction.long,Interaction.select,h]) S
  by_cases h : W ≤ S.card <;> simpa [f,h] using eq

/-- The transported error at a support only reads input coefficients at
its own subsupports, just like the short and long Lie corrections. -/
theorem errorTransport_piece_eq_on {G : Interaction L ι} {G' : Interaction L κ}
    {E : Interaction L χ} {E' : Interaction L ξ} (S : Region L)
    (ga : ∀ T ⊆ S, G.piece T = G'.piece T) (er : ∀ T ⊆ S, E.piece T = E'.piece T) :
    (LogSquaredSweep.errorTransport G E).piece S =
      (LogSquaredSweep.errorTransport G' E').piece S := by
  simp only [LogSquaredSweep.errorTransport,piece_append,er S le_rfl,lieTail_piece,
    lieTail_term_eq_on transportCoeff S ga er]

end ImbrieModel.Multiscale.FrozenEpoch
