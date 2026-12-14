import imbrie.ConnectorGradedProfileTail
import imbrie.ConnectorGradedProfileExact

/-! # The arity tail of the surrogate, with the transport hypothesis discharged

`ConnectorGradedProfileTail.psnap_tail_norm_skew` bounds the arity tail of the
profile surrogate by the sum of the new series of the earlier rotations, under
the hypothesis that the surrogate generators are skew-Hermitian.
`ConnectorGradedProfileExact.psurGen_skew` proves that at every sample. The two
generators are the same term (`pgen_eq`), so the bound holds with no transport
hypothesis.
-/

noncomputable section
open MBL Finset
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.GraphRotation.ConnectorGraded.TailBound

variable {L N : ℕ} {η A : ℕ → ℝ} {γ : ℝ} {ω : Disorder} {o : ℤ}

/-- The generator of the tail file is the surrogate generator of the exactness file. -/
theorem pgen_eq (η A : ℕ → ℝ) (γ : ℝ) (ω : Disorder) (o : ℤ) (L N k : ℕ) :
    pgen η A γ ω o L N k = Exact.psurGen η A γ ω o L N k := rfl

/-- **The arity tail of the surrogate at every sample.** No pass event and no
hypothesis on the transport: the surrogate rotations are unitary. -/
theorem psnap_tail_norm_unitary {θ : ℝ} (hγ : |γ| ≤ θ) (hω : ∀ z, |transverse ω z| ≤ 1)
    (hA : ∀ j, 0 < A j) (k : ℕ) (hθ : ∀ j < k, 2 * (3 * A j) ≤ θ)
    (hθs : Real.exp 3 * CountSharper.sharperBase * θ ≤ 1/2) (hAs : ∀ j < k, tailC * A j ≤ 1/4) :
    ‖(Prof.psnap η A γ ω o L N k).tail.value‖ ≤ ∑ j ∈ range k, pb A L N j :=
  psnap_tail_norm_skew hγ hω hA k hθ hθs hAs fun j _ => by
    rw [pgen_eq]
    exact Exact.psurGen_skew η A γ ω o L N j

end ImbrieModel.GraphRotation.ConnectorGraded.TailBound
