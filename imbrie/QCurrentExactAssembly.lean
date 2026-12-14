import imbrie.QPAssembly
import imbrie.QCurrentExact
import imbrie.QPRun
import imbrie.QPLadder

/-!
# Exact QLIOM endpoint of the existing machine assembly

This is the source `QPAssembly.qa_of_family` construction with its exact finite-volume
diagonalizing frame retained by `QCurrentExact.exactQ_of_twoHalvesOnLe`.
All machine, price, and deterministic inputs are exactly the existing source inputs.
The theorem does not inhabit the analytic or combinatorial input structures.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel QPRun QPLadder ReserveFunction

namespace ImbrieModel.QCurrentExact

/-- The actual family assembly yields exact conserved l-bits with the same
quasi-polynomial tail law; no approximate-diagonalization limit is needed. -/
theorem exactQ_of_family (P : DisorderLaw) (F : RuleFam) (M : CD.Params) (lam : ℝ)
    (hα : alpha M.p < 1 / 2) (hC : Consts M F P lam) (hE : Elem P)
    (hin : ∀ γ, F.InRange γ → Nonempty (QPAssembly.InputsAt M F P γ lam))
    (hdet : ∀ γ, F.InRange γ → ∃ Kw μ : ℝ, 1 ≤ Kw ∧ 0 < μ ∧
      AJTarget.DeterministicOn (fun γ L i m => {ω | F.R γ L i ω ≤ m}) γ Kw μ) :
    ExactQStatement P := by
  apply exactQ_of_twoHalvesOnLe
  apply CD.twoHalves_of_machine F.R
  intro ν C hν hC1
  obtain ⟨γ₀, hγ₀, hγb, hgap⟩ := hC.gap_cutoff ν C hν hC1
  refine ⟨γ₀, hγ₀, fun γ h1 h2 hl => ?_⟩
  have hγ : F.InRange γ := ⟨h1, lt_of_lt_of_le h2 hγb⟩
  obtain ⟨I⟩ := hin γ hγ
  obtain ⟨Kw, μ, hKw, hμ, det⟩ := hdet γ hγ
  exact ⟨M, hα,
    ⟨QPAssembly.machineReadout ⟨hC, hE, hgap γ h1 h2, I⟩ hγ hl⟩,
    Kw, μ, hKw, hμ, det⟩

end ImbrieModel.QCurrentExact
