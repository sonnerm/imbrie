import imbrie.AstraRadiusCover
import imbrie.AstraRadiusLaw

/-! # Exact localization with a uniform law for the onset of exponential decay

The probability estimate is for each site. The deterministic bounds hold
jointly for every sample, volume, site, Pauli direction and radius. As for
ExactQLIOMWitness, the probabilities are outer measures.
-/

set_option autoImplicit false
noncomputable section
open MBL ImbrieModel Matrix Real

namespace AstraRadius

def Kw : ℝ := QDLimit.KwT 1 (1 / 4)

theorem one_le_Kw : 1 ≤ Kw :=
  le_trans (by norm_num : (1 : ℝ) ≤ 2) (QDLimit.two_le_KwT (by norm_num) (by norm_num))

/-- A single exact frame, with a radius shared by the three dressed spins. -/
structure Witness (P : DisorderLaw) (γ A b : ℝ) where
  U : (L : ℕ) → Disorder → unitaryGroup (Config L) ℂ
  R : (L : ℕ) → Fin L → Disorder → ℕ
  diag : ∀ L ω, (Imbrie.inEigenbasis (U L ω) (hamiltonian γ L ω)).IsDiag
  cap : ∀ L i ω, R L i ω ≤ L
  decay : ∀ L i ω a r, R L i ω ≤ r →
    tail (U L ω) i a r ≤ 2 * Kw * (2 * (R L i ω : ℝ) + 1) *
      exp (-(1 / 2 : ℝ) * ((r : ℝ) - R L i ω))
  rare : ∀ L i (m : ℕ), law P {ω | m < R L i ω} ≤
    ENNReal.ofReal (A * exp (-b * log (exp 1 + m) ^ ζ))

variable {P : DisorderLaw} {γ A b : ℝ}

/-- All the dressed Z spins commute exactly with the Hamiltonian. -/
theorem Witness.conserved (w : Witness P γ A b) (L : ℕ) (ω : Disorder) (i : Fin L) :
    Commute (hamiltonian γ L ω) (lbit (w.U L ω) i 2) :=
  Anderson.commute_lbit_of_diagonal _ _ (w.diag L ω) i

private theorem zero (P : DisorderLaw) (A b : ℝ) : Nonempty (Witness P 0 A b) := by
  refine ⟨⟨fun _ _ => 1, fun _ _ _ => 0, ?_, fun _ _ _ => Nat.zero_le _, ?_, ?_⟩⟩
  · intro L ω
    simp [hamiltonian, boxHam_zero, Imbrie.inEigenbasis, bareDiagonal]
  · intro L i ω a r _
    rw [tail_one]
    have : 0 < Kw := zero_lt_one.trans_le one_le_Kw
    positivity
  · intro L i m
    simp

private theorem from_cover (h : QAInside.Proof.QAGauge.BoxSafe.RemainingGEC P) (hr : RadiusLaw A b)
    (ν C : ℝ) (hν : 0 < ν) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, |γ| ≤ γ₀ → LLA P γ ν C →
      Nonempty (Witness P γ A b) := by
  by_cases hc : C ≤ 0
  · exact ⟨1, one_pos, fun γ _ lla => (LLAVacuous.not_LLA_of_nonpos hc lla).elim⟩
  let F := QXFinal.FX P.densityBound h.εx
  have hs := QXFinal.consts_X _ h.εx_pos P le_rfl
  obtain ⟨δ, hδ, hδb, gap⟩ := hs.gap_cutoff ν (max C 1) hν (le_max_right ..)
  refine ⟨δ/2, by positivity, ?_⟩
  intro γ hsmall lla
  by_cases hz : γ = 0
  · subst γ
    exact zero P A b
  have hg := abs_pos.mpr hz
  have hd : |γ| < δ := by linarith
  have hγ : F.InRange γ := ⟨hg, hd.trans_le hδb⟩
  let hm := QPAssembly.machineReadout
    ⟨hs, QPElem.elem P, gap γ hg hd, QAInside.Proof.QAGauge.BoxSafe.inputsAtGEC h γ hγ⟩ hγ
    (LLA.mono_C (lt_of_not_ge hc) (le_max_left ..) lla)
  let d : QDFrame.DetHyp (QDBridgeQP.toRunPar F γ) γ :=
    ⟨1, QPConstEx.θT, 19 / 20, QPConstEx.KT, 1, 1 / 4, (QXFinal.legal_X _ hγ).toL, hs.coupling γ hγ⟩
  have det : AJTarget.DeterministicOn (fun γ L i m => {ω | F.R γ L i ω ≤ m}) γ Kw (1/2) := by
    have rate : d.μ = 1 / 2 := by norm_num [d, QDFrame.DetHyp.μ]
    rw [← rate]
    exact QDBridgeQP.deterministicOn_QP F hγ d fun _ => QDSignPf.signFacts
  choose U good using det
  refine ⟨⟨U, F.R γ, ?_, F.R_le γ, ?_, hr P _ hm rfl rfl⟩⟩
  · intro L ω
    cases L with
    | zero =>
      intro x y hxy
      exact (hxy (funext fun i => Fin.elim0 i)).elim
    | succ n => exact (good _ ω 0 _ (F.R_le γ _ 0 ω)).1
  · intro L i ω
    exact (good L ω i (F.R γ L i ω) (le_refl (F.R γ L i ω))).2

/-- The two radius constants are universal. Only the coupling cutoff
is chosen after the disorder law and LLA parameters. -/
theorem imbrie :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ (P : DisorderLaw) (ν C : ℝ), 0 < ν →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, |γ| ≤ γ₀ → LLA P γ ν C →
      Nonempty (Witness P γ A b) := by
  obtain ⟨A, b, hA, hb, hr⟩ := uniform_law
  refine ⟨A, b, hA, hb, ?_⟩
  intro P ν C hν
  obtain ⟨r, ⟨h⟩⟩ := cover P
  obtain ⟨δ, hδ, run⟩ := from_cover h hr ν C hν
  refine ⟨δ, hδ, ?_⟩
  intro γ hg lla
  obtain ⟨w⟩ := run γ hg lla
  exact ⟨⟨w.U, w.R, w.diag, w.cap, w.decay, w.rare⟩⟩

end AstraRadius
