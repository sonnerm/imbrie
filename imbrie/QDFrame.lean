import imbrie.QDLimit
import imbrie.QDSign
import imbrie.AJTarget

/-!
# QDFrame · the deterministic half for the shared radius (QA round, designer DD)

**`deterministicOn_of`**: for a parameter family `Θ` and a coupling `γ`, the deterministic bundle
`DetHyp (Θ γ) γ` (the T1 constants at `Θ γ` and the coupling link `(Θ γ).P.γ = |γ|`), and for
`γ < 0` the sign symmetry, give

    AJTarget.DeterministicOn (fun γ L i m => {ω | QXRadius.R Θ γ L i ω ≤ m}) γ Kw μ

with `Kw = 32e^λ/(1 − e^{−(λ−2β)})² ≥ 2`, `μ = λ − 2β > 0`. Paper statement: Theorem D of
`CP2_Deterministic.md` §1 (rate `μ = log(1/(C_norm Γ))/(4C_ph) ≥ 1`, `K_w = e² − 1`); here the
rate and constant are those of T5′ at the bundle's `λ`, `β` (any `μ > 0` is what
`AJRate.TwoHalvesOnLe` asks; `QD_DD_log.md` D6).

The frame, per volume and sample (`exists_frame`): on `QXRadius.Sector` the frame of the exact
outputs of `QDLimit.outputs_of_conv` (times `Z_all` for `γ < 0`); off it, the spectral
diagonaliser. One frame for all sites, thresholds and Pauli indices. `DeterministicOn` asks the
tail only on `{R_i ≤ m}`: for `m < L` that event lies in the sector (`QXRadius.sector_of_capR_lt`),
for `m ≥ L` the tail is `0` (`tail_eq_zero_of_le`). Nothing is asked off the event; the
diagonalisation is asked at every sample of the event, and for `m ≥ L` the event is everything.

Non-vacuity: `DetHyp` is inhabited at `PSJ` (`QDInst.detHyp_PSJ`), where this file's theorem gives
`DeterministicOn` for the actual run with no hypothesis (`QDInst.deterministicOn_PSJ`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QDFrame

open MBL Matrix ImbrieModel PX

/-- **The deterministic bundle at one coupling** (data: the T1 constants). -/
structure DetHyp (θ : QXRadius.RunPar) (γ : ℝ) where
  C : ℝ
  θ0 : ℝ
  β' : ℝ
  K : Count.Consts
  lam : ℝ
  βb : ℝ
  /-- T1–T6′ along the canonical run (21 + 1 conditions on the constants). -/
  legal : FC.LegalRunHypL θ.P θ.par θ.n C θ0 β' K lam βb
  /-- the run's coupling is the target's, up to sign. -/
  coupling : θ.P.γ = |γ|

namespace DetHyp

variable {θ : QXRadius.RunPar} {γ : ℝ} (h : DetHyp θ γ)

/-- The weak-locality constant. -/
def Kw : ℝ := QDLimit.KwT h.lam h.βb

/-- The rate. -/
def μ : ℝ := h.lam - 2 * h.βb

theorem μ_pos : 0 < h.μ := by unfold μ; linarith [h.legal.hloc]

theorem two_le_Kw : 2 ≤ h.Kw := QDLimit.two_le_KwT h.legal.lam_nonneg h.legal.hloc

theorem one_le_Kw : 1 ≤ h.Kw := by linarith [h.two_le_Kw]

end DetHyp

/-- The tail vanishes from the volume's length on (`AJTarget`'s private `tail_box_zero`). -/
theorem tail_eq_zero_of_le {L : ℕ} (U : unitaryGroup (Config L) ℂ) (i : Fin L) (a : Fin 3)
    {r : ℕ} (hr : L ≤ r) : tail U i a r = 0 := by
  have whole : ball i r = Finset.univ := by
    ext j
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := i.isLt
    have := j.isLt
    omega
  simp [tail, whole, localize_univ, opNorm]

/-- **The tail of exact outputs at a threshold above the component radius**, in the form of
`DeterministicOn` (from `PKOutputs.Outputs.tail_le`, monotone in the radius). -/
theorem tail_le_of_radius_le {L : ℕ} {Kw μ : ℝ} {H : Op L} (out : PKOutputs.Outputs Kw μ H)
    (i : Fin L) (a : Fin 3) {m : ℕ} (hR : out.radius i ≤ m) (r : ℕ) :
    tail out.frame i a r ≤ 2 * Kw * (2 * (m : ℝ) + 1) * Real.exp (-μ * ((r : ℝ) - m)) := by
  have hKw := out.two_le_Kw
  have hμ := out.μ_pos
  have hRm : (out.radius i : ℝ) ≤ m := by exact_mod_cast hR
  refine (out.tail_le i a r).trans ?_
  unfold PKOutputs.Outputs.capOf
  have e : 2 * Kw * (2 * (m : ℝ) + 1) * Real.exp (-μ * ((r : ℝ) - m)) =
      2 * Kw * (2 * (m : ℝ) + 1) * Real.exp (μ * m) * Real.exp (-μ * r) := by
    rw [mul_assoc (2 * Kw * (2 * (m : ℝ) + 1)), ← Real.exp_add]
    ring_nf
  rw [e]
  gcongr

/-- **The sign transfer**: a diagonaliser of `boxHam |γ|` gives one of `boxHam γ` with the same
tails (for `γ < 0` through `SignFacts`). -/
theorem sign_transfer {L : ℕ} {γ : ℝ} (hs : γ < 0 → QDSign.SignFacts) (ω : Disorder)
    (W : unitaryGroup (Config L) ℂ) (hW : (Imbrie.inEigenbasis W (boxHam |γ| ω 0 L)).IsDiag) :
    ∃ V : unitaryGroup (Config L) ℂ, (Imbrie.inEigenbasis V (boxHam γ ω 0 L)).IsDiag ∧
      ∀ (i : Fin L) (a : Fin 3) (r : ℕ), tail V i a r = tail W i a r := by
  rcases le_or_gt 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ] at hW
    exact ⟨W, hW, fun _ _ _ => rfl⟩
  · obtain ⟨Z, hZ, ht⟩ := (hs hγ).conj L
    refine ⟨W * Z, ?_, fun i a r => ht W i a r⟩
    rw [abs_of_neg hγ, ← hZ γ ω 0] at hW
    have e : Imbrie.inEigenbasis (W * Z) (boxHam γ ω 0 L) =
        Imbrie.inEigenbasis W ((Z : Op L) * boxHam γ ω 0 L * star (Z : Op L)) := by
      unfold Imbrie.inEigenbasis
      rw [Matrix.UnitaryGroup.mul_val, star_mul]
      simp only [mul_assoc]
    rw [e]
    exact hW

/-- The spectral diagonaliser (off the sector). -/
theorem spectral_diag {L : ℕ} (H : Op L) (hH : H.IsHermitian) :
    (Imbrie.inEigenbasis (star hH.eigenvectorUnitary) H).IsDiag := by
  have eq : Imbrie.inEigenbasis (star hH.eigenvectorUnitary) H =
      diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    simpa only [Imbrie.inEigenbasis, Unitary.coe_star, star_star,
      Unitary.conjStarAlgAut_star_apply, Matrix.mul_assoc,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [eq]
  exact Matrix.isDiag_diagonal _

/-- **One frame per volume and sample**: it diagonalises `boxHam γ` and has the tail of
`DeterministicOn` on `{R_i ≤ m}` for every site, threshold and Pauli index. -/
theorem exists_frame {Θ : ℝ → QXRadius.RunPar} {γ : ℝ} (h : DetHyp (Θ γ) γ)
    (hs : γ < 0 → QDSign.SignFacts) (L : ℕ) (ω : Disorder) :
    ∃ V : unitaryGroup (Config L) ℂ, (Imbrie.inEigenbasis V (boxHam γ ω 0 L)).IsDiag ∧
      ∀ (i : Fin L) (m : ℕ), QXRadius.R Θ γ L i ω ≤ m → ∀ (a : Fin 3) (r : ℕ), m ≤ r →
        tail V i a r ≤ 2 * h.Kw * (2 * (m : ℝ) + 1) * Real.exp (-h.μ * ((r : ℝ) - m)) := by
  have hpos : ∀ (m r : ℕ), 0 ≤ 2 * h.Kw * (2 * (m : ℝ) + 1) * Real.exp (-h.μ * ((r : ℝ) - m)) := by
    intro m r
    have := h.two_le_Kw
    positivity
  by_cases hS : QXRadius.Sector (Θ γ) ω L
  · obtain ⟨out, hout, hR⟩ := QDLimit.outputs_of_conv h.legal hS
    have hex : (Imbrie.inEigenbasis out.frame (boxHam |γ| ω 0 L)).IsDiag := by
      rw [← h.coupling]
      exact out.exact
    obtain ⟨V, hV, ht⟩ := sign_transfer hs ω out.frame hex
    refine ⟨V, hV, fun i m hm a r hmr => ?_⟩
    change QXRadius.capR (Θ γ) L i ω ≤ m at hm
    rw [ht]
    rcases lt_or_ge m L with hmL | hmL
    · exact tail_le_of_radius_le out i a (QDLimit.outputs_radius_le out hout hR hm hmL) r
    · rw [tail_eq_zero_of_le _ i a (hmL.trans hmr)]
      exact hpos m r
  · refine ⟨star (boxHam_isHermitian γ ω 0 L).eigenvectorUnitary,
      spectral_diag _ (boxHam_isHermitian γ ω 0 L), fun i m hm a r hmr => ?_⟩
    change QXRadius.capR (Θ γ) L i ω ≤ m at hm
    rw [QXRadius.capR_of_not_sector hS] at hm
    rw [tail_eq_zero_of_le _ i a (hm.trans hmr)]
    exact hpos m r

/-- **The deterministic half for the shared radius** (assembly). -/
theorem deterministicOn_of {Θ : ℝ → QXRadius.RunPar} {γ : ℝ} (h : DetHyp (Θ γ) γ)
    (hs : γ < 0 → QDSign.SignFacts) :
    AJTarget.DeterministicOn (fun γ L i m => {ω | QXRadius.R Θ γ L i ω ≤ m}) γ h.Kw h.μ := by
  intro L
  choose V hV using exists_frame h hs L
  exact ⟨V, fun ω i m hm => ⟨(hV ω).1, (hV ω).2 i m hm⟩⟩

end QDFrame
