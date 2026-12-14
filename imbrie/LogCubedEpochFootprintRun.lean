import imbrie.LogCubedEpochFootprintTrial
import imbrie.LogSquaredRun

/-! # Finite coordinate dependence through the actual bare-reference run -/

noncomputable section
open MBL MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale Filter
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogCubedEpochFootprint
open Interaction FiniteOrder LogSquaredSweep

variable {L n k w : ℕ} {γ t : ℝ} {o : ℤ} {ω ω' : Disorder}

/-- A family of physical states has one fixed read radius at every
support, independently of the number of rotations already performed. -/
def StateAgreement (x : State γ t o ω L n k w) (y : State γ t o ω' L n k w) : Prop :=
  ∀ S, Agree o (w+2) S ω ω' → x.D.piece S = y.D.piece S ∧
    x.P.piece S = y.P.piece S ∧ x.R.piece S = y.R.piece S

theorem update_piece_congr (x : State γ t o ω L n k w) (x' : State γ t o ω' L n k w)
    (before : StateAgreement x x') (S : Region L) (same : Agree o (w+2) S ω ω') :
    let g := Real.exp (-t/8)
    let A := FiniteOrderTrial.generator w g o ω x.R
    let A' := FiniteOrderTrial.generator w g o ω' x'.R
    let V := FiniteOrderTrial.accepted w g o ω x.R
    let V' := FiniteOrderTrial.accepted w g o ω' x'.R
    let B := (x.D.append x.P).append x.R
    let B' := (x'.D.append x'.P).append x'.R
    let Q := (SweptPulledLie.correction A B V).hermitianPart.short w
    let Q' := (SweptPulledLie.correction A' B' V').hermitianPart.short w
    (x.D.append x.R.diagPart).piece S = (x'.D.append x'.R.diagPart).piece S ∧
    (x.P.append (FiniteOrderTrial.deferred w g o ω x.R)).piece S =
      (x'.P.append (FiniteOrderTrial.deferred w g o ω' x'.R)).piece S ∧
    Q.piece S = Q'.piece S := by
  intro g A A' V V' B B' Q Q'
  have previous (T : Region L) (sub : T ⊆ S) := before T (same.mono sub le_rfl)
  obtain ⟨d, p, r⟩ := previous S le_rfl
  refine ⟨by simp only [piece_append, diag_piece, d, r], ?_, ?_⟩
  · simp only [piece_append, p, deferred_piece_congr same r]
  · have raw (T : Region L) (sub : T ⊆ S) : B.piece T = B'.piece T := by
      obtain ⟨d, p, r⟩ := previous T sub
      simp only [B, B', piece_append, d, p, r]
    have accepted (T : Region L) (sub : T ⊆ S) : V.piece T = V'.piece T :=
      accepted_piece_congr (same.mono sub le_rfl) (previous T sub).2.2
    have gen (T : Region L) (sub : T ⊆ S) : A.piece T = A'.piece T :=
      generator_piece_congr (same.mono sub le_rfl) (fun K contained => (previous K (contained.trans sub)).2.2)
    simp only [Q, Q', short_piece, hermitianPart_piece, correction_piece_eq_on S gen raw accepted]

/-- The realized physical states can be chosen simultaneously and satisfy
the same radius-`w+2` coordinate dependence at every order of the run. -/
theorem run_with_footprints {t : ℝ} {n w : ℕ} (t₀ : 0 ≤ t)
    (budget : ∀ j < n, LogSquaredSweep.Prices n j t) (wide : 64*(n+2) ≤ w)
    (γ : ℝ) (size : |γ| = Real.exp (-t)) (o : ℤ) (L : ℕ) (k : ℕ) (cap : k ≤ n) :
    let Sample := {ω : Disorder // ∀ j, |transverse ω j| ≤ 1}
    ∃ x : ∀ ω : Sample, State γ t o ω.val L n k w,
      (∀ ω, Controlled (x ω)) ∧ ∀ ω ω', StateAgreement (x ω) (x ω') := by
  intro Sample
  induction k with
  | zero =>
    have existsX (ω : Sample) := start_with_banks size t₀ o L ω.val ω.property n w (by omega)
    choose x h using existsX
    refine ⟨x, fun ω => (h ω).1, ?_⟩
    intro ω ω' S same
    obtain ⟨_, d, p, r⟩ := h ω
    obtain ⟨_, d', p', r'⟩ := h ω'
    refine ⟨(d S).trans (d' S).symm, (p S).trans (p' S).symm, ?_⟩
    exact (congrArg (fun Q : Interaction L (Region L) => Q.term S) r).trans
      ((bareFlips_piece_congr same).trans (congrArg (fun Q : Interaction L (Region L) => Q.term S) r').symm)
  | succ k ih =>
    obtain ⟨x, h, same⟩ := ih (by omega)
    have existsY (ω : Sample) := step_with_banks (x ω) (h ω) (budget k (by omega)) wide
    choose y hy using existsY
    refine ⟨y, fun ω => (hy ω).1, ?_⟩
    intro ω ω' S sameS
    obtain ⟨_, d, p, r⟩ := hy ω
    obtain ⟨_, d', p', r'⟩ := hy ω'
    obtain ⟨dd, dp, dr⟩ := update_piece_congr (x ω) (x ω') (same ω ω') S sameS
    let term (Q : Interaction L (Region L)) : Op L := Q.term S
    exact ⟨(congrArg term d).trans (dd.trans (congrArg term d').symm),
      (congrArg term p).trans (dp.trans (congrArg term p').symm),
      (congrArg term r).trans (dr.trans (congrArg term r').symm)⟩

end ImbrieModel.Multiscale.LogCubedEpochFootprint
