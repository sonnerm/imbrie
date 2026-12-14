import Mathlib.MeasureTheory.Constructions.Polish.Basic
import imbrie.LogCubedEpochFootprint
import imbrie.FullVolumeInverse

/-! # Measurability and finite-coordinate dependence of the inverse bank -/

noncomputable section

open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale Interaction
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolumeInverse

open LogCubedEpochFootprint

variable {L : ℕ} {ι : Type} [Fintype ι]

theorem inversePower_eq_of_gaps {F : Region L} {X : Op L} (flips : FlipsIn F X)
    {e e' : Config L → ℝ}
    (gaps : ∀ s u, (∀ i ∉ F, s i = u i) → e s-e u = e' s-e' u) (n : ℕ) :
    inversePower e X n = inversePower e' X n := by
  ext s u
  rw [inversePower_apply,inversePower_apply]
  by_cases same : ∀ i ∉ F, s i = u i
  · rw [gaps s u same]
  · push Not at same
    obtain ⟨i,hi,ne⟩ := same
    simp [flips s u ⟨i,hi,ne⟩]

/-- Equality of the source, the near transition energies, and the far
coefficients on subsupports suffices for any grouped inverse coefficient. -/
theorem bank_term_eq_on {far far' : Interaction L ι} (regs : far.region = far'.region)
    {F B S : Region L} {near near' : Config L → ℝ} {X X' : Op L}
    (supp : MFI.SupportedOn B X) (supp' : MFI.SupportedOn B X') (flips : FlipsIn F X)
    (inputs : B ⊆ S → X = X')
    (gaps : B ⊆ S → ∀ s u, (∀ i ∉ F, s i = u i) →
      frozenEnergy B near s-frozenEnergy B near u = frozenEnergy B near' s-frozenEnergy B near' u)
    (terms : ∀ j, far.region j ⊆ S → far.term j = far'.term j) :
    (bank far B near X supp).term S = (bank far' B near' X' supp').term S := by
  change (∑' n, (degree far B near X supp n).piece S) =
    ∑' n, (degree far' B near' X' supp' n).piece S
  apply tsum_congr
  intro n
  rw [degree,degree,piece_scaled,piece_scaled]
  congr 1
  apply nested_piece_eq_on (B := seed B near X supp (n+1))
    (B' := seed B near' X' supp' (n+1)) regs rfl _ terms
  intro j h
  change B ⊆ S at h
  change inversePower (frozenEnergy B near) X (n+1) = inversePower (frozenEnergy B near') X' (n+1)
  rw [← inputs h]
  exact inversePower_eq_of_gaps flips (gaps h) (n+1)

omit [Fintype ι] in
theorem degree_zero_source (far : Interaction L ι) (B : Region L) (near : Config L → ℝ)
    (support : MFI.SupportedOn B (0:Op L)) (n : ℕ) (j : Word ι PUnit n) :
    (degree far B near 0 support n).term j = 0 := by
  have pow_zero (m : ℕ) : inversePower (frozenEnergy B near) (0:Op L) m = 0 := by
    ext s u
    simp [inversePower_apply]
  have nested_zero (m k : ℕ) (j : Word ι PUnit k) :
      (far.nested (seed B near 0 support m) k).term j = 0 := by
    induction k with
    | zero => exact pow_zero m
    | succ k ih =>
      rcases j with ⟨a,j⟩
      simp [nested,bracket,ih j]
  simp [degree,scaled,nested_zero]

theorem bank_zero_source (far : Interaction L ι) (B : Region L) (near : Config L → ℝ)
    (support : MFI.SupportedOn B (0:Op L)) (S : Region L) :
    HasSum (fun n => (degree far B near 0 support n).piece S) ((bank far B near 0 support).term S) := by
  have z (n : ℕ) : (degree far B near 0 support n).piece S = 0 := by
    unfold piece
    simp [degree_zero_source]
  change HasSum (fun n => (degree far B near 0 support n).piece S) (∑' n, (degree far B near 0 support n).piece S)
  simp [z]

theorem bank_term_eq_zero_of_source (far : Interaction L ι) (B : Region L) (near : Config L → ℝ)
    {X : Op L} (support : MFI.SupportedOn B X) (zero : X = 0) (S : Region L) :
    (bank far B near X support).term S = 0 := by
  subst X
  have h (n : ℕ) : (degree far B near 0 support n).piece S = 0 := by
    unfold piece
    simp [degree_zero_source]
  change (∑' n, (degree far B near 0 support n).piece S) = 0
  simp [h]

/-- The series is measurable coefficient by coefficient whenever the
endpoint data are measurable. -/
theorem bank_measurable (far : Disorder → Interaction L ι) (B : Region L)
    (near : Disorder → Config L → ℝ) (X : Disorder → Op L)
    (support : ∀ ω, MFI.SupportedOn B (X ω))
    (reg : ∀ ω, (far ω).region = (far 0).region)
    (mf : ∀ j s u, Measurable fun ω => (far ω).term j s u)
    (me : ∀ s, Measurable fun ω => near ω s)
    (mx : ∀ s u, Measurable fun ω => X ω s u)
    (S : Region L) (s u : Config L) :
    Measurable fun ω => (bank (far ω) B (near ω) (X ω) (support ω)).term S s u := by
  let T (ω : Disorder) (m : ℕ) := seed B (near ω) (X ω) (support ω) m
  have source (m : ℕ) (s u : Config L) :
      Measurable fun ω => inversePower (frozenEnergy B (near ω)) (X ω) m s u := by
    simp only [inversePower_apply,frozenEnergy]
    exact ((Complex.continuous_ofReal.measurable.comp
      ((me (splice B s 0)).sub (me (splice B u 0))).inv).pow_const m).mul (mx s u)
  have nestedMeas (m n : ℕ) : ∀ j s u,
      Measurable fun ω => ((far ω).nested (T ω m) n).term j s u := by
    induction n with
    | zero => exact fun _ s u => source m s u
    | succ n ih =>
      rintro ⟨j,w⟩ s u
      simp only [nested,bracket,Matrix.sub_apply,Matrix.mul_apply]
      exact (Finset.measurable_sum _ (fun k _ => (mf j s k).mul (ih w k u))).sub
        (Finset.measurable_sum _ (fun k _ => (ih w s k).mul (mf j k u)))
  let P (ω : Disorder) (n : ℕ) := degree (far ω) B (near ω) (X ω) (support ω) n
  have entries (n : ℕ) (s u : Config L) : Measurable fun ω => (P ω n).piece S s u := by
    simp only [P,degree,piece_scaled,Matrix.smul_apply,smul_eq_mul]
    apply measurable_const.mul
    simp only [piece,Matrix.sum_apply]
    apply Finset.measurable_sum
    intro w _
    change Measurable fun ω => (if ((far ω).nested (T ω (n+1)) n).region w = S then
      ((far ω).nested (T ω (n+1)) n).term w else 0) s u
    have eq (ω) := congrFun (nested_regions (reg ω) (show (T ω (n+1)).region = (T 0 (n+1)).region from rfl) n) w
    by_cases hit : ((far 0).nested (T 0 (n+1)) n).region w = S
    · simpa only [eq,hit,ite_true] using nestedMeas (n+1) n w s u
    · simp only [eq,ite_eq_right hit]
      exact measurable_const
  have each (n : ℕ) : Measurable fun ω => (P ω n).piece S :=
    measurable_pi_iff.mpr (fun v => measurable_pi_iff.mpr (fun w => entries n v w))
  exact (Measurable.tsum each).eval_matrix (i:=s) (j:=u)

end ImbrieModel.Multiscale.FullVolumeInverse
