import imbrie.LogCubedEpochFootprintRun
import imbrie.LogCubedEpochInput
import imbrie.TransverseRepresentative

/-! # Finite-coordinate dependence of the first-epoch reference gaps -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale Filter
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogCubedEpochFootprint
open Interaction FiniteOrder LogSquaredSweep

variable {L n k w : ℕ} {γ t : ℝ} {o : ℤ} {ω ω' : Disorder}

theorem Agree.clip {r : ℕ} {S : Region L} (h : Agree o r S ω ω') :
    Agree o r S (clipTransverse ω) (clipTransverse ω') := by
  intro i hi j lo up
  obtain ⟨hfield, htransverse, hbond⟩ := h i hi j lo up
  exact ⟨hfield, congrArg (fun z : ℝ => max (-1) (min 1 z)) htransverse, hbond⟩

private theorem footprint_of_interval {F S : Region L} (h : Agree o (2*w+2) F ω ω')
    {i : Fin L} (hi : i ∈ F) (hS : i ∈ S) (small : S.card ≤ w)
    (interval : ∀ j ∈ S, ∀ q ∈ S, Finset.Icc j q ⊆ S) : Agree o (w+2) S ω ω' := by
  intro j hj z lo up
  have loCard := Finset.card_le_card (interval i hS j hj)
  have upCard := Finset.card_le_card (interval j hj i hS)
  rw [Fin.card_Icc] at loCard upCard
  exact h i hi z (by omega) (by omega)

private theorem energy_sum_pieces {ι : Type} [Fintype ι] (A : Interaction L ι) (x : Config L) :
    A.energy x = ∑ S : Region L, ((A.piece S) x x).re := by
  calc
    _ = (A.total x x).re := by simp only [Interaction.energy, Interaction.total, Matrix.sum_apply, Complex.re_sum]
    _ = _ := by
      rw [← A.bySupport_total]
      simp only [Interaction.total, Matrix.sum_apply, Complex.re_sum]
      rfl

/-- Every diagonal piece meeting a flip lies within the old width of one
flipped site, so the whole installed gap reads a radius `2*w+2`. -/
theorem reference_gap_congr (x : State γ t o ω L n k w) (y : State γ t o ω' L n k w)
    (banks : StateAgreement x y) {F : Region L} (h : Agree o (2*w+2) F ω ω')
    (s u : Config L) (same : ∀ j ∉ F, s j = u j) :
    x.referenceEnergy s-x.referenceEnergy u = y.referenceEnergy s-y.referenceEnergy u := by
  have bare := bare_gap_congr (h.mono le_rfl (by omega)) s u same
  let A := x.D.bySupport
  let B := y.D.bySupport
  have sumX (v : Config L) : x.D.energy v = ∑ S : Region L, ((A.term S) v v).re :=
    energy_sum_pieces x.D v
  have sumY (v : Config L) : y.D.energy v = ∑ S : Region L, ((B.term S) v v).re :=
    energy_sum_pieces y.D v
  have diagonal : x.D.energy s-x.D.energy u = y.D.energy s-y.D.energy u := by
    rw [sumX, sumX, sumY, sumY, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases dis : Disjoint S F
    · have agree (j : Fin L) (hj : j ∈ S) : s j = u j :=
        same j (Finset.disjoint_left.mp dis hj)
      rw [A.diagonal_entry_congr S s u agree, B.diagonal_entry_congr S s u agree, sub_self, sub_self]
    · obtain ⟨i, hi, hf⟩ := Finset.not_disjoint_iff.mp dis
      by_cases a : A.term S = 0
      · by_cases b : B.term S = 0
        · simp [a, b]
        · obtain ⟨j, reg, live⟩ := y.D.bySupport_witness S b
          have reads := footprint_of_interval h hf (reg.symm ▸ hi) (y.dw j live) (y.di j live)
          exact congrArg (fun C : Op L => (C s s).re - (C u u).re) (banks S (reg ▸ reads)).1
      · obtain ⟨j, reg, live⟩ := x.D.bySupport_witness S a
        have reads := footprint_of_interval h hf (reg.symm ▸ hi) (x.dw j live) (x.di j live)
        exact congrArg (fun C : Op L => (C s s).re - (C u u).re) (banks S (reg ▸ reads)).1
  simp only [State.referenceEnergy, add_sub_add_comm, bare, diagonal]

/-- A common choice of attained bare-sweep states has the physical weighted
handoff and the finite-coordinate dependence of its installed gaps. -/
theorem eventually_input_reads : ∀ᶠ t : ℝ in atTop, ∀ γ : ℝ, |γ| = Real.exp (-t) →
    ∀ (o : ℤ) (L : ℕ),
    let n := lastOrder t
    let w := LogSquaredSchedule.width ⌊t/2000000⌋₊
    let Sample := {ω : Disorder // ∀ j, |transverse ω j| ≤ 1}
    ∃ x : ∀ ω : Sample, State γ t o ω.val L n n w,
      (∀ ω, Controlled (x ω) ∧ ∃ X : Interaction L (Region L), X.Intervals ∧
        (∀ S, (X.term S).IsHermitian) ∧ X.Bounded (t/64) (Real.exp (-t^2/4096000000)) ∧
        X.total = (x ω).R.total+(x ω).E ∧ inEigenbasis (x ω).U (boxHam γ ω.val o L) =
          diagonal (fun s => ((x ω).referenceEnergy s : ℂ)) + (x ω).P.total + X.total) ∧
      ∀ (ω ω' : Sample) (F : Region L), Agree o (2*w+2) F ω.val ω'.val →
        ∀ s u : Config L, (∀ j ∉ F, s j = u j) →
          (x ω).referenceEnergy s-(x ω).referenceEnergy u =
            (x ω').referenceEnergy s-(x ω').referenceEnergy u := by
  filter_upwards [LogSquaredSweep.prices, lastOrder_linear, eventually_ge_atTop (512000000:ℝ)] with
    t budget linear ht
  intro γ size o L n w Sample
  have t₀ : 0 ≤ t := by linarith only [ht]
  have n₁ : (1:ℝ) ≤ n := by linarith only [linear, ht]
  have hn : 1 ≤ n := by exact_mod_cast n₁
  obtain ⟨depth, width, _⟩ := order_room t₀ hn (le_rfl : n ≤ lastOrder t)
  obtain ⟨x, hx, stateReads⟩ := run_with_footprints t₀ (budget n · depth) width γ size o L n le_rfl
  refine ⟨x, ?_, fun ω ω' F reads s u same => reference_gap_congr (x ω) (x ω') (stateReads ω ω') reads s u same⟩
  intro ω
  have weight : t/64 ≤ errorWeight n t := by
    unfold errorWeight μ
    linarith only [depth]
  obtain ⟨X, ints, herm, bd, sum, form⟩ := LogCubedEpochInput.controlled_handoff (x ω) (hx ω)
    (by linarith only [ht]) hn weight
  refine ⟨hx ω, X, ints, herm, fun i => (bd i).trans (Real.exp_le_exp.mpr ?_), sum, form⟩
  nlinarith only [mul_le_mul_of_nonneg_left linear t₀]

end ImbrieModel.Multiscale.LogCubedEpochFootprint
