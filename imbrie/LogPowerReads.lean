import imbrie.LogPowerBareError
import imbrie.LogPowerHullEpoch

/-! # Coordinate dependence of support coefficients across a frozen epoch -/
noncomputable section
open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.LogPower
open LogCubedEpochFootprint FiniteScaleHull Interaction
variable {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ] {o : ℤ} {L R : ℕ}

/-- Each grouped coefficient reads disorder only in a fixed neighborhood
of its own declared support. -/
def Reads (o : ℤ) (r : ℕ) (X : Disorder → Interaction L ι) : Prop :=
  ∀ ⦃ω ω' : Disorder⦄ (S : Region L), Agree o r S ω ω' → (X ω).piece S = (X ω').piece S

variable {X : Disorder → Interaction L ι} {Y : Disorder → Interaction L κ}
    {V : Disorder → Interaction L χ}

theorem Reads.mono (h : Reads o R X) {r : ℕ} (inc : R ≤ r) : Reads o r X :=
  fun ⦃_ _⦄ S same => h S (same.mono le_rfl inc)

theorem Reads.bySupport (h : Reads o R X) : Reads o R (fun ω => (X ω).bySupport) := by
  intro ω ω' S same
  simpa only [piece_grouped] using h S same

theorem Reads.append (x : Reads o R X) (y : Reads o R Y) : Reads o R (fun ω => (X ω).append (Y ω)) := by
  intro ω ω' S same
  simp only [piece_append,x S same,y S same]

theorem Reads.diagPart (x : Reads o R X) : Reads o R (fun ω => (X ω).diagPart) := by
  intro ω ω' S same
  simp only [diag_piece,x S same]

theorem Reads.hermitianPart (x : Reads o R X) : Reads o R (fun ω => (X ω).hermitianPart) := by
  intro ω ω' S same
  simp only [hermitianPart_piece,x S same]

theorem Reads.short (x : Reads o R X) (W : ℕ) : Reads o R (fun ω => (X ω).short W) := by
  intro ω ω' S same
  simp only [piece_short,x S same]

theorem Reads.long (x : Reads o R X) (W : ℕ) : Reads o R (fun ω => (X ω).long W) := by
  intro ω ω' S same
  simp only [LogCubedBareResponse.long_piece,x S same]

theorem Reads.correction (g : Reads o R X) (raw : Reads o R Y) (v : Reads o R V) :
    Reads o R (fun ω => SweptPulledLie.correction (X ω) (Y ω) (V ω)) := by
  intro ω ω' S same
  exact correction_piece_eq_on S (fun T sub => g T (same.mono sub le_rfl))
    (fun T sub => raw T (same.mono sub le_rfl)) (fun T sub => v T (same.mono sub le_rfl))

theorem Reads.errorTransport (g : Reads o R X) (e : Reads o R Y) :
    Reads o R (fun ω => LogSquaredSweep.errorTransport (X ω) (Y ω)) := by
  intro ω ω' S same
  simp only [LogSquaredSweep.errorTransport,piece_append,lieTail_piece,e S same,
    lieTail_term_eq_on transportCoeff S (fun T sub => g T (same.mono sub le_rfl))
      (fun T sub => e T (same.mono sub le_rfl))]

/-- Installing a width-d diagonal extends the coordinate footprint of a
gap by d. Diagonal terms disjoint from the changed spins cancel. -/
theorem Reads.energy_gap {D : Disorder → Interaction L (Region L)} {d : ℕ}
    (h : Reads o R D) (idx : ∀ ω, (D ω).region = id)
    (ints : ∀ ω, (D ω).Intervals) (width : ∀ ω S, (D ω).term S ≠ 0 → S.card ≤ d)
    {F : Region L} {ω ω' : Disorder} (eq : Agree o (R+d) F ω ω') (s u : Config L)
    (same : ∀ j ∉ F, s j = u j) :
    (D ω).energy s-(D ω).energy u = (D ω').energy s-(D ω').energy u := by
  unfold Interaction.energy
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases dis : Disjoint S F
  · have labels (j) (hj : j ∈ S) := same j (Finset.disjoint_left.mp dis hj)
    have atSample (v : Disorder) : ((D v).term S s s).re = ((D v).term S u u).re :=
      (D v).diagonal_entry_congr S s u (by simpa only [idx,id_eq] using labels)
    simp only [atSample,sub_self]
  · obtain ⟨i,hi,hit⟩ := Finset.not_disjoint_iff.mp dis
    have inside (v : Disorder) (live : (D v).term S ≠ 0) : Agree o R S ω ω' := by
      intro j hj z lo up
      have interval := ints v S live
      rw [idx] at interval
      have h₁ := Finset.card_le_card (interval i hi j hj)
      have h₂ := Finset.card_le_card (interval j hj i hi)
      rw [Fin.card_Icc] at h₁ h₂
      have cap := width v S live
      exact eq i hit z (by dsimp only [id_eq] at *; omega) (by dsimp only [id_eq] at *; omega)
    by_cases live : (D ω).term S ≠ 0 ∨ (D ω').term S ≠ 0
    · have read := h S (live.elim (inside ω) (inside ω'))
      have grouped (v : Disorder) : (D v).piece S = (D v).term S := by
        unfold piece
        simp only [idx,id_eq]
        rw [Finset.sum_eq_single S] <;> simp_all
      rw [grouped,grouped] at read
      rw [read]
    · push Not at live
      simp [live.1,live.2]

end ImbrieModel.Multiscale.LogPower
