import imbrie.FullVolumeGrowth

/-! # The mixed-generation history through the full epoch schedule -/

noncomputable section
open Filter MeasureTheory MBL BoundedMBL BoundedMBL.Multiscale
open scoped ENNReal Classical

namespace ImbrieModel.Multiscale.LogPower
open FiniteOrder LogPowerHull

variable {P : DisorderLaw} {o : ℤ} {L : ℕ}

abbrev FullSpatial (t : ℝ) (j : ℕ) (H : History P o L) : Prop :=
  H.Bounds (fullSpatialSize t j) (fullSpatialSize t j) (j+1)
    (ENNReal.ofReal (Real.exp (-t/16)))

def fullResponsePadding (t : ℝ) (j : ℕ) : ℕ := 4*(fullSpatialSize t j+fullWindow t j)

theorem full_response_padding (t : ℝ) (j : ℕ) (H : History P o L) (h : FullSpatial t j H)
    {oldPad R : ℕ} (old : oldPad ≤ fullSpatialSize t j) (reads : R ≤ fullSpatialSize t j) :
    oldPad ≤ fullResponsePadding t j ∧ fullWindow t j+R ≤ fullResponsePadding t j ∧
    H.certificate.radius ≤ fullResponsePadding t j ∧ fullResponsePadding t j ≤ fullSpatialSize t (j+1) := by
  have raw := H.radius_le _ _ h.radius h.padding
  rw [show fullSpatialSize t (j+1) = 16*(fullSpatialSize t j+fullWindow t j) from rfl]
  unfold fullResponsePadding
  omega

theorem full_spatial_advance (t : ℝ) (j : ℕ) (H : History P o L) (h : FullSpatial t j H)
    (oldPad : ℕ) (ref : InstalledReference o L) (R : ℕ)
    (old : oldPad ≤ fullSpatialSize t j) (collar : ref.collar ≤ fullSpatialSize t j)
    (read : R ≤ fullSpatialSize t j)
    (reads : GapReads ref R) (slope : ref.slope ≤ 1)
    (meas : ∀ i, MeasurableSet {ω | Clear (ref.paid ω) i})
    (off : ∀ᵐ ω ∂law P, ∀ i, i ∉ (H.certificate.pad oldPad).mask ω → Clear (ref.paid ω) i)
    (price : (4:ℝ≥0∞)^(fullWindow t j+2*ref.collar)*
      ((2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (fullGap t j)) ≤ ENNReal.ofReal (Real.exp (-t/16))) :
    FullSpatial t (j+1) (nextHistory H oldPad ref (fullWindow t j) R
      (fullGap t j) reads slope meas off) := by
  let W := fullWindow t j
  let G := freshMarks ref (H.certificate.pad oldPad) W R (fullGap t j) reads slope meas off
  let added := oldPad+ref.collar+W
  have raw := h.next added G price
  have cert := H.radius_le _ _ h.radius h.padding
  have fresh : G.radius ≤ W+3*fullSpatialSize t j := by
    change W+max R (H.certificate.radius+oldPad) ≤ _
    exact Nat.add_le_add_left (max_le (by omega) (by omega)) W
  have radius : max (fullSpatialSize t j) G.radius ≤ fullSpatialSize t (j+1) := by
    rw [fullSpatialSize]
    exact max_le (by dsimp only [W] at fresh; omega) (by dsimp only [W] at fresh; omega)
  have enlarge : added+fullSpatialSize t j ≤ fullSpatialSize t (j+1) := by
    rw [fullSpatialSize]
    dsimp [added,W]
    omega
  exact ⟨fun g hg => (raw.radius g hg).trans radius,fun g hg => (raw.padding g hg).trans enlarge,
    raw.count,raw.prices⟩

theorem eventually_full_history_law (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop, ∀ j ≤ fullDepth t,
    ∀ (o : ℤ) (L : ℕ) (H : History P o L), FullSpatial t j H →
    ∀ r d : ℕ, r ≤ fullSpatialSize t j → d ≤ fullSpatialSize t j → ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ FiniteOrderSettlement.paid r d (H.certificate.mask ω), NearHull i I ∧ m ≤ I.card} ≤
        ENNReal.ofReal ((10*Real.exp (9/2))*Real.exp (-(1/6)*(1+Real.log (1+(m:ℝ))^2))) := by
  filter_upwards [eventually_full_spatial_room,eventually_full_terminal_law P] with t space hull
  intro j hj o L H bounds r d rr dd i m
  exact hull o L H _ _ (space j hj).1 (space j hj).2.1 bounds r d rr dd (two_le_fullSpatialSize t j) i m

end ImbrieModel.Multiscale.LogPower
