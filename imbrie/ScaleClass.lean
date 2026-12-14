import imbrie.PhysicalStep
import imbrie.ext.bounded_mbl.ScaleClass

/-! # Physical scale classes and the variable-scale induction problem

Installed energies supply the denominators. New diagonal terms can remain in
the small interaction until their field response has been proved. Active cores
carry the possibly large terms. Spatial weights count each paid core once.
-/

noncomputable section
open MBL MBL.Imbrie MeasureTheory Matrix BoundedMBL
open BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale

/-- A site outside all footprints is its own atom. On disjoint footprints this
labels each member of a block by that entire block. -/
def atom {L : ℕ} (B : Hulls L) (i : Fin L) : Region L :=
  insert i ((B.filter (fun I => i ∈ I)).biUnion id)

def contracted {L : ℕ} (B : Hulls L) (S : Region L) := S.image (atom B)

def ContractedBound {L : ℕ} {ι : Type} [Fintype ι] (B : Hulls L)
    (R : Interaction L ι) (μ b : ℝ) : Prop :=
  ∀ j, (∑ h, if atom B j ∈ contracted B (R.region h) then
    Real.exp (μ * (contracted B (R.region h)).card) * ‖R.term h‖ else 0) ≤ b

theorem contractedBound_empty {L : ℕ} {ι : Type} [Fintype ι]
    (R : Interaction L ι) (μ b : ℝ) :
    ContractedBound ∅ R μ b ↔ R.Bounded μ b := by
  have inj : Function.Injective (atom (∅ : Hulls L)) := by
    intro i j eq
    simpa [atom] using eq
  simp [ContractedBound, contracted, Finset.card_image_of_injective _ inj,
    atom, Interaction.Bounded, Interaction.weight]

/-- The physical disorder is indexed on ℤ even when the box begins elsewhere. -/
def vary (ω : ImbrieModel.Disorder) (x : ℤ) (v : ℝ) : ImbrieModel.Disorder :=
  (Function.update ω.1 x v, ω.2)

def Clear {L : ℕ} (paid : Hulls L) (i : Fin L) := ∀ I ∈ paid, i ∉ I

/-- Secants relative to the bare gap, for every flipped coordinate, with both
endpoints clear. The bare coefficient has absolute value two at such a site. -/
def GapResponse {L : ℕ} (o : ℤ) (paid : ImbrieModel.Disorder → Hulls L)
    (E : ImbrieModel.Disorder → Config L → ℝ) (η : ℝ) : Prop :=
  ∀ (ω : ImbrieModel.Disorder) (s u : Config L) (i : Fin L), s i ≠ u i →
    ∀ x y : ℝ, let atH := vary ω (o + (i.val : ℤ))
      let c := fun z => (E (atH z) s - E (atH z) u) -
        (bareEnergy (atH z) o s - bareEnergy (atH z) o u)
      Clear (paid (atH x)) i → Clear (paid (atH y)) i → |c x - c y| ≤ η * |x-y|

/-- Two-sided secants add when additional footprints are paid for. -/
theorem gapResponse_install {L : ℕ} {o : ℤ} {B B' : ImbrieModel.Disorder → Hulls L}
    {E E' : ImbrieModel.Disorder → Config L → ℝ} {a b : ℝ}
    (old : GapResponse o B E a) (keep : ∀ ω i, Clear (B' ω) i → Clear (B ω) i)
    (inc : ∀ ω (s u : Config L) (i : Fin L), s i ≠ u i → ∀ x y : ℝ,
      let f := vary ω (o + (i.val : ℤ))
      let d := fun z => (E' (f z) s-E' (f z) u)-(E (f z) s-E (f z) u)
      Clear (B' (f x)) i → Clear (B' (f y)) i → |d x-d y| ≤ b*|x-y|) :
    GapResponse o B' E' (a+b) := by
  intro ω s u i ne x y
  dsimp only
  intro hx hy
  have h := old ω s u i ne x y (keep _ _ hx) (keep _ _ hy)
  have g := inc ω s u i ne x y hx hy
  dsimp only at h g ⊢
  rw [abs_le] at h g ⊢
  rw [add_mul]
  constructor <;> linarith [h.1,h.2,g.1,g.2]

structure Prices (t : ℝ) where
  κ : ℕ → ℝ
  floor : ℝ
  floor_pos : 0 < floor
  floor_le : ∀ k, floor ≤ κ k
  weight_loss : Antitone κ
  strength : ℕ → ℝ
  gain : ℝ
  gain_pos : 0 < gain
  contract : ∀ k, strength (k+1) ≤ strength k * Real.exp (-gain*t)
  slope : ℕ → ℝ
  slope_nn : ∀ k, 0 ≤ slope k
  slope_small : ∀ k, slope k ≤ 1
  hullRate : ℝ
  hullRate_pos : 0 < hullRate
  hullFactor : ℝ
  exteriorRate : ℝ
  exteriorRate_pos : 0 < exteriorRate
  exteriorFactor : ℝ

/-- A physical-diameter price consistent with Imbrie's (4.33). -/
def hullPrice {t : ℝ} (p : Prices t) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (p.hullFactor * Real.exp (-p.hullRate*t*(1+Real.log (1+m:ℝ)^2)))

structure ScaleClass (P : DisorderLaw) (γ t : ℝ) (p : Prices t) (o : ℤ) (L k : ℕ) where
  RIndex : Type
  [finiteR : Fintype RIndex]
  CIndex : Type
  [finiteC : Fintype CIndex]
  U : ImbrieModel.Disorder → Frame L
  energy : ImbrieModel.Disorder → Config L → ℝ
  active : ImbrieModel.Disorder → Hulls L
  paid : ImbrieModel.Disorder → Hulls L
  pending : ImbrieModel.Disorder → Interaction L CIndex
  remainder : ImbrieModel.Disorder → Interaction L RIndex
  form : ∀ᵐ ω ∂law P, inEigenbasis (U ω) (boxHam γ ω o L) =
    diagonal (fun s => (energy ω s : ℂ)) + (pending ω).total + (remainder ω).total
  measurable_energy : ∀ s, Measurable (fun ω => energy ω s)
  geometry : ∀ ω, CoreGeometry (paid ω) 1
  covered : ∀ ω I, I ∈ active ω → ∃ J ∈ paid ω, I ⊆ J
  reserved : ∀ᵐ ω ∂law P, ∀ j, (pending ω).term j ≠ 0 →
    ∃ I ∈ active ω, (pending ω).region j ⊆ I
  response : GapResponse o paid energy (p.slope k)
  residual : ∀ᵐ ω ∂law P, (remainder ω).Intervals ∧
    ContractedBound (paid ω) (remainder ω) (p.κ k*t) (p.strength k)
  hull_law : ∀ (i : Fin L) (m : ℕ),
    law P {ω | ∃ I ∈ paid ω, NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m
  exterior : ∀ᵐ ω ∂law P, ∀ i a r, ClearAt (paid ω) i r →
    tail (U ω) i a r ≤ p.exteriorFactor * Real.exp (-p.exteriorRate * t * r)

attribute [instance] ScaleClass.finiteR ScaleClass.finiteC

/-- A single physical hull event pays for every larger test radius and all
three Pauli operators at the site. The decay profile is explicit in hullPrice. -/
theorem tail_above_radius {P γ t} {p : Prices t} {o L k} (x : ScaleClass P γ t p o L k)
    (i : Fin L) (m : ℕ) :
    law P {ω | ∃ (a : Fin 3) (r : ℕ), 4*m ≤ r ∧
      p.exteriorFactor * Real.exp (-p.exteriorRate*t*r) < tail (x.U ω) i a r} ≤
        hullPrice p (m+1) := by
  refine (measure_mono_ae ?_).trans (x.hull_law i (m+1))
  filter_upwards [x.exterior] with ω ext
  rintro ⟨a,r,hr,bad⟩
  by_contra h
  apply bad.not_ge (ext i a r ?_)
  intro I hi near
  have hc : I.card < m+1 := lt_of_not_ge (fun large => h ⟨I,hi,near,large⟩)
  omega

/-- A variable-scale proposal must use the installed gap for every accepted
matrix element. Failed tests have a graded price in the reduced graph degree.
Their physical footprints obey the separate hull law of the output class. -/
structure ScaleStep {P γ t} {p : Prices t} {o L k} (x : ScaleClass P γ t p o L k)
    (y : ScaleClass P γ t p o L (k+1)) where
  Label : Type
  [finiteLabel : Fintype Label]
  source : ImbrieModel.Disorder → Interaction L Label
  rest : ImbrieModel.Disorder → Interaction L x.RIndex
  split : ∀ᵐ ω ∂law P, (x.remainder ω).total = (source ω).total + (rest ω).total
  degree : Label → ℕ
  degree_pos : ∀ h, 0 < degree h
  pass : ImbrieModel.Disorder → Finset Label
  ratio : ∀ᵐ ω ∂law P, ∀ h ∈ pass ω, ∀ s u,
    ‖(source ω).term h s u‖ ≤ Real.exp (-p.gain*t*degree h) * |x.energy ω s-x.energy ω u|
  failure_price : ∀ (i : Fin L) (d : ℕ),
    law P {ω | ∃ h, h ∉ pass ω ∧ (source ω).term h ≠ 0 ∧
      i ∈ (source ω).region h ∧ d ≤ degree h} ≤
      ENNReal.ofReal (p.hullFactor * Real.exp (-p.hullRate*t*d))
  repairs : ImbrieModel.Disorder → List (ShellGate L)
  repair_paid : ∀ ω g, g ∈ repairs ω → ∃ I ∈ y.paid ω, g.window ⊆ I
  frame : ∀ᵐ ω ∂law P, (y.U ω).val =
    (((repairs ω).map ShellGate.gate).prod : Frame L).val *
      NormedSpace.exp (∑ h ∈ pass ω, swGenerator (x.energy ω) ((source ω).term h)) * (x.U ω).val
  keep : ∀ ω i, Clear (y.paid ω) i → Clear (x.paid ω) i

/-- History-dependent conditions (rank, Jacobians, graph estimates) can be
included in `admissible`, so the step is only required along a constructed run. -/
def StepAvailable {P γ t} {p : Prices t}
    (admissible : ∀ {o L k}, ScaleClass P γ t p o L k → Prop) : Prop :=
  ∀ o L k (x : ScaleClass P γ t p o L k), admissible x →
    ∃ y : ScaleClass P γ t p o L (k+1), admissible y ∧ Nonempty (ScaleStep x y)

theorem reach_scale {P γ t} {p : Prices t}
    {admissible : ∀ {o L k}, ScaleClass P γ t p o L k → Prop}
    (step : StepAvailable admissible) {o L} (seed : ScaleClass P γ t p o L 0)
    (start : admissible seed) (k : ℕ) : ∃ x : ScaleClass P γ t p o L k, admissible x := by
  induction k with
  | zero => exact ⟨seed, start⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy,_⟩ := step o L k x hx
    exact ⟨y,hy⟩

end ImbrieModel.Multiscale
