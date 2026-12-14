import imbrie.FiniteOrderBounds
import imbrie.FiniteOrderHull
import imbrie.FiniteOrderSettlement

/-! # Data of a finite-order perturbative normal form -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone BoundedMBL BoundedMBL.Multiscale MeasureTheory Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FiniteOrder

/-- The width bounds nonzero terms. The default marks are those of the
fixed-cutoff bare-reference run. A frozen epoch may carry a different
background and supply its own mass and truncation budgets. -/
structure State (γ t : ℝ) (o : ℤ) (ω : Disorder) (L n k w : ℕ)
    (marks : Region L := FiniteOrderHull.marks w t o L ω)
    (background : Op L := bareDiagonal ω o L) (heldMass : ℝ := reserve k t)
    (activeMass : ℝ := mass k t) (errorDensity : ℝ := (k:ℝ)*Real.exp (-((n:ℝ)+2)*t)) where
  DI : Type
  PI : Type
  RI : Type
  [fd : Fintype DI]
  [fp : Fintype PI]
  [fr : Fintype RI]
  D : Interaction L DI
  P : Interaction L PI
  R : Interaction L RI
  U : Frame L
  E : Op L
  form : inEigenbasis U (boxHam γ ω o L) =
    background + D.total + P.total + R.total + E
  diag : D.RealDiagonal
  pHerm : ∀ j, (P.term j).IsHermitian
  rHerm : ∀ j, (R.term j).IsHermitian
  di : D.Intervals
  pi : P.Intervals
  ri : R.Intervals
  dw : ∀ j, D.term j ≠ 0 → (D.region j).card ≤ w
  pw : ∀ j, P.term j ≠ 0 → (P.region j).card ≤ w
  rwid : ∀ j, R.term j ≠ 0 → (R.region j).card ≤ w
  marked : ∀ j, P.term j ≠ 0 → ∃ i ∈ marks, P.region j ⊆ ball i w
  db : D.Bounded 0 heldMass
  pb : P.Bounded 0 heldMass
  rb : R.Bounded 0 activeMass
  error : ‖E‖ ≤ (L:ℝ)*errorDensity

attribute [instance] State.fd State.fp State.fr

variable {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n k w : ℕ}
  {marks : Region L}

/-- A step using installed denominators reads the real energy of the
bare matrix plus the diagonal bank already present in the normal form. -/
def State.referenceEnergy (x : State γ t o ω L n k w marks)
    (s : Config L) : ℝ :=
  bareEnergy ω o s + x.D.energy s

theorem State.reference_eq (x : State γ t o ω L n k w marks) :
    diagonal (fun s => (x.referenceEnergy s : ℂ)) = bareDiagonal ω o L + x.D.total := by
  rw [Interaction.RealDiagonal.total_eq x.diag]
  simp only [State.referenceEnergy, Complex.ofReal_add, Matrix.diagonal_add, bareDiagonal]

theorem State.installed_form (x : State γ t o ω L n k w marks) :
    inEigenbasis x.U (boxHam γ ω o L) =
      diagonal (fun s => (x.referenceEnergy s : ℂ)) + x.P.total + x.R.total + x.E := by
  rw [x.reference_eq]
  exact x.form

private def emptyBank (L : ℕ) : Interaction L Empty :=
  ⟨Empty.elim,Empty.elim,fun j => j.elim⟩

/-- With the identity frame all transverse flips are the initial physical
source and there are no installed or reserved perturbations. -/
def seed (γ t : ℝ) (size : |γ|=Real.exp (-t)) (o : ℤ) (ω : Disorder) (L n : ℕ)
    (amp : ∀ j, |transverse ω j| ≤ 1) : State γ t o ω L n 0 1 where
  DI := Empty
  PI := Empty
  RI := Fin L
  D := emptyBank L
  P := emptyBank L
  R := bareFlips γ ω o L
  U := 1
  E := 0
  form := by simp [inEigenbasis,emptyBank,Interaction.total,boxHam,bareFlips]
  diag := fun j => j.elim
  pHerm := fun j => j.elim
  rHerm := fun i => flipTerm_isHermitian γ ω o i
  di := fun j => j.elim
  pi := fun j => j.elim
  ri := bareFlips_intervals γ ω o L
  dw := fun j => j.elim
  pw := fun j => j.elim
  rwid := fun j _ => by simp [bareFlips]
  marked := fun j => j.elim
  db := by intro i; simp [reserve]
  pb := by intro i; simp [reserve]
  rb := by simpa [mass,order,size] using bareFlips_bound γ 0 ω o L amp
  error := by simp

theorem seed_tail (γ t : ℝ) (size : |γ|=Real.exp (-t)) (o : ℤ) (ω : Disorder) (L n : ℕ)
    (amp : ∀ j, |transverse ω j| ≤ 1) (i : Fin L) (s : Fin 3) (r : ℕ) :
    tail (seed γ t size o ω L n amp).U i s r = 0 := by
  change tail 1 i s r = 0
  simp [tail,lbit,localize_ball_siteOp,MFI.opNorm_eq]

end ImbrieModel.Multiscale.FiniteOrder

