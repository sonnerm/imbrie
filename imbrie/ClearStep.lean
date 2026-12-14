import imbrie.ClearTrial
import imbrie.ClearSweep
import imbrie.ContractedExterior

/-! # A graded clear rotation at arbitrary order in the physical chain -/

noncomputable section
open MBL MBL.Imbrie Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open BoundedMBL.ScaleClass (increment)
open scoped Classical ENNReal Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.ClearTrial
variable {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {L k : ℕ}
variable {x : ScaleClass P γ t p o L k} {ι : Type} [Fintype ι] (v : ClearTrial x ι)

def newEnergy (ω : ImbrieModel.Disorder) (s : Config L) : ℝ :=
  x.energy ω s + ClearDiagonalField.increment (v.generator ω) (x.remainder ω) (v.accepted ω) (L+1) s

private theorem tail_triangle (U S : Frame L) (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail S i a r ≤ tail U i a r + increment U S i a r := by
  simp only [tail,MFI.opNorm_eq,increment,Anderson.localize_sub]
  convert norm_add_le (lbit U i a-localize (ball i r) (lbit U i a))
    ((lbit S i a-lbit U i a)-(localize (ball i r) (lbit S i a)-localize (ball i r) (lbit U i a))) using 2
  abel

/-- The observable history has a finite budget. A clear rotation spends only
the difference between that budget and the accumulated old tail. -/
def TailRoomOn (paid : ImbrieModel.Disorder → Hulls L) : Prop :=
  ∀ᵐ ω ∂law P, ∀ i a r, ClearAt (paid ω) i r →
  increment (x.U ω) (v.rotation ω * x.U ω) i a r ≤
    p.exteriorFactor * Real.exp (-p.exteriorRate*t*r) - tail (x.U ω) i a r

abbrev TailRoom : Prop := v.TailRoomOn x.paid

/-- Ordinary interval bounds before conjugation. The retained bank includes
both the failed labels and the rest of the physical remainder. -/
structure LieBudget (μ a b h e : ℝ) : Prop where
  weight : p.κ (k+1)*t < μ
  output_nn : 0 ≤ p.κ (k+1)*t
  a_nn : 0 ≤ a
  b_nn : 0 ≤ b
  h_nn : 0 ≤ h
  small : 4*Real.exp 1*a/(μ-p.κ (k+1)*t) < 1
  fits : let q := 4*Real.exp 1*a/(μ-p.κ (k+1)*t)
    2*(e+2*((b+2*h)*q/(1-q))) ≤ p.strength (k+1)
  terms : ∀ᵐ ω ∂law P,
    (v.generator ω).Intervals ∧ (x.remainder ω).Intervals ∧ (v.accepted ω).Intervals ∧
    (v.kept ω).Intervals ∧ (v.generator ω).Bounded μ a ∧ (x.remainder ω).Bounded μ b ∧
    (v.accepted ω).Bounded μ h ∧ (v.kept ω).Bounded (p.κ (k+1)*t) e

/-- Remove the terms already assignable to a single paid interval. -/
def exteriorBank {τ : Type} [Fintype τ] (paid : ImbrieModel.Disorder → Hulls L)
    (N : ImbrieModel.Disorder → Interaction L τ) (ω : ImbrieModel.Disorder) : Interaction L τ :=
  (N ω).select (fun j => ¬Internal (paid ω) (N ω) j)

/-- Assemble the exact paid-bank and exterior-bank split after a clear sweep. -/
theorem assemble_paid_step {χ τ : Type} [Fintype χ] [Fintype τ]
    (newPaid : ImbrieModel.Disorder → Hulls L)
    (geometry : ∀ ω, CoreGeometry (newPaid ω) 1)
    (keep : ∀ ω i, Clear (newPaid ω) i → Clear (x.paid ω) i)
    (hull : ∀ (i : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ newPaid ω, NearHull i I ∧ m ≤ I.card} ≤ hullPrice p m)
    (E : ImbrieModel.Disorder → Config L → ℝ)
    (pending : ImbrieModel.Disorder → Interaction L χ)
    (N : ImbrieModel.Disorder → Interaction L τ)
    {cost θ : ℝ}
    (output_nn : 0 ≤ p.κ (k+1)*t) (fits : 2*cost ≤ p.strength (k+1))
    (sweep : ∀ᵐ ω ∂law P,
      inEigenbasis (v.rotation ω * x.U ω) (boxHam γ ω o L) =
        diagonal (fun s => (E ω s : ℂ)) + (pending ω).total + (N ω).total ∧
      (N ω).Intervals ∧ (N ω).Bounded (p.κ (k+1)*t) cost)
    (reserved : ∀ᵐ ω ∂law P, ∀ j, (pending ω).term j ≠ 0 →
      ∃ I ∈ newPaid ω, (pending ω).region j ⊆ I)
    (response : GapResponse o newPaid E θ) (slope : θ ≤ p.slope (k+1))
    (meas : ∀ s, Measurable (fun ω => E ω s))
    (room : v.TailRoomOn newPaid)
    (post : ∀ {τ' : Type} [Fintype τ'], (ImbrieModel.Disorder → Interaction L τ') → Prop)
    (postBank : post (exteriorBank newPaid N)) :
    ∃ y : ScaleClass P γ t p o L (k+1), y.energy = E ∧ y.paid = newPaid ∧
      (∀ ω, y.U ω = v.rotation ω * x.U ω) ∧ post y.remainder ∧ Nonempty (ScaleStep x y) := by
  classical
  let inside ω := (N ω).select (Internal (newPaid ω) (N ω))
  let outside := exteriorBank newPaid N
  let C ω := (pending ω).append (inside ω)
  let y : ScaleClass P γ t p o L (k+1) := {
    RIndex := _, CIndex := _
    U := fun ω => v.rotation ω * x.U ω
    energy := E, paid := newPaid, active := newPaid
    pending := C, remainder := outside
    form := by
      filter_upwards [sweep] with ω sw
      rw [sw.1,(reserve_split (newPaid ω) (N ω)).1]
      simp only [C,inside,outside,exteriorBank,Interaction.append_total,add_assoc]
    measurable_energy := meas
    geometry := geometry
    covered := fun _ I hI => ⟨I,hI,Finset.Subset.rfl⟩
    reserved := by
      filter_upwards [reserved] with ω old
      intro j nz
      cases j with
      | inl j =>
        exact old j nz
      | inr j => exact (reserve_split (newPaid ω) (N ω)).2 j nz
    response := by
      intro ω s u i ne z w
      dsimp only
      intro hz hw
      exact (response ω s u i ne z w hz hw).trans (mul_le_mul_of_nonneg_right slope (abs_nonneg _))
    residual := by
      filter_upwards [sweep] with ω sw
      refine ⟨Interaction.intervals_select sw.2.1 _,fun j => ?_⟩
      exact (contractedBound_select_exterior (geometry ω) _ sw.2.1 output_nn sw.2.2 j).trans
        fits
    hull_law := hull
    exterior := by
      filter_upwards [room] with ω spare
      intro i a r clear
      linarith only [tail_triangle (x.U ω) (v.rotation ω*x.U ω) i a r,spare i a r clear]
  }
  refine ⟨y,rfl,rfl,fun _ => rfl,postBank,⟨{
    Label := ι, source := v.source, rest := v.rest, split := v.split
    degree := v.degree, degree_pos := v.degree_pos, pass := v.pass
    ratio := v.ratio, failure_price := v.failure_price, repairs := fun _ => []
    repair_paid := by simp
    frame := .of_forall fun ω => by simp [y,rotation,v.generator_total]
    keep := keep
  }⟩⟩


/-- With the pre-rotation norm estimates and the secant estimate on the
installed diagonal, the next member and its actual graded step are constructed.
The same paid intervals cover all old and newly reserved terms. -/
theorem step_of_response_with_post {μ a b h e θ : ℝ} (budget : v.LieBudget μ a b h e)
    (response : GapResponse o x.paid v.newEnergy θ) (slope : θ ≤ p.slope (k+1))
    (meas : ∀ s : Config L, Measurable fun ω =>
      ClearDiagonalField.increment (v.generator ω) (x.remainder ω) (v.accepted ω) (L+1) s)
    (room : v.TailRoom)
    (post : ∀ {τ' : Type} [Fintype τ'], (ImbrieModel.Disorder → Interaction L τ') → Prop)
    (postBank : post (exteriorBank x.paid
      (fun ω => ClearSweep.remainder (v.generator ω) (x.remainder ω) (v.accepted ω) (v.kept ω)))) :
    ∃ y : ScaleClass P γ t p o L (k+1), y.energy = v.newEnergy ∧ y.paid = x.paid ∧
      (∀ ω, y.U ω = v.rotation ω * x.U ω) ∧ post y.remainder ∧ Nonempty (ScaleStep x y) := by
  classical
  let N ω := ClearSweep.remainder (v.generator ω) (x.remainder ω) (v.accepted ω) (v.kept ω)
  let q := 4*Real.exp 1*a/(μ-p.κ (k+1)*t)
  let cost := e+2*((b+2*h)*q/(1-q))
  have sweep : ∀ᵐ ω ∂law P,
      inEigenbasis (v.rotation ω * x.U ω) (boxHam γ ω o L) =
        diagonal (fun s => (v.newEnergy ω s : ℂ)) + (x.pending ω).total + (N ω).total ∧
      (N ω).Intervals ∧ (N ω).Bounded (p.κ (k+1)*t) cost := by
    filter_upwards [budget.terms,x.form,v.split_accepted,v.cancel,v.commute_pending]
      with ω terms old split cancel comm
    obtain ⟨ia,ir,iv,ik,ga,rb,vb,kb⟩ := terms
    have result := ClearSweep.sweep (v.generator ω) (x.remainder ω) (v.accepted ω) (v.kept ω)
      (x.energy ω) (x.pending ω).total (v.skew ω) comm split cancel ia ir iv ik
      budget.output_nn budget.weight budget.a_nn budget.b_nn budget.h_nn ga rb vb kb budget.small
    refine ⟨?_,result.2⟩
    have comp : inEigenbasis (v.rotation ω * x.U ω) (boxHam γ ω o L) =
        inEigenbasis (v.rotation ω) (inEigenbasis (x.U ω) (boxHam γ ω o L)) := by
      simp [inEigenbasis,star_mul,mul_assoc]
    rw [comp,old]
    exact result.1

  have reserved : ∀ᵐ ω ∂law P, ∀ j, (x.pending ω).term j ≠ 0 →
      ∃ I ∈ x.paid ω, (x.pending ω).region j ⊆ I := by
    filter_upwards [x.reserved] with ω current
    intro j nz
    obtain ⟨I,hI,sub⟩ := current j nz
    obtain ⟨J,hJ,sub'⟩ := x.covered ω I hI
    exact ⟨J,hJ,sub.trans sub'⟩
  exact v.assemble_paid_step x.paid x.geometry (fun _ _ hx => hx) x.hull_law
    v.newEnergy x.pending N budget.output_nn budget.fits sweep reserved response slope
    (fun s => (x.measurable_energy s).add (meas s)) room post postBank

theorem step_of_response {μ a b h e θ : ℝ} (budget : v.LieBudget μ a b h e)
    (response : GapResponse o x.paid v.newEnergy θ) (slope : θ ≤ p.slope (k+1))
    (meas : ∀ s : Config L, Measurable fun ω =>
      ClearDiagonalField.increment (v.generator ω) (x.remainder ω) (v.accepted ω) (L+1) s)
    (room : v.TailRoom) :
    ∃ y : ScaleClass P γ t p o L (k+1), y.energy = v.newEnergy ∧ y.paid = x.paid ∧
      (∀ ω, y.U ω = v.rotation ω * x.U ω) ∧ Nonempty (ScaleStep x y) := by
  obtain ⟨y,energy,paid,frame,_,step⟩ := v.step_of_response_with_post budget response slope meas room
    (fun {_} [_] _ => True) trivial
  exact ⟨y,energy,paid,frame,step⟩

/-- At every positive scale the grouped input secants suffice for the field
part of the transition. The threshold is independent of the history, scale,
volume, and trial. An incoming history may have a sharper slope than its cap. -/
theorem scheduled_clear_step (M c : ℝ) (hM : 0<M) (hc : 0<c) :
    ∃ T : ℝ, ∀ {P γ t} {p : Prices t} {o L k} (x : ScaleClass P γ t p o L k)
      {ι : Type} [Fintype ι] (v : ClearTrial x ι) {μ a b h e θ : ℝ},
      T≤t → 1≤k → v.LieBudget μ a b h e → GapResponse o x.paid x.energy θ →
      θ+Real.exp (-c*t*k) ≤ p.slope (k+1) →
      ClearDiagonalField.ClearInputs o x.paid v.generator x.remainder v.accepted M (Real.exp (-2*c*t*k)) →
      ClearDiagonalField.MeasurableBank v.generator →
      ClearDiagonalField.MeasurableBank x.remainder →
      ClearDiagonalField.MeasurableBank v.accepted →
      v.TailRoom →
      ∃ y : ScaleClass P γ t p o L (k+1), y.energy = v.newEnergy ∧ y.paid = x.paid ∧
        GapResponse o y.paid y.energy (θ+Real.exp (-c*t*k)) ∧
        (∀ ω, y.U ω = v.rotation ω * x.U ω) ∧ Nonempty (ScaleStep x y) := by
  obtain ⟨T,est⟩ := ClearDiagonalField.scheduled_gapResponse M c hM hc
  refine ⟨T,?_⟩
  intro P γ t p o L k x ι _ v μ a b h e θ ht hk budget old slope inputs ma mr mv room
  have resp : GapResponse o x.paid v.newEnergy (θ+Real.exp (-c*t*k)) :=
    est ht hk v.generator x.remainder v.accepted (L+1) old (fun _ _ hi => hi) inputs
  obtain ⟨y,energy,paid,frame,step⟩ := v.step_of_response budget resp slope (ma.increment mr mv (L+1)) room
  exact ⟨y,energy,paid,by simpa only [paid,energy] using resp,frame,step⟩

end ImbrieModel.Multiscale.ClearTrial
