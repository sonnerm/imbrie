import imbrie.ext.bounded_mbl.ApproximateStopping
import imbrie.ext.bounded_mbl.BareElimination
import imbrie.ext.bounded_mbl.UniformSectorRepair
import imbrie.ext.bounded_mbl.SmoothHop
import imbrie.ext.bounded_mbl.ParentShellInteraction

/-! # A common-frame induction for the physical bounded XXZ chain

The open inputs to a scale transition are predicates on a proposed pair
of rotations. The step combines their errors and probabilities. At the
stopping scale no interval in the box can still be a reserved core.
-/

open MBL Matrix MeasureTheory Filter MBL.Imbrie
open scoped Topology ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
namespace Multiscale

abbrev Frame (L : ℕ) := unitaryGroup (Config L) ℂ
abbrev Region (L : ℕ) := Finset (Fin L)
abbrev Hulls (L : ℕ) := Finset (Region L)

/-- Quantities shared by all lengths at a fixed physical coupling. -/
structure Schedule where
  μ : ℕ → ℝ
  floor : ℝ
  floor_pos : 0 < floor
  floor_le : ∀ k, floor ≤ μ k
  shellRate : ℝ
  μ_le_shellRate : ∀ k, μ k ≤ shellRate
  range : ℕ → ℕ
  range_mono : Monotone range
  strength : ℕ → ℝ
  allowance : ℕ → ℝ
  allowance_nn : ∀ k, 0 ≤ allowance k
  allowance_le : ∀ k, allowance k ≤ 1
  risk : ℕ → ℝ
  hullRisk : ℕ → ℝ
  risk_nn : ∀ k, 0 ≤ risk k
  hullRisk_nn : ∀ k, 0 ≤ hullRisk k
  ξ : ℝ
  α : ℝ
  β : ℝ
  K : ℝ
  ξ_pos : 0 < ξ
  α_pos : 0 < α
  β_pos : 0 < β
  β_le : β ≤ 1
  weight_le_exterior : ∀ r : ℕ, ((r:ℝ)/ξ)^β ≤ floor*r
  one_le_K : 1 ≤ K
  risk_le : ∀ k, risk k ≤ K
  stop : ℕ → ℕ
  exhausts : ∀ L, L < range (stop L)
  decay : Tendsto (fun L : ℕ => (L:ℝ)*strength (stop L)) atTop (𝓝 0)

def Schedule.weight (p : Schedule) (r : ℕ) := Real.exp (((r:ℝ)/p.ξ)^p.β)

def tailEvent (p : Schedule) {L : ℕ} (U : Disorder → Frame L) (i : Fin L) (u : ℝ) :=
  {ω | ∃ (a : Fin 3) (r : ℕ), u < p.weight r * tail (U ω) i a r}

/-- A footprint influences a collar of its own length on either side. -/
def NearHull {L : ℕ} (i : Fin L) (I : Region L) := ∃ j ∈ I, i ∈ ball j I.card

def hullEvent (p : Schedule) {L : ℕ} (B : Disorder → Hulls L) (i : Fin L) (u : ℝ) :=
  {ω | ∃ I ∈ B ω, NearHull i I ∧ u < 2*p.weight (4*I.card)}

structure ShellGate (L : ℕ) where
  window : Region L
  gate : Frame L
  support : MFI.SupportedOn window gate.val

def ShellGate.fee {L} (s : ShellGate L) (σ : ℝ) :=
  2 * ‖s.gate.val - 1‖ * Real.exp (σ*s.window.card) * s.window.card

/-- The seed can rotate freely inside its core. Each subsequent factor pays
for its entire support in the boundary-interaction norm. Lists are ordered
with the last applied factor on the left. -/
structure CoreRepair (L : ℕ) where
  footprint : Region L
  seed : ShellGate L
  shells : List (ShellGate L)

def CoreRepair.rotation {L} (b : CoreRepair L) : Frame L :=
  (b.shells.map ShellGate.gate).prod * b.seed.gate

structure RepairLayer (L : ℕ) where
  bulk : Frame L
  paid : Hulls L
  repairs : List (CoreRepair L)

def RepairLayer.rotation {L} (v : RepairLayer L) : Frame L :=
  (v.repairs.map CoreRepair.rotation).prod

def RepairLayer.Profile {L} (v : RepairLayer L) (σ : ℝ) : Prop :=
  (∀ I ∈ v.paid, ∀ j ∈ I, ∀ k ∈ I, Finset.Icc j k ⊆ I) ∧
  ∀ b ∈ v.repairs, b.footprint ∈ v.paid ∧
    (∀ i ∈ b.seed.window, ball i b.seed.window.card ⊆ b.footprint) ∧
    (∀ s ∈ b.shells, s.window ⊆ b.footprint) ∧
    (b.shells.map fun s => s.fee σ).sum ≤ 1

def paidHulls {L} : List (RepairLayer L) → Hulls L
  | [] => ∅
  | v :: vs => v.paid ∪ paidHulls vs

inductive Recorded {L} (σ : ℝ) : List (RepairLayer L) → Frame L → Prop
  | nil : Recorded σ [] 1
  | cons {ls U} (v : RepairLayer L) : Recorded σ ls U → v.Profile σ →
      Recorded σ (v :: ls) (v.rotation * (v.bulk * U))

/-- A labeled energy has a measurable version with controlled one-field
secants on fibers where both samples are outside paid pivot collars. -/
structure FieldIncrement {L} (H : Disorder → Hulls L)
    (E₀ E : Disorder → Config L → ℝ) (budget : ℝ) : Prop where
  measurable : ∀ s, Measurable fun ω => E ω s
  clear_measurable : ∀ i, MeasurableSet {ω | ∀ I ∈ H ω, ¬NearHull i I}
  secant : ∀ (i : Fin L) (s : Config L) (ω : Disorder) (x y : ℝ),
    let atField := fun z => Function.update ω i.val z
    let corr := fun z => E (atField z) s - E₀ (atField z) s
    (∀ I ∈ H (atField x), ¬NearHull i I) →
    (∀ I ∈ H (atField y), ¬NearHull i I) → |corr x-corr y| ≤ budget*(|x-y|/2)

abbrev FieldControl {L} (Δ : ℝ) (H : Disorder → Hulls L) (E : Disorder → Config L → ℝ)
    (budget : ℝ) := FieldIncrement H (fun ω s => bareEnergy Δ ω 0 L s) E budget

theorem FieldIncrement.trans {L} {H H' : Disorder → Hulls L} {E₀ E E' : Disorder → Config L → ℝ}
    {a b d : ℝ} (old : FieldIncrement H E₀ E a) (inc : FieldIncrement H' E E' b)
    (keep : ∀ ω, H ω ⊆ H' ω) (fits : a+b ≤ d) : FieldIncrement H' E₀ E' d where
  measurable := inc.measurable
  clear_measurable := inc.clear_measurable
  secant := by
    intro i s ω x y
    dsimp only
    intro hx hy
    let u := fun z => Function.update ω i.val z
    have before := old.secant i s ω x y (fun I hi => hx I (keep _ hi)) (fun I hi => hy I (keep _ hi))
    have after := inc.secant i s ω x y hx hy
    have eq : (E' (u x) s-E₀ (u x) s)-(E' (u y) s-E₀ (u y) s) =
        ((E (u x) s-E₀ (u x) s)-(E (u y) s-E₀ (u y) s))+
        ((E' (u x) s-E (u x) s)-(E' (u y) s-E (u y) s)) := by abel
    rw [eq]
    exact (abs_add_le ..).trans ((add_le_add before after).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right fits (by positivity)))

def ClearAt {L} (H : Hulls L) (i : Fin L) (r : ℕ) :=
  ∀ I ∈ H, NearHull i I → 4*I.card ≤ r

def ExteriorLocality {L} (p : Schedule) (k : ℕ) (H : Hulls L) (U : Frame L) : Prop :=
  ∀ i a r, ClearAt H i r →
    Real.exp (p.floor*r) * tail U i a r ≤ p.allowance k

structure CoreGeometry {L : ℕ} (B : Hulls L) (r : ℕ) : Prop where
  large : ∀ I ∈ B, r ≤ I.card
  intervals : ∀ I ∈ B, ∀ i ∈ I, ∀ j ∈ I, Finset.Icc i j ⊆ I
  disjoint : ∀ I ∈ B, ∀ Q ∈ B, I≠Q → Disjoint I Q

/-- All three interactions use the same label coordinates after rotation.
Finite index types can change at every scale. -/
structure ScaleData (L : ℕ) where
  DIndex : Type
  CIndex : Type
  RIndex : Type
  [dFinite : Fintype DIndex]
  [cFinite : Fintype CIndex]
  [rFinite : Fintype RIndex]
  U : Disorder → Frame L
  D : Disorder → Interaction L DIndex
  C : Disorder → Interaction L CIndex
  R : Disorder → Interaction L RIndex
  cores : Disorder → Hulls L
  layers : Disorder → List (RepairLayer L)

attribute [instance] ScaleData.dFinite ScaleData.cFinite ScaleData.rFinite

end Multiscale
open Multiscale

/-- The induction invariant at length L and scale k. Core terms are
reserved at their full strength. Only the remaining interaction is small. -/
structure ScaleClass (J Δ : ℝ) (p : Schedule) (L k : ℕ) extends ScaleData L where
  form : ∀ᵐ ω ∂law, inEigenbasis (U ω) (hamiltonian J Δ L ω) =
    (D ω).total + (C ω).total + (R ω).total
  diagonal : ∀ᵐ ω ∂law, (D ω).RealDiagonal ∧ (D ω).Intervals
  reserved : ∀ᵐ ω ∂law, ∀ x, (C ω).term x ≠ 0 →
    ∃ I ∈ cores ω, (C ω).region x ⊆ I
  geometry : ∀ᵐ ω ∂law, CoreGeometry (cores ω) (p.range k)
  fields : FieldControl Δ (fun ω => paidHulls (layers ω)) (fun ω s => ((D ω).total s s).re) (p.allowance k)
  exterior : ∀ᵐ ω ∂law, ExteriorLocality p k (paidHulls (layers ω)) (U ω)
  shell_profile : ∀ᵐ ω ∂law, Recorded p.shellRate (layers ω) (U ω)
  cores_paid : ∀ ω, cores ω ⊆ paidHulls (layers ω)
  remainder : ∀ᵐ ω ∂law, (R ω).Intervals ∧ (R ω).Bounded (p.μ k) (p.strength k)
  hull_law : ∀ (i : Fin L) (M : ℝ), 1≤M →
    law (hullEvent p (fun ω => paidHulls (layers ω)) i M) ≤ ENNReal.ofReal (p.risk k*M^(-p.α))

namespace ScaleClass
variable {J Δ : ℝ} {p : Schedule} {L k : ℕ}

/-- A common bulk rotation followed by a common core rotation. Footprints
include repairs finished this step, even if their core is no longer active. -/
structure Proposal (L : ℕ) where
  G : Disorder → Frame L
  S : Disorder → Frame L
  middle : Disorder → Op L
  spill : Disorder → Op L
  bulk : Disorder → Interaction L (Region L)
  feedback : Disorder → Interaction L (Region L)
  D : Disorder → Interaction L (Region L)
  C : Disorder → Interaction L (Region L)
  cores : Disorder → Hulls L
  footprints : Disorder → Hulls L
  repairs : Disorder → List (CoreRepair L)
  bulkCost : ℝ
  feedbackCost : ℝ
  tailCost : ℝ

def Proposal.frame (v : Proposal L) (U : Disorder → Frame L) (ω : Disorder) :=
  v.S ω*(v.G ω*U ω)

def Proposal.layer (v : Proposal L) (ω : Disorder) : RepairLayer L :=
  ⟨v.G ω, v.footprints ω, v.repairs ω⟩

def Proposal.history (v : Proposal L) (x : ScaleClass J Δ p L k) (ω : Disorder) :=
  v.layer ω :: x.layers ω

structure ChargedElimination (x : ScaleClass J Δ p L k) (v : Proposal L) : Prop where
  rotate : ∀ᵐ ω ∂law, inEigenbasis (v.G ω) ((x.D ω).total+(x.C ω).total+(x.R ω).total) =
    v.middle ω+(v.bulk ω).total
  bulk : ∀ᵐ ω ∂law, (v.bulk ω).Intervals ∧ (v.bulk ω).Bounded (p.μ (k+1)) v.bulkCost

structure InternalRepair (x : ScaleClass J Δ p L k) (v : Proposal L) : Prop where
  rotate : ∀ᵐ ω ∂law, inEigenbasis (v.S ω) (v.middle ω) =
    (v.D ω).total+(v.C ω).total+v.spill ω
  diagonal : ∀ᵐ ω ∂law, (v.D ω).RealDiagonal ∧ (v.D ω).Intervals
  reserved : ∀ᵐ ω ∂law, ∀ x, (v.C ω).term x ≠ 0 → ∃ I ∈ v.cores ω, (v.C ω).region x ⊆ I
  geometry : ∀ᵐ ω ∂law, CoreGeometry (v.cores ω) (p.range (k+1))
  field_increment : FieldIncrement (fun ω => paidHulls (v.history x ω))
    (fun ω s => ((x.D ω).total s s).re) (fun ω s => ((v.D ω).total s s).re) v.tailCost
  shells : ∀ᵐ ω ∂law, (v.layer ω).rotation = v.S ω ∧ (v.layer ω).Profile p.shellRate

/-- This bill includes conjugation of the *entire* bulk remainder by the
core gate. Its bound must hold at the next spatial weight. -/
structure RangeBudget (p : Schedule) (k : ℕ) (v : Proposal L) : Prop where
  account : ∀ᵐ ω ∂law, (v.feedback ω).total =
    v.spill ω + inEigenbasis (v.S ω) (v.bulk ω).total - (v.bulk ω).total
  feedback : ∀ᵐ ω ∂law, (v.feedback ω).Intervals ∧
    (v.feedback ω).Bounded (p.μ (k+1)) v.feedbackCost
  fits : v.bulkCost+v.feedbackCost ≤ p.strength (k+1)

def increment (U V : Frame L) (i : Fin L) (a : Fin 3) (r : ℕ) :=
  let X := lbit V i a - lbit U i a
  ‖X-localize (ball i r) X‖

private theorem tail_add (U V : Frame L) (i : Fin L) (a : Fin 3) (r : ℕ) :
    tail V i a r ≤ tail U i a r + increment U V i a r := by
  simp only [tail,MFI.opNorm_eq,increment,Anderson.localize_sub]
  convert norm_add_le (lbit U i a-localize (ball i r) (lbit U i a))
    ((lbit V i a-lbit U i a)-(localize (ball i r) (lbit V i a)-localize (ball i r) (lbit U i a))) using 2
  abel

structure SelectedCoreControl (x : ScaleClass J Δ p L k) (v : Proposal L) : Prop where
  contained : ∀ ω, v.cores ω ⊆ v.footprints ω
  hulls : ∀ (i : Fin L) (M : ℝ), 1≤M →
    law (hullEvent p v.footprints i M) ≤ ENNReal.ofReal (p.hullRisk (k+1)*M^(-p.α))
  allowance : p.allowance k + v.tailCost ≤ p.allowance (k+1)
  risk : p.risk k + p.hullRisk (k+1) ≤ p.risk (k+1)
  exterior_increment : ∀ᵐ ω ∂law, ∀ i a r, ClearAt (paidHulls (v.history x ω)) i r →
    Real.exp (p.floor*r) * increment (x.U ω) (v.frame x.U ω) i a r ≤ v.tailCost

private theorem unionRisk {x : ScaleClass J Δ p L k} {v : Proposal L}
    (h : SelectedCoreControl x v) {M : ℝ} (hm : 0 ≤ M)
    {A B : Set Disorder} (ha : law A ≤ ENNReal.ofReal (p.risk k*M^(-p.α)))
    (hb : law B ≤ ENNReal.ofReal (p.hullRisk (k+1)*M^(-p.α))) :
    law (A ∪ B) ≤ ENNReal.ofReal (p.risk (k+1)*M^(-p.α)) := by
  apply (measure_union_le ..).trans ((add_le_add ha hb).trans _)
  have nn := Real.rpow_nonneg hm (-p.α)
  rw [← ENNReal.ofReal_add (mul_nonneg (p.risk_nn _) nn) (mul_nonneg (p.hullRisk_nn _) nn)]
  apply ENNReal.ofReal_le_ofReal
  simpa [add_mul] using mul_le_mul_of_nonneg_right h.risk nn

/-- Both rotations act on every source. Neither the hull union bound nor
the feedback estimate uses independence from the incoming frame. -/
def step (x : ScaleClass J Δ p L k) (v : Proposal L) (g : ChargedElimination x v)
    (c : InternalRepair x v) (b : RangeBudget p k v) (h : SelectedCoreControl x v) :
    ScaleClass J Δ p L (k+1) where
  DIndex := Region L
  CIndex := Region L
  RIndex := Region L ⊕ Region L
  U := v.frame x.U
  D := v.D
  C := v.C
  R := fun ω => (v.bulk ω).append (v.feedback ω)
  cores := v.cores
  layers := v.history x
  fields := x.fields.trans c.field_increment (fun _ _ hi => Finset.mem_union_right _ hi) h.allowance
  exterior := by
    filter_upwards [x.exterior,h.exterior_increment] with ω old gain
    intro i a r clear
    have before := old i a r (fun I hi => clear I (Finset.mem_union_right _ hi))
    have split := mul_le_mul_of_nonneg_left (tail_add (x.U ω) (v.frame x.U ω) i a r)
      (Real.exp_pos (p.floor*r)).le
    rw [mul_add] at split
    exact split.trans ((add_le_add before (gain i a r clear)).trans h.allowance)
  shell_profile := by
    filter_upwards [x.shell_profile,c.shells] with ω old hs
    change Recorded _ _ (v.S ω * (v.G ω * x.U ω))
    rw [← hs.1]
    exact Recorded.cons (v.layer ω) old hs.2
  cores_paid := fun ω _ hi => Finset.mem_union_left _ (h.contained ω hi)
  form := by
    filter_upwards [x.form,g.rotate,c.rotate,b.account] with ω old first second account
    have compose (S U : Frame L) (A : Op L) :
        inEigenbasis (S*U) A = inEigenbasis S (inEigenbasis U A) := by
      simp [inEigenbasis,star_mul,mul_assoc]
    rw [Proposal.frame,compose,compose,old,first]
    rw [show inEigenbasis (v.S ω) (v.middle ω+(v.bulk ω).total) =
        inEigenbasis (v.S ω) (v.middle ω) + inEigenbasis (v.S ω) (v.bulk ω).total by
      simp only [inEigenbasis,mul_add,add_mul]]
    rw [second,Interaction.append_total,account]
    abel
  diagonal := c.diagonal
  reserved := c.reserved
  geometry := c.geometry
  remainder := by
    filter_upwards [g.bulk,b.feedback] with ω gb fb
    exact ⟨Interaction.intervals_append gb.1 fb.1,
      fun i => ((Interaction.bounded_append gb.2 fb.2) i).trans b.fits⟩
  hull_law := by
    intro i M hM
    apply (measure_mono _).trans (unionRisk h (by linarith : 0≤M) (x.hull_law i M hM) (h.hulls i M hM))
    rintro ω ⟨I,mem,hit,size⟩
    rcases Finset.mem_union.mp mem with new | old
    · exact Or.inr ⟨I,new,hit,size⟩
    · exact Or.inl ⟨I,old,hit,size⟩

/-- The historical footprint law pays the entire stretched tail probability.
On a clean radius the exponential bound is deterministic. On a dirty radius
one of the nearby footprints pays the trivial operator bound of two. -/
theorem frame_law (x : ScaleClass J Δ p L k) (i : Fin L) (M : ℝ) (hM : 1 ≤ M) :
    law (tailEvent p x.U i M) ≤ ENNReal.ofReal (p.risk k*M^(-p.α)) := by
  apply (measure_mono_ae _).trans (x.hull_law i M hM)
  filter_upwards [x.exterior] with ω ext
  rintro ⟨a,r,hit⟩
  by_cases clean : ClearAt (paidHulls (x.layers ω)) i r
  · have nn : 0 ≤ tail (x.U ω) i a r := norm_nonneg _
    have le := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (p.weight_le_exterior r)) nn
    exact False.elim (hit.not_ge (le.trans ((ext i a r clean).trans ((p.allowance_le k).trans hM))))
  · unfold ClearAt at clean
    push Not at clean
    obtain ⟨I,mem,near,lt⟩ := clean
    refine ⟨I,mem,near,hit.trans_le ?_⟩
    have mono : p.weight r ≤ p.weight (4*I.card) := by
      apply Real.exp_le_exp.mpr
      apply Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg r) p.ξ_pos.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast lt.le) p.ξ_pos.le) p.β_pos.le
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul mono (WeakLink.tail_le_two ..) (norm_nonneg _) (Real.exp_pos _).le

/-- Verifies that the invariant at the chosen stopping scales yields the
original common-frame, operator-norm localization conclusion. -/
theorem localized_of_stopped (finished : ∀ L, ScaleClass J Δ p L (p.stop L)) :
    IsPLAIOMLocalized law (hamiltonian J Δ) p.β := by
  apply plaiom_of_local_strength (ι := fun L => (finished L).RIndex)
    (fun L => (finished L).U) (fun L => p.strength (p.stop L)) (K := p.K)
    p.floor_pos.le p.ξ_pos p.α_pos p.β_pos p.β_le p.decay
  · intro L
    let x := finished L
    filter_upwards [x.form,x.diagonal,x.reserved,x.geometry,x.remainder] with ω form diag reserved geom rem
    have zero : (x.C ω).total=0 := by
      apply Finset.sum_eq_zero
      intro label _
      by_contra ne
      obtain ⟨I,mem,_⟩ := reserved label ne
      exact (p.exhausts L).not_ge ((geom.large I mem).trans (by simpa using Finset.card_le_univ I))
    refine ⟨(x.D ω).total,x.R ω,diag.1.total_eq ▸ isDiag_diagonal _,?_,rem.2.weaken (p.floor_le _)⟩
    simpa only [zero,add_zero] using form
  · intro L i M pos
    by_cases hM : 1≤M
    · exact ((finished L).frame_law i M hM).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (p.risk_le _) (Real.rpow_nonneg pos.le _)))
    · apply prob_le_one.trans
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact one_le_mul_of_one_le_of_one_le p.one_le_K
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos pos (le_of_not_ge hM) (neg_nonpos.mpr p.α_pos.le))

end ScaleClass
end BoundedMBL
