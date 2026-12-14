import imbrie.LogCubedBareRunResponse
import imbrie.LogCubedEpochFootprintReference
import imbrie.FiniteOrderInstallDiagonal

/-! # The responsive installed reference at the first epoch handoff -/

noncomputable section

open MBL MBL.Imbrie Matrix MeasureTheory Filter BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.LogCubedEpochReference

open FiniteOrder LogSquaredSweep LogCubedBareResponse LogCubedEpochFootprint
open FiniteScaleHull Interaction

private theorem old_clear_measurable {L : ℕ} (w d : ℕ) (t : ℝ) (o : ℤ) (i : Fin L) :
    MeasurableSet {ω | Clear (FiniteOrderHull.paid w d t o L ω) i} := by
  have marks (j : Fin L) : MeasurableSet {ω | j ∈ FiniteOrderHull.marks w t o L ω} := by
    simp only [FiniteOrderHull.marks, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.ofPred_exists, Set.ofPred_and]
    refine MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter ?_
    apply (measurable_gapTest _ _).preimage
    apply Measurable.of_eval
    rintro ⟨a,z⟩
    fin_cases a <;> simp [chunk,field,transverse,bond] <;> fun_prop
  have eq : {ω | Clear (FiniteOrderHull.paid w d t o L ω) i} =
      ⋂ j : Fin L, {ω | i ∈ ball j d → j ∉ FiniteOrderHull.marks w t o L ω} := by
    ext ω
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · intro clear j near mark
      obtain ⟨I,hI,fit⟩ := FiniteOrderHull.paid_contains_ball w d t o ω j mark
      exact clear I hI (fit near)
    · intro every I hI hi
      have inc := (mem_contiguousComponents.mp hI).1.2.1
      obtain ⟨j,hj,near⟩ := Finset.mem_biUnion.mp (inc hi)
      exact every j near hj
  rw [eq]
  refine MeasurableSet.iInter fun j => ?_
  by_cases near : i ∈ ball j d
  · simp only [near,true_implies]
    have eq' : {ω | j ∉ FiniteOrderHull.marks w t o L ω} =
        {ω | j ∈ FiniteOrderHull.marks w t o L ω}ᶜ := Set.ext fun _ => Iff.rfl
    rw [eq']
    exact (marks j).compl
  · simp [near]

/-- Clipping transverse amplitudes leaves all bare padded marks unchanged. -/
theorem paid_clipTransverse {L : ℕ} (w d : ℕ) (t : ℝ) (o : ℤ) (ω : Disorder) :
    FiniteOrderHull.paid w d t o L (clipTransverse ω) = FiniteOrderHull.paid w d t o L ω := by
  have marks : FiniteOrderHull.marks w t o L (clipTransverse ω) =
      FiniteOrderHull.marks w t o L ω := by
    ext i
    simp only [FiniteOrderHull.marks, Finset.mem_filter, Finset.mem_univ, true_and,
      gapTest, Set.mem_ofPred_eq, windowEnergy_chunk, clipTransverse_bare]
  simp only [FiniteOrderHull.paid, marks]

/-- One installed reference and its actual bare-sweep handoff, with the
original physical anchors and both spin and finite-coordinate locality. -/
structure Input (P : DisorderLaw) (γ t : ℝ) (o : ℤ) (L n w : ℕ) where
  reference : InstalledReference o L
  slope_le_one : reference.slope ≤ 1
  collar_eq : reference.collar = max 2 w
  measurable_clear : ∀ i : Fin L, MeasurableSet {ω | Clear (reference.paid ω) i}
  paid_eq : reference.paid = FiniteOrderHull.paid w (w+2) t o L
  paid_ae : reference.paid =ᵐ[law P] FiniteOrderHull.paid w (w+2) t o L
  reads : ∀ ω ω' (F : Region L), Agree o (2*w+2) F ω ω' →
    ∀ s u : Config L, (∀ j ∉ F, s j = u j) →
      reference.energy ω s-reference.energy ω u = reference.energy ω' s-reference.energy ω' u
  physical : ∀ᵐ ω ∂law P, ∃ x : State γ t o ω L n n w, Controlled x ∧ reference.Matches x ∧
    (∀ j, x.P.term j ≠ 0 → ∃ I ∈ reference.paid ω, x.P.region j ⊆ I) ∧
    ∃ X : Interaction L (Region L), X.Intervals ∧ (∀ S, (X.term S).IsHermitian) ∧
      X.Bounded (t/64) (Real.exp (-t^2/4096000000)) ∧ X.total = x.R.total+x.E ∧
      inEigenbasis x.U (boxHam γ ω o L) =
        diagonal (fun s => (reference.energy ω s : ℂ)) + x.P.total + X.total

/-- The second epoch starts with the same measurable, responsive, local
reference on all samples. The physical error and the retained bare source
are already combined at the required log-squared weighted mass. -/
theorem eventually_reference_input (P : DisorderLaw) : ∀ᶠ t : ℝ in atTop,
    ∀ γ : ℝ, |γ| = Real.exp (-t) → ∀ (o : ℤ) (L : ℕ),
    Nonempty (Input P γ t o L (lastOrder t) (LogSquaredSchedule.width ⌊t/2000000⌋₊)) := by
  filter_upwards [reaches_response, lastOrder_linear, eventually_ge_atTop (512000000:ℝ)]
    with t run linear ht
  intro γ size o L
  let n := lastOrder t
  let w := LogSquaredSchedule.width ⌊t/2000000⌋₊
  have t0 : 0 ≤ t := by linarith only [ht]
  have n₁ : (1:ℝ) ≤ n := by linarith only [linear,ht]
  have hn : 1 ≤ n := by exact_mod_cast n₁
  obtain ⟨depth,wide,_⟩ := order_room t0 hn (le_rfl : n ≤ lastOrder t)
  obtain ⟨B,h⟩ := run n w depth wide γ size o L
  have room : 0 ≤ μ n t := by unfold μ; linarith only [depth,t0]
  let E := B.energy o
  let H := paidAt w t o L
  let ref : InstalledReference o L := {
    energy := fun ω => E (clipTransverse ω)
    paid := fun ω => H (clipTransverse ω)
    collar := max 2 w
    slope := 2*((n:ℝ)*sourceRate 0 t)
    measurable_energy := fun s => (h.measurable_energy s).comp clipTransverse_measurable
    local_gaps := by
      intro ω S
      obtain ⟨x,_,hd,_,_⟩ := h.physical (clipTransverse ω) (clipTransverse_bound ω)
      change LocalEnergyDifferences (B.energy o (clipTransverse ω)) S _
      rw [B.energy_eq_state x hd]
      exact x.reference_local S
    response := fun ω s u i ne x y => h.gapResponse room (clipTransverse ω) s u i ne x y }
  have paidExact : ref.paid = FiniteOrderHull.paid w (w+2) t o L := by
    funext ω
    change H (clipTransverse ω) = _
    rw [show H (clipTransverse ω) = FiniteOrderHull.paid w (w+2) t o L (clipTransverse ω)
      by simp only [H,paidAt,paidOn,ite_eq_left (clipTransverse_bound ω)]]
    exact paid_clipTransverse w (w+2) t o ω
  have paidEq : ref.paid =ᵐ[law P] FiniteOrderHull.paid w (w+2) t o L :=
    Eventually.of_forall (congrFun paidExact)
  refine ⟨⟨ref,handoff_slope_le_one depth,rfl,?_,paidExact,paidEq,?_,?_⟩⟩
  · intro i
    rw [paidExact]
    exact old_clear_measurable w (w+2) t o i
  · intro ω ω' F agree s u same
    obtain ⟨x,_,hd,hp,hr⟩ := h.physical (clipTransverse ω) (clipTransverse_bound ω)
    obtain ⟨y,_,yd,yp,yr⟩ := h.physical (clipTransverse ω') (clipTransverse_bound ω')
    have pieces : StateAgreement x y := by
      intro S read
      have shared := h.reads (clipTransverse ω) (clipTransverse ω') S read
      simpa only [← hd,← hp,← hr,← yd,← yp,← yr,piece_grouped] using shared
    change B.energy o (clipTransverse ω) s-B.energy o (clipTransverse ω) u =
      B.energy o (clipTransverse ω') s-B.energy o (clipTransverse ω') u
    rw [B.energy_eq_state x hd,B.energy_eq_state y yd]
    exact reference_gap_congr x y pieces agree.clip s u same
  · filter_upwards [clipTransverse_ae P,ae_transverse_bound P,paidEq] with ω clip amp paid
    obtain ⟨x,hx,hd,_,_⟩ := h.physical ω amp
    have installed : ref.Matches x := by
      change x.referenceEnergy = B.energy o (clipTransverse ω)
      rw [clip,B.energy_eq_state x hd]
    have weight : t/64 ≤ errorWeight n t := by
      unfold errorWeight μ
      linarith only [depth]
    obtain ⟨X,ints,herm,bd,sum,form⟩ :=
      LogCubedEpochInput.controlled_handoff x hx (by linarith only [ht]) hn weight
    refine ⟨x,hx,installed,?_,X,ints,herm,fun i => (bd i).trans (Real.exp_le_exp.mpr ?_),sum,?_⟩
    · intro j nz
      obtain ⟨i,mark,fit⟩ := x.marked j nz
      obtain ⟨I,hI,inc⟩ := FiniteOrderHull.paid_contains_ball w (w+2) t o ω i mark
      have wide : ball i w ⊆ ball i (w+2) := fun p hp => by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        omega
      rw [paid]
      exact ⟨I,hI,fit.trans (wide.trans inc)⟩
    · nlinarith only [mul_le_mul_of_nonneg_left linear t0]
    · rwa [installed] at form

end ImbrieModel.Multiscale.LogCubedEpochReference
