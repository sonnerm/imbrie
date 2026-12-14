import imbrie.ext.bounded_mbl.RegularBareSweep
import imbrie.ext.bounded_mbl.WeightedSpins
import imbrie.ext.bounded_mbl.FrameResampling

/-! # A first interacting scale transition at every length

The bulk exponential eliminates all passing bonds. The failed bonds retain
their physical pair supports inside disjoint runs. Core rotations are
deferred, so the first step creates no core feedback.
-/

open MBL Matrix NormedSpace MeasureTheory MBL.Imbrie MBL.LightCone
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale

def spinBudget := 1/(512*Real.exp 4)

theorem small_spin_tail {L : ℕ} (A : Interaction L (Fin L)) (U : Frame L)
    (eq : U.val=exp A.total) (sk : star A.total= -A.total) (ints : A.Intervals)
    (ha : A.Bounded 4 spinBudget) (i : Fin L) (s : Fin 3) (r : ℕ) :
    Real.exp r*tail U i s r ≤ 1/8 := by
  let X := siteOp i (pauli s)
  have hη : 0 ≤ spinBudget := by unfold spinBudget; positivity
  have ηle : spinBudget ≤ 1 := (div_le_iff₀ (by positivity : 0<512*Real.exp 4)).mpr
    (by linarith [Real.add_one_le_exp (4:ℝ)])
  have supp : MFI.SupportedOn {i} X := fun j hj P =>
    Anderson.siteOp_commute (by simpa using hj) P (pauli s)
  have small := exp_intertwining_le A.total A.total X sk sk
  rw [← eq] at small
  have localChange : ‖lbit U i s-X‖ ≤ 2*spinBudget := by
    have eqX : U.val*(lbit U i s-X) = -(U.val*X-X*U.val) := by
      simp [lbit,X,mul_sub,← Matrix.mul_assoc]
    rw [← CStarRing.norm_coe_unitary_mul U (lbit U i s-X),eqX,norm_neg]
    have mass := Interaction.touching_norm (by norm_num : (0:ℝ) ≤ 4) ha {i}
    simp only [Finset.card_singleton,Nat.cast_one,one_mul] at mass
    refine small.trans ((norm_commutator_sum_touching A.term A.region A.supported supp).trans ?_)
    exact (mul_le_mul_of_nonneg_left (Anderson.norm_siteOp_pauli_le i s) (by positivity)).trans
      (by rw [mul_one]; linarith only [mass])
  have short : tail U i s r ≤ 4*spinBudget := by
    have ct := WeakLink.norm_sub_localize_le (ball i r) (lbit U i s-X)
    rw [Anderson.localize_sub,show localize (ball i r) X=X from localize_ball_siteOp ..,
      show lbit U i s-X-(localize (ball i r) (lbit U i s)-X)=lbit U i s-localize (ball i r) (lbit U i s) by abel] at ct
    rw [tail,MFI.opNorm_eq]; linarith only [ct,localChange]
  have far := frameProduct_lbit_tail (fun _ => A) (fun _ => U) (fun _ => spinBudget) 1
    (by norm_num : (0:ℝ)<2) (μ := 4) (by simp; linarith) (fun _ _ => ints)
    (fun _ _ => hη) (fun _ _ => ha) (fun _ _ => eq) (fun _ _ => sk) i s r
  simp only [frameProduct,mul_one] at far
  by_cases near : Real.exp r ≤ 16*Real.exp 4
  · exact (mul_le_mul near short (norm_nonneg _) (by positivity)).trans_eq (by unfold spinBudget; field_simp; norm_num)
  · apply (mul_le_mul_of_nonneg_left far (Real.exp_pos _).le).trans
    rw [show Real.exp r*(2*Real.exp 4*Real.exp (-2*r)) = 2*Real.exp 4/Real.exp r by
      rw [div_eq_mul_inv,← Real.exp_neg]; rw [mul_left_comm,← Real.exp_add]; ring_nf]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr; linarith

private def pairSupport {L} (j : Fin L) : Region L :=
  Finset.univ.filter fun k => j.val ≤ k.val ∧ k.val ≤ j.val+1

def reservedPairs {L : ℕ} (J : ℝ) (F : Region L) : Interaction L (Fin L) where
  region := pairSupport
  term j := if j ∈ F then cutBond J 0 j else 0
  supported j := by
    classical
    split_ifs
    · intro k hk Q
      by_cases h : j.val+1<L
      · have out : ¬(j.val ≤ k.val ∧ k.val ≤ j.val+1) := by simpa [pairSupport] using hk
        have ne : j≠k := by intro e; subst k; omega
        have yn : (⟨j.val+1,h⟩ : Fin L) ≠ k := by intro e; have := congrArg Fin.val e; simp at this; omega
        simpa [cutBond,h] using ((hop_commute_site ne yn Q).smul_left (J:ℂ)).symm
      · simp [cutBond,h]
    · exact fun _ _ _ => Commute.zero_right _

private abbrev failedHopping (J Δ g : ℝ) (L : ℕ) (ω : Disorder) :=
  reservedPairs J (failedMask J Δ g L ω)

theorem reservedPairs_total (J Δ g : ℝ) (L : ℕ) (ω : Disorder) :
    (reservedPairs J (failedMask J Δ g L ω)).total = (retainedBare J Δ ω 0 L g).total := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val+1<L
  · simp [reservedPairs,failedMask,retainedBare,Interaction.select,Interaction.hopping,h]
  · simp [reservedPairs,failedMask,retainedBare,Interaction.select,Interaction.hopping,cutBond,h]

private theorem failed_reserved (J Δ g : ℝ) (L : ℕ) (ω : Disorder) (S : Region L)
    (nz : (failedHopping J Δ g L ω).bySupport.term S ≠ 0) :
    ∃ I ∈ runCores (failedMask J Δ g L ω), S ⊆ I := by
  classical
  obtain ⟨j,reg,term⟩ := Interaction.bySupport_witness _ _ nz
  have fail : j ∈ failedMask J Δ g L ω := by
    by_contra no; simp [failedHopping,reservedPairs,no] at term
  have hj : j.val+1<L := (Finset.mem_filter.mp fail).2.1
  obtain ⟨I,hi,sub⟩ := failed_pair_covered (failedMask J Δ g L ω) j
    fail hj
  refine ⟨I,hi,fun z hz => sub ?_⟩
  rw [← reg] at hz
  obtain ⟨lo,up⟩ := (Finset.mem_filter.mp hz).2
  by_cases e : z.val=j.val
  · rw [Fin.ext e]; exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext (by dsimp; omega)))

theorem grouped_intervals {L ι} [Fintype ι] {A : Interaction L ι}
    (h : A.Intervals) : A.bySupport.Intervals := by
  intro S nz
  obtain ⟨x,rfl,hx⟩ := A.bySupport_witness S nz
  exact h x hx

theorem grouped_diag {L ι} [Fintype ι] {A : Interaction L ι}
    (h : A.RealDiagonal) : A.bySupport.RealDiagonal := by
  intro S
  let V : Interaction L ι := A.select fun x => A.region x=S
  have rv : V.RealDiagonal := by
    intro x; dsimp [V,Interaction.select]; split_ifs with e
    · exact h x
    · simp
  change V.total=Matrix.diagonal (fun s => ((V.total s s).re:ℂ))
  rw [rv.total_eq]; simp

def zeroR (L : ℕ) : Interaction L (Region L) :=
  ⟨id,fun _ => 0,fun _ _ _ _ => Commute.zero_right _⟩

open ScaleClass in
/-- Every eligible length and disorder uses the same parameters. The bulk
cost is quadratic in hopping. The core support of a single failed bond is
exactly its two endpoints, including at the edge of the physical box. -/
theorem regular_first_sweep_proposal_of_box_bound (g : ℝ) (hg : 0<g) :
    ∃ J₀ K : ℝ, 0<J₀ ∧ 0<K ∧ ∀ J Δ : ℝ, |J|≤J₀ → FirstBoxBound J Δ g → ∀ L,
      let p := geometricSchedule J
      let x := base J Δ p (geometric_starts J) L
      ∃ v : Proposal L, v.cores = (fun ω => runCores (failedMask J Δ g L ω)) ∧
        v.footprints = (fun ω => firstFootprints (failedMask J Δ g L ω)) ∧
        v.C = (fun ω => (reservedPairs J (failedMask J Δ g L ω)).bySupport) ∧
        (∀ ω, v.middle ω = partialHam J Δ ω 0 (failedMask J Δ g L ω)) ∧
        (∀ ω, v.S ω=1 ∧ v.repairs ω=[] ∧ v.D ω=(Interaction.physical 0 Δ ω 0 L).bySupport) ∧
        (∀ ω i a (r : ℕ), Real.exp r*tail (v.G ω) i a r ≤ 1/8) ∧
        v.bulkCost=K*|J|^2 ∧ v.feedbackCost=0 ∧ ChargedElimination x v ∧ InternalRepair x v ∧
        RangeBudget p 0 v ∧ SelectedCoreControl x v ∧ ResponseBudget x v (K*|J|^2) ∧
        (∀ ω, v.G ω=sweepUnitary J Δ g ω ∧
          (fieldGenerator (L := L) J Δ g ω).Bounded 4 spinBudget) := by
  classical
  obtain ⟨j₀,K,hj,hK,run⟩ := regular_bare_start (η := spinBudget) hg (by unfold spinBudget; positivity)
  refine ⟨min j₀ (1/K),K,lt_min hj (by positivity),hK,?_⟩
  intro J Δ small boxes L p x
  let A := fieldGenerator (L := L) J Δ g
  let U := sweepUnitary (L := L) J Δ g
  let R := sweepTail (L := L) J Δ g
  obtain ⟨gen,form,quality,response⟩ := run J Δ (small.trans (min_le_left ..)) L
  have frame (ω) : (U ω).val=exp (A ω).total := rfl
  have sk (ω) : star (A ω).total= -(A ω).total := fieldGenerator_skew J Δ g ω
  have ints (ω) : (A ω).Intervals := Interaction.intervals_of_balls id (fun _ => 5) (fun _ => rfl)
  let D := fun ω => Interaction.physical 0 Δ ω 0 L
  let B := fun ω => failedHopping J Δ g L ω
  let cores := fun ω => runCores (failedMask J Δ g L ω)
  let v : Proposal L := {
    G := U, S := fun _ => 1, D := fun ω => (D ω).bySupport, C := fun ω => (B ω).bySupport
    bulk := fun ω => (R ω).bySupport, feedback := fun _ => zeroR L
    middle := fun ω => (D ω).total+(B ω).total, spill := fun _ => 0
    cores := cores, footprints := fun ω => firstFootprints (failedMask J Δ g L ω), repairs := fun _ => []
    bulkCost := K*|J|^2, feedbackCost := 0, tailCost := 1/2 }
  have hist (ω) : paidHulls (v.history x ω) = firstFootprints (failedMask J Δ g L ω) := by
    simp [Proposal.history,Proposal.layer,v,x,base,paidHulls]
  have middle (ω) : v.middle ω = partialHam J Δ ω 0 (failedMask J Δ g L ω) := by
    change boxHam 0 Δ ω 0 L + (∑ j, if j ∈ failedMask J Δ g L ω then cutBond J 0 j else 0) = _
    simp [partialHam]
  refine ⟨v,rfl,rfl,rfl,middle,fun _ => ⟨rfl,rfl,rfl⟩,
    fun ω => small_spin_tail (A ω) (U ω) (frame ω) (sk ω) (ints ω) (gen ω),rfl,rfl,⟨?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,
    ⟨fun _ => Finset.subset_union_left,?_,?_,?_,?_⟩,?_,fun ω => ⟨rfl,gen ω⟩⟩
  · filter_upwards [x.form] with ω old
    rw [← old,hamiltonian_eq_boxHam]
    have dEq : (D ω).total = boxHam 0 Δ ω 0 L := rfl
    have bEq : (B ω).total = (failedSource J (failedMask J Δ g L ω)).total := by
      apply Finset.sum_congr rfl; intro j _; rfl
    simpa [v,Interaction.bySupport_total,show x.U ω=1 from rfl,inEigenbasis,dEq,bEq] using form ω
  · exact .of_forall fun ω => ⟨grouped_intervals (quality ω).1,Interaction.bySupport_bounded (quality ω).2⟩
  · exact .of_forall fun ω => by simp [v,inEigenbasis,Interaction.bySupport_total]
  · exact .of_forall fun ω => ⟨grouped_diag (Interaction.bare_real_diagonal Δ ω 0 L),
      grouped_intervals (Interaction.intervals_of_balls id (fun _ => 1) (fun _ => rfl))⟩
  · exact .of_forall fun ω => failed_reserved J Δ g L ω
  · exact .of_forall fun ω => run_geometry _
  · simp only [v,Interaction.bySupport_total]
    apply bareFields Δ _ (by norm_num : (0:ℝ)≤1/2)
    intro i; change MeasurableSet {ω | ∀ I ∈ paidHulls (v.history x ω), ¬NearHull i I}
    simp_rw [hist]; exact measurable_mask_property J Δ g (fun F : Region L => ∀ I ∈ firstFootprints F, ¬NearHull i I)
  · exact .of_forall fun ω => by
      simpa [v,Proposal.layer,RepairLayer.rotation,RepairLayer.Profile] using
        first_footprint_intervals (failedMask J Δ g L ω)
  · exact .of_forall fun ω => by simp [v,zeroR,Interaction.total,inEigenbasis]
  · exact .of_forall fun _ => ⟨by intro S; simp [v,zeroR],fun i => by
      simp [v,zeroR,Interaction.weight]⟩
  · change K*|J|^2+0 ≤ 6*Real.exp 3*|J| * (1/2)^1
    have cap := (le_div_iff₀ hK).mp (small.trans (min_le_right ..))
    nlinarith only [mul_le_mul_of_nonneg_right cap (abs_nonneg J),
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (3:ℝ)) (abs_nonneg J),abs_nonneg J]
  · intro i M hm; simpa [p,geometricSchedule] using first_footprint_law_of_box_bound boxes i M hm
  · norm_num [v,p,geometricSchedule]
  · norm_num [p,geometricSchedule]
  · refine .of_forall fun ω i a r _ => ?_
    have inc : increment (x.U ω) (v.frame x.U ω) i a r = tail (U ω) i a r := by
      simp [Proposal.frame,v,x,base,increment,tail,MFI.opNorm_eq,Anderson.localize_sub,lbit,localize_ball_siteOp]
    rw [inc]
    simpa [p,geometricSchedule,v] using (small_spin_tail (A ω) (U ω) (frame ω) (sk ω) (ints ω) (gen ω) i a r).trans (by norm_num : (1:ℝ)/8 ≤ 1/2)

  · have history : (fun ω => paidHulls (v.history x ω))=(fun ω => firstFootprints (failedMask J Δ g L ω)) := funext hist
    have nn : 0≤K*|J|^2 := by positivity
    refine ⟨⟨K*|J|^2,0,by simp,?_,RemainderResponse.const _ _ _ le_rfl⟩,?_,?_,?_⟩
    · rw [history]; exact (response _ (failedMask_eq_on_clear J Δ g)).bySupport
    · rw [history]; exact (response_of_first_mask J Δ g 1 (fun F => (reservedPairs J F).bySupport)).weaken nn
    · exact fun F => measurable_mask_property J Δ g (fun m => runCores m=F)
    · apply layerMeasurable_no_repairs _ (fun _ => rfl)
      · exact fun P => measurable_mask_property J Δ g (fun m => P (firstFootprints m))
      · exact sweepUnitary_measurable J Δ g

open ScaleClass in
theorem regular_first_sweep_proposal (ν C : ℝ) (hν : 0<ν) :
    ∃ J₀ K : ℝ, 0<J₀ ∧ 0<K ∧ ∀ J Δ : ℝ, |J|≤J₀ → LLA J Δ ν C → ∀ L,
      let p := geometricSchedule J
      let x := base J Δ p (geometric_starts J) L
      ∃ v : Proposal L, v.cores = (fun ω => runCores (failedMask J Δ (firstGap ν C) L ω)) ∧
        v.footprints = (fun ω => firstFootprints (failedMask J Δ (firstGap ν C) L ω)) ∧
        v.C = (fun ω => (reservedPairs J (failedMask J Δ (firstGap ν C) L ω)).bySupport) ∧
        (∀ ω, v.middle ω = partialHam J Δ ω 0 (failedMask J Δ (firstGap ν C) L ω)) ∧
        (∀ ω, v.S ω=1 ∧ v.repairs ω=[] ∧ v.D ω=(Interaction.physical 0 Δ ω 0 L).bySupport) ∧
        (∀ ω i a (r : ℕ), Real.exp r*tail (v.G ω) i a r ≤ 1/8) ∧
        v.bulkCost=K*|J|^2 ∧ v.feedbackCost=0 ∧ ChargedElimination x v ∧ InternalRepair x v ∧
        RangeBudget p 0 v ∧ SelectedCoreControl x v ∧ ResponseBudget x v (K*|J|^2) ∧
        (∀ ω, v.G ω=sweepUnitary J Δ (firstGap ν C) ω ∧
          (fieldGenerator (L := L) J Δ (firstGap ν C) ω).Bounded 4 spinBudget) := by
  obtain ⟨j,K,hj,hK,run⟩ := regular_first_sweep_proposal_of_box_bound _ (firstGap_pos ν C)
  exact ⟨j,K,hj,hK,fun J Δ sm lla L => run J Δ sm (firstBoxBound_of_lla lla hν) L⟩

open ScaleClass in
theorem first_sweep_controlled (ν C : ℝ) (hν : 0<ν) :
    ∃ J₀ K : ℝ, 0<J₀ ∧ 0<K ∧ ∀ J Δ : ℝ, |J|≤J₀ → LLA J Δ ν C → ∀ L,
      let p := geometricSchedule J
      let x := base J Δ p (geometric_starts J) L
      ∃ v : Proposal L, v.cores = (fun ω => runCores (failedMask J Δ (firstGap ν C) L ω)) ∧
        v.footprints = (fun ω => firstFootprints (failedMask J Δ (firstGap ν C) L ω)) ∧
        v.C = (fun ω => (reservedPairs J (failedMask J Δ (firstGap ν C) L ω)).bySupport) ∧
        (∀ ω, v.middle ω = partialHam J Δ ω 0 (failedMask J Δ (firstGap ν C) L ω)) ∧
        (∀ ω, v.S ω=1 ∧ v.repairs ω=[] ∧ v.D ω=(Interaction.physical 0 Δ ω 0 L).bySupport) ∧
        (∀ ω i a (r : ℕ), Real.exp r*tail (v.G ω) i a r ≤ 1/8) ∧
        v.bulkCost=K*|J|^2 ∧ ChargedElimination x v ∧ InternalRepair x v ∧
        RangeBudget p 0 v ∧ SelectedCoreControl x v := by
  obtain ⟨j,K,hj,hK,run⟩ := regular_first_sweep_proposal ν C hν
  refine ⟨j,K,hj,hK,fun J Δ sm lla L => ?_⟩
  obtain ⟨u,core,paid,c,mid,fixed,tail,cost,_,a,b,d,s,_⟩ := run J Δ sm lla L
  exact ⟨u,core,paid,c,mid,fixed,tail,cost,a,b,d,s⟩

open ScaleClass in
theorem first_sweep_proposal (ν C : ℝ) (hν : 0<ν) :
    ∃ J₀ K : ℝ, 0<J₀ ∧ 0<K ∧ ∀ J Δ : ℝ, |J|≤J₀ → LLA J Δ ν C → ∀ L,
      let p := geometricSchedule J
      let x := base J Δ p (geometric_starts J) L
      ∃ v : Proposal L, v.cores = (fun ω => runCores (failedMask J Δ (firstGap ν C) L ω)) ∧
        v.footprints = (fun ω => firstFootprints (failedMask J Δ (firstGap ν C) L ω)) ∧
        v.C = (fun ω => (reservedPairs J (failedMask J Δ (firstGap ν C) L ω)).bySupport) ∧
        (∀ ω, v.middle ω = partialHam J Δ ω 0 (failedMask J Δ (firstGap ν C) L ω)) ∧
        v.bulkCost=K*|J|^2 ∧ ChargedElimination x v ∧ InternalRepair x v ∧
        RangeBudget p 0 v ∧ SelectedCoreControl x v := by
  obtain ⟨j,K,hj,hK,run⟩ := first_sweep_controlled ν C hν
  refine ⟨j,K,hj,hK,fun J Δ hj' lla L => ?_⟩
  obtain ⟨v,cores,paid,c,mid,_,_,rest⟩ := run J Δ hj' lla L
  exact ⟨v,cores,paid,c,mid,rest⟩

open ScaleClass in
theorem regular_first_scale_all_lengths (ν C : ℝ) (hν : 0<ν) :
    ∃ j K : ℝ, 0<j ∧ 0<K ∧ ∀ J Δ : ℝ, |J|≤j → LLA J Δ ν C → ∀ L,
      ∃ x : ScaleClass J Δ (geometricSchedule J) L 1, x.Regular (K*|J|^2) := by
  obtain ⟨j,K,hj,hK,run⟩ := regular_first_sweep_proposal ν C hν
  refine ⟨j,K,hj,hK,fun J Δ sm lla L => ?_⟩
  obtain ⟨v,_,_,_,_,_,_,_,_,a,b,c,d,rv,_⟩ := run J Δ sm lla L
  exact ⟨step _ v a b c d,step_regular _ v a b c d rv HistoryMeasurable.nil⟩

open ScaleClass in
theorem first_scale_all_lengths (ν C : ℝ) (hν : 0<ν) :
    ∃ J₀ : ℝ, 0<J₀ ∧ ∀ J Δ : ℝ, |J|≤J₀ → LLA J Δ ν C →
      ∀ L, Nonempty (ScaleClass J Δ (geometricSchedule J) L 1) := by
  obtain ⟨j,K,hj,_,run⟩ := first_sweep_proposal ν C hν
  refine ⟨j,hj,fun J Δ small lla L => ?_⟩
  obtain ⟨v,_,_,_,_,_,a,b,c,d⟩ := run J Δ small lla L
  exact ⟨step _ v a b c d⟩

end BoundedMBL
