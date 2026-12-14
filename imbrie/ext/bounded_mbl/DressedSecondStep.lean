import imbrie.ext.bounded_mbl.DressedIslandLayer

/-! # Quadratic strength schedule and physical repair in the first frame -/

open MBL Matrix MeasureTheory MBL.Imbrie Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale ScaleClass
variable {L : ℕ}

/-- Minimal physical pair supports at the base and a quadratic cap from
the first rotation onward. The scale-two coefficient includes the cost
of transporting the full incoming error. -/
def quadraticSchedule (J K : ℝ) : Schedule :=
  { geometricSchedule J with
    strength := fun n => if n=0 then 4*Real.exp 2*|J| else K*|J|^2*(1/2)^(n-1)
    decay := by
      have limit := (tendsto_self_mul_const_pow_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (2*K*|J|^2)
      rw [mul_zero] at limit
      apply limit.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      change (2*K*|J|^2)*(n*(1/2:ℝ)^n)=n*(if n=0 then _ else _)
      change _ = (n:ℝ)*(if n=0 then 4*Real.exp 2*|J| else K*|J|^2*(1/2)^(n-1))
      rw [ite_eq_right (by omega),show (1/2:ℝ)^n=(1/2)^(n-1)*(1/2) by
        rw [← pow_succ]; congr 1; omega]
      ring }

def sharpBase (J Δ K : ℝ) (L : ℕ) : ScaleClass J Δ (quadraticSchedule J K) L 0 :=
  let x := base J Δ (geometricSchedule J) (geometric_starts J) L
  { x with
    R := fun _ => reservedPairs J Finset.univ
    form := by
      filter_upwards [x.form] with ω eq
      rw [eq]; congr 1
      change (Interaction.hopping J L).total=(reservedPairs J Finset.univ).total
      apply Finset.sum_congr rfl; intro k _; simp [reservedPairs,Interaction.hopping]
    remainder := .of_forall fun _ => ⟨reservedPairs_intervals J _,reservedPairs_bounded J _⟩ }

/-- Under the sharp budget this is the actual first proposal, including
its history, exact frame and decomposition, with a uniform quadratic cap. -/
theorem sharp_first_transition_of_box_bound (g : ℝ) (hg : 0<g) :
    ∃ j k : ℝ, 0<j ∧ 0<k ∧ ∀ J Δ : ℝ, |J|≤j → FirstBoxBound J Δ g → ∀ L,
      let p := quadraticSchedule J (2*(9*Real.exp 8+2)*k)
      let x₀ := sharpBase J Δ (2*(9*Real.exp 8+2)*k) L
      ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
        (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
        let x := step x₀ u a b c s
        x.Regular (k*|J|^2) ∧
        (∀ᵐ ω ∂law, inEigenbasis (x.U ω) (boxHam J Δ ω 0 L)=
          partialHam J Δ ω 0 (failedMask J Δ g L ω)+(x.R ω).total ∧
          (x.R ω).Intervals ∧ (x.R ω).Bounded 1 (k*|J|^2)) ∧
        x.cores=(fun ω => runCores (failedMask J Δ g L ω)) ∧
        (∀ ω, paidHulls (x.layers ω)=firstFootprints (failedMask J Δ g L ω)) ∧
        (∀ ω, x.U ω=sweepUnitary J Δ g ω ∧ (fieldGenerator (L := L) J Δ g ω).Bounded 4 spinBudget) ∧
        (∀ ω, (x.D ω).total=boxHam 0 Δ ω 0 L) := by
  obtain ⟨j,k,hj,hk,run⟩ := regular_first_sweep_proposal_of_box_bound g hg
  refine ⟨j,k,hj,hk,?_⟩
  intro J Δ sm boxes L p x₀
  obtain ⟨u,cores,paid,ret,_,fixed,_,size,fb,a₀,b₀,c₀,s₀,reg,gen⟩ := run J Δ sm boxes L
  have a : ChargedElimination x₀ u := by
    refine ⟨?_,a₀.bulk⟩
    filter_upwards [a₀.rotate,x₀.form,(base J Δ _ (geometric_starts J) L).form] with ω old new eq
    rw [← new]; change inEigenbasis (u.G ω) (inEigenbasis (1 : Frame L) _) = _
    rw [← eq] at old; exact old
  have b : InternalRepair x₀ u := ⟨b₀.rotate,b₀.diagonal,b₀.reserved,b₀.geometry,b₀.field_increment,b₀.shells⟩
  have c : RangeBudget p 0 u := by
    refine ⟨c₀.account,c₀.feedback,?_⟩
    change _ ≤ 2*(9*Real.exp 8+2)*k*|J|^2*(1/2)^0
    rw [size,fb,add_zero,pow_zero,mul_one]
    gcongr
    nlinarith only [mul_pos (Real.exp_pos (8:ℝ)) hk,hk]
  have s : SelectedCoreControl x₀ u := ⟨s₀.contained,s₀.hulls,s₀.allowance,s₀.risk,s₀.exterior_increment⟩
  refine ⟨u,a,b,c,s,?_⟩
  intro x
  refine ⟨step_regular _ _ a b c s ⟨reg.costs,reg.reserved,reg.cores,reg.layer⟩ HistoryMeasurable.nil,?_,cores,?_,?_,?_⟩
  · filter_upwards [x.form,a.bulk,c.feedback] with ω eq bulk feed
    have decomp : (x.D ω).total+(x.C ω).total=partialHam J Δ ω 0 (failedMask J Δ g L ω) := by
      change (u.D ω).total+(u.C ω).total=_
      rw [(fixed ω).2.2,ret,Interaction.bySupport_total,Interaction.bySupport_total]
      change boxHam 0 Δ ω 0 L+(∑ j, if j∈_ then cutBond J 0 j else 0)=_
      simp [partialHam]
    rw [hamiltonian_eq_boxHam,decomp] at eq
    refine ⟨eq,Interaction.intervals_append bulk.1 feed.1,?_⟩
    change ((u.bulk ω).append (u.feedback ω)).Bounded _ _
    rw [← size,← add_zero u.bulkCost,← fb]; exact Interaction.bounded_append bulk.2 feed.2
  · intro ω; simp [x,step,Proposal.history,Proposal.layer,x₀,sharpBase,base,paidHulls,paid]

  · intro ω; refine ⟨?_,(gen ω).2⟩
    change u.S ω*(u.G ω*1)=_; rw [(fixed ω).1,one_mul,mul_one,(gen ω).1]

  · intro ω; change (u.D ω).total=_
    rw [(fixed ω).2.2,Interaction.bySupport_total]; rfl

theorem sharp_first_transition (ν C : ℝ) (hν : 0<ν) :
    ∃ j k : ℝ, 0<j ∧ 0<k ∧ ∀ J Δ : ℝ, |J|≤j → LLA J Δ ν C → ∀ L,
      let p := quadraticSchedule J (2*(9*Real.exp 8+2)*k)
      let x₀ := sharpBase J Δ (2*(9*Real.exp 8+2)*k) L
      ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
        (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
        let x := step x₀ u a b c s
        x.Regular (k*|J|^2) ∧
        (∀ᵐ ω ∂law, inEigenbasis (x.U ω) (boxHam J Δ ω 0 L)=
          partialHam J Δ ω 0 (failedMask J Δ (firstGap ν C) L ω)+(x.R ω).total ∧
          (x.R ω).Intervals ∧ (x.R ω).Bounded 1 (k*|J|^2)) ∧
        x.cores=(fun ω => runCores (failedMask J Δ (firstGap ν C) L ω)) ∧
        (∀ ω, paidHulls (x.layers ω)=firstFootprints (failedMask J Δ (firstGap ν C) L ω)) ∧
        (∀ ω, x.U ω=sweepUnitary J Δ (firstGap ν C) ω ∧ (fieldGenerator (L := L) J Δ (firstGap ν C) ω).Bounded 4 spinBudget) ∧
        (∀ ω, (x.D ω).total=boxHam 0 Δ ω 0 L) := by
  obtain ⟨j,k,hj,hk,run⟩ := sharp_first_transition_of_box_bound _ (firstGap_pos ν C)
  exact ⟨j,k,hj,hk,fun J Δ sm lla L => run J Δ sm (firstBoxBound_of_lla lla hν) L⟩

/-- The repair half-step on the sharp physical first class. The bulk gate
is the identity. All separated failed bonds are rotated in the incoming
frame and the full nonlinear error is charged at quadratic strength. -/
theorem dressed_repair_proposals_of_box_bound (g : ℝ) (hg : 0<g) :
    ∃ j k : ℝ, 0<j ∧ 0<k ∧ ∀ J Δ : ℝ, |J|≤j → FirstBoxBound J Δ g → ∀ L,
      let p := quadraticSchedule J (2*(9*Real.exp 8+2)*k)
      let x₀ := sharpBase J Δ (2*(9*Real.exp 8+2)*k) L
      let F := failedMask J Δ g L
      ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
        (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
        let x := step x₀ u a b c s
        x.Regular (k*|J|^2) ∧ ∃ (v : Proposal L), ChargedElimination x v ∧ InternalRepair x v ∧
          RangeBudget p 1 v ∧ SelectedCoreControl x v ∧ ResponseBudget x v (Real.exp 8*k*|J|^2) ∧
          v.G=(fun _ => 1) ∧ v.S=(fun ω => dimerFrame (F ω) J Δ ω) ∧
          v.C=(fun ω => (islandReserved (F ω) J Δ ω).bySupport) ∧ v.cores=(fun ω => dressedCores (F ω)) ∧
          v.D=(fun ω => islandDiagonal (F ω) J Δ ω) ∧ v.bulkCost+v.feedbackCost=9*Real.exp 8*k*|J|^2 ∧
          (∀ ω, x.U ω=sweepUnitary J Δ g ω) := by
  classical
  obtain ⟨j,k,hj,hk,first⟩ := sharp_first_transition_of_box_bound g hg
  refine ⟨j,k,hj,hk,?_⟩
  intro J Δ sm boxes L p x₀ F
  obtain ⟨u,a,b,c,s,rx,form,_,hist,frame,diag₁⟩ := first J Δ sm boxes L
  refine ⟨u,a,b,c,s,?_⟩
  intro x; refine ⟨rx,?_⟩
  let q := k*|J|^2
  let E := repairedError J Δ g x.R
  let v : Proposal L := {
    G := fun _ => 1, S := fun ω => dimerFrame (F ω) J Δ ω,
    middle := fun ω => partialHam J Δ ω 0 (F ω)+(x.R ω).total,
    spill := fun ω => (E ω).total, bulk := fun _ => zeroR L, feedback := fun ω => (E ω).bySupport,
    D := fun ω => islandDiagonal (F ω) J Δ ω, C := fun ω => (islandReserved (F ω) J Δ ω).bySupport,
    cores := fun ω => dressedCores (F ω), footprints := fun ω => dressedFootprints (F ω),
    repairs := fun ω => dimerRepairs (F ω) J Δ ω, bulkCost := 0, feedbackCost := 9*Real.exp 8*q, tailCost := 1/4 }
  let H := fun ω => paidHulls (v.history x ω)
  have hH (ω) : H ω=dressedFootprints (F ω) ∪ firstFootprints (F ω) := by
    change dressedFootprints (F ω) ∪ paidHulls (x.layers ω)=_
    rw [hist]
  have old (ω) : firstFootprints (F ω) ⊆ H ω := hH ω ▸ Finset.subset_union_right
  have incoming : RemainderResponse H x.R 1 q := {
    region_measurable := rx.remainder.region_measurable, term_measurable := rx.remainder.term_measurable
    secant := fun i ω y z hy hz => rx.remainder.secant i ω y z
      (fun I h => hy I (Finset.mem_union_right _ h)) (fun I h => hz I (Finset.mem_union_right _ h)) }
  have transported (ω) (ints : (x.R ω).Intervals) :
      (E ω).total=inEigenbasis (v.S ω) (x.R ω).total := by
    simp only [E,repairedError,intervalPieces_eq ints,dimerTransport,islandTransport_total,Interaction.bySupport_total]; rfl
  have xD (ω : Disorder) (d : Config L) :
      ((x.D ω).total d d).re=((boxHam 0 Δ ω 0 L) d d).re := by
    exact congrArg (fun X : Op L => (X d d).re) (diag₁ ω)
  refine ⟨v,⟨?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,?_,rfl,rfl,rfl,rfl,rfl,?_,fun ω => (frame ω).1⟩
  · filter_upwards [x.form,form] with ω oldEq f
    rw [← oldEq]
    change inEigenbasis 1 (inEigenbasis (x.U ω) (hamiltonian J Δ L ω))= _+(zeroR L).total
    rw [show (zeroR L).total=0 by simp [zeroR,Interaction.total],add_zero,hamiltonian_eq_boxHam]
    change inEigenbasis (1 : Frame L) _=partialHam J Δ ω 0 (F ω)+(x.R ω).total
    simpa only [inEigenbasis,OneMemClass.coe_one,one_mul,star_one,mul_one] using f.1
  · exact .of_forall fun _ => ⟨fun _ nz => (nz rfl).elim,fun i => by simp [v,zeroR,Interaction.weight]⟩
  · filter_upwards [form] with ω f
    change inEigenbasis (v.S ω) (partialHam J Δ ω 0 (F ω)+(x.R ω).total)=_+_+(E ω).total
    rw [transported ω f.2.1,show ∀ A B : Op L, inEigenbasis (v.S ω) (A+B)=inEigenbasis (v.S ω) A+inEigenbasis (v.S ω) B by
      intros; simp [inEigenbasis,mul_add,add_mul]]
    simp only [v,Interaction.bySupport_total,island_middle_split]
  · exact .of_forall fun ω => ⟨(islandDiagonal_local (F ω) J Δ ω).1,(islandDiagonal_local (F ω) J Δ ω).2.1⟩
  · refine .of_forall fun ω I nz => ?_
    obtain ⟨t,rt,nt⟩ := Interaction.bySupport_witness (islandReserved (F ω) J Δ ω) I nz
    have mem : t ∈ F ω \ isolatedDimers (F ω) := by
      by_contra no; apply nt; simp only [islandReserved,reservedPairs,no,ite_false,inEigenbasis,mul_zero,zero_mul]
    obtain ⟨P,hP,sub⟩ := remaining_pair_paid (F ω) (fun j h => (Finset.mem_filter.mp h).2.1) t mem
    exact ⟨P,hP,rt ▸ sub⟩
  · exact .of_forall fun ω => dressed_core_geometry (F ω)
  · refine ⟨island_energy_measurable J Δ g,?_,?_⟩
    · intro i
      change MeasurableSet {ω | ∀ I ∈ H ω, ¬NearHull i I}
      simp_rw [hH]
      exact measurable_mask_property J Δ g (fun m => ∀ I∈dressedFootprints m ∪ firstFootprints m, ¬NearHull i I)
    · intro i d ω y z; dsimp only; intro hy hz
      simp only [xD]
      have eq := island_field_secant J Δ g i d ω y z (fun I h => hy I (old _ h)) (fun I h => hz I (old _ h))
      dsimp only [v,F] at ⊢; dsimp only at eq
      rw [eq,sub_self,abs_zero]; positivity
  · exact .of_forall fun ω => dimer_layer_profile (F ω) J Δ ω _
  · refine .of_forall fun ω => ?_
    change (E ω).bySupport.total = (E ω).total+inEigenbasis _ (zeroR L).total-(zeroR L).total
    rw [Interaction.bySupport_total,show (zeroR L).total=0 by simp [zeroR,Interaction.total]]
    simp [inEigenbasis]
  · filter_upwards [form] with ω f
    have pp := Interaction.bySupport_bounded f.2.2
    have pi := grouped_intervals f.2.1
    change (E ω).bySupport.Intervals ∧ (E ω).bySupport.Bounded 1 _
    dsimp only [E,repairedError,dimerTransport]; rw [intervalPieces_eq f.2.1]
    refine ⟨grouped_intervals (islandTransport_intervals _ _ _ _ _ pi),Interaction.bySupport_bounded ?_⟩
    have h := islandTransport_bound (islandPartition (isolatedDimers (F ω))) (islandFrame_spec _ J Δ ω).2.1
      (x.R ω).bySupport 4 (dimer_lengths _) (by positivity) pp pi
    convert h using 1; dsimp only [v,q]; norm_num; ring
  · change 0+9*Real.exp 8*q ≤ 2*(9*Real.exp 8+2)*k*|J|^2*(1/2)^1
    dsimp [q]; nlinarith only [mul_nonneg hk.le (sq_nonneg |J|)]
  · exact fun _ => Finset.subset_union_left
  · intro i M hm
    change law (hullEvent (geometricSchedule J) (fun ω => dressedFootprints (F ω)) i M) ≤
      ENNReal.ofReal ((1/2:ℝ)^2*M^(-(1:ℝ)))
    rw [show (1/2:ℝ)^2=1/4 by norm_num]
    exact dressed_footprint_law_of_box_bound boxes i M hm
  · norm_num [v,p,quadraticSchedule,geometricSchedule]
  · norm_num [p,quadraticSchedule,geometricSchedule]
  · refine .of_forall fun ω i d r clear => ?_
    have h := dressed_exterior_increment (F ω) J Δ ω (fieldGenerator J Δ g ω) (x.U ω)
      (by rw [(frame ω).1]; rfl) (fieldGenerator_skew ..)
      (Interaction.intervals_of_balls id (fun _ => 5) (fun _ => rfl)) (frame ω).2 i d r
      (fun I h => clear I (Finset.mem_union_left _ h))
    simpa [p,quadraticSchedule,geometricSchedule,Proposal.frame,v] using h
  · have er := (repairedError_response J Δ g x.R H old incoming).bySupport
    have cr := (islandReserved_response J Δ g H old).bySupport
    refine ⟨⟨0,Real.exp 8*q,by dsimp [q]; rw [zero_add,mul_assoc],RemainderResponse.const _ _ _ le_rfl,er⟩,
      cr.weaken (by positivity),fun B => measurable_mask_property J Δ g (fun m => dressedCores m=B),dimer_layer_measurable J Δ g⟩
  · dsimp [v,q]; ring

theorem dressed_repair_proposals (ν C : ℝ) (hν : 0<ν) :
    ∃ j k : ℝ, 0<j ∧ 0<k ∧ ∀ J Δ : ℝ, |J|≤j → LLA J Δ ν C → ∀ L,
      let p := quadraticSchedule J (2*(9*Real.exp 8+2)*k)
      let x₀ := sharpBase J Δ (2*(9*Real.exp 8+2)*k) L
      let F := failedMask J Δ (firstGap ν C) L
      ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
        (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
        let x := step x₀ u a b c s
        x.Regular (k*|J|^2) ∧ ∃ (v : Proposal L), ChargedElimination x v ∧ InternalRepair x v ∧
          RangeBudget p 1 v ∧ SelectedCoreControl x v ∧ ResponseBudget x v (Real.exp 8*k*|J|^2) ∧
          v.G=(fun _ => 1) ∧ v.S=(fun ω => dimerFrame (F ω) J Δ ω) ∧
          v.C=(fun ω => (islandReserved (F ω) J Δ ω).bySupport) ∧ v.cores=(fun ω => dressedCores (F ω)) ∧
          v.D=(fun ω => islandDiagonal (F ω) J Δ ω) ∧ v.bulkCost+v.feedbackCost=9*Real.exp 8*k*|J|^2 := by
  obtain ⟨j,k,hj,hk,run⟩ := dressed_repair_proposals_of_box_bound _ (firstGap_pos ν C)
  refine ⟨j,k,hj,hk,fun J Δ sm lla L => ?_⟩
  obtain ⟨u,a,b,c,s,reg,v,elim,repair,budget,control,response,G,S,C',cores,D,cost,_⟩ :=
    run J Δ sm (firstBoxBound_of_lla lla hν) L
  exact ⟨u,a,b,c,s,reg,v,elim,repair,budget,control,response,G,S,C',cores,D,cost⟩

end BoundedMBL
