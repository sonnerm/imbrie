import imbrie.ext.bounded_mbl.DiagonalResponse
import Mathlib.Analysis.Complex.ExponentialBounds

import imbrie.ext.bounded_mbl.ScaleFirstSweep
/-! # Simultaneous second comparison in the first-sweep frame -/

open MBL Matrix MeasureTheory MBL.Imbrie
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale ScaleClass
variable {L : ℕ}

theorem law_failed_retest {J Δ ν C d g : ℝ} (lla : LLA J Δ ν C) (hd : 0<d)
    (h : d≤g) (j : Fin L) :
    law {ω | j ∈ failedMask J Δ g L ω ∧ j ∈ failedMask J Δ d L ω} ≤
      ENNReal.ofReal (d^ν*C^(residualLength j 5)) := by
  classical
  have eq : {ω | j ∈ failedMask J Δ g L ω ∧ j ∈ failedMask J Δ d L ω} =
      {ω | j ∈ failedMask J Δ d L ω} := by ext ω; exact and_iff_right_of_imp (fun hj => failedMask_mono J Δ h ω hj)
  rw [eq]
  exact (measure_mono (t := {ω | ¬ passingCore J Δ ω 0 id (fun _ => 5) (fun _ => d) j})
    (fun ω hj => by change j ∈ failedMask J Δ d L ω at hj; exact (Finset.mem_filter.mp hj).2.2)).trans (lla _ _ d hd)

private theorem card_two (S : Region L) (a b : ℕ) (sub : ∀ k ∈ S, k.val=a ∨ k.val=b) : S.card ≤ 2 := by
  have incl : S.image Fin.val ⊆ {a,b} := by
    intro n hn; obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn; simpa using sub k hk
  simpa [Finset.card_image_of_injective _ Fin.val_injective] using
    (Finset.card_le_card incl).trans ((Finset.card_insert_le ..).trans (by simp : ({b} : Finset ℕ).card+1 ≤ 2))

theorem reservedPairs_intervals (J : ℝ) (F : Region L) : (reservedPairs J F).Intervals := by
  intro j _ a ha b hb k hk
  obtain ⟨lo,_⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨_,hi⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨ak,kb⟩ := Finset.mem_Icc.mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo.trans (show a.val ≤ k.val from ak),(show k.val ≤ b.val from kb).trans hi⟩

/-- Each site meets at most two hopping pairs, each of support size at most two.
This keeps the exact spatial cost at a site, including sites shared by failures. -/
theorem reservedPairs_bounded (J : ℝ) (F : Region L) : (reservedPairs J F).Bounded 1 (4*Real.exp 2*|J|) := by
  let B := reservedPairs J F
  have size (j : Fin L) : (B.region j).card ≤ 2 := by
    apply card_two _ j.val (j.val+1)
    intro k hk; obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp hk).2; omega
  have mass (j : Fin L) : B.weight 1 j ≤ Real.exp 2*(2*|J|) := by
    have op : ‖B.term j‖ ≤ 2*|J| := by
      by_cases hj : j∈F
      · simpa [B,reservedPairs,hj] using norm_cutBond_le J 0 j
      · simp [B,reservedPairs,hj]
    exact mul_le_mul (Real.exp_le_exp.mpr (by simpa using (show ((B.region j).card:ℝ)≤2 by exact_mod_cast size j)))
      op (norm_nonneg _) (Real.exp_pos _).le
  intro i
  let T := Finset.univ.filter fun j => i ∈ B.region j
  have near : T.card ≤ 2 := by
    apply card_two _ i.val (i.val-1)
    intro j hj
    obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
    omega
  change (∑ j, if i ∈ B.region j then B.weight 1 j else 0) ≤ _
  rw [← Finset.sum_filter]
  change (∑ j ∈ T, _) ≤ _
  calc
    _ ≤ ∑ _j ∈ T, Real.exp 2*(2*|J|) := Finset.sum_le_sum fun j _ => mass j
    _ = (T.card:ℝ)*(Real.exp 2*(2*|J|)) := by simp [nsmul_eq_mul]
    _ ≤ 2*(Real.exp 2*(2*|J|)) := mul_le_mul_of_nonneg_right (by exact_mod_cast near) (by positivity)
    _ = _ := by ring

private theorem inc_le (U V : Frame L) (i : Fin L) (a : Fin 3) (r : ℕ) :
    increment U V i a r ≤ tail V i a r + tail U i a r := by
  simp only [increment,tail,MFI.opNorm_eq,Anderson.localize_sub]
  convert norm_sub_le (lbit V i a-localize (ball i r) (lbit V i a))
    (lbit U i a-localize (ball i r) (lbit U i a)) using 2
  abel

private def headroom := (3/2:ℝ)*Real.exp 3-4*Real.exp 2

private theorem headroom_pos : 0<headroom := by
  have e : (8/3:ℝ)<Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  rw [headroom,show (3:ℝ)=2+1 by norm_num,Real.exp_add]
  nlinarith only [mul_lt_mul_of_pos_left e (Real.exp_pos 2)]

/-- Two proposals in sequence for the same disorder and physical Hamiltonian.
The second comparison is at half the first threshold. Its remaining linear
terms are exactly the bonds failing this tighter test, including isolated
pairs. They are charged to the scale-two remainder. -/
theorem regular_second_sweep_proposals (ν C : ℝ) (hν : 0<ν) :
    ∃ J₀ K : ℝ, 0<J₀ ∧ 0<K ∧ ∀ J Δ : ℝ, |J|≤J₀ → LLA J Δ ν C → ∀ L,
      let p := geometricSchedule J
      let x₀ := base J Δ p (geometric_starts J) L
      ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
        (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
        let x := step x₀ u a b c s
        u.cores = (fun ω => runCores (failedMask J Δ (firstGap ν C) L ω)) ∧
        (∃ q₁, x.Regular q₁) ∧ ∃ (v : Proposal L) (Q : Disorder → Interaction L (Region L)),
          ChargedElimination x v ∧ InternalRepair x v ∧ RangeBudget p 1 v ∧ SelectedCoreControl x v ∧ ResponseBudget x v (K*|J|^2) ∧
          K*|J|^2 ≤ 1/4 ∧ (∀ ω, (v.D ω).total = boxHam 0 Δ ω 0 L +
            realDiag (sweepTail J Δ (firstGap ν C/2) ω).total) ∧ (∀ ω s, (((v.bulk ω).total s s).re)=0) ∧ (∀ ω, v.cores ω=∅ ∧ (Q ω).Bounded 1 (K*|J|^2) ∧
            (v.bulk ω).total = (reservedPairs J (failedMask J Δ (firstGap ν C/2) L ω)).total+(Q ω).total) := by
  classical
  let g := firstGap ν C
  obtain ⟨j₁,_,hj₁,_,first⟩ := regular_first_sweep_proposal ν C hν
  obtain ⟨j₂,k,hj₂,hk,second⟩ := regular_bare_start (η := spinBudget) (half_pos (firstGap_pos ν C)) (by unfold spinBudget; positivity)
  let K := 2*k
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨min (min j₁ (min j₂ (headroom/K))) (min 1 (1/(4*K))),K,
    lt_min (lt_min hj₁ (lt_min hj₂ (div_pos headroom_pos hK))) (lt_min zero_lt_one (by positivity)),hK,?_⟩
  intro J Δ small lla L p x₀
  have sm := small.trans (min_le_left ..)
  have size₂ := sm.trans (min_le_right ..)
  have cap₁ := (small.trans (min_le_right ..)).trans (min_le_left ..)
  have cap := (le_div_iff₀ (show 0<4*K by positivity)).mp ((small.trans (min_le_right ..)).trans (min_le_right ..))
  have cap₂ : K*|J|^2 ≤ 1/4 := by
    nlinarith only [mul_le_mul_of_nonneg_right cap (abs_nonneg J),cap₁]
  obtain ⟨u,cores,paid,_,_,fixed,tail₁,_,_,a,b,c,s,rc,_⟩ := first J Δ (sm.trans (min_le_left ..)) lla L
  refine ⟨u,a,b,c,s,?_⟩
  intro x
  refine ⟨cores,⟨_,step_regular _ _ a b c s rc HistoryMeasurable.nil⟩,?_⟩
  let A := fieldGenerator (L := L) J Δ (g/2)
  let U := sweepUnitary (L := L) J Δ (g/2)
  let R := sweepTail (L := L) J Δ (g/2)
  obtain ⟨gen,form,quality,response⟩ := second J Δ (size₂.trans (min_le_left ..)) L
  have frame (ω) : (U ω).val=NormedSpace.exp (A ω).total := rfl
  have sk (ω) : star (A ω).total= -(A ω).total := fieldGenerator_skew J Δ (g/2) ω
  have ints (ω) : (A ω).Intervals := Interaction.intervals_of_balls id (fun _ => 5) (fun _ => rfl)
  let Q := fun ω => (R ω).bySupport
  let B := fun ω => reservedPairs J (failedMask J Δ (g/2) L ω)
  let D₀ := fun ω => (Interaction.physical 0 Δ ω 0 L).bySupport
  let D := fun ω => ((D₀ ω).append (Q ω).diagPart).bySupport
  let v : Proposal L := {
    G := fun ω => U ω*(x.U ω)⁻¹, S := fun _ => 1, middle := fun ω => (D ω).total,
    spill := fun _ => 0, bulk := fun ω => ((B ω).append (Q ω).offPart).bySupport, feedback := fun _ => zeroR L,
    D := D, C := fun _ => zeroR L, cores := fun _ => ∅, footprints := fun _ => ∅, repairs := fun _ => [],
    bulkCost := 4*Real.exp 2*|J|+K*|J|^2, feedbackCost := 0, tailCost := 1/4 }
  have qBound (ω) : (Q ω).offPart.Bounded 1 (K*|J|^2) := by
    simpa only [K,mul_assoc] using (Q ω).offPart_bound (Interaction.bySupport_bounded (quality ω).2)
  have dTotal (ω) : (D ω).total=(D₀ ω).total+realDiag (Q ω).total := by
    simp only [D,Interaction.bySupport_total,Interaction.append_total,Interaction.diagPart_total]
  have bareD (ω) : (D₀ ω).total=boxHam 0 Δ ω 0 L := by
    change (Interaction.physical 0 Δ ω 0 L).bySupport.total=_
    rw [Interaction.bySupport_total]; rfl
  have vFrame (ω) : v.frame x.U ω = U ω := by simp [Proposal.frame,v,mul_assoc]
  have xFrame (ω) : x.U ω = u.G ω := by
    change u.S ω*(u.G ω*1)=_
    rw [(fixed ω).1]; simp
  have xD (ω) : (x.D ω).total=(D₀ ω).total := congrArg Interaction.total (fixed ω).2.2
  have hist (ω) : paidHulls (v.history x ω)=paidHulls (x.layers ω) := by
    simp [Proposal.history,Proposal.layer,v,paidHulls]
  let H := fun ω => paidHulls (v.history x ω)
  have old (ω) : H ω=firstFootprints (failedMask J Δ g L ω) := by
    rw [show H ω=paidHulls (x.layers ω) from hist ω]
    simp [x,step,Proposal.history,Proposal.layer,x₀,base,paidHulls,paid,g]
  have same (i : Fin L) (ω) (y z : ℝ) (hy : ∀ I ∈ H (Function.update ω i.val y), ¬NearHull i I)
      (hz : ∀ I ∈ H (Function.update ω i.val z), ¬NearHull i I) :
      failedMask J Δ (g/2) L (Function.update ω i.val y)=failedMask J Δ (g/2) L (Function.update ω i.val z) :=
    retestMask_eq_on_clear J Δ g (half_le_self (firstGap_pos ν C).le) i ω y z (old _ ▸ hy) (old _ ▸ hz)
  have hQ := (response H same).bySupport
  refine ⟨v,fun ω => (Q ω).offPart,⟨?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,?_,cap₂,?_,?_,?_⟩
  · filter_upwards [x.form] with ω hx
    rw [← hx,show inEigenbasis (v.G ω) (inEigenbasis (x.U ω) (hamiltonian J Δ L ω)) =
          inEigenbasis (U ω) (hamiltonian J Δ L ω) by
      rw [← show inEigenbasis (v.G ω*x.U ω) (hamiltonian J Δ L ω) =
          inEigenbasis (v.G ω) (inEigenbasis (x.U ω) (hamiltonian J Δ L ω)) by simp [inEigenbasis,mul_assoc]]
      simp [v,mul_assoc],hamiltonian_eq_boxHam]
    have sameB : (B ω).total=(failedSource J (failedMask J Δ (g/2) L ω)).total := by
      apply Finset.sum_congr rfl; intro j _; rfl
    change _ = (D ω).total+((B ω).append (Q ω).offPart).bySupport.total
    rw [dTotal,bareD,Interaction.bySupport_total ((B ω).append (Q ω).offPart),Interaction.append_total,Interaction.offPart_total,sameB,
      show (Q ω).total=(R ω).total from Interaction.bySupport_total _]
    rw [form ω]; abel
  · exact .of_forall fun ω => ⟨grouped_intervals (Interaction.intervals_append (reservedPairs_intervals J _)
      ((Q ω).part_intervals (grouped_intervals (quality ω).1)).2),Interaction.bySupport_bounded (Interaction.bounded_append (reservedPairs_bounded J _) (qBound ω))⟩
  · exact .of_forall fun ω => by simp [v,zeroR,Interaction.total,inEigenbasis]
  · filter_upwards [x.diagonal] with ω hd
    change (u.D ω).RealDiagonal ∧ (u.D ω).Intervals at hd
    rw [(fixed ω).2.2] at hd
    exact ⟨grouped_diag (fun j => by cases j with
      | inl j => exact hd.1 j
      | inr j => exact (Q ω).diagPart_real j),
      grouped_intervals (Interaction.intervals_append hd.2 ((Q ω).part_intervals (grouped_intervals (quality ω).1)).1)⟩
  · exact .of_forall fun ω I nz => (nz rfl).elim
  · exact .of_forall fun ω => ⟨by simp [v],by simp [v],by simp [v]⟩
  · have rel : k*|J|^2 ≤ 1/4 := (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith : k≤K) (sq_nonneg _)).trans cap₂
    have hh := (hQ.weaken rel).install_diagonal (by norm_num : (0:ℝ)≤1)
      (fun ω s => ((x.D ω).total s s).re) x.fields.measurable (fun i => by
        change MeasurableSet {ω | ∀ I ∈ paidHulls (v.history x ω), ¬NearHull i I}
        simpa only [hist] using x.fields.clear_measurable i)
    have en (ω) (s : Config L) : ((v.D ω).total s s).re =
        ((x.D ω).total s s).re+((Q ω).total s s).re := by
      change ((D ω).total s s).re=_; rw [dTotal,xD]; simp [realDiag]
    simpa only [en] using hh
  · exact .of_forall fun _ => by simp [v,Proposal.layer,RepairLayer.rotation,RepairLayer.Profile]
  · exact .of_forall fun ω => by simp [v,zeroR,Interaction.total,inEigenbasis]
  · exact .of_forall fun _ => ⟨by intro I; simp [v,zeroR],fun i => by simp [v,zeroR,Interaction.weight]⟩
  · have linear := mul_le_mul_of_nonneg_right ((le_div_iff₀ hK).mp (size₂.trans (min_le_right ..))) (abs_nonneg J)
    change 4*Real.exp 2*|J|+K*|J|^2+0 ≤ 6*Real.exp 3*|J| *(1/2)^2
    unfold headroom at linear; linarith only [linear]
  · exact fun _ => Finset.empty_subset _
  · intro i M hm; simp [v,hullEvent]
  · norm_num [v,p,geometricSchedule]
  · norm_num [p,geometricSchedule]
  · refine .of_forall fun ω i z r _ => ?_
    rw [vFrame]
    change Real.exp (1*r)*increment (x.U ω) (U ω) i z r ≤ 1/4
    rw [one_mul]
    have inc := mul_le_mul_of_nonneg_left (inc_le (x.U ω) (U ω) i z r) (Real.exp_pos (r:ℝ)).le
    rw [mul_add] at inc
    rw [xFrame] at inc ⊢
    have t₂ := small_spin_tail (A ω) (U ω) (frame ω) (sk ω) (ints ω) (gen ω) i z r
    linarith only [inc,t₂,tail₁ ω i z r]
  · have hB := response_of_mask_on J Δ (g/2) 1 H (reservedPairs J) same
    refine ⟨⟨K*|J|^2,0,by simp,?_,RemainderResponse.const _ _ _ le_rfl⟩,
      RemainderResponse.const _ _ _ (by positivity),fun F => MeasurableSet.const ((∅ : Hulls L)=F),?_⟩
    · exact (hB.append hQ.offPart (by dsimp [K]; rw [zero_add,mul_assoc])).bySupport
    · apply layerMeasurable_no_repairs _ (fun _ => rfl) (fun P => MeasurableSet.const (P ∅))
      have firstM (s t : Config L) : Measurable fun ω => (x.U ω).val s t := by
        simpa only [xFrame,RepairLayer.gates,Proposal.layer,List.getElem?_cons_zero,Option.getD_some] using rc.layer.gates 0 s t
      intro l m
      change Measurable fun ω => ((U ω).val * star (x.U ω).val) l m
      simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
      exact Finset.measurable_sum _ fun h _ => (sweepUnitary_measurable J Δ (g/2) l h).mul (Complex.continuous_conj.measurable.comp (firstM m h))
  · intro ω
    change (D ω).total=_
    rw [dTotal,bareD,show (Q ω).total=(R ω).total from Interaction.bySupport_total _]
  · intro ω z
    have bare : ((B ω).total z z)=0 := by
      simp only [B,reservedPairs,Interaction.total,Matrix.sum_apply]
      apply Finset.sum_eq_zero; intro j _; split_ifs <;> first | exact cutBond_zero_diag J j z | rfl
    simp [v,Interaction.bySupport_total,Interaction.append_total,Interaction.offPart_total,realDiag,bare]
  · exact fun ω => ⟨rfl,qBound ω,by simp only [v,B,g,Interaction.bySupport_total,Interaction.append_total]⟩

theorem second_sweep_proposals (ν C : ℝ) (hν : 0<ν) :
    ∃ J₀ K : ℝ, 0<J₀ ∧ 0<K ∧ ∀ J Δ : ℝ, |J|≤J₀ → LLA J Δ ν C → ∀ L,
      let p := geometricSchedule J
      let x₀ := base J Δ p (geometric_starts J) L
      ∃ (u : Proposal L) (a : ChargedElimination x₀ u) (b : InternalRepair x₀ u)
        (c : RangeBudget p 0 u) (s : SelectedCoreControl x₀ u),
        let x := step x₀ u a b c s
        u.cores = (fun ω => runCores (failedMask J Δ (firstGap ν C) L ω)) ∧
        ∃ (v : Proposal L) (Q : Disorder → Interaction L (Region L)),
          ChargedElimination x v ∧ InternalRepair x v ∧ RangeBudget p 1 v ∧ SelectedCoreControl x v ∧
          (∀ ω, v.cores ω=∅ ∧ (Q ω).Bounded 1 (K*|J|^2) ∧
            (v.bulk ω).total = (reservedPairs J (failedMask J Δ (firstGap ν C/2) L ω)).total+(Q ω).total) := by
  obtain ⟨j,K,hj,hK,run⟩ := regular_second_sweep_proposals ν C hν
  refine ⟨j,K,hj,hK,fun J Δ sm lla L => ?_⟩
  obtain ⟨u,a,b,c,s,cores,_,v,Q,e,f,z,t,_,_,_,_,terms⟩ := run J Δ sm lla L
  exact ⟨u,a,b,c,s,cores,v,Q,e,f,z,t,terms⟩

theorem regular_second_scale_all_lengths (ν C : ℝ) (hν : 0<ν) :
    ∃ j K : ℝ, 0<j ∧ 0<K ∧ ∀ J Δ : ℝ, |J|≤j → LLA J Δ ν C → ∀ L,
      ∃ x : ScaleClass J Δ (geometricSchedule J) L 2, x.Regular (K*|J|^2) ∧ K*|J|^2≤1/4 := by
  obtain ⟨j,K,hj,hK,run⟩ := regular_second_sweep_proposals ν C hν
  refine ⟨j,K,hj,hK,fun J Δ sm lla L => ?_⟩
  obtain ⟨u,a,b,c,s,_,⟨q,hx⟩,v,Q,e,f,z,t,rv,cap,_⟩ := run J Δ sm lla L
  exact ⟨step _ v e f z t,step_regular _ v e f z t rv hx.history,cap⟩

theorem second_scale_all_lengths (ν C : ℝ) (hν : 0<ν) :
    ∃ J₀ : ℝ, 0<J₀ ∧ ∀ J Δ : ℝ, |J|≤J₀ → LLA J Δ ν C →
      ∀ L, Nonempty (ScaleClass J Δ (geometricSchedule J) L 2) := by
  obtain ⟨j,K,hj,_,run⟩ := second_sweep_proposals ν C hν
  refine ⟨j,hj,fun J Δ sm lla L => ?_⟩
  obtain ⟨u,a,b,c,s,_,v,Q,h₁,h₂,h₃,h₄,_⟩ := run J Δ sm lla L
  exact ⟨step _ v h₁ h₂ h₃ h₄⟩

end BoundedMBL
