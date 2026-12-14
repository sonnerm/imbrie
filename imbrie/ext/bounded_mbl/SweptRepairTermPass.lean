import imbrie.ext.bounded_mbl.SweptRepairClear
import imbrie.ext.bounded_mbl.RatioCoreFree

/-! # Termwise ratio tests on clear windows after the first physical repair -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal Classical

noncomputable section
namespace BoundedMBL.SweptRepairTermPass
open Multiscale Interaction LocalChargeRepair PhysicalRatioLookahead SweptLocalRepairWindows

universe u
variable {L : ℕ}

private theorem nested_hermitian {α β : Type u} [Fintype α] [Fintype β]
    (A : Interaction L α) (V : Interaction L β)
    (sk : ∀ k, star (A.term k)= -(A.term k)) (hv : ∀ k,(V.term k).IsHermitian) :
    ∀ n k, ((nested A V n).term k).IsHermitian := by
  intro n
  induction n with
  | zero => exact hv
  | succ n ih =>
    rintro ⟨k,j⟩
    change star (A.term k * (nested A V n).term j - (nested A V n).term j * A.term k) =
      A.term k * (nested A V n).term j - (nested A V n).term j * A.term k
    rw [star_sub,star_mul,star_mul,sk,(ih j).star_eq,mul_neg,neg_mul]
    abel

private theorem lie_hermitian {α β : Type u} [Fintype α] [Fintype β]
    (A : Interaction L α) (V : Interaction L β) (q : ℕ → ℝ)
    (sk : ∀ k, star (A.term k)= -(A.term k)) (hv : ∀ k,(V.term k).IsHermitian)
    (S : Region L) : ((lieTail A V q).term S).IsHermitian := by
  change star (∑' n, (scaled (q n) (nested A V n)).piece S) = _
  rw [tsum_star]
  apply tsum_congr
  intro n
  rw [piece,star_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases e : (nested A V n).region k = S
  · simp only [scaled,e,ite_true,star_smul,Complex.star_def,Complex.conj_ofReal,
      (nested_hermitian A V sk hv n k).star_eq]
  · simp [scaled,e]

/-- The original summed Lie words are Hermitian separately on each support. -/
theorem sweepTail_hermitian (J Δ x : ℝ) (ω : Disorder) (k : Region L ⊕ Region L) :
    ((sweepTail J Δ x ω).term k).IsHermitian := by
  let A := fieldGenerator (L:=L) J Δ x ω
  have skew (j : Fin L) : star (A.term j)= -(A.term j) := by
    by_cases fail : j ∈ failedMask J Δ x L ω
    · simp [A,fieldGenerator,fail]
    · simpa only [A,fieldGenerator,ite_eq_right fail] using swGenerator_skew (bareEnergy Δ ω 0 L) (cutBond_isHermitian J 0 j)
  have hop (j : Fin L) : ((hopping J L).term j).IsHermitian := cutBond_isHermitian J 0 j
  have failed (j : Fin L) : ((failedSource J (failedMask J Δ x L ω)).term j).IsHermitian := by
    by_cases hit : j ∈ failedMask J Δ x L ω <;> simp [failedSource,select,hit,hop]
  rcases k with S|S
  · exact lie_hermitian _ _ _ skew hop S
  · exact lie_hermitian _ _ _ skew failed S

/-- Exact tail interaction in the measurable island frame, grouped by the
original Lie-word labels. Its support is the closure by repaired islands. -/
def repairedTail (J Δ x : ℝ) (ω : Disorder) : Interaction L (Region L ⊕ Region L) :=
  let A := failedMask J Δ x L ω
  let c := islandPartition A
  let hc := islandPartition_cuts A
  transported (S:=frame A c hc J Δ (fun j => ω j.val)) c
    (frame_spec A c hc J Δ (fun j => ω j.val)).2.1 (sweepTail J Δ x ω)

/-- Summing the very same transported terms recovers the conjugated physical tail. -/
theorem repairedTail_total (J Δ x : ℝ) (ω : Disorder) :
    let A := failedMask J Δ x L ω
    let c := islandPartition A
    let U := frame A c (islandPartition_cuts A) J Δ (fun j => ω j.val)
    (repairedTail J Δ x ω).total = inEigenbasis U (sweepTail J Δ x ω).total := by
  simp only [repairedTail,transported,Interaction.total,inEigenbasis,Finset.mul_sum,Finset.sum_mul]

/-- The actual first-swept and repaired Hamiltonian uses this very interaction,
with the repaired partial Hamiltonian as its diagonal background. -/
theorem actual_split :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ) (ω : Disorder),
      let A := failedMask J Δ x L ω
      let c := islandPartition A
      let U := frame A c (islandPartition_cuts A) J Δ (fun j => ω j.val)
      let D := inEigenbasis U (partialHam J Δ ω 0 A)
      D.IsDiag ∧ SweptRepairClear.actual J Δ x ω=D+(repairedTail J Δ x ω).total := by
  obtain ⟨δ,hδ,run⟩ := repaired_form
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L ω A c U D
  obtain ⟨T,eq,diag,_,terms,_,_⟩ := run hx sm hop Δ L A c (islandPartition_cuts A) L c.blocksFun_le ω rfl
  have same : T.total=(repairedTail J Δ x ω).total :=
    Finset.sum_congr rfl (fun k _ => (terms k).2)
  exact ⟨diag,eq.trans (congrArg (D+·) same)⟩

theorem repairedTail_hermitian (J Δ x : ℝ) (ω : Disorder) (k : Region L ⊕ Region L) :
    ((repairedTail J Δ x ω).term k).IsHermitian :=
  isHermitian_inEigenbasis (sweepTail_hermitian J Δ x ω k)

theorem closure_eq_of_clear (J Δ x : ℝ) (ω : Disorder) (a : Fin L) (r : ℕ)
    (clear : Disjoint (failedMask J Δ x L ω) (ball a (r+4))) (S : Region L) (sub : S⊆ball a r) :
    islandClosure (islandPartition (failedMask J Δ x L ω)) S=S := by
  let A := failedMask J Δ x L ω
  let c := islandPartition A
  ext i
  constructor
  · intro hit
    obtain ⟨j,hj,same⟩ := (Finset.mem_filter.mp hit).2
    exact (SweptRepairClear.singleton_of_clear A c (islandPartition_cuts A) a r clear (sub hj) same.symm).symm ▸ hj
  · intro hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hit,rfl⟩

private theorem bare_short (Δ : ℝ) (ω : Disorder) (d : ℕ) (hd : 3<d) (s : Config L) :
    ((Interaction.physical 0 Δ ω 0 L).short d).energy s = bareEnergy Δ ω 0 L s := by
  have small (j : Fin L) : ((Interaction.physical 0 Δ ω 0 L).region j).card<d :=
    (MFI.card_ball_le j 1).trans_lt hd
  change ((Interaction.physical 0 Δ ω 0 L).short d).energy s = ((Interaction.physical 0 Δ ω 0 L).total s s).re
  simp [Interaction.energy,Interaction.total,Matrix.sum_apply,Complex.re_sum,Interaction.short,Interaction.select,small]

private theorem norm_term {α : Type*} [Fintype α] (R : Interaction L α) {b : ℝ} (mass : R.Bounded 0 b)
    (k : α) (i : Fin L) (hit : i ∈ R.region k) : ‖R.term k‖ ≤ b := by
  have le := Finset.single_le_sum (s := Finset.univ) (f := fun j => if i∈R.region j then R.weight 0 j else 0)
    (fun j _ => by split_ifs <;> first | exact weight_nonneg .. | exact le_rfl) (Finset.mem_univ k)
  simpa [hit,weight] using le.trans (mass i)

/-- A nonempty original term support pays for the norm of its conjugate. -/
theorem repairedTail_term_norm (J Δ x : ℝ) (ω : Disorder) {b : ℝ}
    (mass : (sweepTail (L:=L) J Δ x ω).Bounded 0 b) (k : Region L ⊕ Region L)
    (ne : ((sweepTail J Δ x ω).region k).Nonempty) : ‖(repairedTail J Δ x ω).term k‖ ≤ b := by
  obtain ⟨i,hi⟩ := ne
  change ‖inEigenbasis _ ((sweepTail J Δ x ω).term k)‖ ≤ b
  rw [norm_inEigenbasis]
  exact norm_term _ mass k i hi

/-- Each supported source is tested separately against the bare short diagonal.
The frozen-window support controls the number of destinations in any row. -/
theorem term_pass (J Δ x : ℝ) (ω : Disorder) (a : Fin L) (r d : ℕ) (hd : 3<d)
    (mass : (sweepTail (L:=L) J Δ x ω).Bounded 0 (massConstant*x^3))
    (clear : Disjoint (failedMask J Δ x L ω) (ball a (r+4)))
    (gap : ∀ s t : Config L, s≠t → (∀ j∉ball a r,s j=t j) →
      massConstant*x < |bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t|)
    (k : Region L ⊕ Region L) (sub : (sweepTail J Δ x ω).region k⊆ball a r) :
    let V := (repairedTail J Δ x ω).offPart
    let E := ((Interaction.physical 0 Δ ω 0 L).short d).energy
    V.region k=(sweepTail J Δ x ω).region k ∧
      (V.term k).IsHermitian ∧ (∀ s t, ‖V.term k s t‖≤x^2*|E s-E t|) ∧
      RatioTermBound E (V.term k) ((2:ℝ)^((sweepTail J Δ x ω).region k).card*x^2) := by
  intro V E
  let R := sweepTail (L:=L) J Δ x ω
  let W := repairedTail (L:=L) J Δ x ω
  have region : V.region k=R.region k := closure_eq_of_clear J Δ x ω a r clear _ sub
  have hW := repairedTail_hermitian J Δ x ω k
  have herm : (V.term k).IsHermitian := by
    change (W.term k-realDiag (W.term k)).IsHermitian
    exact hW.sub (Matrix.isHermitian_diagonal_of_self_adjoint _ (by funext s; simp))
  have pass (s t : Config L) : ‖V.term k s t‖≤x^2*|E s-E t| := by
    have b0 : 0≤x^2*|E s-E t| := by positivity
    by_cases eq : s=t
    · subst t
      have real : ((W.term k s s).re:ℂ)=W.term k s s := hW.coe_re_apply_self s
      change ‖(W.term k-realDiag (W.term k)) s s‖≤_
      simp [Matrix.sub_apply,realDiag,real]
    by_cases outside : ∀ j∉R.region k,s j=t j
    · have bg := gap s t eq (fun j hj => outside j (fun hit => hj (sub hit)))
      obtain ⟨i,flip⟩ := Function.ne_iff.mp eq
      have hit : i ∈ R.region k := by by_contra miss; exact flip (outside i miss)
      have normW : ‖W.term k‖ ≤ massConstant*x^3 := by
        change ‖inEigenbasis _ (R.term k)‖≤_
        rw [norm_inEigenbasis]
        exact norm_term R mass k i hit
      calc
        _ = ‖W.term k s t‖ := by
          change ‖(W.term k-realDiag (W.term k)) s t‖=_
          simp [Matrix.sub_apply,realDiag,diagonal_apply_ne _ eq]
        _ ≤ massConstant*x^3 := (entry_le_norm ..).trans normW
        _ ≤ x^2*|E s-E t| := by
          have mul := mul_le_mul_of_nonneg_left bg.le (sq_nonneg x)
          simpa [E,bare_short Δ ω d hd,mul_assoc,mul_left_comm,mul_comm,pow_succ] using mul
    · push Not at outside
      obtain ⟨i,hi,ne⟩ := outside
      have zero := HeavyTail.apply_eq_zero_of_commute_z _ i ((V.supported k i (region.symm ▸ hi) (pauli 2)).symm) s t ne
      simpa [zero] using b0
  refine ⟨region,herm,pass,?_⟩
  have test := RatioTermBound.of_degree (R.region k) E (V.term k) herm (region ▸ V.supported k)
    (R.region k).card 1 (by simp) (sq_nonneg x) (by simpa using pass)
  simpa using test

set_option maxHeartbeats 600000 in
/-- A clear term also passes the dimension-independent active inverse test.
The second inequality charges its generator directly to its original Lie-term norm. -/
theorem active_term_pass (J Δ x : ℝ) (hx : 0<x) (ω : Disorder) (a : Fin L) (r d : ℕ) (hd : 3<d)
    (clear : Disjoint (failedMask J Δ x L ω) (ball a (r+4)))
    (gap : ∀ s t : Config L, s≠t → (∀ j∉ball a r,s j=t j) →
      massConstant*x < |bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t|)
    (k : Region L ⊕ Region L) (sub : (sweepTail J Δ x ω).region k⊆ball a r) :
    let V := (repairedTail J Δ x ω).offPart.term k
    let E := ((Interaction.physical 0 Δ ω 0 L).short d).energy
    RatioTermBound E V ((18/(massConstant*x))*‖V‖) ∧
      ‖swGenerator E V‖ ≤ (36/(massConstant*x))*‖(sweepTail J Δ x ω).term k‖ := by
  intro V E
  let R := sweepTail (L:=L) J Δ x ω
  let W := repairedTail (L:=L) J Δ x ω
  have reg : W.offPart.region k=R.region k := closure_eq_of_clear J Δ x ω a r clear _ sub
  have herm := repairedTail_hermitian J Δ x ω k
  have diag (s : Config L) : V s s=0 := by
    have real : ((W.term k s s).re:ℂ)=W.term k s s := herm.coe_re_apply_self s
    change (W.term k-realDiag (W.term k)) s s=0
    simp [Matrix.sub_apply,realDiag,real]
  let g := massConstant*x
  have hg : 0<g := mul_pos massConstant_pos hx
  have active (s t : Config L) (nz : V s t≠0) : g≤|E s-E t| := by
    have ne : s≠t := fun eq => nz (eq ▸ diag s)
    have agree (j : Fin L) (out : j∉ball a r) : s j=t j := by
      by_contra flip
      have away : j∉W.offPart.region k := fun h => out (sub (reg ▸ h))
      exact nz (HeavyTail.apply_eq_zero_of_commute_z V j ((W.offPart.supported k j away (pauli 2)).symm) s t flip)
    simpa only [E,bare_short Δ ω d hd] using (gap s t ne agree).le
  have gen := swGenerator_active_bound E V hg active
  refine ⟨⟨?_,gen⟩,gen.trans ?_⟩
  · intro s t eq
    by_contra nz
    have hh := active s t nz
    rw [eq,sub_self,abs_zero] at hh
    exact hg.not_ge hh
  · have source : ‖V‖ ≤ 2*‖R.term k‖ := by
      change ‖W.term k-realDiag (W.term k)‖≤_
      calc
        _ ≤ ‖W.term k‖+‖realDiag (W.term k)‖ := norm_sub_le ..
        _ ≤ ‖W.term k‖+‖W.term k‖ := add_le_add (le_refl _) (norm_realDiag (W.term k))
        _ = _ := by
          change ‖inEigenbasis _ (R.term k)‖+‖inEigenbasis _ (R.term k)‖=2*‖R.term k‖
          rw [norm_inEigenbasis,two_mul]
    exact (mul_le_mul_of_nonneg_left source (div_nonneg (by norm_num) hg.le)).trans_eq (by
      change (18/g)*(2*‖R.term k‖) = (36/g)*‖R.term k‖
      ring)

/-- Sum generator norms over any chosen terms meeting a set of sites. The
charge is proportional to incoming site mass and has no term-count factor. -/
theorem active_generator_touch (J Δ x : ℝ) (hx : 0<x) (ω : Disorder) (d : ℕ)
    (mass : (sweepTail (L:=L) J Δ x ω).Bounded 0 (massConstant*x^3))
    (K : Finset (Region L ⊕ Region L)) (F : Region L)
    (cert : ∀ k∈K, ‖swGenerator ((Interaction.physical 0 Δ ω 0 L).short d).energy
      ((repairedTail J Δ x ω).offPart.term k)‖ ≤ (36/(massConstant*x))*‖(sweepTail J Δ x ω).term k‖) :
    (∑ k ∈ K, if Disjoint F ((sweepTail J Δ x ω).region k) then 0 else
      ‖swGenerator ((Interaction.physical 0 Δ ω 0 L).short d).energy ((repairedTail J Δ x ω).offPart.term k)‖) ≤
      36*(F.card:ℝ)*x^2 := by
  let R := sweepTail (L:=L) J Δ x ω
  let c := 36/(massConstant*x)
  have c0 : 0≤c := div_nonneg (by norm_num) (mul_nonneg massConstant_pos.le hx.le)
  let cost k := if Disjoint F (R.region k) then 0 else R.weight 0 k
  calc
    _ ≤ ∑ k ∈ K, c*cost k := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases out : Disjoint F (R.region k)
      · simp [cost,out,R]
      · simpa [cost,out,weight,R,c] using cert k hk
    _ = c*(∑ k ∈ K, cost k) := (Finset.mul_sum ..).symm
    _ ≤ c*(∑ k, cost k) := by
      apply mul_le_mul_of_nonneg_left _ c0
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => by
        unfold cost; split_ifs <;> first | exact weight_nonneg .. | exact le_rfl)
    _ ≤ c*(F.card*(massConstant*x^3)) := mul_le_mul_of_nonneg_left (touch_sum mass F) c0
    _ = _ := by dsimp [c]; field_simp [massConstant_pos.ne',hx.ne']

/-- A local exception for all of the actual short terms at once. The exception
reads only the fields of the original flip ball, so any prior independent of
those fields supplies a multiplicative factor under the original iid law. -/
theorem local_pass_envelope :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ)
      (a : Fin L) (r d : ℕ),3<d →
      ∃ B : Set Disorder, MeasurableSet B ∧
        (∀ ω ν : Disorder, (∀ j∈ball a r,ω j.val=ν j.val) → (ω∈B ↔ ν∈B)) ∧
        (∀ {P : Set Disorder}, MeasurableSet P →
          (∀ j∈ball a r,∀ ω z,Function.update ω j.val z ∈ P ↔ ω∈P) →
          law (P∩B) ≤ law P*((2:ℝ≥0∞)^((ball a (r+1)).card+(ball a r).card)*
            ENNReal.ofReal ((massConstant*x)/2))) ∧
        ∀ ω ∉ B, Disjoint (failedMask J Δ x L ω) (ball a (r+4)) →
          ∀ k : Region L ⊕ Region L, (sweepTail J Δ x ω).region k ⊆ ball a r →
          let V := (repairedTail J Δ x ω).offPart
          let E := ((Interaction.physical 0 Δ ω 0 L).short d).energy
          V.region k=(sweepTail J Δ x ω).region k ∧
            (V.term k).IsHermitian ∧ (∀ s t, ‖V.term k s t‖≤x^2*|E s-E t|) ∧
            RatioTermBound E (V.term k) ((2:ℝ)^((sweepTail J Δ x ω).region k).card*x^2) ∧
            RatioTermBound E (V.term k) ((18/(massConstant*x))*‖V.term k‖) ∧
            ‖swGenerator E (V.term k)‖ ≤ (36/(massConstant*x))*‖(sweepTail J Δ x ω).term k‖ := by
  obtain ⟨δ,hδ,scale⟩ := scaled_remainder
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L a r d hd
  have inc : ball a r ⊆ ball a (r+1) := by
    intro j hj
    simp [ball] at hj ⊢
    omega
  obtain ⟨B,cover,me,only,bill⟩ := bare_menu_envelope Δ (massConstant*x) (ball a r) (ball a (r+1))
    inc (fun ω => SweptRepairClear.bare_nearest Δ ω a r)
  refine ⟨B,me,only,bill,?_⟩
  intro ω out clear k sub
  have bg (s t : Config L) (ne : s≠t) (ag : ∀ j∉ball a r,s j=t j) :
      massConstant*x < |bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t| := by
    by_contra! fail
    obtain ⟨j,flip⟩ := Function.ne_iff.mp ne
    have inside : j∈ball a r := by by_contra miss; exact flip (ag j miss)
    exact out (cover ⟨s,t,ag,⟨j,inside,flip⟩,fail⟩)
  obtain ⟨loc,herm,entry,row⟩ := term_pass J Δ x ω a r d hd
    ((scale hx sm hop Δ L ω).2.2.weaken (by norm_num)) clear bg k sub
  exact ⟨loc,herm,entry,row,active_term_pass J Δ x hx ω a r d hd clear bg k sub⟩

end BoundedMBL.SweptRepairTermPass
