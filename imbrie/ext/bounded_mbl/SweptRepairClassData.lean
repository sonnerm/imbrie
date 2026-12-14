import imbrie.ext.bounded_mbl.SweptRepairKept
import imbrie.ext.bounded_mbl.MergedCoreRepair

/-! # Core geometry and installed field response for the physical second sweep -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator Classical

noncomputable section
namespace BoundedMBL.SweptRepairClassData
open Multiscale Interaction SweptRepairKept
open PhysicalRatioLookahead (massConstant scaled_diagonal_response rotated)

variable {L : ℕ}

private theorem card_ball_lower (a : Fin L) (g : ℕ) : min (g+1) L ≤ (ball a g).card := by
  let lo : Fin L := ⟨a.val-g,by have := a.isLt; omega⟩
  let hi : Fin L := ⟨min (a.val+g) (L-1),by have := a.isLt; omega⟩
  have eq : ball a g=Finset.Icc lo hi := by
    ext i
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc,Fin.le_iff_val_le_val,lo,hi]
    have := i.isLt
    omega
  rw [eq,Fin.card_Icc]
  dsimp [lo,hi]
  have := a.isLt
  omega

private theorem guard_ball (F : Region L) (g : ℕ) {a : Fin L} (ha : a∈F) :
    ball a g⊆HeavyTail.blockSites (guardPartition F g) ((guardPartition F g).index a) := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,guard_inside F g ha i hi a (by simp [ball])⟩

/-- Guard blocks have the required minimum size even at physical box ends. -/
theorem geometry (J Δ x : ℝ) (r g : ℕ) (ω : Disorder) :
    CoreGeometry (failureHulls J Δ x L r g ω) (min (g+1) L) := by
  let F := failureCenters J Δ x L r ω
  let c := guardPartition F g
  constructor
  · rintro I hI
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hI
    exact (card_ball_lower a g).trans (Finset.card_le_card (guard_ball F g ha))
  · rintro I hI
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hI
    exact block_interval c (c.index a)
  · rintro I hI Q hQ ne
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hQ
    exact Finset.disjoint_left.mpr fun i hi hj => ne (congrArg (HeavyTail.blockSites c)
      ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

/-- Every old failed-bond center is dirty for the new sufficient test. -/
theorem old_mark_new (J Δ x : ℝ) (r : ℕ) (ω : Disorder) {a : Fin L}
    (old : a∈failedMask J Δ x L ω) : a∈failureCenters J Δ x L r ω := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,fun good => Finset.disjoint_left.mp good.1 old (by simp [ball])⟩

/-- Every old failed-box footprint fits inside the new guard block at the same mark. -/
theorem old_box_hull (J Δ x : ℝ) (r g : ℕ) (hg : 6≤g) (ω : Disorder) {a : Fin L}
    (old : a∈failedMask J Δ x L ω) : ∃ I∈failureHulls J Δ x L r g ω, ball a 6⊆I := by
  let F := failureCenters J Δ x L r ω
  let c := guardPartition F g
  have ha : a∈F := old_mark_new J Δ x r ω old
  exact ⟨HeavyTail.blockSites c (c.index a),Finset.mem_image_of_mem _ ha,
    (ball_subset_ball (by simpa using hg)).trans (guard_ball F g ha)⟩

/-- The actual nonzero retained first hopping term is reserved in a new core,
with its declared support rather than just its two physical endpoints. -/
theorem failed_source_hull (J Δ x : ℝ) (r g : ℕ) (hg : 6≤g) (ω : Disorder) (a : Fin L)
    (nz : (failedSource J (failedMask J Δ x L ω)).term a≠0) :
    ∃ I∈failureHulls J Δ x L r g ω, (failedSource J (failedMask J Δ x L ω)).region a⊆I := by
  have old : a∈failedMask J Δ x L ω := by
    by_contra h
    exact nz (by simp [failedSource,select,h])
  obtain ⟨I,hI,inside⟩ := old_box_hull J Δ x r g hg ω old
  exact ⟨I,hI,(ball_subset_ball (by simp)).trans inside⟩

/-- Whole consecutive runs of old marks fit inside a new guard block. -/
private theorem old_run_hull (J Δ x : ℝ) (r g : ℕ) (ω : Disorder) (I : Region L)
    (old : I∈runCores (failedMask J Δ x L ω)) : ∃ Q∈failureHulls J Δ x L r g ω, I⊆Q := by
  let A := failedMask J Δ x L ω
  let F := failureCenters J Δ x L r ω
  let c := (WeakLink.exists_composition_of_cuts L (fun j => ∀ k ∈ A, k.val≠j)).choose
  let C := guardPartition F g
  change I∈(Finset.univ.filter fun b : Fin c.length => 2≤c.blocksFun b).image (HeavyTail.blockSites c) at old
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp old
  have size : 2≤c.blocksFun b := (Finset.mem_filter.mp hb).2
  have cuts (j : ℕ) (hj : j+1<L) : c.index ⟨j,by omega⟩≠c.index ⟨j+1,hj⟩ ↔ ∀ k∈A,k.val≠j :=
    (WeakLink.exists_composition_of_cuts L (fun j => ∀ k ∈ A, k.val≠j)).choose_spec.1 j hj
  let a := c.embedding b ⟨0,by omega⟩
  let next := c.embedding b ⟨1,by omega⟩
  have ia : c.index a=b := c.index_embedding _ _
  have inext : c.index next=b := c.index_embedding _ _
  have step : next.val=a.val+1 := by simp [a,next,c.coe_embedding]
  have ea : a.val+1<L := by have := next.isLt; omega
  have olda : a∈A := by
    by_contra missing
    have clear (k : Fin L) (hk : k∈A) : k.val≠a.val := fun eq => missing (Fin.ext eq ▸ hk)
    have no := (cuts a.val ea).mpr clear
    apply no
    have en : (⟨a.val+1,ea⟩ : Fin L)=next := Fin.ext step.symm
    rw [en]
    exact ia.trans inext.symm
  have ha : a∈F := old_mark_new J Δ x r ω olda
  refine ⟨HeavyTail.blockSites C (C.index a),Finset.mem_image_of_mem _ ha,?_⟩
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  apply same_block_of_cut_agreement C i a
  intro j hj sep
  have clear (k : Fin L) (hk : k∈A) : k.val≠j := by
    have marked : k∈F := old_mark_new J Δ x r ω hk
    have h := ((guardPartition_cuts F g j hj).mp sep) k marked
    omega
  exact agree_at_boundary c i a ((Finset.mem_filter.mp hi).2.trans ia.symm) j hj ((cuts j hj).mpr clear)

/-- The old paid ledger is contained footprint by footprint in the new ledger. -/
theorem old_footprint_hull (J Δ x : ℝ) (r g : ℕ) (hg : 6≤g) (ω : Disorder)
    (I : Region L) (old : I∈firstFootprints (failedMask J Δ x L ω)) :
    ∃ Q∈failureHulls J Δ x L r g ω, I⊆Q := by
  rcases Finset.mem_union.mp old with run | win
  · exact old_run_hull J Δ x r g ω I run
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp win
    exact old_box_hull J Δ x r g hg ω ha

private theorem mono_near {i : Fin L} {I Q : Region L} (sub : I⊆Q) : NearHull i I → NearHull i Q := by
  rintro ⟨j,hj,near⟩
  exact ⟨j,sub hj,ball_subset_ball (by simpa using Finset.card_le_card sub) near⟩

/-- The new paid hulls give the old exterior clearance at the same radius. -/
theorem clearAt_old (J Δ x : ℝ) (r g : ℕ) (hg : 6≤g) (ω : Disorder) (i : Fin L) (n : ℕ)
    (clear : ClearAt (failureHulls J Δ x L r g ω) i n) :
    ClearAt (firstFootprints (failedMask J Δ x L ω)) i n := by
  intro I old near
  obtain ⟨Q,new,sub⟩ := old_footprint_hull J Δ x r g hg ω I old
  exact (Nat.mul_le_mul_left 4 (Finset.card_le_card sub)).trans (clear Q new (mono_near sub near))

/-- Exact measurability of the sufficient test, which uses finite label lists. -/
theorem measurable_windowPass (J Δ x : ℝ) (r : ℕ) (a : Fin L) :
    MeasurableSet {ω | windowPass J Δ x r ω a} := by
  unfold windowPass
  apply MeasurableSet.inter
  · exact measurable_mask_property J Δ x (fun F => Disjoint F (ball a (r+4)))
  · change MeasurableSet {ω : Disorder | ∀ s t : Config L, s≠t → (∀ j∉ball a r,s j=t j) →
      massConstant*x < |bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t|}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro s
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro t
    by_cases ne : s≠t <;> by_cases ag : ∀ j∉ball a r,s j=t j
    · have eq : {ω : Disorder | s≠t → (∀ j∉ball a r,s j=t j) →
          massConstant*x < |bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t|} =
          {ω : Disorder | massConstant*x < |bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t|} := by
        ext ω
        exact ⟨fun has => has ne ag,fun has _ _ => has⟩
      rw [eq]
      exact measurableSet_lt measurable_const
        (((measurable_bareEnergy Δ 0 s).sub (measurable_bareEnergy Δ 0 t)).abs)
    · simp [ag]
    · simp [ne]
    · simp [ne]

/-- Arbitrary predicates on the finite sufficient-failure mask are measurable. -/
theorem measurable_centers_property (J Δ x : ℝ) (r : ℕ) (P : Region L → Prop) :
    MeasurableSet {ω | P (failureCenters J Δ x L r ω)} := by
  have entry (j : Fin L) : MeasurableSet {ω | j∈failureCenters J Δ x L r ω} := by
    simpa only [failureCenters,Finset.mem_filter,Finset.mem_univ,true_and,Set.compl_ofPred] using
      (measurable_windowPass J Δ x r j).compl
  have fib (F : Region L) : MeasurableSet {ω | failureCenters J Δ x L r ω=F} := by
    have eq : {ω | failureCenters J Δ x L r ω=F} =
        ⋂ j : Fin L, {ω | j∈failureCenters J Δ x L r ω ↔ j∈F} := by ext; simp [Finset.ext_iff]
    rw [eq]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j∈F
    · simpa [hj] using entry j
    · simpa only [hj,iff_false,Set.compl_ofPred] using (entry j).compl
  let good := Finset.univ.filter P
  have eq : {ω | P (failureCenters J Δ x L r ω)} =
      ⋃ F∈good, {ω | failureCenters J Δ x L r ω=F} := by ext; simp [good]
  rw [eq]
  exact MeasurableSet.biUnion good.countable_toSet fun F _ => fib F

/-- In particular the new ledger's exact clear set is measurable. -/
theorem measurable_hulls_property (J Δ x : ℝ) (r g : ℕ) (P : Hulls L → Prop) :
    MeasurableSet {ω | P (failureHulls J Δ x L r g ω)} :=
  measurable_centers_property J Δ x r (fun F =>
    P (F.image (fun j => HeavyTail.blockSites (guardPartition F g) ((guardPartition F g).index j))))

/-- Install the bare diagonal and the real diagonal of each original tail term,
without changing its physical support label. -/
def installedDiagonal (J Δ x : ℝ) (ω : Disorder) : Interaction L (Fin L ⊕ SweptRepairGenerator.Label L) :=
  (Interaction.physical 0 Δ ω 0 L).append (sweepTail J Δ x ω).diagPart

theorem installed_diagonal_data (J Δ x : ℝ) (ω : Disorder)
    (ints : (sweepTail (L:=L) J Δ x ω).Intervals) :
    (installedDiagonal (L:=L) J Δ x ω).RealDiagonal ∧ (installedDiagonal (L:=L) J Δ x ω).Intervals := by
  constructor
  · intro k
    rcases k with j|j
    · exact bare_real_diagonal Δ ω 0 L j
    · exact (sweepTail (L:=L) J Δ x ω).diagPart_real j
  · exact intervals_append (intervals_of_balls (V := Interaction.physical 0 Δ ω 0 L) id (fun _ => 1) (fun _ => rfl))
      ((sweepTail (L:=L) J Δ x ω).part_intervals ints).1

theorem installed_values (J Δ x : ℝ) (ω : Disorder) (s : Config L) :
    ((installedDiagonal J Δ x ω).total s s).re=
      bareEnergy Δ ω 0 L s+((sweepTail J Δ x ω).total s s).re := by
  have bare : (((Interaction.physical 0 Δ ω 0 L).total) s s).re=bareEnergy Δ ω 0 L s := rfl
  rw [installedDiagonal,append_total,diagPart_total]
  simp only [Matrix.add_apply,Complex.add_re,bare,realDiag,diagonal_apply_eq,Complex.ofReal_re]

/-- The response of the installed physical diagonal holds outside the new paid
hulls. The old field theorem transfers by containment, not by equality of ledgers. -/
theorem field_control :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L r g : ℕ),6≤g →
      K*x^2≤1 ∧ FieldControl Δ (failureHulls J Δ x L r g)
        (fun ω s => ((installedDiagonal J Δ x ω).total s s).re) (K*x^2) ∧
      ∀ ω (s : Config L), ((installedDiagonal J Δ x ω).total s s).re=((rotated J Δ x ω) s s).re := by
  obtain ⟨δ,K,hδ,hK,run⟩ := scaled_diagonal_response
  refine ⟨δ,K,hδ,hK,?_⟩
  intro J x hx sm hop Δ L r g hg
  obtain ⟨cap,response,actual⟩ := run hx sm hop Δ L
  have old := response.install_diagonal (by norm_num) (fun ω s => bareEnergy Δ ω 0 L s)
    (measurable_bareEnergy Δ 0) (fun i => measurable_mask_property J Δ x
      (fun A : Region L => ∀ I∈firstFootprints A, ¬NearHull i I))
  refine ⟨cap,⟨?_,?_,?_⟩,?_⟩
  · intro s
    simpa only [installed_values] using old.measurable s
  · intro i
    exact measurable_hulls_property J Δ x r g (fun H => ∀ I∈H, ¬NearHull i I)
  · intro i s ω y z
    dsimp only
    intro cy cz
    let upd := fun v => Function.update ω i.val v
    have clear (v : ℝ) (c : ∀ Q∈failureHulls J Δ x L r g (upd v), ¬NearHull i Q) :
        ∀ I∈firstFootprints (failedMask J Δ x L (upd v)), ¬NearHull i I := by
      intro I mem near
      obtain ⟨Q,hit,sub⟩ := old_footprint_hull J Δ x r g hg (upd v) I mem
      exact c Q hit (mono_near sub near)
    simpa only [installed_values,upd] using old.secant i s ω y z (clear y cy) (clear z cz)
  · intro ω s
    rw [installed_values,actual,Interaction.energy,Interaction.total,Matrix.sum_apply,Complex.re_sum]

end BoundedMBL.SweptRepairClassData
