import imbrie.ext.bounded_mbl.MeasurableCoreBasis
import imbrie.ext.bounded_mbl.SecondIslandRepair

/-! # Measurable ordered island seeds and their exterior field response -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale
variable {L : ℕ}

def activeBlock (T : Region L) (b : Fin (islandPartition T).length) :=
  ∃ j ∈ T, (islandPartition T).index j=b

def blockGate (T : Region L) (J Δ : ℝ) (ω : Disorder) (b : Fin (islandPartition T).length) : Frame L :=
  open Classical in
  let c := islandPartition T
  let h := island_block_data T J Δ ω 0 c (islandPartition_cuts T)
  if activeBlock T b then
    (measurable_controlled_diagonalizer (mobileSites T) (HeavyTail.blockSites c b)).choose
      ⟨islandBlockTerm T J Δ ω 0 c b,h.2.1 b,h.2.2.1 b⟩
  else 1

theorem gate_spec (T : Region L) (J Δ : ℝ) (ω : Disorder) (b : Fin (islandPartition T).length) :
    let c := islandPartition T
    let G := blockGate T J Δ ω b
    ControlledOn (mobileSites T) (HeavyTail.blockSites c b) G.val ∧
      (inEigenbasis G (islandBlockTerm T J Δ ω 0 c b)).IsDiag := by
  classical
  intro c G
  by_cases active : activeBlock T b
  · simpa only [G,blockGate,active,ite_true,c] using
      (measurable_controlled_diagonalizer (mobileSites T) (HeavyTail.blockSites c b)).choose_spec.2
        ⟨_,(island_block_data T J Δ ω 0 c (islandPartition_cuts T)).2.1 b,
          (island_block_data T J Δ ω 0 c (islandPartition_cuts T)).2.2.1 b⟩
  · have empty : T.filter (fun j => c.index j=b)=∅ := Finset.filter_eq_empty_iff.mpr (fun j hj hb => active ⟨j,hj,hb⟩)
    rw [show G=1 by simp [G,blockGate,active]]
    refine ⟨⟨flipsIn_one _,fun _ _ _ => Commute.one_right _⟩,?_⟩
    simp only [inEigenbasis,OneMemClass.coe_one,one_mul,star_one,mul_one,islandBlockTerm,empty,
      Finset.sum_empty,add_zero,boxHam_zero_diagonal,WeakLink.blockOp_diagonal]
    exact isDiag_diagonal _

theorem gate_measurable (T : Region L) (J Δ : ℝ) (b : Fin (islandPartition T).length) :
    Measurable (fun ω => blockGate T J Δ ω b) := by
  classical
  let c := islandPartition T
  have mh : Measurable (fun ω : Disorder => islandBlockTerm T J Δ ω 0 c b) := by
    apply Measurable.of_eval_matrix; intro s t
    simp only [islandBlockTerm,Matrix.add_apply]
    apply Measurable.add _ measurable_const
    change Measurable (fun ω => ∏ a, Function.update (fun t => (1 : Op (c.blocksFun t))) b (boxHam 0 Δ ω _ _) a
      (WeakLink.blockRes c a s) (WeakLink.blockRes c a t))
    apply Finset.measurable_prod; intro a _
    by_cases eq : a=b
    · subst a; simp only [Function.update_self]
      exact measurable_sweep_entry (fun _ => id) (fun _ => 0) 0 Δ _ 0 _ _
    · simp only [Function.update_of_ne eq]; exact measurable_const
  by_cases active : activeBlock T b
  · simp only [blockGate,active,ite_true]
    exact (measurable_controlled_diagonalizer _ _).choose_spec.1.comp mh.subtype_mk
  · simp only [blockGate,active,ite_false]; exact measurable_const

def islandGateList (T : Region L) (J Δ : ℝ) (ω : Disorder) : List (Frame L) :=
  (List.finRange (islandPartition T).length).map (blockGate T J Δ ω)

def islandFrame (T : Region L) (J Δ : ℝ) (ω : Disorder) : Frame L := (islandGateList T J Δ ω).prod

theorem islandFrame_spec (T : Region L) (J Δ : ℝ) (ω : Disorder) :
    let c := islandPartition T
    let S := islandFrame T J Δ ω
    (inEigenbasis S (partialHam J Δ ω 0 T)).IsDiag ∧
    (∀ Z, BlockClosed c Z → ∀ X, MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis S X)) ∧
    FlipsIn (mobileSites T) S.val := by
  intro c S
  obtain ⟨eq,ha,_,hd,fixed⟩ := island_block_data T J Δ ω 0 c (islandPartition_cuts T)
  rw [eq]
  exact rotate_block_product c _ _ _ ha hd fixed _ (fun b => (gate_spec T J Δ ω b).1)
    (fun b => (gate_spec T J Δ ω b).2)

theorem islandFrame_measurable (T : Region L) (J Δ : ℝ) : Measurable (islandFrame T J Δ) := by
  let c := islandPartition T
  have aux (l : List (Fin c.length)) : Measurable fun ω => (l.map (blockGate T J Δ ω)).prod := by
    induction l with
    | nil => exact measurable_const
    | cons a l ih => exact (gate_measurable T J Δ a).mul ih
  exact aux _

private theorem clear_off (J Δ g : ℝ) (i : Fin L) (ω : Disorder)
    (clear : ∀ I ∈ firstFootprints (failedMask J Δ g L ω), ¬NearHull i I)
    (j : Fin L) (hj : j ∈ failedMask J Δ g L ω) : i ∉ ball j 6 := by
  intro near
  exact clear _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hj,rfl⟩)) ⟨i,near,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_add_right ..,Nat.le_add_right ..⟩⟩

/-- With the first mask fixed, every selected dimer gate reads only fields
in its own guarded block. A clear one-field change leaves the entire gate
list unchanged, including its ordering. -/
theorem isolated_gate_list_clear (J Δ g : ℝ) (i : Fin L) (ω : Disorder) (x y : ℝ)
    (hx : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val x)), ¬NearHull i I)
    (hy : ∀ I ∈ firstFootprints (failedMask J Δ g L (Function.update ω i.val y)), ¬NearHull i I) :
    let atF := fun z => Function.update ω i.val z
    let gates := fun z => islandGateList (isolatedDimers (failedMask J Δ g L (atF z))) J Δ (atF z)
    gates x=gates y := by
  classical
  intro atF gates
  let F := failedMask J Δ g L (atF x)
  let T := isolatedDimers F
  let c := islandPartition T
  have mask := failedMask_eq_on_clear J Δ g i ω x y hx hy
  change islandGateList _ J Δ (atF x)=islandGateList _ J Δ (atF y)
  rw [← mask]
  apply List.map_congr_left; intro b _
  by_cases active : activeBlock T b
  · obtain ⟨j,hj,idx⟩ := active
    have len := separated_dimer_blocks T (fun u hu v hv => (Finset.mem_filter.mp hu).2 v (Finset.mem_filter.mp hv).1)
    have far : i ∉ ball j 6 := clear_off J Δ g i _ hx j (Finset.mem_filter.mp hj).1
    have outside (k : Fin (c.blocksFun b)) : c.sizeUpTo b+k.val ≠ i.val := by
      intro eq
      have jj := (HeavyTail.index_eq_iff c b j).mp idx
      have ll : c.blocksFun b≤4 := len b
      have kk := k.isLt
      apply far
      simp [ball]; omega
    have h := show boxHam 0 Δ (atF x) (0+c.sizeUpTo b) (c.blocksFun b)=
        boxHam 0 Δ (atF y) (0+c.sizeUpTo b) (c.blocksFun b) by
      unfold boxHam chainHam; apply Finset.sum_congr rfl; intro k _
      simp [atF,Function.update_of_ne (outside k)]
    have op : islandBlockTerm T J Δ (atF x) 0 c b=islandBlockTerm T J Δ (atF y) 0 c b := by simp only [islandBlockTerm,h]
    have act : activeBlock T b := ⟨j,hj,idx⟩
    change blockGate T J Δ (atF x) b=blockGate T J Δ (atF y) b
    simp only [blockGate,act,ite_true]
    exact congrArg (measurable_controlled_diagonalizer (mobileSites T) (HeavyTail.blockSites c b)).choose (Subtype.ext op)
  · change blockGate T J Δ (atF x) b=blockGate T J Δ (atF y) b
    simp [blockGate,active]

end BoundedMBL
