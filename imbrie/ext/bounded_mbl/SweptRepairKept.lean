import imbrie.ext.bounded_mbl.SweptRepairGenerator
import imbrie.ext.bounded_mbl.BlockFrame
import imbrie.ext.bounded_mbl.OrbitalBlockRepair
import imbrie.ext.bounded_mbl.SecondIslands

/-! # The kept physical terms of the accepted second sweep -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator Classical

noncomputable section
namespace BoundedMBL.SweptRepairKept
open Multiscale Interaction PhysicalRatioLookahead SweptRepairTermPass SweptRepairGenerator
open FreeRotation (preservesExterior dephase_rotate)

variable {L : ℕ}

/-- The exact island frame which precedes the accepted generator. -/
def repairFrame (J Δ x : ℝ) (ω : Disorder) : Frame L :=
  let A := failedMask J Δ x L ω
  let c := islandPartition A
  LocalChargeRepair.frame A c (islandPartition_cuts A) J Δ (fun j => ω j.val)

private theorem preserves (J Δ x : ℝ) (ω : Disorder) :
    PreservesBlocks (islandPartition (failedMask J Δ x L ω)) (repairFrame J Δ x ω : Frame L) :=
  (LocalChargeRepair.frame_spec _ _ (islandPartition_cuts _) J Δ (fun j => ω j.val)).2.1

private theorem motion_outside {J Δ x : ℝ} {ω : Disorder} {a : Fin L} {r : ℕ}
    (clear : Disjoint (failedMask J Δ x L ω) (ball a (r+4))) {S : Region L} (inside : S⊆ball a r) :
    preservesExterior Sᶜ (repairFrame (L:=L) J Δ x ω : Op L) := by
  intro s t nz i out
  by_contra flip
  have hi : i∈S := by simpa using out
  have near := inside hi
  have fl := (LocalChargeRepair.frame_spec (failedMask J Δ x L ω) _ (islandPartition_cuts _)
    J Δ (fun j => ω j.val)).2.2.1
  apply nz (fl s t ⟨i,?_,flip⟩)
  intro live
  obtain ⟨k,hk,_,edge⟩ := (Finset.mem_filter.mp live).2
  apply Finset.disjoint_left.mp clear hk
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near ⊢
  rcases edge with rfl|edge <;> omega

private theorem dephase_supported_realDiag {S : Region L} {X : Op L}
    (loc : MFI.SupportedOn S X) (herm : X.IsHermitian) : dephase S X=realDiag X := by
  ext s t
  by_cases eq : s=t
  · subst t
    have diag : ((X s s).re : ℂ)=X s s := herm.coe_re_apply_self s
    simp [dephase,realDiag,diag]
  · rw [realDiag,diagonal_apply_ne _ eq]
    by_cases same : ∀ i∈S,s i=t i
    · obtain ⟨i,flip⟩ := Function.ne_iff.mp eq
      have out : i∉S := fun hi => flip (same i hi)
      rw [dephase,Matrix.of_apply,ite_eq_left same]
      exact HeavyTail.apply_eq_zero_of_commute_z X i (loc i out (pauli 2)).symm s t flip
    · simp [dephase,same]

private theorem raw_realDiag_fixed (J Δ x : ℝ) (ω : Disorder) (k : Label L)
    (fix : preservesExterior ((sweepTail J Δ x ω).region k)ᶜ (repairFrame (L:=L) J Δ x ω : Op L)) :
    inEigenbasis (repairFrame J Δ x ω) (realDiag ((sweepTail J Δ x ω).term k)) =
      realDiag ((sweepTail J Δ x ω).term k) := by
  let U := repairFrame (L:=L) J Δ x ω
  let R := sweepTail (L:=L) J Δ x ω
  have comm : Commute (U : Op L) (realDiag (R.term k)) := by
    ext s t
    rw [realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases z : (U : Op L) s t=0
    · simp [z]
    · rw [R.diagonal_entry_congr k s t (fun i hi => fix s t z i (Finset.notMem_compl.mpr hi)),mul_comm]
  change inEigenbasis U (realDiag (R.term k))=realDiag (R.term k)
  rw [inEigenbasis,comm.eq,Matrix.mul_assoc,
    show (U : Op L)*star (U : Op L)=1 from Unitary.coe_mul_star_self U,mul_one]

/-- Dephasing a transported term on an accepted window gives the original
real diagonal. This allows an exact pullback of the off-diagonal numerator. -/
theorem clear_realDiag (J Δ x : ℝ) (ω : Disorder) (a : Fin L) (r : ℕ)
    (clear : Disjoint (failedMask J Δ x L ω) (ball a (r+4))) (k : Label L)
    (inside : (sweepTail J Δ x ω).region k⊆ball a r) :
    realDiag ((repairedTail J Δ x ω).term k)=realDiag ((sweepTail J Δ x ω).term k) := by
  let U := repairFrame (L:=L) J Δ x ω
  let R := sweepTail (L:=L) J Δ x ω
  let S := R.region k
  let X := R.term k
  let Y := (repairedTail J Δ x ω).term k
  have fix := motion_outside clear inside
  have reg : (repairedTail J Δ x ω).region k=S := closure_eq_of_clear J Δ x ω a r clear S inside
  have sy : MFI.SupportedOn S Y := reg ▸ (repairedTail J Δ x ω).supported k
  change realDiag Y=realDiag X
  rw [← dephase_supported_realDiag sy (repairedTail_hermitian J Δ x ω k)]
  change dephase S (inEigenbasis U X)=_
  have eq := dephase_rotate Sᶜ U fix X
  rw [compl_compl] at eq
  rw [eq,dephase_supported_realDiag (R.supported k) (sweepTail_hermitian J Δ x ω k)]
  exact raw_realDiag_fixed J Δ x ω k fix

/-- The termwise source selected directly in the original spin coordinates. -/
def rawAccepted (J Δ x : ℝ) (r : ℕ) (ω : Disorder) : Interaction L (Label L) :=
  (sweepTail J Δ x ω).offPart.select (accepted J Δ x r ω)

private theorem source_closed (J Δ x : ℝ) (r : ℕ) (ω : Disorder) (k : Label L)
    (nz : (source J Δ x r ω).term k≠0) :
    BlockClosed (islandPartition (failedMask J Δ x L ω)) ((source J Δ x r ω).region k) := by
  have yes : accepted J Δ x r ω k := by
    by_contra fail
    exact nz (by simp [source,fail])
  obtain ⟨_,a,inside,clear,_⟩ := yes
  change BlockClosed _ ((sweepTail J Δ x ω).region k)
  rw [← closure_eq_of_clear J Δ x ω a r clear _ inside]
  exact closure_closed _ _

/-- Pull the actual accepted source back to the original spin coordinates. -/
def pulledSource (J Δ x : ℝ) (r : ℕ) (ω : Disorder) : Interaction L (Label L) :=
  pullInteraction (source J Δ x r ω) (islandPartition (failedMask J Δ x L ω))
    (repairFrame J Δ x ω) (preserves J Δ x ω) (source_closed J Δ x r ω)

theorem conjugated_source (J Δ x : ℝ) (r : ℕ) (ω : Disorder) (k : Label L) :
    (source J Δ x r ω).term k = inEigenbasis (repairFrame J Δ x ω) ((rawAccepted J Δ x r ω).term k) := by
  by_cases yes : accepted J Δ x r ω k
  · have data := yes
    obtain ⟨_,a,inside,clear,_⟩ := data
    have eq := clear_realDiag J Δ x ω a r clear k inside
    simp only [source,rawAccepted,select,yes,ite_true]
    change (repairedTail J Δ x ω).term k-realDiag ((repairedTail J Δ x ω).term k) =
      inEigenbasis (repairFrame J Δ x ω) ((sweepTail J Δ x ω).term k-realDiag ((sweepTail J Δ x ω).term k))
    rw [inEigenbasis_sub,eq,raw_realDiag_fixed J Δ x ω k (motion_outside clear inside)]
    rfl
  · simp [source,rawAccepted,select,yes,inEigenbasis]

/-- Inverse conjugation removes exactly the accepted original off-diagonal
term, with its original support label. -/
theorem pulled_source_term (J Δ x : ℝ) (r : ℕ) (ω : Disorder) (k : Label L) :
    (pulledSource J Δ x r ω).term k = (rawAccepted J Δ x r ω).term k := by
  let U := repairFrame (L:=L) J Δ x ω
  let X := (rawAccepted J Δ x r ω).term k
  change inEigenbasis U⁻¹ ((source J Δ x r ω).term k)=X
  rw [conjugated_source]
  change star (U:Op L)*((U:Op L)*X*star (U:Op L))*star (star (U:Op L))=X
  rw [star_star,← Matrix.mul_assoc (star (U:Op L)) ((U:Op L)*X) (star (U:Op L)),
    ← Matrix.mul_assoc (star (U:Op L)) (U:Op L) X,Unitary.coe_star_mul_self,one_mul,
    Matrix.mul_assoc,Unitary.coe_star_mul_self,mul_one]

/-- The sufficient all-label test used by the actual accepted generator. -/
def windowPass (J Δ x : ℝ) (r : ℕ) (ω : Disorder) (a : Fin L) : Prop :=
  Disjoint (failedMask J Δ x L ω) (ball a (r+4)) ∧
    ∀ s t : Config L, s≠t → (∀ j∉ball a r,s j=t j) →
      massConstant*x < |bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t|

/-- The marks correspond to failure of the sufficient gate, including dirty
windows as well as close bare gaps. -/
def failureCenters (J Δ x : ℝ) (L r : ℕ) (ω : Disorder) : Region L :=
  Finset.univ.filter fun a => ¬ windowPass J Δ x r ω a

def failureHulls (J Δ x : ℝ) (L r g : ℕ) (ω : Disorder) : Hulls L :=
  let F := failureCenters J Δ x L r ω
  let c := guardPartition F g
  F.image (fun a => HeavyTail.blockSites c (c.index a))

/-- Original off-diagonal terms which the sufficient gate leaves behind. -/
def rejected (J Δ x : ℝ) (r : ℕ) (ω : Disorder) : Interaction L (Label L) :=
  (sweepTail J Δ x ω).offPart.select (fun k => ¬ accepted J Δ x r ω k)

def shortRejected (J Δ x : ℝ) (r : ℕ) (ω : Disorder) : Interaction L (Label L) :=
  (rejected J Δ x r ω).short (r+1)

def longRejected (J Δ x : ℝ) (r : ℕ) (ω : Disorder) : Interaction L (Label L) :=
  (rejected J Δ x r ω).long (r+1)

/-- The exact kept physical tail after source cancellation. The diagonal and
both rejected interactions retain their original support labels. -/
theorem kept_split (J Δ x : ℝ) (r : ℕ) (ω : Disorder) :
    let R := sweepTail (L:=L) J Δ x ω
    R.total-(pulledSource J Δ x r ω).total =
      R.diagPart.total+(shortRejected J Δ x r ω).total+(longRejected J Δ x r ω).total := by
  intro R
  have eq : R.total-(pulledSource J Δ x r ω).total = R.diagPart.total+(rejected J Δ x r ω).total := by
    simp only [Interaction.total,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [pulled_source_term]
    by_cases yes : accepted J Δ x r ω k
    · simp only [rawAccepted,rejected,select,yes,ite_true,not_true_eq_false,ite_false,add_zero]
      change R.term k-(R.term k-realDiag (R.term k))=realDiag (R.term k)
      abel
    · simp only [rawAccepted,rejected,select,yes,ite_false,not_false_eq_true,ite_true,sub_zero]
      change R.term k=realDiag (R.term k)+(R.term k-realDiag (R.term k))
      abel
  rw [eq,split_total (rejected J Δ x r ω) (r+1)]
  exact (add_assoc ..).symm

/-- The long rejected portion spends half the available exponential weight.
This estimate retains the actual original source mass and gains `exp(-r/2)`. -/
theorem long_rejected_bound (J Δ x : ℝ) (r : ℕ) (ω : Disorder) {b : ℝ} (hb : 0≤b)
    (mass : (sweepTail (L:=L) J Δ x ω).Bounded 1 b) :
    (longRejected (L:=L) J Δ x r ω).Bounded (1/2) (Real.exp (-(r:ℝ)/2)*(2*b)) := by
  have kept : (rejected (L:=L) J Δ x r ω).Bounded 1 (2*b) :=
    bounded_select _ (Interaction.offPart_bound _ mass)
  have long := long_bounded (μ:=1/2) (by norm_num : (1/2:ℝ)≤1) kept (r+1)
  intro i
  exact (long i).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by push_cast; linarith)) (by positivity))

/-- The short rejected portion stays within its original sitewise mass budget. -/
theorem short_rejected_bound (J Δ x : ℝ) (r : ℕ) (ω : Disorder) {μ b : ℝ}
    (mass : (sweepTail (L:=L) J Δ x ω).Bounded μ b) :
    (shortRejected (L:=L) J Δ x r ω).Bounded μ (2*b) :=
  bounded_select _ (bounded_select _ (Interaction.offPart_bound _ mass))

/-- The diagonal part retains the original sitewise bound at any weight. -/
theorem diagonal_bound (J Δ x : ℝ) (ω : Disorder) {μ b : ℝ}
    (mass : (sweepTail (L:=L) J Δ x ω).Bounded μ b) :
    (sweepTail (L:=L) J Δ x ω).diagPart.Bounded μ b := by
  let R := sweepTail (L:=L) J Δ x ω
  intro i
  refine (Finset.sum_le_sum (fun k _ => ?_)).trans (mass i)
  by_cases hit : i∈R.region k
  · simpa only [Interaction.diagPart,weight,R,hit,ite_true] using
      mul_le_mul_of_nonneg_left (norm_realDiag (R.term k)) (Real.exp_pos (μ*(R.region k).card)).le
  · simp [Interaction.diagPart,R,hit]

/-- All three pieces carry the original interval geometries. -/
theorem kept_intervals (J Δ x : ℝ) (r : ℕ) (ω : Disorder)
    (ints : (sweepTail (L:=L) J Δ x ω).Intervals) :
    (sweepTail (L:=L) J Δ x ω).diagPart.Intervals ∧
    (shortRejected (L:=L) J Δ x r ω).Intervals ∧ (longRejected (L:=L) J Δ x r ω).Intervals := by
  have part := (sweepTail (L:=L) J Δ x ω).part_intervals ints
  have keep : (rejected (L:=L) J Δ x r ω).Intervals := intervals_select part.2 _
  exact ⟨part.1,intervals_select keep _,intervals_select keep _⟩

private theorem interval_ball {S : Region L} {a : Fin L} (ha : a∈S) {r : ℕ} (size : S.card≤r)
    (ints : ∀ j∈S, ∀ k∈S, Finset.Icc j k ⊆ S) : S⊆ball a r := by
  intro j hj
  have aj := Finset.card_le_card (ints a ha j hj)
  have ja := Finset.card_le_card (ints j hj a ha)
  rw [Fin.card_Icc] at aj ja
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> omega

private theorem off_nonempty (J Δ x : ℝ) (ω : Disorder) (k : Label L)
    (nz : (sweepTail J Δ x ω).offPart.term k≠0) : ((sweepTail J Δ x ω).region k).Nonempty := by
  let R := sweepTail (L:=L) J Δ x ω
  by_contra n
  have h := dephase_supported_realDiag (R.supported k) (sweepTail_hermitian J Δ x ω k)
  have eq : R.region k=∅ := Finset.not_nonempty_iff_eq_empty.mp n
  rw [eq] at h
  have fixed : dephase ∅ (R.term k)=R.term k := by ext s t; simp [dephase]
  rw [fixed] at h
  exact nz (sub_eq_zero.mpr h)

/-- Each nonzero short rejected term has an anchor in a failed sufficient
window, and its original interval is contained in that center's guarded hull. -/
theorem short_rejected_hull (J Δ x : ℝ) (r g : ℕ) (hg : r≤g) (ω : Disorder)
    (ints : (sweepTail (L:=L) J Δ x ω).Intervals) (k : Label L)
    (nz : (shortRejected J Δ x r ω).term k≠0) :
    ∃ I∈failureHulls J Δ x L r g ω, (shortRejected J Δ x r ω).region k⊆I := by
  let R := sweepTail (L:=L) J Δ x ω
  let S := R.region k
  have off : R.offPart.term k≠0 := by
    intro z
    exact nz (by simp [shortRejected,rejected,short,select,R,z])
  have raw : R.term k≠0 := by
    intro z
    exact off (by simp [Interaction.offPart,Interaction.difference,Interaction.diagPart,realDiag,z])
  have size : S.card≤r := by
    by_contra! h
    have le : ¬S.card<r+1 := by omega
    apply nz
    change (if S.card<r+1 then (rejected J Δ x r ω).term k else 0)=0
    rw [ite_eq_right le]
  have no : ¬accepted J Δ x r ω k := by
    intro yes
    exact nz (by simp [shortRejected,rejected,short,select,yes])
  have ne : S.Nonempty := off_nonempty J Δ x ω k off
  obtain ⟨a,ha⟩ := ne
  have fit : S⊆ball a r := interval_ball ha size (ints k raw)
  let F := failureCenters J Δ x L r ω
  have fail : a∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun pass => no ⟨⟨a,ha⟩,a,fit,pass⟩⟩
  let c := guardPartition F g
  refine ⟨HeavyTail.blockSites c (c.index a),Finset.mem_image_of_mem _ fail,?_⟩
  intro j hj
  have near : j∈ball a g := by
    have near := fit hj
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near ⊢
    constructor <;> omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,guard_inside F g fail j near a (by simp [ball])⟩

/-- For the actual small-hopping sweep, the kept terms have the stated
physical mass budgets and the only short off-diagonal terms are reserved
inside the failure hulls. -/
theorem physical_kept :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ}, 0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L r g : ℕ), r≤g → ∀ ω : Disorder,
      let R := sweepTail (L:=L) J Δ x ω
      let D := R.diagPart
      let C := shortRejected (L:=L) J Δ x r ω
      let E := longRejected (L:=L) J Δ x r ω
      let b := massConstant*x^3
      R.total-(pulledSource J Δ x r ω).total=D.total+C.total+E.total ∧ D.RealDiagonal ∧
        D.Intervals ∧ C.Intervals ∧ E.Intervals ∧
        D.Bounded 1 b ∧ C.Bounded 1 (2*b) ∧ E.Bounded (1/2) (Real.exp (-(r:ℝ)/2)*(2*b)) ∧
        ∀ k, C.term k≠0 → ∃ I∈failureHulls J Δ x L r g ω, C.region k⊆I := by
  obtain ⟨δ,hδ,run⟩ := scaled_remainder
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L r g hg ω R D C E b
  obtain ⟨_,ints,mass⟩ := run hx sm hop Δ L ω
  obtain ⟨di,ci,ei⟩ := kept_intervals J Δ x r ω ints
  have bp : 0≤b := mul_nonneg massConstant_pos.le (pow_nonneg hx.le 3)
  exact ⟨kept_split J Δ x r ω,R.diagPart_real,di,ci,ei,
    diagonal_bound J Δ x ω mass,short_rejected_bound J Δ x r ω mass,long_rejected_bound J Δ x r ω bp mass,
    fun k nz => short_rejected_hull J Δ x r g hg ω ints k nz⟩

end BoundedMBL.SweptRepairKept
