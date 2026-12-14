import imbrie.ext.bounded_mbl.SweptRepairFrozenRotation
import imbrie.ext.bounded_mbl.OrbitalRemoteRepair

/-! # Norm and support of projections onto pivot transitions -/

open MBL MBL.Imbrie Matrix BoundedRG.Jacobi
open scoped Matrix.Norms.L2Operator Classical
noncomputable section
namespace BoundedMBL.SweptRepairPivotProjection
open Interaction FreeRotation SweptRepairFrozenRotation
variable {L : ℕ}

/-- Retaining specified matrix entries is complex linear. -/
def mask (P : Config L → Config L → Prop) : Op L →ₗ[ℂ] Op L where
  toFun X := Matrix.of fun s t => if P s t then X s t else 0
  map_add' X Y := by ext s t; by_cases h : P s t <;> simp [h]
  map_smul' c X := by ext s t; by_cases h : P s t <;> simp [h]

@[simp] theorem mask_apply (P : Config L → Config L → Prop) (X : Op L) (s t : Config L) :
    mask P X s t=if P s t then X s t else 0 := rfl

abbrev single (i : Fin L) (F : Finset (Fin L)) := mask (pivotPairs F i)
abbrev either (i : Fin L) (F G : Finset (Fin L)) :=
  mask (fun s t => pivotPairs F i s t ∨ pivotPairs G i s t)

theorem single_eq (i : Fin L) (F : Finset (Fin L)) (X : Op L) :
    single i F X=dephase Fᶜ X-dephase (insert i Fᶜ) X := by
  ext s t
  by_cases hi : s i=t i <;> by_cases h : ∀ j∉F,s j=t j <;>
    simp [single,pivotPairs,dephase,hi,h]

theorem single_norm (i : Fin L) (F : Finset (Fin L)) (X : Op L) :
    ‖single i F X‖≤2*‖X‖ := by
  rw [single_eq,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (dephase_norm ..) (dephase_norm ..))

theorem single_supported (i : Fin L) (F : Finset (Fin L)) {W : Finset (Fin L)} {X : Op L}
    (loc : MFI.SupportedOn W X) : MFI.SupportedOn W (single i F X) := by
  rw [single_eq]; exact (supported_dephase loc).sub (supported_dephase loc)

theorem single_diag (i : Fin L) (F : Finset (Fin L)) (X : Op L) (s : Config L) :
    single i F X s s=0 := by simp [single,pivotPairs]

theorem single_freeze (i : Fin L) (F W : Finset (Fin L)) (X : Op L) :
    single i F (freeze W 0 X)=freeze W 0 (single i F X) := by
  rw [single_eq,single_eq,freeze_sub,dephase_freeze,dephase_freeze]

theorem pivot_inter (i : Fin L) (F G : Finset (Fin L)) (s t : Config L) :
    pivotPairs (F∩G) i s t ↔ pivotPairs F i s t ∧ pivotPairs G i s t := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun j hj => h.2 j (fun m => hj (Finset.mem_inter.mp m).1)⟩,
      ⟨h.1,fun j hj => h.2 j (fun m => hj (Finset.mem_inter.mp m).2)⟩⟩
  · rintro ⟨hf,hg⟩
    refine ⟨hf.1,fun j hj => ?_⟩
    by_cases h : j∈F
    · exact hg.2 j (fun k => hj (Finset.mem_inter.mpr ⟨h,k⟩))
    · exact hf.2 j h

theorem either_eq (i : Fin L) (F G : Finset (Fin L)) (X : Op L) :
    either i F G X=single i F X+single i G X-single i (F∩G) X := by
  ext s t
  by_cases hf : pivotPairs F i s t <;> by_cases hg : pivotPairs G i s t <;>
    simp [either,single,pivot_inter,hf,hg]

theorem either_norm (i : Fin L) (F G : Finset (Fin L)) (X : Op L) :
    ‖either i F G X‖≤6*‖X‖ := by
  rw [either_eq]
  refine (norm_sub_le ..).trans ?_
  linarith only [norm_add_le (single i F X) (single i G X),single_norm i F X,
    single_norm i G X,single_norm i (F∩G) X]

theorem either_supported (i : Fin L) (F G : Finset (Fin L)) {W : Finset (Fin L)} {X : Op L}
    (loc : MFI.SupportedOn W X) : MFI.SupportedOn W (either i F G X) := by
  rw [either_eq]
  intro j hj Q
  exact (((single_supported i F loc) j hj Q).add_right ((single_supported i G loc) j hj Q)).sub_right
    ((single_supported i (F∩G) loc) j hj Q)

theorem either_diag (i : Fin L) (F G : Finset (Fin L)) (X : Op L) (s : Config L) :
    either i F G X s s=0 := by simp [either,pivotPairs]

theorem either_freeze (i : Fin L) (F G W : Finset (Fin L)) (X : Op L) :
    either i F G (freeze W 0 X)=freeze W 0 (either i F G X) := by
  have add (A B : Op L) : freeze W 0 (A+B)=freeze W 0 A+freeze W 0 B := by
    ext s t; simp only [freeze_apply,Matrix.add_apply]; split_ifs <;> simp
  simp only [either_eq,single_freeze,freeze_sub,add]

/-- Assign a transition to its least differing site by restricting the permissible flip set. -/
theorem least_pivot (i : Fin L) (F : Finset (Fin L)) (s t : Config L) :
    pivotPairs (F.filter fun j => i≤j) i s t ↔ pivotPairs F i s t ∧ ∀ j < i,s j=t j := by
  constructor
  · intro h
    refine ⟨⟨h.1,fun j hj => h.2 j (by simp [hj])⟩,fun j hj => h.2 j ?_⟩
    simp [not_le.mpr hj]
  · rintro ⟨h,early⟩
    refine ⟨h.1,fun j hj => ?_⟩
    by_cases mem : j∈F
    · exact early j (lt_of_not_ge fun ge => hj (Finset.mem_filter.mpr ⟨mem,ge⟩))
    · exact h.2 j mem

theorem mask_zero_of_misses {P : Config L → Config L → Prop} (i : Fin L)
    (pivot : ∀ s t,P s t → s i≠t i) {W : Finset (Fin L)} {X : Op L}
    (loc : MFI.SupportedOn W X) (out : i∉W) : mask P X=0 := by
  ext s t
  by_cases h : P s t
  · simp [h,HeavyTail.apply_eq_zero_of_commute_z _ i (loc i out (pauli 2)).symm s t (pivot s t h)]
  · simp [h]

theorem mask_total {ι : Type*} [Fintype ι] (E : Interaction L ι) {P : Config L → Config L → Prop}
    (i : Fin L) (pivot : ∀ s t,P s t → s i≠t i) :
    mask P E.total = ∑ k,if i∈E.region k then mask P (E.term k) else 0 := by
  rw [total,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i∈E.region k <;> simp [h,mask_zero_of_misses i pivot (E.supported k)]

theorem mask_total_norm {ι : Type*} [Fintype ι] (E : Interaction L ι) {P : Config L → Config L → Prop}
    (i : Fin L) (pivot : ∀ s t,P s t → s i≠t i) {b c : ℝ} (hc : 0≤c)
    (bound : E.Bounded 0 b) (price : ∀ X,‖mask P X‖≤c*‖X‖) : ‖mask P E.total‖≤c*b := by
  rw [mask_total E i pivot]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
    (show (∑ k,c*(if i∈E.region k then E.weight 0 k else 0)) ≤ c*b by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (bound i) hc))
  by_cases h : i∈E.region k
  · simpa [h,weight] using price (E.term k)
  · simp [h]

theorem single_total_norm {ι : Type*} [Fintype ι] (E : Interaction L ι) {b : ℝ}
    (bound : E.Bounded 0 b) (i : Fin L) (F : Finset (Fin L)) : ‖single i F E.total‖≤2*b :=
  mask_total_norm E i (fun _ _ h => h.1) (by norm_num) bound (single_norm i F)

theorem either_total_norm {ι : Type*} [Fintype ι] (E : Interaction L ι) {b : ℝ}
    (bound : E.Bounded 0 b) (i : Fin L) (F G : Finset (Fin L)) : ‖either i F G E.total‖≤6*b :=
  mask_total_norm E i (fun _ _ h => h.elim (fun f => f.1) (fun g => g.1)) (by norm_num) bound (either_norm i F G)

/-- The frozen and unfrozen channels have the same site-mass budget. -/
theorem frozen_either_total_norm {ι : Type*} [Fintype ι] (E : Interaction L ι) {b : ℝ}
    (bound : E.Bounded 0 b) (i : Fin L) (F G W : Finset (Fin L)) :
    ‖either i F G (freeze W 0 E.total)‖≤6*b := by
  rw [either_freeze]
  exact (norm_freeze ..).trans (either_total_norm E bound i F G)

theorem frozen_single_total_norm {ι : Type*} [Fintype ι] (E : Interaction L ι) {b : ℝ}
    (bound : E.Bounded 0 b) (i : Fin L) (F W : Finset (Fin L)) :
    ‖single i F (freeze W 0 E.total)‖≤2*b := by
  rw [single_freeze]
  exact (norm_freeze ..).trans (single_total_norm E bound i F)

end BoundedMBL.SweptRepairPivotProjection
