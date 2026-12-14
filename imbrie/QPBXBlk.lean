import imbrie.QPBXWO

/-! # QPBXBlk · package BLK of the BX ladder

Block-projection and compression lemmas (`commute_of_supp`, `cmp_apply`, `proj_idem`, `resol`,
`norm_cmp_le`) for `QPBXW.proj` and `QPBXW.cmp`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL QPBXW

namespace QPBXBlk

variable {L : ℕ}

/-- `proj {x} z` is the site operator of the rank-one diagonal unit at `x`. -/
theorem proj_single (x : Fin L) (z : Config L) :
    proj {x} z = siteOp x (Matrix.single (z x) (z x) (1 : ℂ)) := by
  ext s t
  simp only [proj, siteOp, Matrix.of_apply, Matrix.diagonal_apply, Agree, Finset.mem_singleton,
    forall_eq]
  by_cases h : ∀ j, j ≠ x → s j = t j
  · simp
    by_cases hs : s = t
    · subst hs
      by_cases hz : s x = z x
      · simp [hz]
      · simp [hz, Ne.symm hz]
    · have : s x ≠ t x := by
        intro hx; apply hs; funext j
        by_cases hj : j = x
        · subst hj; exact hx
        · exact h j hj
      simp [hs]
      by_cases h1 : z x = s x
      · have : z x ≠ t x := fun h2 => this (h1.symm.trans h2)
        simp [this]
      · simp [h1]
  · simp [h]
    have hs : s ≠ t := fun e => h (fun j _ => by rw [e])
    simp [hs]

theorem proj_insert (x : Fin L) (S : Finset (Fin L)) (_hx : x ∉ S) (z : Config L) :
    proj (insert x S) z = proj {x} z * proj S z := by
  simp only [proj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext u
  have : Agree (insert x S) z u ↔ Agree {x} z u ∧ Agree S z u := by
    simp only [Agree, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h; exact ⟨fun y hy => h y (Or.inl hy), fun y hy => h y (Or.inr hy)⟩
    · rintro ⟨h1, h2⟩ y (hy | hy)
      · exact h1 y hy
      · exact h2 y hy
  by_cases h1 : Agree {x} z u <;> by_cases h2 : Agree S z u <;> simp [this, h1, h2]

theorem proj_empty (z : Config L) : proj ∅ z = 1 := by
  simp [proj, Agree, Matrix.diagonal_one]

/-- An operator acting off `S'` commutes with the labels on `S`, `S` disjoint from `S'`. -/
theorem commute_of_supp (S S' : Finset (Fin L)) (z : Config L) (T : Op L)
    (hd : Disjoint S S') (hT : MFI.SupportedOn S' T) : Commute T (proj S z) := by
  have key : ∀ S : Finset (Fin L), Disjoint S S' → Commute T (proj S z) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; rw [proj_empty]; exact Commute.one_right _
    | insert x S hx ih =>
      intro h
      rw [proj_insert x S hx, proj_single]
      refine Commute.mul_right ?_ (ih (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) h))
      have hxS' : x ∉ S' := fun hm => Finset.disjoint_left.mp h (Finset.mem_insert_self _ _) hm
      exact (hT x hxS' _).symm
  exact key S hd

theorem proj_apply (S : Finset (Fin L)) (z u v : Config L) :
    proj S z u v = if u = v then (if Agree S z u then 1 else 0) else 0 := by
  simp [proj, Matrix.diagonal_apply]

theorem cmp_apply (S : Finset (Fin L)) (z z' : Config L) (X : Op L) (u v : Config L) :
    cmp S z z' X u v = (if Agree S z u then 1 else 0) * X u v * (if Agree S z' v then 1 else 0) := by
  simp [QPBXW.cmp, proj]

theorem sum_proj (S : Finset (Fin L)) : ∑ z ∈ labs S, proj S z = 1 := by
  ext u v
  rw [Matrix.sum_apply]
  simp only [proj_apply]
  by_cases huv : u = v
  · subst huv
    simp only [ite_true, Matrix.one_apply_eq]
    let z0 : Config L := fun x => if x ∈ S then u x else 0
    rw [Finset.sum_eq_single z0]
    · simp [z0, Agree]
      intro x hx; simp [hx]
    · intro z hz hne
      rw [ite_eq_right_iff]
      intro hag
      exfalso
      apply hne
      funext x
      have hz' := (Finset.mem_filter.mp hz).2 x
      by_cases hx : x ∈ S
      · simp [z0, hx, hag x hx]
      · simp [z0, hx, hz' hx]
    · intro hn
      exfalso; apply hn
      simp [labs, z0]
      intro x hx; simp [hx]
  · simp [huv, Matrix.one_apply_ne huv]

theorem proj_idem (S : Finset (Fin L)) (z : Config L) : proj S z * proj S z = proj S z := by
  simp only [proj, Matrix.diagonal_mul_diagonal]
  congr 1; funext u; split_ifs <;> simp

theorem resol (S : Finset (Fin L)) (X : Op L) :
    ∑ z ∈ labs S, ∑ z' ∈ labs S, cmp S z z' X = X := by
  have : ∑ z ∈ labs S, ∑ z' ∈ labs S, cmp S z z' X =
      (∑ z ∈ labs S, proj S z) * X * (∑ z' ∈ labs S, proj S z') := by
    simp only [QPBXW.cmp, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [this, sum_proj, one_mul, mul_one]

theorem norm_proj_le (S : Finset (Fin L)) (z : Config L) : ‖proj S z‖ ≤ 1 := by
  unfold proj
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun u => ?_
  split_ifs <;> simp

theorem norm_cmp_le (S : Finset (Fin L)) (z z' : Config L) (X : Op L) :
    ‖cmp S z z' X‖ ≤ ‖X‖ := by
  unfold QPBXW.cmp
  calc ‖proj S z * X * proj S z'‖ ≤ ‖proj S z * X‖ * ‖proj S z'‖ := norm_mul_le _ _
    _ ≤ (‖proj S z‖ * ‖X‖) * 1 := by
        gcongr
        · exact norm_mul_le _ _
        · exact norm_proj_le _ _
    _ ≤ (1 * ‖X‖) * 1 := by gcongr; exact norm_proj_le _ _
    _ = ‖X‖ := by ring

end QPBXBlk
