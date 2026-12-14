import imbrie.QPBXWO

/-! # QPBXCarry · package CARRY of the BX ladder

`QPBXW.CarryStmt`: the step's `T = ∏ T_{c'}` commutes with `proj S z` when every cell meeting `S`
has `T c' = 1`. The commutation lemma for operators supported off `S` is proved locally. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPBXW

namespace QPBXCarry

/-- An operator supported on `W` has no entry between configurations differing off `W`. -/
theorem entry_eq_zero {L : ℕ} {W : Finset (Fin L)} {A : Op L} (hA : MFI.SupportedOn W A)
    (j : Fin L) (hj : j ∉ W) (u v : Config L) (h : u j ≠ v j) : A u v = 0 := by
  have hc := hA j hj (Matrix.single (u j) (u j) (1 : ℂ))
  have := congrArg (fun M : Op L => M u v) hc.eq
  simp only [MFI.siteOp_mul_apply, MFI.mul_siteOp_apply] at this
  have h1 : ∀ b : Fin 2, (Matrix.single (u j) (u j) (1 : ℂ)) (u j) b * A (Function.update u j b) v
      = if b = u j then A u v else 0 := by
    intro b
    by_cases hb : b = u j
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  have h2 : ∀ b : Fin 2, A u (Function.update v j b) * (Matrix.single (u j) (u j) (1 : ℂ)) b (v j)
      = 0 := by
    intro b
    by_cases hb : b = u j
    · subst hb; simp [h]
    · simp [Ne.symm hb]
  simp only [h1, h2] at this
  simpa using this

theorem commute_proj {L : ℕ} {W S : Finset (Fin L)} {A : Op L} (hA : MFI.SupportedOn W A)
    (hd : Disjoint W S) (z : Config L) : Commute A (proj S z) := by
  show A * proj S z = proj S z * A
  ext u v
  simp only [proj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : A u v = 0
  · simp [h0]
  · have hag : ∀ j ∈ S, u j = v j := fun j hj => by
      by_contra hne
      exact h0 (entry_eq_zero hA j (Finset.disjoint_right.1 hd hj) u v hne)
    have : Agree S z u ↔ Agree S z v := by
      constructor <;> intro h j hj
      · rw [← hag j hj]; exact h j hj
      · rw [hag j hj]; exact h j hj
    by_cases hu : Agree S z u
    · simp [hu, this.1 hu]
    · simp [hu, mt this.2 hu]

theorem coe_prod {L : ℕ} (l : List (Matrix.unitaryGroup (Config L) ℂ)) :
    ((l.prod : Matrix.unitaryGroup (Config L) ℂ) : Op L) = (l.map fun x : Matrix.unitaryGroup (Config L) ℂ => (x : Op L)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem hCarry : QPBXW.CarryStmt := by
  intro L Z g hg S z h
  have hT : (g.Tall : Op L) = ((List.ofFn fun c' => g.T c').map
      fun x : Matrix.unitaryGroup (Config L) ℂ => (x : Op L)).prod := by
    rw [← coe_prod]; simp [StrongData.Tall, BHComponents.gates, PX.Partition.parts, List.map_ofFn]
    rfl
  rw [hT]
  refine (Commute.list_prod_left _ _ ?_)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hy
  by_cases hc : (g.part.cell c' ∩ S).Nonempty
  · rw [h c' hc]; exact Commute.one_left _
  · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hc
    exact commute_proj (hg.T_supp c') hc z
end QPBXCarry
