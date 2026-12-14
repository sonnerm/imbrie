import imbrie.RSDefs
import imbrie.BHFibers

/-! # RS · batch T: controlled unitaries of `BHFibers` (`RS_workorder.md`)

Facts about `BHFibers.controlled Q V` used for the rotation `T_B` of the rule (`RSDefs.rot`):
it diagonalises an operator whose flips lie in `Q` (proved: `controlled_diag`, the argument of
`BJReplay.spectral_rebase` for an arbitrary diagonalisation rule), it is supported on `S ⊇ Q` when
its blocks depend on the labels of `S` only, and it commutes with every diagonal operator
supported off `Q`. -/

noncomputable section
open scoped Classical

namespace PX.RS

open MBL Matrix ImbrieModel BHFibers

variable {L : ℕ}

/-- T-0 (proved). Conjugation by a controlled unitary acts slice by slice. -/
theorem controlled_conj (Q : Finset (Fin L)) (V : Outside Q → unitaryGroup (Inside Q) ℂ)
    (A : Op L) (hf : flips A ⊆ Q) :
    (controlled Q V).val * A * star (controlled Q V).val =
      join Q (fun e => (V e).val * slice Q A e * star (V e).val) := by
  have h : join Q (fun e => (V e).val) * join Q (slice Q A) *
      star (join Q (fun e => (V e).val)) =
      join Q (fun e => (V e).val * slice Q A e * star (V e).val) := by
    rw [star_join, ← mul_join, ← mul_join]
  rw [← recover A Q hf] at h
  exact h

/-- T-1 (proved). A controlled unitary whose blocks are a diagonalisation rule applied to the
slices of a Hermitian `A` with `flips A ⊆ Q` diagonalises `A`. -/
theorem controlled_diag (D : Diag L) (Q : Finset (Fin L)) (A : Op L) (herm : A.IsHermitian)
    (hf : flips A ⊆ Q) :
    ((controlled Q fun e => D.U Q (slice Q A e)).val * A *
      star (controlled Q fun e => D.U Q (slice Q A e)).val).IsDiag := by
  rw [controlled_conj Q _ A hf]
  apply join_diag
  intro e
  exact D.spec Q (slice Q A e) (herm.submatrix _)

/-- The flip matrix. -/
def rsT_X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => if b = a + 1 then 1 else 0

theorem rsT_step {S : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) {j : Fin L}
    (hj : j ∉ S) (s t : Config L) :
    A (Function.update s j (s j + 1)) (Function.update t j (t j + 1)) = A s t := by
  have hc := congrFun (congrFun (h j hj rsT_X) (s)) (Function.update t j (t j + 1))
  rw [MFI.siteOp_mul_apply, MFI.mul_siteOp_apply] at hc
  simp only [rsT_X, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hc
  simp only [Function.update_self, Function.update_idem, add_left_inj, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Function.update_eq_self] at hc
  exact hc

/-- Flip the sites of `D`. -/
def rsT_fl (D : Finset (Fin L)) (x : Config L) : Config L := fun i => if i ∈ D then x i + 1 else x i

theorem rsT_flip {S : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) (D : Finset (Fin L))
    (hD : ∀ j ∈ D, j ∉ S) (x y : Config L) : A (rsT_fl D x) (rsT_fl D y) = A x y := by
  induction D using Finset.induction_on with
  | empty =>
    have e : ∀ z : Config L, rsT_fl (∅ : Finset (Fin L)) z = z := fun z => by
      funext i; simp [rsT_fl]
    rw [e, e]
  | insert j D hjD ih =>
    have h1 : rsT_fl (insert j D) x = Function.update (rsT_fl D x) j (rsT_fl D x j + 1) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [rsT_fl, hjD]
      · simp [rsT_fl, hij]
    have h2 : rsT_fl (insert j D) y = Function.update (rsT_fl D y) j (rsT_fl D y j + 1) := by
      funext i
      by_cases hij : i = j
      · subst hij; simp [rsT_fl, hjD]
      · simp [rsT_fl, hij]
    rw [h1, h2, rsT_step h (hD j (Finset.mem_insert_self _ _)),
      ih (fun k hk => hD k (Finset.mem_insert_of_mem hk))]

theorem rsT_fl_diff (x y : Config L) : rsT_fl (Finset.univ.filter fun i => x i ≠ y i) x = y := by
  funext i
  by_cases hi : x i = y i
  · simp [rsT_fl, hi]
  · simp only [rsT_fl, Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_true, ne_eq,
      not_false_eq_true]
    revert hi; generalize x i = a; generalize y i = b; revert a b; decide

/-- T-2. An operator supported on `S` has its flips in `S`. -/
theorem flips_subset_of_supported {S : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) :
    flips A ⊆ S := by
  intro j hj
  by_contra hjS
  obtain ⟨x, y, hne, hxy⟩ := (Finset.mem_filter.mp hj).2
  exact hne (ImbrieModel.Multiscale.FullVolume.support_flips h x y ⟨j, hjS, hxy⟩)

/-- T-3. If `A` is supported on `S`, its slice on `Q` depends only on the labels of `S`. -/
theorem slice_congr {S Q : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A)
    (e e' : Outside Q) (hee : ∀ i : {i : Fin L // i ∉ Q}, i.val ∈ S → e i = e' i) :
    slice Q A e = slice Q A e' := by
  have sy : ∀ (z : Inside Q) (e : Outside Q) (i : Fin L),
      (labels Q).symm (z, e) i = if hi : i ∈ Q then z ⟨i, hi⟩ else e ⟨i, hi⟩ := by
    intro z e i
    by_cases hi : i ∈ Q <;> simp [labels, Equiv.piEquivPiSubtypeProd, hi]
  ext z z'
  simp only [BHFibers.slice, Matrix.submatrix_apply]
  have hD : (Finset.univ.filter fun i => (labels Q).symm (z, e) i ≠ (labels Q).symm (z, e') i) =
      (Finset.univ.filter fun i => (labels Q).symm (z', e) i ≠ (labels Q).symm (z', e') i) := by
    ext i
    by_cases hi : i ∈ Q <;> simp [sy, hi]
  rw [← rsT_flip h (Finset.univ.filter fun i => (labels Q).symm (z, e) i ≠
    (labels Q).symm (z, e') i) ?_ ((labels Q).symm (z, e)) ((labels Q).symm (z', e))]
  · rw [hD, rsT_fl_diff, ← hD, rsT_fl_diff]
  · intro i hiD hiS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sy] at hiD
    by_cases hi : i ∈ Q
    · simp [hi] at hiD
    · simp only [hi, dite_false] at hiD
      exact hiD (hee ⟨i, hi⟩ hiS)

/-- T-4. A controlled unitary on `Q ⊆ S` whose blocks depend only on the labels of `S` is
supported on `S`. -/
theorem controlled_supported {S Q : Finset (Fin L)} (hQS : Q ⊆ S)
    (V : Outside Q → unitaryGroup (Inside Q) ℂ)
    (hV : ∀ e e' : Outside Q, (∀ i : {i : Fin L // i ∉ Q}, i.val ∈ S → e i = e' i) → V e = V e') :
    MFI.SupportedOn S (controlled Q V).val := by
  intro j hjS P
  have hjQ : j ∉ Q := fun h => hjS (hQS h)
  have hl1 : ∀ (s : Config L) (b : Fin 2),
      (labels Q (Function.update s j b)).1 = (labels Q s).1 := by
    intro s b; funext k
    have : k.val ≠ j := fun h => hjQ (h ▸ k.property)
    simp [labels, Equiv.piEquivPiSubtypeProd, Function.update_of_ne this]
  have hl2 : ∀ (s : Config L) (b : Fin 2), (labels Q (Function.update s j b)).2 =
      Function.update (labels Q s).2 ⟨j, hjQ⟩ b := by
    intro s b; funext k
    by_cases hk : k = ⟨j, hjQ⟩
    · subst hk; simp [labels, Equiv.piEquivPiSubtypeProd]
    · have : k.val ≠ j := fun h => hk (Subtype.ext h)
      simp [labels, Equiv.piEquivPiSubtypeProd, Function.update_of_ne this,
        Function.update_of_ne hk]
  have hj : ∀ s : Config L, (labels Q s).2 ⟨j, hjQ⟩ = s j := fun s => rfl
  show siteOp j P * (controlled Q V).val = (controlled Q V).val * siteOp j P
  ext s t
  rw [MFI.siteOp_mul_apply, MFI.mul_siteOp_apply]
  show ∑ b, P (s j) b * join Q (fun e => (V e).val) (Function.update s j b) t =
    ∑ b, join Q (fun e => (V e).val) s (Function.update t j b) * P b (t j)
  simp only [entry, hl1, hl2]
  by_cases hag : ∀ k : {i : Fin L // i ∉ Q}, k ≠ ⟨j, hjQ⟩ → (labels Q s).2 k = (labels Q t).2 k
  · have hVe : V (labels Q s).2 = V (labels Q t).2 := by
      apply hV
      intro i hiS
      have hij : i ≠ ⟨j, hjQ⟩ := fun h => hjS (by simpa [h] using hiS)
      exact hag i hij
    rw [Finset.sum_eq_single (t j), Finset.sum_eq_single (s j)]
    · have h1 : Function.update (labels Q s).2 ⟨j, hjQ⟩ (t j) = (labels Q t).2 := by
        funext k
        by_cases hk : k = ⟨j, hjQ⟩
        · subst hk; simp [hj]
        · simp [Function.update_of_ne hk, hag k hk]
      have h2 : (labels Q s).2 = Function.update (labels Q t).2 ⟨j, hjQ⟩ (s j) := by
        funext k
        by_cases hk : k = ⟨j, hjQ⟩
        · subst hk; simp [hj]
        · simp [Function.update_of_ne hk, hag k hk]
      rw [ite_eq_left h1, ite_eq_left h2, h1, hVe]
      ring
    · intro b _ hb
      have : ¬ (labels Q s).2 = Function.update (labels Q t).2 ⟨j, hjQ⟩ b := by
        intro h
        have := congrFun h ⟨j, hjQ⟩
        simp [hj] at this
        exact hb this.symm
      rw [ite_eq_right this]; simp
    · simp
    · intro b _ hb
      have : ¬ Function.update (labels Q s).2 ⟨j, hjQ⟩ b = (labels Q t).2 := by
        intro h
        have := congrFun h ⟨j, hjQ⟩
        simp [hj] at this
        exact hb this
      rw [ite_eq_right this]; simp
    · simp
  · have a1 : ∀ b, ¬ Function.update (labels Q s).2 ⟨j, hjQ⟩ b = (labels Q t).2 := by
      intro b h
      apply hag
      intro k hk
      have := congrFun h k
      simpa [Function.update_of_ne hk] using this
    have a2 : ∀ b, ¬ (labels Q s).2 = Function.update (labels Q t).2 ⟨j, hjQ⟩ b := by
      intro b h
      apply hag
      intro k hk
      have := congrFun h k
      simpa [Function.update_of_ne hk] using this
    simp [a1, a2]

/-- T-5. A controlled unitary on `Q` commutes with every diagonal operator supported off `Q`. -/
theorem controlled_commute_diag {S Q : Finset (Fin L)} (hd : Disjoint S Q)
    (V : Outside Q → unitaryGroup (Inside Q) ℂ) (d : Op L) (hdiag : d.IsDiag)
    (hsupp : MFI.SupportedOn S d) : Commute (controlled Q V).val d := by
  have hdd : d = Matrix.diagonal (fun i => d i i) := (Matrix.IsDiag.diagonal_diag hdiag).symm
  have key : ∀ x y : Config L, (labels Q x).2 = (labels Q y).2 → d x x = d y y := by
    intro x y hxy
    have hin : ∀ i ∈ (Finset.univ.filter fun i => x i ≠ y i), i ∉ S := by
      intro i hi hiS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hiQ : i ∈ Q
      · exact Finset.disjoint_left.mp hd hiS hiQ
      · exact hi (congrFun hxy ⟨i, hiQ⟩)
    have := rsT_flip hsupp _ hin x x
    rw [rsT_fl_diff] at this
    exact this.symm
  ext x y
  show ((controlled Q V).val * d) x y = (d * (controlled Q V).val) x y
  have h1 : ((controlled Q V).val * d) x y = (controlled Q V).val x y * d y y := by
    conv_lhs => rw [hdd]
    rw [Matrix.mul_diagonal]
  have h2 : (d * (controlled Q V).val) x y = d x x * (controlled Q V).val x y := by
    conv_lhs => rw [hdd]
    rw [Matrix.diagonal_mul]
  rw [h1, h2, mul_comm]
  by_cases hxy : (labels Q x).2 = (labels Q y).2
  · rw [key x y hxy]
  · have : (controlled Q V).val x y = 0 := by
      show join Q _ x y = 0
      rw [entry, ite_eq_right hxy]
    rw [this]; simp

end PX.RS
