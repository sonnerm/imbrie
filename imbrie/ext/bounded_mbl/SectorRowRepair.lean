import imbrie.ext.bounded_mbl.SpectralComparison

/-! # Exact basis repair with absolute row and column estimates -/

open MBL Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
namespace SectorRepair

variable {n : Type*} [Fintype n]
variable {κ : Type*}

def row (X : Matrix n n ℂ) (s : n) := ∑ t, ‖X s t‖

lemma row_mul (X Y : Matrix n n ℂ) (s : n) :
    row (X*Y) s ≤ ∑ u, ‖X s u‖ * row Y u := by
  unfold row
  calc
    _ ≤ ∑ t, ∑ u, ‖X s u‖ * ‖Y u t‖ := by
      apply Finset.sum_le_sum
      intro t _
      simpa only [Matrix.mul_apply,norm_mul] using norm_sum_le Finset.univ (fun u => X s u * Y u t)
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

lemma row_mul_le (X Y : Matrix n n ℂ) (s : n) {b : ℝ} (h : ∀ u, row Y u ≤ b) :
    row (X*Y) s ≤ row X s * b := by
  apply (row_mul X Y s).trans
  rw [row,Finset.sum_mul]
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (norm_nonneg _)

lemma row_sum_le {ι : Type*} [Fintype ι] (X : ι → Matrix n n ℂ) (s : n) :
    row (∑ i,X i) s ≤ ∑ i,row (X i) s := by
  unfold row
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro t _
  simpa only [Matrix.sum_apply] using norm_sum_le Finset.univ (fun i => X i s t)

variable [DecidableEq n]

def off (X : Matrix n n ℂ) := X - diagonal X.diag

omit [Fintype n] in
lemma off_at (X : Matrix n n ℂ) (s t : n) :
    off X s t = if s=t then 0 else X s t := by
  by_cases h : s=t <;> simp [off,h,diagonal_apply_ne]

variable [Nonempty n]

/-- The exact rows have been matched to trial labels. Only entries within
one sector require denominators. -/
theorem off_bounds (q : n → κ) (U : unitaryGroup n ℂ) (V : Matrix n n ℂ) (E e : n → ℝ)
    (sector : ∀ s t, q s ≠ q t → (U:Matrix n n ℂ) s t = 0)
    (eig : diagonal (fun s => (E s : ℂ)) * (U:Matrix n n ℂ) -
      (U:Matrix n n ℂ) * diagonal (fun s => (e s : ℂ)) = (U:Matrix n n ℂ)*V)
    {g v : ℝ} (hv : 0 ≤ v) (small : v < g)
    (gap : ∀ s t, q s=q t → s ≠ t → g ≤ |E s-e t|)
    (rows : ∀ s, row V s ≤ v) (cols : ∀ s, row Vᴴ s ≤ v) :
    (∀ s, row (off U.val) s ≤ v/(g-v)) ∧
    (∀ s, row (off U.val)ᴴ s ≤ v/(g-v)) := by
  let X := U.val
  have diag_le (s : n) : ‖X s s‖ ≤ 1 := by
    exact entry_norm_bound_of_unitary U.property s s
  have split (s) : row X s ≤ 1 + row (off X) s := by
    unfold row
    rw [← Finset.add_sum_erase Finset.univ (fun t => ‖X s t‖) (Finset.mem_univ s),
      ← Finset.add_sum_erase Finset.univ (fun t => ‖off X s t‖) (Finset.mem_univ s)]
    simp only [off_at,ite_true,norm_zero,zero_add]
    apply add_le_add (diag_le s)
    exact (Finset.sum_congr rfl fun t ht => by simp [Ne.symm (Finset.ne_of_mem_erase ht)]).ge
  have split_col (t) : row Xᴴ t ≤ 1 + row (off X)ᴴ t := by
    simp only [row,conjTranspose_apply,norm_star]
    rw [← Finset.add_sum_erase Finset.univ (fun s => ‖X s t‖) (Finset.mem_univ t),
      ← Finset.add_sum_erase Finset.univ (fun s => ‖off X s t‖) (Finset.mem_univ t)]
    simp only [off_at,ite_true,norm_zero,zero_add]
    apply add_le_add (diag_le t)
    exact (Finset.sum_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]).ge
  have point (s t) : g * ‖off X s t‖ ≤ ‖(X*V) s t‖ := by
    by_cases same : s=t
    · simp [off_at,same]
    by_cases eq : q s=q t
    · have he := congrFun (congrFun eig s) t
      change _ - _ = (X*V) s t at he
      simp only [diagonal_mul,mul_diagonal] at he
      rw [off_at,ite_eq_right same,← he,mul_comm ((U:Matrix n n ℂ) s t),← sub_mul,
        ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (gap s t eq same) (norm_nonneg _)
    · have hz : X s t = 0 := sector s t eq
      simp [off_at,same,hz]
  constructor
  · intro s
    have h : g * row (off X) s ≤ row (X*V) s := by
      rw [row,Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => point s t
    have res := h.trans ((row_mul_le X V s rows).trans (mul_le_mul_of_nonneg_right (split s) hv))
    apply (le_div_iff₀ (sub_pos.mpr small)).mpr
    linarith
  · obtain ⟨t,_,big⟩ := Finset.exists_max_image Finset.univ (row (off X)ᴴ) Finset.univ_nonempty
    have h : g * row (off X)ᴴ t ≤ row (X*V)ᴴ t := by
      simp only [row,conjTranspose_apply,norm_star,Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => point s t
    rw [conjTranspose_mul] at h
    have bound := row_mul_le Vᴴ Xᴴ t (fun j => (split_col j).trans (add_le_add le_rfl (big j (Finset.mem_univ _))))
    have res := h.trans (bound.trans (mul_le_mul_of_nonneg_right (cols t)
      (by dsimp [row]; positivity)))
    intro j
    apply (big j (Finset.mem_univ _)).trans
    apply (le_div_iff₀ (sub_pos.mpr small)).mpr
    linarith

omit [Nonempty n] in
/-- In a charge-preserving exact basis the residual gives a nearby level
in the same sector for every trial label. -/
theorem near_in_sector (q : n → κ) (U : unitaryGroup n ℂ) (V : Matrix n n ℂ) (E e : n → ℝ)
    (sector : ∀ s t, q s ≠ q t → U.val s t = 0)
    (eig : diagonal (fun s => (E s:ℂ))*U.val - U.val*diagonal (fun s => (e s:ℂ)) = U.val*V)
    {η : ℝ} (res : ‖V‖ ≤ η) (s : n) : ∃ u, q u=q s ∧ |E u-e s| ≤ η := by
  classical
  let F := Finset.univ.filter fun u => q u=q s
  have hs : s ∈ F := by simp [F]
  obtain ⟨t,ht,minimal⟩ := Finset.exists_min_image F (fun u => |E u-e s|) ⟨s,hs⟩
  have mass := column_sq_eq_one U.val (Unitary.coe_star_mul_self U) s
  have le (u : n) : |E t-e s|^2*‖U.val u s‖^2 ≤ ‖(U.val*V) u s‖^2 := by
    rw [← eig,Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm (U.val u s),← sub_mul,
      ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    by_cases same : q u=q s
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (minimal u (by simp [F,same])) _) (sq_nonneg _)
    · simp [sector u s same]
  have nrm : ∑ u, ‖(U.val*V) u s‖^2 ≤ η^2 := (column_sq_le (U.val*V) s).trans (by
    rw [CStarRing.norm_coe_unitary_mul]; exact pow_le_pow_left₀ (norm_nonneg _) res 2)
  have bound := (Finset.sum_le_sum (s := Finset.univ) fun u _ => le u).trans nrm
  rw [← Finset.mul_sum,mass,mul_one] at bound
  exact ⟨t,(Finset.mem_filter.mp ht).2,(sq_le_sq₀ (abs_nonneg _) ((norm_nonneg _).trans res)).mp bound⟩

omit [Nonempty n] in
/-- In a charge-preserving exact basis the residual gives a nearby level
in the same sector for every trial label. Separation is needed only for
two trial labels within the same sector. -/
theorem matching (q : n → κ) (U : unitaryGroup n ℂ) (V : Matrix n n ℂ) (E e : n → ℝ)
    (sector : ∀ s t, q s ≠ q t → U.val s t = 0)
    (eig : diagonal (fun s => (E s:ℂ))*U.val - U.val*diagonal (fun s => (e s:ℂ)) = U.val*V)
    {δ η : ℝ} (res : ‖V‖ ≤ η) (small : 2*η < δ)
    (sep : ∀ s t, q s=q t → s ≠ t → δ ≤ |e s-e t|) :
    ∃ σ : Equiv.Perm n, ∀ s, q (σ s) = q s ∧ |E (σ s)-e s| ≤ η := by
  classical
  have near := near_in_sector q U V E e sector eig res
  choose σ hσ using near
  have inj : Function.Injective σ := by
    intro s t eq
    by_contra ne
    have charge := (hσ s).1.symm.trans ((congrArg q eq).trans (hσ t).1)
    have h := abs_sub_le (e s) (E (σ t)) (e t)
    have hs := (hσ s).2
    rw [eq,abs_sub_comm] at hs
    linarith [(hσ t).2,sep s t charge ne]
  exact ⟨Equiv.ofBijective σ ⟨inj,Finite.surjective_of_injective inj⟩,hσ⟩

/-- Relabel the exact basis by the bare labels. Both absolute off-diagonal
row and column sums are bounded independently of the sector dimension. -/
theorem repair (q : n → κ) (U : unitaryGroup n ℂ) (V : Matrix n n ℂ) (E e : n → ℝ)
    (sector : ∀ s t, q s ≠ q t → U.val s t = 0)
    (D : U.val * (diagonal (fun s => (e s:ℂ)) + V) * star U.val = diagonal (fun s => (E s:ℂ)))
    {δ v : ℝ} (res : ‖V‖ ≤ v) (small : 2*v < δ)
    (rows : ∀ s, row V s ≤ v) (cols : ∀ s, row Vᴴ s ≤ v)
    (sep : ∀ s t, q s=q t → s ≠ t → δ ≤ |e s-e t|) :
    ∃ (σ : Equiv.Perm n) (W : unitaryGroup n ℂ),
      (∀ s, q (σ s) = q s ∧ |E (σ s)-e s| ≤ v) ∧
      (∀ s t, q s ≠ q t → W.val s t=0) ∧
      W.val * (diagonal (fun s => (e s:ℂ)) + V) * star W.val =
        diagonal (fun s => (E (σ s):ℂ)) ∧
      (∀ s, row (off W.val) s ≤ v/(δ-2*v)) ∧
      (∀ s, row (off W.val)ᴴ s ≤ v/(δ-2*v)) := by
  have eig : diagonal (fun s => (E s:ℂ))*U.val - U.val*diagonal (fun s => (e s:ℂ)) = U.val*V := by
    rw [← D,Matrix.mul_assoc _ (star U.val),Unitary.coe_star_mul_self,mul_one,mul_add,add_sub_cancel_left]
  obtain ⟨σ,near⟩ := matching q U V E e sector eig res small sep
  let W : unitaryGroup n ℂ := ⟨U.val.submatrix σ (Equiv.refl n),submatrix_equiv_mem_unitary.mpr U.property⟩
  have wentry (s t) : W.val s t = U.val (σ s) t := rfl
  have offq (s t) (h : q s ≠ q t) : W.val s t=0 :=
    sector _ _ (fun eq => h ((near s).1.symm.trans eq))
  have he : diagonal (fun s => (E (σ s):ℂ))*W.val - W.val*diagonal (fun s => (e s:ℂ)) = W.val*V := by
    ext s t
    have h := congrFun (congrFun eig (σ s)) t
    simp only [Matrix.sub_apply,diagonal_mul,mul_diagonal] at h ⊢
    simpa only [Matrix.mul_apply,wentry] using h
  have exactW : W.val*(diagonal (fun s => (e s:ℂ))+V)*star W.val =
      diagonal (fun s => (E (σ s):ℂ)) := by
    rw [mul_add,← he,add_sub_cancel,Matrix.mul_assoc,show W.val * star W.val = 1 from Unitary.coe_mul_star_self W,mul_one]
  have gap (s t) (h : q s=q t) (ne : s ≠ t) : δ-v ≤ |E (σ s)-e t| := by
    have tri := abs_sub_le (e s) (E (σ s)) (e t)
    have hn := (near s).2
    rw [abs_sub_comm] at hn
    linarith [sep s t h ne]
  have hb := off_bounds q W V (E ∘ σ) e offq he ((norm_nonneg _).trans res)
    (by linarith : v < δ-v) gap rows cols
  exact ⟨σ,W,near,offq,exactW,by simpa only [show δ-v-v=δ-2*v by ring] using hb⟩

omit [Nonempty n] in
private lemma row_diag (X : Matrix n n ℂ) (s : n) : row (diagonal X.diag) s = ‖X s s‖ := by
  simp [row,diagonal_apply,apply_ite norm]

omit [Nonempty n] in
/-- If the unperturbed hopping has no entry to the targets in T, its entire
row into T after exact repair is second order in the perturbations. -/
theorem new_entries (W : unitaryGroup n ℂ) (Y : Matrix n n ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (wr : ∀ s, row (off W.val) s ≤ a)
    (wc : ∀ s, row (off W.val)ᴴ s ≤ a) (yr : ∀ s, row Y s ≤ b)
    (s : n) (T : Finset n) (zero : ∀ t ∈ T, Y s t=0) :
    ∑ t ∈ T, ‖(W.val*Y*star W.val) s t‖ ≤ (2*a+a^2)*b := by
  let D := diagonal W.val.diag
  let F := off W.val
  have rd (j) : row D j ≤ 1 := (row_diag W.val j).le.trans (entry_norm_bound_of_unitary W.property j j)
  have rc (j) : row Dᴴ j ≤ 1 := by
    simpa [D,row,diagonal_conjTranspose,diagonal_apply,apply_ite norm] using entry_norm_bound_of_unitary W.property j j
  have rW (j) : row W.valᴴ j ≤ 1+a := by
    have e : W.val=D+F := by dsimp [D,F,off]; abel
    conv_lhs => rw [e,conjTranspose_add]
    exact (by
      unfold row
      exact (Finset.sum_le_sum fun t _ => norm_add_le (Dᴴ j t) (Fᴴ j t)).trans_eq Finset.sum_add_distrib :
      row (Dᴴ+Fᴴ) j ≤ row Dᴴ j+row Fᴴ j).trans (add_le_add (rc j) (wc j))
  have split : W.val*Y*star W.val = D*Y*Dᴴ + (F*Y*W.valᴴ + D*Y*Fᴴ) := by
    simp only [F,off,conjTranspose_sub,sub_mul,mul_sub,D,star_eq_conjTranspose]
    abel
  have rz (t) (ht : t ∈ T) : (D*Y*Dᴴ) s t=0 := by
    simp [D,diagonal_conjTranspose,mul_diagonal,diagonal_mul,zero t ht]
  rw [split]
  calc
    _ ≤ ∑ t ∈ T, (‖(F*Y*W.valᴴ) s t‖ + ‖(D*Y*Fᴴ) s t‖) := by
      apply Finset.sum_le_sum
      intro t ht
      simp only [Matrix.add_apply,rz t ht,zero_add]
      exact norm_add_le .. 
    _ ≤ row (F*Y*W.valᴴ) s + row (D*Y*Fᴴ) s := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _)
        (Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _)
    _ ≤ ((a*b)*(1+a)) + (1*b)*a := by
      apply add_le_add
      · exact (row_mul_le _ _ s rW).trans (by gcongr; exact (row_mul_le F Y s yr).trans (mul_le_mul_of_nonneg_right (wr s) hb))
      · exact (row_mul_le _ _ s wc).trans (by gcongr; exact (row_mul_le D Y s yr).trans (mul_le_mul_of_nonneg_right (rd s) hb))
    _ = _ := by ring

end SectorRepair
end BoundedMBL
