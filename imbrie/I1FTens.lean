import imbrie.ext.common.Twirl

/-!
# I1FTens: supports, the conditional expectation `τ_X` and the `Z`-pinching on `MBL.Op L`

Tool file of the `I1F*` family (the structural half of (I1) for an abstract formal run,
`imbrie/i1_structure.md` §4; log `imbrie/I1F_log.md`). No statement of the paper is proved here; these
are the facts about tensor factors that `i1_structure.md` 4.2–4.4 uses without comment.

* `Loc X A` ("`A` is supported on `X`", `i1_structure.md` §4 l.273: `W = τ_{Λ∖X}(W)`): `MFI.SupportedOn X A`,
  the predicate of the Lean state (`PX.J1`, `PX.J2`): `A` commutes with every single-site operator off `X`.
* `tau X` (`τ_X(W) = 2^{-|X|} 1_X ⊗ Tr_X W`): `MBL.localize Xᶜ`. `tau_loc`, `tau_eq_self`, the bimodule
  property `tau_mul_left/right`, `tau_conjTranspose`, linearity, `Loc.tau`.
* `Loc.commute`: operators with disjoint supports commute (through the entries: `Loc.entry_zero`,
  `Loc.entry_update`, `Loc.entry_ov`).
* `pinch F` (`𝒵`, the pinching in the `Z` basis of the sites of `F`), `Zs i = Z_i`, `Xs i = X_i`.
-/

set_option autoImplicit false

noncomputable section

namespace I1FTens

open Matrix MBL

variable {L : ℕ}

/-- `A` is supported on `X`: it commutes with every single-site operator off `X`. -/
def Loc (X : Finset (Fin L)) (A : Op L) : Prop := MFI.SupportedOn X A

/-- `Z_i`. -/
def Zs (i : Fin L) : Op L := siteOp i (pauli 2)

/-- `X_i`. -/
def Xs (i : Fin L) : Op L := siteOp i (pauli 0)

/-- `τ_X`: the normalised partial trace over `X`, tensored with the identity on `X`. -/
def tau (X : Finset (Fin L)) (A : Op L) : Op L := localize Xᶜ A

/-! ### `Loc X` is a `*`-subalgebra, monotone in `X` -/

section alg
variable {X Y : Finset (Fin L)} {A B : Op L}

theorem Loc.mono (h : Loc X A) (hXY : X ⊆ Y) : Loc Y A := MFI.SupportedOn.mono h hXY

theorem loc_one (X : Finset (Fin L)) : Loc X (1 : Op L) := fun _ _ _ => Commute.one_right _

theorem loc_zero (X : Finset (Fin L)) : Loc X (0 : Op L) := fun _ _ _ => Commute.zero_right _

theorem Loc.add (hA : Loc X A) (hB : Loc X B) : Loc X (A + B) :=
  fun j hj P => (hA j hj P).add_right (hB j hj P)

theorem Loc.sub (hA : Loc X A) (hB : Loc X B) : Loc X (A - B) :=
  fun j hj P => (hA j hj P).sub_right (hB j hj P)

theorem Loc.mul (hA : Loc X A) (hB : Loc X B) : Loc X (A * B) :=
  fun j hj P => (hA j hj P).mul_right (hB j hj P)

theorem Loc.smul (c : ℂ) (hA : Loc X A) : Loc X (c • A) := fun j hj P => (hA j hj P).smul_right c

theorem Loc.conjTranspose (hA : Loc X A) : Loc X Aᴴ := by
  intro j hj P
  have h := hA j hj Pᴴ
  have hs : (siteOp j Pᴴ : Op L)ᴴ = siteOp j P := by
    rw [← star_eq_conjTranspose, MFI.star_siteOp, star_eq_conjTranspose, conjTranspose_conjTranspose]
  show siteOp j P * Aᴴ = Aᴴ * siteOp j P
  rw [← hs, ← conjTranspose_mul, ← conjTranspose_mul, h.eq]

theorem loc_sum {ι : Type*} (s : Finset ι) (f : ι → Op L) (h : ∀ i ∈ s, Loc X (f i)) :
    Loc X (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact loc_zero X
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem loc_list_sum (l : List (Op L)) (h : ∀ A ∈ l, Loc X A) : Loc X l.sum := by
  induction l with
  | nil => exact loc_zero X
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a List.mem_cons_self).add (ih fun A hA => h A (List.mem_cons_of_mem a hA))

theorem Loc.inter (hX : Loc X A) (hY : Loc Y A) : Loc (X ∩ Y) A := by
  intro j hj P
  rw [Finset.mem_inter, not_and_or] at hj
  rcases hj with h | h
  · exact hX j h P
  · exact hY j h P

/-- Supported on `X` and trivial on `Y`: supported on `X \ Y`. -/
theorem Loc.sdiff (hX : Loc X A) (hY : Loc Yᶜ A) : Loc (X \ Y) A := by
  have h := hX.inter hY
  rwa [← Finset.sdiff_eq_inter_compl] at h

end alg

/-! ### Single-site operators -/

theorem siteOp_mul_siteOp_apply {i j : Fin L} (hij : i ≠ j) (P Q : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : Config L) :
    (siteOp j Q * siteOp i P) s t =
      if ∀ k, k ≠ i → k ≠ j → s k = t k then Q (s j) (t j) * P (s i) (t i) else 0 := by
  rw [MFI.siteOp_mul_apply, Finset.sum_eq_single (t j)]
  · simp only [siteOp, Matrix.of_apply]
    have hi : Function.update s j (t j) i = s i := Function.update_of_ne hij _ _
    rw [hi]
    by_cases h : ∀ k, k ≠ i → k ≠ j → s k = t k
    · have h' : ∀ k, k ≠ i → Function.update s j (t j) k = t k := by
        intro k hk
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj]; exact h k hk hkj
      rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    · have h' : ¬ ∀ k, k ≠ i → Function.update s j (t j) k = t k := by
        intro h'
        apply h
        intro k hk hkj
        have := h' k hk
        rwa [Function.update_of_ne hkj] at this
      rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
  · intro b _ hb
    simp only [siteOp, Matrix.of_apply]
    have h' : ¬ ∀ k, k ≠ i → Function.update s j b k = t k := by
      intro h'
      have := h' j (Ne.symm hij)
      rw [Function.update_self] at this
      exact hb this
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem siteOp_commute {i j : Fin L} (hij : i ≠ j) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (siteOp j Q : Op L) (siteOp i P) := by
  show siteOp j Q * siteOp i P = siteOp i P * siteOp j Q
  ext s t
  rw [siteOp_mul_siteOp_apply hij, siteOp_mul_siteOp_apply (Ne.symm hij)]
  have hiff : (∀ k, k ≠ i → k ≠ j → s k = t k) ↔ (∀ k, k ≠ j → k ≠ i → s k = t k) :=
    ⟨fun h k hj hi => h k hi hj, fun h k hi hj => h k hj hi⟩
  simp only [hiff, mul_comm]

theorem loc_siteOp (i : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ) : Loc {i} (siteOp i P : Op L) := by
  intro j hj Q
  rw [Finset.mem_singleton] at hj
  exact siteOp_commute (Ne.symm hj) P Q

theorem loc_Zs (i : Fin L) : Loc {i} (Zs i) := loc_siteOp i _

theorem Zs_isHermitian (i : Fin L) : (Zs i).IsHermitian := by
  show (siteOp i (pauli 2) : Op L)ᴴ = siteOp i (pauli 2)
  rw [← star_eq_conjTranspose, MFI.star_siteOp, MFI.star_pauli_two]

theorem Xs_isHermitian (i : Fin L) : (Xs i).IsHermitian := by
  show (siteOp i (pauli 0) : Op L)ᴴ = siteOp i (pauli 0)
  rw [← star_eq_conjTranspose, MFI.star_siteOp, MFI.star_pauli_zero]

theorem pauli_two_apply (a b : Fin 2) :
    pauli 2 a b = if a = b then (if a = 0 then (1 : ℂ) else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauli]

/-- `Z_i` is diagonal: `Z_i = diag(±1)`. -/
theorem Zs_eq_diagonal (i : Fin L) :
    Zs i = diagonal fun s : Config L => if s i = 0 then (1 : ℂ) else -1 := by
  ext s t
  simp only [Zs, siteOp, Matrix.of_apply, diagonal_apply, pauli_two_apply]
  by_cases hst : s = t
  · subst hst; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hst)]
    by_cases hk : ∀ k, k ≠ i → s k = t k
    · have hi : s i ≠ t i := by
        intro hi
        apply hst
        funext k
        by_cases hki : k = i
        · subst hki; exact hi
        · exact hk k hki
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk), ite_eq_right_of_eq_false _ _ (eq_false hi)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]

theorem Zs_commute (i j : Fin L) : Commute (Zs i) (Zs j) := by
  rw [Zs_eq_diagonal, Zs_eq_diagonal]
  show diagonal _ * diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

/-! ### The conditional expectation `τ_X` -/

theorem tau_loc (X : Finset (Fin L)) (A : Op L) : Loc Xᶜ (tau X A) :=
  MFI.supportedOn_localize Xᶜ A

section norms
open scoped Matrix.Norms.L2Operator

/-- An operator that is trivial on `X` is fixed by `τ_X`. -/
theorem tau_eq_self {X : Finset (Fin L)} {A : Op L} (h : Loc Xᶜ A) : tau X A = A := by
  have h1 := Anderson.norm_sub_localize_compl_le X A
  have h2 : ∀ j ∈ X, ‖A - Anderson.traceSite j A‖ = 0 := by
    intro j hj
    have hjc : j ∉ Xᶜ := fun h' => (Finset.mem_compl.mp h') hj
    have h3 := Anderson.norm_sub_traceSite_le j A
    have hc0 : A * siteOp j (pauli 0) - siteOp j (pauli 0) * A = 0 := by
      rw [sub_eq_zero]; exact (h j hjc (pauli 0)).eq.symm
    have hc2 : A * siteOp j (pauli 2) - siteOp j (pauli 2) * A = 0 := by
      rw [sub_eq_zero]; exact (h j hjc (pauli 2)).eq.symm
    rw [hc0, hc2, norm_zero] at h3
    exact le_antisymm (by linarith) (norm_nonneg _)
  rw [Finset.sum_eq_zero h2] at h1
  have h4 := norm_le_zero_iff.mp h1
  exact (sub_eq_zero.mp h4).symm

end norms

theorem avg_mul_left {P C A : Op L} (h : Commute P C) :
    Anderson.avg P (C * A) = C * Anderson.avg P A := by
  have h1 : P * (C * A) * P = C * (P * A * P) := by
    rw [← mul_assoc P C A, h.eq]; simp only [mul_assoc]
  simp only [Anderson.avg]
  rw [h1, mul_smul_comm, mul_add]

theorem avg_mul_right {P C A : Op L} (h : Commute P C) :
    Anderson.avg P (A * C) = Anderson.avg P A * C := by
  have h1 : P * (A * C) * P = P * A * P * C := by
    rw [mul_assoc P (A * C) P, mul_assoc A C P, ← h.eq]; simp only [mul_assoc]
  simp only [Anderson.avg]
  rw [h1, smul_mul_assoc, add_mul]

theorem avg_conjTranspose {P A : Op L} (hP : Pᴴ = P) :
    Anderson.avg P Aᴴ = (Anderson.avg P A)ᴴ := by
  simp only [Anderson.avg]
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hP, mul_assoc]
  congr 1
  simp

theorem traceSite_mul_left {j : Fin L} {C : Op L} (hC : ∀ P, Commute (siteOp j P) C) (A : Op L) :
    Anderson.traceSite j (C * A) = C * Anderson.traceSite j A := by
  rw [Anderson.traceSite_eq, Anderson.traceSite_eq, avg_mul_left (hC _), avg_mul_left (hC _)]

theorem traceSite_mul_right {j : Fin L} {C : Op L} (hC : ∀ P, Commute (siteOp j P) C) (A : Op L) :
    Anderson.traceSite j (A * C) = Anderson.traceSite j A * C := by
  rw [Anderson.traceSite_eq, Anderson.traceSite_eq, avg_mul_right (hC _), avg_mul_right (hC _)]

theorem traceSite_conjTranspose (j : Fin L) (A : Op L) :
    Anderson.traceSite j Aᴴ = (Anderson.traceSite j A)ᴴ := by
  rw [Anderson.traceSite_eq, Anderson.traceSite_eq,
    avg_conjTranspose (P := siteOp j (pauli 0)) (Xs_isHermitian j),
    avg_conjTranspose (P := siteOp j (pauli 2)) (Zs_isHermitian j)]

/-- `τ_X(C A) = C τ_X(A)` for `C` trivial on `X`. -/
theorem tau_mul_left {X : Finset (Fin L)} {C : Op L} (hC : Loc Xᶜ C) (A : Op L) :
    tau X (C * A) = C * tau X A := by
  classical
  unfold tau
  induction X using Finset.induction_on generalizing A with
  | empty => rw [Finset.compl_empty, MBL.localize_univ, MBL.localize_univ]
  | insert j T hj ih =>
    have hjc : j ∈ Tᶜ := Finset.mem_compl.2 hj
    have hCj : ∀ P, Commute (siteOp j P) C :=
      fun P => hC j (fun h => (Finset.mem_compl.mp h) (Finset.mem_insert_self j T)) P
    have hCT : Loc Tᶜ C :=
      fun k hk P => hC k (fun h => hk (Finset.mem_compl.mpr fun hkT =>
        (Finset.mem_compl.mp h) (Finset.mem_insert_of_mem hkT))) P
    rw [Finset.compl_insert, Anderson.localize_erase _ j hjc, Anderson.localize_erase _ j hjc,
      traceSite_mul_left hCj, ih hCT]

/-- `τ_X(A C) = τ_X(A) C` for `C` trivial on `X`. -/
theorem tau_mul_right {X : Finset (Fin L)} {C : Op L} (hC : Loc Xᶜ C) (A : Op L) :
    tau X (A * C) = tau X A * C := by
  classical
  unfold tau
  induction X using Finset.induction_on generalizing A with
  | empty => rw [Finset.compl_empty, MBL.localize_univ, MBL.localize_univ]
  | insert j T hj ih =>
    have hjc : j ∈ Tᶜ := Finset.mem_compl.2 hj
    have hCj : ∀ P, Commute (siteOp j P) C :=
      fun P => hC j (fun h => (Finset.mem_compl.mp h) (Finset.mem_insert_self j T)) P
    have hCT : Loc Tᶜ C :=
      fun k hk P => hC k (fun h => hk (Finset.mem_compl.mpr fun hkT =>
        (Finset.mem_compl.mp h) (Finset.mem_insert_of_mem hkT))) P
    rw [Finset.compl_insert, Anderson.localize_erase _ j hjc, Anderson.localize_erase _ j hjc,
      traceSite_mul_right hCj, ih hCT]

theorem tau_conjTranspose (X : Finset (Fin L)) (A : Op L) : tau X Aᴴ = (tau X A)ᴴ := by
  classical
  unfold tau
  induction X using Finset.induction_on generalizing A with
  | empty => rw [Finset.compl_empty, MBL.localize_univ, MBL.localize_univ]
  | insert j T hj ih =>
    have hjc : j ∈ Tᶜ := Finset.mem_compl.2 hj
    rw [Finset.compl_insert, Anderson.localize_erase _ j hjc, Anderson.localize_erase _ j hjc,
      traceSite_conjTranspose, ih]

theorem tau_add (X : Finset (Fin L)) (A B : Op L) : tau X (A + B) = tau X A + tau X B := by
  ext s t
  simp only [tau, localize, Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib, mul_add]
  split_ifs
  · rfl
  · rw [add_zero]

theorem tau_smul (X : Finset (Fin L)) (c : ℂ) (A : Op L) : tau X (c • A) = c • tau X A := by
  ext s t
  simp only [tau, localize, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  split_ifs
  · ring
  · rw [mul_zero]

/-- `τ_X` commutes with the commutator with an operator that is trivial on `X`. -/
theorem tau_commute {X : Finset (Fin L)} {C A : Op L} (hC : Loc Xᶜ C) (h : Commute C A) :
    Commute C (tau X A) := by
  show C * tau X A = tau X A * C
  rw [← tau_mul_left hC, ← tau_mul_right hC, h.eq]

/-- `τ_X` preserves supports. -/
theorem Loc.tau_mem {X Y : Finset (Fin L)} {A : Op L} (h : Loc Y A) : Loc Y (tau X A) := by
  intro j hj P
  by_cases hjX : j ∈ X
  · exact tau_loc X A j (fun h' => (Finset.mem_compl.mp h') hjX) P
  · have hC : Loc Xᶜ (siteOp j P : Op L) :=
      (loc_siteOp j P).mono (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hjX))
    exact tau_commute hC (h j hj P)

/-! ### Entries of a supported operator; disjoint supports commute -/

/-- The matrix unit `|x⟩⟨y|` on one site. -/
def mu (x y : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => if a = x ∧ b = y then 1 else 0

theorem mu_apply (x y a b : Fin 2) : mu x y a b = if a = x ∧ b = y then 1 else 0 := rfl

theorem Loc.entry_zero {X : Finset (Fin L)} {A : Op L} (h : Loc X A) {s t : Config L} {j : Fin L}
    (hj : j ∉ X) (hst : s j ≠ t j) : A s t = 0 := by
  have hc := congrFun (congrFun (h j hj (mu (s j) (s j))).eq s) t
  rw [MFI.siteOp_mul_apply, MFI.mul_siteOp_apply] at hc
  have hL : ∑ b : Fin 2, mu (s j) (s j) (s j) b * A (Function.update s j b) t = A s t := by
    rw [Finset.sum_eq_single (s j)]
    · rw [mu_apply, ite_eq_left ⟨rfl, rfl⟩, one_mul, Function.update_eq_self]
    · intro b _ hb
      rw [mu_apply, ite_eq_right (fun h' => hb h'.2), zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hR : ∑ b : Fin 2, A s (Function.update t j b) * mu (s j) (s j) b (t j) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [mu_apply, ite_eq_right (fun h' => hst h'.2.symm), mul_zero]
  rw [hL, hR] at hc
  exact hc

theorem Loc.entry_update {X : Finset (Fin L)} {A : Op L} (h : Loc X A) {j : Fin L} (hj : j ∉ X)
    (s t : Config L) (b : Fin 2) (hst : s j = t j) :
    A (Function.update s j b) (Function.update t j b) = A s t := by
  have hc := congrFun (congrFun (h j hj (mu b (s j))).eq (Function.update s j b)) t
  rw [MFI.siteOp_mul_apply, MFI.mul_siteOp_apply] at hc
  have hL : ∑ b' : Fin 2, mu b (s j) (Function.update s j b j) b' *
      A (Function.update (Function.update s j b) j b') t = A s t := by
    rw [Finset.sum_eq_single (s j)]
    · rw [mu_apply, ite_eq_left ⟨Function.update_self _ _ _, rfl⟩, one_mul, Function.update_idem,
        Function.update_eq_self]
    · intro b' _ hb'
      rw [mu_apply, ite_eq_right (fun h' => hb' h'.2), zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hR : ∑ b' : Fin 2, A (Function.update s j b) (Function.update t j b') * mu b (s j) b' (t j) =
      A (Function.update s j b) (Function.update t j b) := by
    rw [Finset.sum_eq_single b]
    · rw [mu_apply, ite_eq_left ⟨rfl, hst.symm⟩, mul_one]
    · intro b' _ hb'
      rw [mu_apply, ite_eq_right (fun h' => hb' h'.1), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hL, hR] at hc
  exact hc.symm

/-- `w` on `Y`, `s` off `Y`. -/
def ov (Y : Finset (Fin L)) (w s : Config L) : Config L := fun j => if j ∈ Y then w j else s j

theorem ov_of_mem {Y : Finset (Fin L)} (w s : Config L) {j : Fin L} (hj : j ∈ Y) :
    ov Y w s j = w j := by
  simp only [ov, hj, ↓reduceIte]

theorem ov_of_not_mem {Y : Finset (Fin L)} (w s : Config L) {j : Fin L} (hj : j ∉ Y) :
    ov Y w s j = s j := by
  simp only [ov, hj, ↓reduceIte]

theorem ov_insert (Y : Finset (Fin L)) (j : Fin L) (w s : Config L) :
    ov (insert j Y) w s = Function.update (ov Y w s) j (w j) := by
  funext k
  by_cases hkj : k = j
  · subst hkj
    rw [Function.update_self, ov_of_mem _ _ (Finset.mem_insert_self k Y)]
  · rw [Function.update_of_ne hkj]
    by_cases hk : k ∈ Y
    · rw [ov_of_mem _ _ hk, ov_of_mem _ _ (Finset.mem_insert_of_mem hk)]
    · rw [ov_of_not_mem _ _ hk,
        ov_of_not_mem _ _ (fun h => (Finset.mem_insert.mp h).elim hkj hk)]

/-- The entries of an operator supported on `X` do not change when both arguments are overwritten
by the same configuration on a set disjoint from `X` on which they agree. -/
theorem Loc.entry_ov {X : Finset (Fin L)} {A : Op L} (h : Loc X A) (Y : Finset (Fin L))
    (hXY : Disjoint X Y) (w s t : Config L) (hst : ∀ j ∈ Y, s j = t j) :
    A (ov Y w s) (ov Y w t) = A s t := by
  classical
  induction Y using Finset.induction_on with
  | empty =>
    have e : ∀ u : Config L, ov ∅ w u = u := fun u => funext fun k => ov_of_not_mem _ _ (by simp)
    rw [e, e]
  | insert j Y hj ih =>
    have hjX : j ∉ X := fun hjX =>
      (Finset.disjoint_left.mp hXY hjX) (Finset.mem_insert_self j Y)
    have hXY' : Disjoint X Y := hXY.mono_right (Finset.subset_insert j Y)
    have hst' : ∀ k ∈ Y, s k = t k := fun k hk => hst k (Finset.mem_insert_of_mem hk)
    rw [ov_insert, ov_insert, h.entry_update hjX _ _ _ ?_, ih hXY' hst']
    rw [ov_of_not_mem _ _ hj, ov_of_not_mem _ _ hj]
    exact hst j (Finset.mem_insert_self j Y)

/-- Operators with disjoint supports commute. -/
theorem Loc.commute {X Y : Finset (Fin L)} {A B : Op L} (hA : Loc X A) (hB : Loc Y B)
    (hXY : Disjoint X Y) : Commute A B := by
  show A * B = B * A
  ext s t
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hXYl := Finset.disjoint_left.mp hXY
  have hXYr := Finset.disjoint_right.mp hXY
  -- the only intermediate configurations that contribute
  have h1 : ∑ u, A s u * B u t = A s (ov X t s) * B (ov X t s) t := by
    refine Finset.sum_eq_single _ (fun u _ hu => ?_) (fun h => absurd (Finset.mem_univ _) h)
    by_cases hsu : ∀ j, j ∉ X → s j = u j
    · have : ∃ j, j ∈ X ∧ u j ≠ t j := by
        by_contra hcon
        apply hu
        funext j
        by_cases hjX : j ∈ X
        · rw [ov_of_mem _ _ hjX]
          by_contra hne
          exact hcon ⟨j, hjX, hne⟩
        · rw [ov_of_not_mem _ _ hjX]; exact (hsu j hjX).symm
      obtain ⟨j, hjX, hne⟩ := this
      rw [hB.entry_zero (hXYl hjX) hne, mul_zero]
    · have : ∃ j, j ∉ X ∧ s j ≠ u j := by
        by_contra hcon
        exact hsu fun j hjX => by
          by_contra hne
          exact hcon ⟨j, hjX, hne⟩
      obtain ⟨j, hjX, hne⟩ := this
      rw [hA.entry_zero hjX hne, zero_mul]
  have h2 : ∑ u, B s u * A u t = B s (ov Y t s) * A (ov Y t s) t := by
    refine Finset.sum_eq_single _ (fun u _ hu => ?_) (fun h => absurd (Finset.mem_univ _) h)
    by_cases hsu : ∀ j, j ∉ Y → s j = u j
    · have : ∃ j, j ∈ Y ∧ u j ≠ t j := by
        by_contra hcon
        apply hu
        funext j
        by_cases hjY : j ∈ Y
        · rw [ov_of_mem _ _ hjY]
          by_contra hne
          exact hcon ⟨j, hjY, hne⟩
        · rw [ov_of_not_mem _ _ hjY]; exact (hsu j hjY).symm
      obtain ⟨j, hjY, hne⟩ := this
      rw [hA.entry_zero (hXYr hjY) hne, mul_zero]
    · have : ∃ j, j ∉ Y ∧ s j ≠ u j := by
        by_contra hcon
        exact hsu fun j hjY => by
          by_contra hne
          exact hcon ⟨j, hjY, hne⟩
      obtain ⟨j, hjY, hne⟩ := this
      rw [hB.entry_zero hjY hne, zero_mul]
  rw [h1, h2]
  by_cases hoff : ∀ j, j ∉ X → j ∉ Y → s j = t j
  · have e1 : ov Y t (ov X t s) = t := by
      funext j
      by_cases hjY : j ∈ Y
      · rw [ov_of_mem _ _ hjY]
      · rw [ov_of_not_mem _ _ hjY]
        by_cases hjX : j ∈ X
        · rw [ov_of_mem _ _ hjX]
        · rw [ov_of_not_mem _ _ hjX]; exact hoff j hjX hjY
    have e2 : ov X t (ov Y t s) = t := by
      funext j
      by_cases hjX : j ∈ X
      · rw [ov_of_mem _ _ hjX]
      · rw [ov_of_not_mem _ _ hjX]
        by_cases hjY : j ∈ Y
        · rw [ov_of_mem _ _ hjY]
        · rw [ov_of_not_mem _ _ hjY]; exact hoff j hjX hjY
    have hA' := hA.entry_ov Y hXY t s (ov X t s)
      (fun j hjY => (ov_of_not_mem _ _ (hXYr hjY)).symm)
    have hB' := hB.entry_ov X hXY.symm t s (ov Y t s)
      (fun j hjX => (ov_of_not_mem _ _ (hXYl hjX)).symm)
    rw [e1] at hA'
    rw [e2] at hB'
    rw [← hA', ← hB', mul_comm]
  · have : ∃ j, j ∉ X ∧ j ∉ Y ∧ s j ≠ t j := by
      by_contra hcon
      exact hoff fun j hjX hjY => by
        by_contra hne
        exact hcon ⟨j, hjX, hjY, hne⟩
    obtain ⟨j, hjX, hjY, hne⟩ := this
    have hB0 : B (ov X t s) t = 0 :=
      hB.entry_zero hjY (by rw [ov_of_not_mem _ _ hjX]; exact hne)
    have hA0 : A (ov Y t s) t = 0 :=
      hA.entry_zero hjX (by rw [ov_of_not_mem _ _ hjY]; exact hne)
    rw [hB0, hA0, mul_zero, mul_zero]

/-! ### The pinching `𝒵_F` in the `Z` basis of the sites of `F` -/

/-- `𝒵_F`: the entries with `s = t` on `F` are kept. -/
def pinch (F : Finset (Fin L)) (A : Op L) : Op L :=
  Matrix.of fun s t => if ∀ j ∈ F, s j = t j then A s t else 0

theorem pinch_apply (F : Finset (Fin L)) (A : Op L) (s t : Config L) :
    pinch F A s t = if ∀ j ∈ F, s j = t j then A s t else 0 := rfl

theorem pinch_add (F : Finset (Fin L)) (A B : Op L) : pinch F (A + B) = pinch F A + pinch F B := by
  ext s t
  simp only [pinch_apply, Matrix.add_apply]
  split_ifs
  · rfl
  · rw [add_zero]

theorem pinch_sub (F : Finset (Fin L)) (A B : Op L) : pinch F (A - B) = pinch F A - pinch F B := by
  ext s t
  simp only [pinch_apply, Matrix.sub_apply]
  split_ifs
  · rfl
  · rw [sub_zero]

theorem pinch_smul (F : Finset (Fin L)) (c : ℂ) (A : Op L) : pinch F (c • A) = c • pinch F A := by
  ext s t
  simp only [pinch_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · rw [mul_zero]

theorem pinch_conjTranspose (F : Finset (Fin L)) (A : Op L) : pinch F Aᴴ = (pinch F A)ᴴ := by
  ext s t
  simp only [pinch_apply, Matrix.conjTranspose_apply]
  have hiff : (∀ j ∈ F, s j = t j) ↔ (∀ j ∈ F, t j = s j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j ∈ F, s j = t j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (hiff.mpr h')), star_zero]

/-- `C` is diagonal on `F`: its nonzero entries have `s = t` on `F`. -/
def DiagOn (F : Finset (Fin L)) (C : Op L) : Prop := ∀ s t, C s t ≠ 0 → ∀ j ∈ F, s j = t j

theorem pinch_mul_left {F : Finset (Fin L)} {C : Op L} (hC : DiagOn F C) (A : Op L) :
    pinch F (C * A) = C * pinch F A := by
  ext s t
  rw [pinch_apply, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hst : ∀ j ∈ F, s j = t j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hst)]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hCu : C s u = 0
    · rw [hCu, zero_mul, zero_mul]
    · have hut : ∀ j ∈ F, u j = t j := fun j hj => (hC s u hCu j hj).symm.trans (hst j hj)
      rw [pinch_apply, ite_eq_left_of_eq_true _ _ (eq_true hut)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hst)]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hCu : C s u = 0
    · rw [hCu, zero_mul]
    · have hut : ¬ ∀ j ∈ F, u j = t j :=
        fun h => hst fun j hj => (hC s u hCu j hj).trans (h j hj)
      rw [pinch_apply, ite_eq_right_of_eq_false _ _ (eq_false hut), mul_zero]

theorem pinch_mul_right {F : Finset (Fin L)} {C : Op L} (hC : DiagOn F C) (A : Op L) :
    pinch F (A * C) = pinch F A * C := by
  ext s t
  rw [pinch_apply, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hst : ∀ j ∈ F, s j = t j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hst)]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hCu : C u t = 0
    · rw [hCu, mul_zero, mul_zero]
    · have hsu : ∀ j ∈ F, s j = u j := fun j hj => (hst j hj).trans (hC u t hCu j hj).symm
      rw [pinch_apply, ite_eq_left_of_eq_true _ _ (eq_true hsu)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hst)]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hCu : C u t = 0
    · rw [hCu, mul_zero]
    · have hsu : ¬ ∀ j ∈ F, s j = u j :=
        fun h => hst fun j hj => (h j hj).trans (hC u t hCu j hj)
      rw [pinch_apply, ite_eq_right_of_eq_false _ _ (eq_false hsu), zero_mul]

/-- An operator supported off `F` is diagonal on `F`. -/
theorem Loc.diagOn {X F : Finset (Fin L)} {C : Op L} (h : Loc X C) (hXF : Disjoint X F) :
    DiagOn F C := by
  intro s t hne j hj
  by_contra hst
  exact hne (h.entry_zero (Finset.disjoint_right.mp hXF hj) hst)

/-- `𝒵_F(A)` commutes with every operator that is diagonal on `F` and commutes with `A`. -/
theorem pinch_commute {F : Finset (Fin L)} {C A : Op L} (hC : DiagOn F C) (h : Commute C A) :
    Commute C (pinch F A) := by
  show C * pinch F A = pinch F A * C
  rw [← pinch_mul_left hC, ← pinch_mul_right hC, h.eq]

/-- `𝒵_F(A)` commutes with `Z_i` for every `i ∈ F` (claim (α), `j = 0`, of `i1_structure.md` 4.4). -/
theorem pinch_commute_Zs {F : Finset (Fin L)} {i : Fin L} (hi : i ∈ F) (A : Op L) :
    Commute (pinch F A) (Zs i) := by
  show pinch F A * Zs i = Zs i * pinch F A
  ext s t
  rw [Zs_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, pinch_apply]
  by_cases hst : ∀ j ∈ F, s j = t j
  · rw [hst i hi, mul_comm]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hst), zero_mul, mul_zero]

/-- `𝒵_F` preserves supports (Lemma T-sup, the pinching). -/
theorem Loc.pinch_mem {X F : Finset (Fin L)} {A : Op L} (h : Loc X A) : Loc X (pinch F A) := by
  classical
  intro j hj P
  have key : ∀ F' : Finset (Fin L), j ∉ F' → Commute (siteOp j P) (I1FTens.pinch F' A) := by
    intro F' hjF'
    refine pinch_commute ?_ (h j hj P)
    exact (loc_siteOp j P).diagOn (Finset.disjoint_singleton_left.mpr hjF')
  by_cases hjF : j ∈ F
  · have e : I1FTens.pinch F A = I1FTens.pinch (F.erase j) A := by
      ext s t
      rw [pinch_apply, pinch_apply]
      by_cases hsj : s j = t j
      · have hiff : (∀ k ∈ F, s k = t k) ↔ (∀ k ∈ F.erase j, s k = t k) := by
          constructor
          · exact fun h' k hk => h' k (Finset.mem_of_mem_erase hk)
          · intro h' k hk
            by_cases hkj : k = j
            · rw [hkj]; exact hsj
            · exact h' k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
        simp only [hiff]
      · rw [h.entry_zero hj hsj]
        simp only [ite_self]
    rw [e]
    exact key _ (Finset.notMem_erase j F)
  · exact key F hjF

end I1FTens
