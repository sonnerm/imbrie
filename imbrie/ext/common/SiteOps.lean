import imbrie.ext.Definitions

/-!
# Single-site operators, norms and supports

Model-independent lemmas about the objects of `Definitions.lean`, used by every model
directory. The namespace is `MFI` for historical reasons: the file was split off
`mfi/Basic.lean`.

* `MFI.opNorm_eq` — `opNorm` is the L2 operator norm instance on matrices;
* `MFI.siteOp_mul_siteOp`, `MFI.siteOp_one`, `MFI.star_siteOp` — algebra of `siteOp`;
* `MFI.SupportedOn S A` — `A` commutes with every single-site operator off `S`;
* `MFI.supportedOn_localize` — `localize S` lands in `SupportedOn S`;
* `MFI.card_ball_le` — a ball of radius `k` has at most `2k+1` sites.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace MBL

/-- Tracing out nothing changes nothing. -/
theorem localize_univ {L : ℕ} (A : Op L) : localize Finset.univ A = A := by
  ext s t
  have hsp : ∀ (u w : Config L), splice Finset.univ u w = u := by
    intro u w
    funext k
    simp [splice]
  have hcond : ∀ j, j ∉ (Finset.univ : Finset (Fin L)) → s j = t j :=
    fun j hj => absurd (Finset.mem_univ j) hj
  simp only [localize, Matrix.of_apply, hsp]
  simp only [eq_true hcond, ↓reduceIte]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [← mul_pow, inv_mul_cancel₀ (two_ne_zero), one_pow, one_mul]

/-- A commutator of operator norm zero vanishes. -/
theorem commute_of_opNorm_sub_le_zero {L : ℕ} {A B : Op L}
    (h : opNorm (A * B - B * A) ≤ 0) : Commute A B := by
  have h' : ‖A * B - B * A‖ ≤ 0 := h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h')

end MBL

namespace MFI

open MBL

/-- The challenge's `opNorm` is the L2 operator norm instance on matrices. -/
theorem opNorm_eq {L : ℕ} (A : Op L) : opNorm A = ‖A‖ := rfl

/-- `A` acts trivially off `S`: it commutes with every single-site operator outside `S`. -/
def SupportedOn {L : ℕ} (S : Finset (Fin L)) (A : Op L) : Prop :=
  ∀ j, j ∉ S → ∀ P : Matrix (Fin 2) (Fin 2) ℂ, Commute (siteOp j P) A

/-! ### Algebra of single-site operators -/

theorem siteOp_mul_apply {L : ℕ} (j : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Op L)
    (s t : Config L) :
    (siteOp j P * B) s t = ∑ b : Fin 2, P (s j) b * B (Function.update s j b) t := by
  classical
  rw [Matrix.mul_apply]
  have hinj : Function.Injective (fun b : Fin 2 => Function.update s j b) := by
    intro a b hab
    have := congrFun hab j
    simpa using this
  have hsub : ∑ u, siteOp j P s u * B u t =
      ∑ u ∈ Finset.univ.image (fun b : Fin 2 => Function.update s j b),
        siteOp j P s u * B u t := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    have hnot : ¬ ∀ k, k ≠ j → s k = u k := by
      intro hk
      apply hu
      rw [Finset.mem_image]
      refine ⟨u j, Finset.mem_univ _, ?_⟩
      funext k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Function.update_of_ne hkj, hk k hkj]
    simp only [siteOp, Matrix.of_apply]
    rw [if_neg (hnot), zero_mul]
  rw [hsub, Finset.sum_image (fun a _ b _ hab => hinj hab)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hyes : ∀ k, k ≠ j → s k = Function.update s j b k := fun k hk => by
    simp [Function.update_of_ne hk]
  simp only [siteOp, Matrix.of_apply]
  rw [if_pos (hyes), Function.update_self]

theorem mul_siteOp_apply {L : ℕ} (j : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Op L)
    (s t : Config L) :
    (B * siteOp j P) s t = ∑ b : Fin 2, B s (Function.update t j b) * P b (t j) := by
  classical
  rw [Matrix.mul_apply]
  have hinj : Function.Injective (fun b : Fin 2 => Function.update t j b) := by
    intro a b hab
    have := congrFun hab j
    simpa using this
  have hsub : ∑ u, B s u * siteOp j P u t =
      ∑ u ∈ Finset.univ.image (fun b : Fin 2 => Function.update t j b),
        B s u * siteOp j P u t := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ hu
    have hnot : ¬ ∀ k, k ≠ j → u k = t k := by
      intro hk
      apply hu
      rw [Finset.mem_image]
      refine ⟨u j, Finset.mem_univ _, ?_⟩
      funext k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Function.update_of_ne hkj, hk k hkj]
    simp only [siteOp, Matrix.of_apply]
    rw [if_neg (hnot), mul_zero]
  rw [hsub, Finset.sum_image (fun a _ b _ hab => hinj hab)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hyes : ∀ k, k ≠ j → Function.update t j b k = t k := fun k hk => by
    simp [Function.update_of_ne hk]
  simp only [siteOp, Matrix.of_apply]
  rw [if_pos (hyes), Function.update_self]

theorem siteOp_apply_update {L : ℕ} (j : Fin L) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : Config L) (b : Fin 2) :
    siteOp j Q (Function.update s j b) t = if ∀ k, k ≠ j → s k = t k then Q b (t j) else 0 := by
  simp only [siteOp, Matrix.of_apply, Function.update_self]
  refine if_congr ?_ rfl rfl
  constructor
  · intro hk k hkj
    simpa [Function.update_of_ne hkj] using hk k hkj
  · intro hk k hkj
    simpa [Function.update_of_ne hkj] using hk k hkj

theorem siteOp_mul_siteOp {L : ℕ} (j : Fin L) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j P * siteOp j Q = siteOp j (P * Q) := by
  ext s t
  rw [siteOp_mul_apply]
  simp only [siteOp_apply_update]
  by_cases hk : ∀ k, k ≠ j → s k = t k
  · simp only [siteOp, Matrix.of_apply, eq_true hk, ↓reduceIte, Matrix.mul_apply]
  · simp only [siteOp, Matrix.of_apply, eq_false hk, ↓reduceIte, mul_zero,
      Finset.sum_const_zero]

theorem siteOp_one {L : ℕ} (j : Fin L) : siteOp j (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext s t
  simp only [siteOp, Matrix.of_apply]
  by_cases hst : s = t
  · subst hst; simp
  · rw [Matrix.one_apply_ne hst]
    by_cases hk : ∀ k, k ≠ j → s k = t k
    · have hj : s j ≠ t j := by
        intro hj
        apply hst
        funext k
        by_cases hkj : k = j
        · subst hkj; exact hj
        · exact hk k hkj
      rw [if_pos (hk), Matrix.one_apply_ne hj]
    · rw [if_neg (hk)]

theorem star_siteOp {L : ℕ} (j : Fin L) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    star (siteOp j P) = siteOp j (star P) := by
  ext s t
  simp only [siteOp, Matrix.star_apply, Matrix.of_apply]
  by_cases hk : ∀ k, k ≠ j → s k = t k
  · have hk' : ∀ k, k ≠ j → t k = s k := fun k hkj => (hk k hkj).symm
    rw [if_pos (hk), if_pos (hk')]
  · have hk' : ¬ ∀ k, k ≠ j → t k = s k := fun h => hk fun k hkj => (h k hkj).symm
    rw [if_neg (hk), if_neg (hk'), star_zero]

theorem pauli_zero_sq : pauli 0 * pauli 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_two_sq : pauli 2 * pauli 2 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem star_pauli_zero : star (pauli 0) = pauli 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.star_apply]

theorem star_pauli_two : star (pauli 2) = pauli 2 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.star_apply]

/-! ### Norms -/

theorem norm_one_le {L : ℕ} : ‖(1 : Op L)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

theorem norm_le_one_of_star_mul_self {L : ℕ} (S : Op L) (hS : star S * S = 1) : ‖S‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := S)
  rw [hS] at h
  have h1 := norm_one_le (L := L)
  nlinarith [norm_nonneg S]

theorem norm_siteOp_pauli_zero_le {L : ℕ} (j : Fin L) : ‖siteOp j (pauli 0)‖ ≤ 1 :=
  norm_le_one_of_star_mul_self _ (by
    rw [star_siteOp, star_pauli_zero, siteOp_mul_siteOp, pauli_zero_sq, siteOp_one])

theorem norm_siteOp_pauli_two_le {L : ℕ} (j : Fin L) : ‖siteOp j (pauli 2)‖ ≤ 1 :=
  norm_le_one_of_star_mul_self _ (by
    rw [star_siteOp, star_pauli_two, siteOp_mul_siteOp, pauli_two_sq, siteOp_one])

/-! ### Supports -/

theorem SupportedOn.mono {L : ℕ} {S T : Finset (Fin L)} {A : Op L}
    (hA : SupportedOn S A) (hST : S ⊆ T) : SupportedOn T A :=
  fun j hj P => hA j (fun hjS => hj (hST hjS)) P

theorem SupportedOn.sub {L : ℕ} {S : Finset (Fin L)} {A B : Op L}
    (hA : SupportedOn S A) (hB : SupportedOn S B) : SupportedOn S (A - B) :=
  fun j hj P => (hA j hj P).sub_right (hB j hj P)

theorem splice_update {L : ℕ} (S : Finset (Fin L)) {j : Fin L} (hj : j ∉ S)
    (s w : Config L) (b : Fin 2) :
    splice S (Function.update s j b) w = splice S s w := by
  funext k
  unfold splice
  by_cases hk : k ∈ S
  · have hkj : k ≠ j := fun hkj => hj (hkj ▸ hk)
    simp [hk, Function.update_of_ne hkj]
  · simp [hk]

/-- The challenge's `localize S` produces operators that act trivially off `S`. -/
theorem supportedOn_localize {L : ℕ} (S : Finset (Fin L)) (A : Op L) :
    SupportedOn S (localize S A) := by
  intro j hj P
  show siteOp j P * localize S A = localize S A * siteOp j P
  ext s t
  rw [siteOp_mul_apply, mul_siteOp_apply]
  have hl : ∀ b : Fin 2, localize S A (Function.update s j b) t =
      if (∀ k, k ∉ S → k ≠ j → s k = t k) ∧ b = t j then
        (2 : ℂ)⁻¹ ^ L * ∑ w : Config L, A (splice S s w) (splice S t w) else 0 := by
    intro b
    simp only [localize, Matrix.of_apply, splice_update S hj]
    refine if_congr ?_ rfl rfl
    constructor
    · intro hk
      refine ⟨fun k hkS hkj => ?_, ?_⟩
      · simpa [Function.update_of_ne hkj] using hk k hkS
      · simpa using hk j hj
    · rintro ⟨hk, hb⟩ k hkS
      by_cases hkj : k = j
      · subst hkj; simpa using hb
      · simpa [Function.update_of_ne hkj] using hk k hkS hkj
  have hr : ∀ b : Fin 2, localize S A s (Function.update t j b) =
      if (∀ k, k ∉ S → k ≠ j → s k = t k) ∧ s j = b then
        (2 : ℂ)⁻¹ ^ L * ∑ w : Config L, A (splice S s w) (splice S t w) else 0 := by
    intro b
    simp only [localize, Matrix.of_apply, splice_update S hj]
    refine if_congr ?_ rfl rfl
    constructor
    · intro hk
      refine ⟨fun k hkS hkj => ?_, ?_⟩
      · simpa [Function.update_of_ne hkj] using hk k hkS
      · simpa using hk j hj
    · rintro ⟨hk, hb⟩ k hkS
      by_cases hkj : k = j
      · subst hkj; simpa using hb
      · simpa [Function.update_of_ne hkj] using hk k hkS hkj
  simp only [hl, hr]
  by_cases hrest : ∀ k, k ∉ S → k ≠ j → s k = t k
  · simp only [eq_true hrest, true_and]
    simp [mul_comm]
  · simp only [eq_false hrest, false_and, ↓reduceIte, mul_zero, zero_mul]

/-- For `r ≥ L` the ball is the whole chain and `localize` is the identity. -/
theorem localize_ball_of_le {L : ℕ} (i : Fin L) {r : ℕ} (hr : L ≤ r) (A : Op L) :
    localize (ball i r) A = A := by
  have hall : ∀ j : Fin L, j ∈ ball i r := by
    intro j
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  ext s t
  have hsp : ∀ (u w : Config L), splice (ball i r) u w = u := by
    intro u w
    funext k
    simp [splice, hall k]
  have hcond : ∀ j, j ∉ ball i r → s j = t j := fun j hj => absurd (hall j) hj
  simp only [localize, Matrix.of_apply, hsp]
  rw [if_pos (hcond), Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [← mul_pow, inv_mul_cancel₀ (two_ne_zero), one_pow, one_mul]

theorem ball_subset_succ {L : ℕ} (i : Fin L) (k : ℕ) : ball i k ⊆ ball i (k + 1) := by
  intro j hj
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  omega

theorem card_ball_le {L : ℕ} (i : Fin L) (k : ℕ) : (ball i k).card ≤ 2 * k + 1 := by
  have h : (ball i k).card ≤ (Finset.Icc (i.val - k) (i.val + k)).card := by
    apply Finset.card_le_card_of_injOn (fun j : Fin L => j.val)
    · intro j hj
      simp only [ball, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      simp only [Finset.coe_Icc, Set.mem_Icc]
      omega
    · intro a _ b _ hab
      exact Fin.ext hab
  rw [Nat.card_Icc] at h
  omega

end MFI
