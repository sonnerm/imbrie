import imbrie.ext.anderson.Conservation
import imbrie.ext.common.SiteOps

/-!
# Jordan–Wigner Majorana operators and the Anderson dressing

The adjoint of the Anderson dressing is the second-quantized orbital rotation.
This file proves that it acts linearly on the Jordan–Wigner operators:

  `star U * majorana a k * U = ∑ x, W x k • majorana a x`,   `a = 0, 1`,

where `U = dressing v` and `W = labeledBasis v` (rows are sites, columns are
orbitals). The proof for creation operators is the Laplace expansion of a
Slater determinant along the row of the created orbital; annihilation
operators follow by taking adjoints.
-/

open Matrix Finset MBL
open scoped Matrix.Norms.L2Operator
open Set.powersetCard

noncomputable section

namespace Anderson

/-! ### Single-site operators -/

theorem siteOp_add {L : ℕ} (i : Fin L) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i (A + B) = siteOp i A + siteOp i B := by
  ext s t
  simp only [siteOp, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem siteOp_smul {L : ℕ} (i : Fin L) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i (c • A) = c • siteOp i A := by
  ext s t
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem siteOp_mul_siteOp_apply {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (P Q : Matrix (Fin 2) (Fin 2) ℂ) (s t : Config L) :
    (siteOp i P * siteOp j Q) s t =
      if ∀ k, k ≠ i → k ≠ j → s k = t k then P (s i) (t i) * Q (s j) (t j) else 0 := by
  rw [MFI.siteOp_mul_apply]
  simp only [siteOp, Matrix.of_apply, Function.update_of_ne hij.symm]
  by_cases hag : ∀ k, k ≠ i → k ≠ j → s k = t k
  · simp only [eq_true hag, ↓reduceIte]
    rw [Finset.sum_eq_single (t i)]
    · have hc : ∀ k, k ≠ j → Function.update s i (t i) k = t k := by
        intro k hkj
        by_cases hki : k = i
        · subst hki
          simp
        · rw [Function.update_of_ne hki]
          exact hag k hki hkj
      simp only [eq_true hc, ↓reduceIte]
    · intro b _ hb
      have hc : ¬ ∀ k, k ≠ j → Function.update s i b k = t k := by
        intro h
        have := h i hij
        rw [Function.update_self] at this
        exact hb this
      simp only [eq_false hc, ↓reduceIte, mul_zero]
    · simp
  · simp only [eq_false hag, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b _
    have hc : ¬ ∀ k, k ≠ j → Function.update s i b k = t k := by
      intro h
      apply hag
      intro k hki hkj
      have := h k hkj
      rwa [Function.update_of_ne hki] at this
    simp only [eq_false hc, ↓reduceIte, mul_zero]

theorem siteOp_commute {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp i P * siteOp j Q = siteOp j Q * siteOp i P := by
  ext s t
  rw [siteOp_mul_siteOp_apply hij, siteOp_mul_siteOp_apply hij.symm]
  have hiff : (∀ k, k ≠ i → k ≠ j → s k = t k) ↔ (∀ k, k ≠ j → k ≠ i → s k = t k) :=
    ⟨fun h k hj hi => h k hi hj, fun h k hi hj => h k hj hi⟩
  rw [mul_comm]
  exact if_congr hiff rfl rfl

theorem star_pauli (a : Fin 3) : star (pauli a) = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.star_apply]

theorem pauli_mul_self (a : Fin 3) : pauli a * pauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem norm_siteOp_pauli_le {L : ℕ} (i : Fin L) (a : Fin 3) : ‖siteOp i (pauli a)‖ ≤ 1 :=
  MFI.norm_le_one_of_star_mul_self _ (by
    rw [star_siteOp, star_pauli, MFI.siteOp_mul_siteOp, pauli_mul_self, MFI.siteOp_one])

/-! ### The Jordan–Wigner string -/

/-- Sign of a bit: `+1` for an empty site, `-1` for an occupied one. -/
def zsign (b : Fin 2) : ℂ := if b = 1 then -1 else 1

theorem zsign_mul_self (b : Fin 2) : zsign b * zsign b = 1 := by
  unfold zsign
  split_ifs <;> norm_num

theorem siteOp_pauli_two {L : ℕ} (i : Fin L) :
    siteOp i (pauli 2) = Matrix.diagonal (fun s : Config L => zsign (s i)) := by
  ext s t
  by_cases hst : s = t
  · subst hst
    simp only [siteOp, Matrix.of_apply, Matrix.diagonal_apply_eq]
    simp only [implies_true, ↓reduceIte]
    generalize s i = b
    fin_cases b <;> simp [pauli, zsign]
  · rw [Matrix.diagonal_apply_ne _ hst]
    simp only [siteOp, Matrix.of_apply]
    split_ifs with hk
    · have hi : s i ≠ t i := by
        intro hi
        apply hst
        funext k
        by_cases hki : k = i
        · subst hki
          exact hi
        · exact hk k hki
      generalize s i = a at hi
      generalize t i = b at hi
      fin_cases a <;> fin_cases b <;> simp [pauli] at hi ⊢
    · rfl

/-- The sign of the Jordan–Wigner string through the sites below `k`. -/
def jwSign {L : ℕ} (k : ℕ) (s : Config L) : ℂ :=
  ∏ l : Fin L, if l.val < k then zsign (s l) else 1

/-- The Jordan–Wigner string `∏_{l < k} Z_l`. -/
def jw {L : ℕ} (k : ℕ) : Op L := Matrix.diagonal (jwSign k)

theorem jwSign_mul_self {L : ℕ} (k : ℕ) (s : Config L) : jwSign k s * jwSign k s = 1 := by
  unfold jwSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro l _
  split_ifs
  · exact zsign_mul_self _
  · exact one_mul _

theorem jwSign_congr {L : ℕ} {k : ℕ} {s t : Config L}
    (h : ∀ l : Fin L, l.val < k → s l = t l) : jwSign k s = jwSign k t := by
  unfold jwSign
  apply Finset.prod_congr rfl
  intro l _
  split_ifs with hl
  · rw [h l hl]
  · rfl

theorem star_jwSign {L : ℕ} (k : ℕ) (s : Config L) : star (jwSign k s) = jwSign k s := by
  unfold jwSign
  rw [star_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  unfold zsign
  split_ifs <;> simp

theorem jw_mul_self {L : ℕ} (k : ℕ) : (jw k : Op L) * jw k = 1 := by
  rw [jw, Matrix.diagonal_mul_diagonal]
  simp only [jwSign_mul_self]
  exact Matrix.diagonal_one

theorem star_jw {L : ℕ} (k : ℕ) : star (jw k : Op L) = jw k := by
  rw [jw, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  exact star_jwSign k s

theorem norm_jw_le {L : ℕ} (k : ℕ) : ‖(jw k : Op L)‖ ≤ 1 :=
  MFI.norm_le_one_of_star_mul_self _ (by rw [star_jw, jw_mul_self])

theorem jw_commute_siteOp {L : ℕ} {k : ℕ} {j : Fin L} (h : k ≤ j.val)
    (P : Matrix (Fin 2) (Fin 2) ℂ) : jw k * siteOp j P = siteOp j P * jw k := by
  ext s t
  rw [jw, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [siteOp, Matrix.of_apply]
  split_ifs with hk
  · have hj : jwSign k s = jwSign k t :=
      jwSign_congr fun l hl => hk l (fun e => by rw [e] at hl; omega)
    rw [hj, mul_comm]
  · simp

theorem jw_zero {L : ℕ} : (jw 0 : Op L) = 1 := by
  have h : jwSign (L := L) 0 = fun _ => 1 := by
    funext s
    simp [jwSign]
  rw [jw, h]
  exact Matrix.diagonal_one

theorem jw_succ {L : ℕ} {k : ℕ} (hk : k < L) :
    (jw (k + 1) : Op L) = jw k * siteOp ⟨k, hk⟩ (pauli 2) := by
  rw [siteOp_pauli_two, jw, jw, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  have hz : zsign (s ⟨k, hk⟩) =
      ∏ l : Fin L, if l = ⟨k, hk⟩ then zsign (s l) else 1 := by
    simp [Finset.prod_ite_eq']
  unfold jwSign
  rw [hz, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  by_cases h1 : l.val < k
  · have h2 : l ≠ ⟨k, hk⟩ := fun e => by rw [e] at h1; simp at h1
    have h3 : l.val < k + 1 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : l = ⟨k, hk⟩
    · subst h2
      simp
    · have h3 : ¬ l.val < k + 1 := by
        intro h3
        apply h2
        apply Fin.ext
        simp only
        omega
      simp [h1, h2, h3]

/-! ### Majorana operators -/

/-- `majorana 0 x = (∏_{l<x} Z_l) X_x` and `majorana 1 x = (∏_{l<x} Z_l) Y_x`. -/
def majorana {L : ℕ} (a : Fin 3) (x : Fin L) : Op L := jw x.val * siteOp x (pauli a)

theorem majorana_mul_self {L : ℕ} (a : Fin 3) (x : Fin L) :
    majorana a x * majorana a x = 1 := by
  unfold majorana
  calc
    jw x.val * siteOp x (pauli a) * (jw x.val * siteOp x (pauli a))
        = jw x.val * (siteOp x (pauli a) * jw x.val) * siteOp x (pauli a) := by
      simp only [mul_assoc]
    _ = jw x.val * (jw x.val * siteOp x (pauli a)) * siteOp x (pauli a) := by
      rw [jw_commute_siteOp le_rfl]
    _ = (jw x.val * jw x.val) * (siteOp x (pauli a) * siteOp x (pauli a)) := by
      simp only [mul_assoc]
    _ = 1 := by
      rw [jw_mul_self, MFI.siteOp_mul_siteOp, pauli_mul_self, MFI.siteOp_one, one_mul]

theorem star_majorana {L : ℕ} (a : Fin 3) (x : Fin L) : star (majorana a x) = majorana a x := by
  unfold majorana
  rw [star_mul, star_jw, star_siteOp, star_pauli, jw_commute_siteOp le_rfl]

theorem norm_majorana_le {L : ℕ} (a : Fin 3) (x : Fin L) : ‖majorana a x‖ ≤ 1 :=
  MFI.norm_le_one_of_star_mul_self _ (by rw [star_majorana, majorana_mul_self])

/-- A Majorana operator at `x` commutes with every operator at a site to its right. -/
theorem majorana_commute_siteOp {L : ℕ} (a : Fin 3) {x j : Fin L} (h : x.val < j.val)
    (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    majorana a x * siteOp j Q = siteOp j Q * majorana a x := by
  have hxj : x ≠ j := fun e => by rw [e] at h; omega
  unfold majorana
  rw [mul_assoc, siteOp_commute hxj, ← mul_assoc, jw_commute_siteOp h.le, mul_assoc]

theorem siteOp_pauli_eq {L : ℕ} (a : Fin 3) (x : Fin L) :
    siteOp x (pauli a) = jw x.val * majorana a x := by
  unfold majorana
  rw [← mul_assoc, jw_mul_self, one_mul]

theorem pauli_zero_mul_one : pauli 0 * pauli 1 = Complex.I • pauli 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem siteOp_pauli_two_eq {L : ℕ} (x : Fin L) :
    siteOp x (pauli 2) = (-Complex.I) • (majorana 0 x * majorana 1 x) := by
  have h : majorana 0 x * majorana 1 x = Complex.I • siteOp x (pauli 2) := by
    unfold majorana
    calc
      jw x.val * siteOp x (pauli 0) * (jw x.val * siteOp x (pauli 1))
          = jw x.val * (siteOp x (pauli 0) * jw x.val) * siteOp x (pauli 1) := by
        simp only [mul_assoc]
      _ = jw x.val * (jw x.val * siteOp x (pauli 0)) * siteOp x (pauli 1) := by
        rw [jw_commute_siteOp le_rfl]
      _ = (jw x.val * jw x.val) * (siteOp x (pauli 0) * siteOp x (pauli 1)) := by
        simp only [mul_assoc]
      _ = Complex.I • siteOp x (pauli 2) := by
        rw [jw_mul_self, MFI.siteOp_mul_siteOp, pauli_zero_mul_one, siteOp_smul, one_mul]
  rw [h, smul_smul]
  simp

/-! ### Creation operators -/

/-- Fill an empty site. -/
def raise : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1

/-- The Jordan–Wigner creation operator at site `x`. -/
def create {L : ℕ} (x : Fin L) : Op L := jw x.val * siteOp x raise

theorem star_create {L : ℕ} (x : Fin L) : star (create x) = jw x.val * siteOp x (star raise) := by
  unfold create
  rw [star_mul, star_jw, star_siteOp, jw_commute_siteOp le_rfl]

theorem pauli_zero_eq : pauli 0 = raise + star raise := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, raise, Matrix.single, Matrix.star_apply]

theorem pauli_one_eq : pauli 1 = Complex.I • raise - Complex.I • star raise := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, raise, Matrix.single, Matrix.star_apply]

theorem majorana_zero_eq {L : ℕ} (x : Fin L) : majorana 0 x = create x + star (create x) := by
  rw [star_create]
  unfold majorana create
  rw [pauli_zero_eq, siteOp_add, mul_add]

theorem majorana_one_eq {L : ℕ} (x : Fin L) :
    majorana 1 x = Complex.I • create x - Complex.I • star (create x) := by
  rw [star_create]
  unfold majorana create
  rw [pauli_one_eq, sub_eq_add_neg, ← neg_smul, siteOp_add, siteOp_smul, siteOp_smul, mul_add,
    mul_smul_comm, mul_smul_comm, neg_smul, ← sub_eq_add_neg]

theorem create_mul_apply {L : ℕ} (x : Fin L) (B : Op L) (c t : Config L) :
    (create x * B) c t =
      jwSign x.val c * (if c x = 1 then B (Function.update c x 0) t else 0) := by
  unfold create
  rw [mul_assoc, jw, Matrix.diagonal_mul, MFI.siteOp_mul_apply, Fin.sum_univ_two]
  congr 1
  generalize c x = b
  fin_cases b <;> simp [raise, Matrix.single]

theorem mul_create_apply {L : ℕ} (k : Fin L) (B : Op L) (c t : Config L) :
    (B * create k) c t =
      if t k = 0 then jwSign k.val t * B c (Function.update t k 1) else 0 := by
  unfold create
  rw [← mul_assoc, MFI.mul_siteOp_apply, Fin.sum_univ_two]
  simp only [jw, Matrix.mul_diagonal]
  have hj : jwSign k.val (Function.update t k 1) = jwSign k.val t :=
    jwSign_congr fun l hl =>
      Function.update_of_ne (fun e => by rw [e] at hl; omega) _ _
  rw [hj]
  generalize t k = b
  fin_cases b <;> simp [raise, Matrix.single, mul_comm]

/-! ### Particle number and the entries of the dressing -/

/-- The number of occupied sites. -/
def num {L : ℕ} (c : Config L) : ℕ := (occupiedSites L c).card

theorem num_configOf {L : ℕ} {n : Fin (L + 1)} (s : Fin n.val ↪o Fin L) :
    num (configOf s) = n.val := by
  have h := congrArg (fun z : Sectors L => z.1.val) (sectorIndex_configOf s)
  exact h

theorem adjoint_eq_zero_of_num_ne {L : ℕ} (v : Fin L → ℝ) (c u : Config L)
    (h : num c ≠ num u) : (star (dressing v : Op L)) c u = 0 := by
  rw [dressing_adjoint_apply, Matrix.blockDiagonal'_apply_ne _ _ _
    (fun e => h (congrArg Fin.val e))]
  rfl

theorem adjoint_configOf {L : ℕ} (v : Fin L → ℝ) {n : Fin (L + 1)}
    (s m : Fin n.val ↪o Fin L) :
    (star (dressing v : Op L)) (configOf s) (configOf m) =
      (slater (labeledBasis v) m s : ℂ) := by
  rw [dressing_adjoint_apply, sectorIndex_configOf, sectorIndex_configOf,
    Matrix.blockDiagonal'_apply_eq, sectorBasis_apply]
  simp

theorem occupiedSites_apply {L : ℕ} (c : Config L) :
    occupiedSites L c = univ.filter (fun i => c i = 1) := rfl

theorem num_update_zero {L : ℕ} (c : Config L) (x : Fin L) (h : c x = 1) :
    num (Function.update c x 0) + 1 = num c := by
  unfold num
  rw [occupiedSites_apply, occupiedSites_apply]
  have he : univ.filter (fun i => Function.update c x 0 i = 1) =
      (univ.filter (fun i => c i = 1)).erase x := by
    ext y
    by_cases hy : y = x
    · subst hy
      simp
    · simp [hy]
  rw [he, Finset.card_erase_add_one (by simp [h])]

theorem num_update_one {L : ℕ} (t : Config L) (k : Fin L) (h : t k = 0) :
    num (Function.update t k 1) = num t + 1 := by
  unfold num
  rw [occupiedSites_apply, occupiedSites_apply]
  have he : univ.filter (fun i => Function.update t k 1 i = 1) =
      insert k (univ.filter (fun i => t i = 1)) := by
    ext y
    by_cases hy : y = k
    · subst hy
      simp
    · simp [hy]
  rw [he, Finset.card_insert_of_notMem (by simp [h])]

theorem config_ext_one {L : ℕ} {c d : Config L} (h : ∀ x, c x = 1 ↔ d x = 1) : c = d := by
  funext x
  have hx := h x
  generalize c x = a at hx
  generalize d x = b at hx
  fin_cases a <;> fin_cases b <;> simp_all

theorem configOf_injective {L : ℕ} {n : Fin (L + 1)} :
    Function.Injective (configOf (L := L) (n := n)) := by
  intro s s' h
  have h1 := (sectorIndex L).symm.injective h
  simpa using h1

theorem sum_occupied {L : ℕ} {n : Fin (L + 1)} (s : Fin n.val ↪o Fin L) (f : Fin L → ℂ) :
    ∑ x, (if configOf s x = 1 then f x else 0) = ∑ b, f (s b) := by
  classical
  simp only [configOf_apply]
  rw [← Finset.sum_filter]
  have he : univ.filter (fun x => x ∈ Set.range s) = univ.map s.toEmbedding := by
    ext x
    simp
  rw [he, Finset.sum_map]
  rfl

theorem jwSign_configOf {L : ℕ} {n : Fin (L + 1)} (s : Fin n.val ↪o Fin L) (b : Fin n.val) :
    jwSign (s b).val (configOf s) = (-1 : ℂ) ^ b.val := by
  classical
  unfold jwSign zsign
  have hterm : ∀ l : Fin L,
      (if l.val < (s b).val then (if configOf s l = 1 then (-1 : ℂ) else 1) else 1) =
        if l ∈ (Finset.Iio b).map s.toEmbedding then (-1 : ℂ) else 1 := by
    intro l
    have hmem : l ∈ (Finset.Iio b).map s.toEmbedding ↔ l.val < (s b).val ∧ configOf s l = 1 := by
      rw [configOf_apply]
      simp only [Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding, Set.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨s.lt_iff_lt.mpr ha, a, rfl⟩
      · rintro ⟨hl, a, rfl⟩
        exact ⟨a, s.lt_iff_lt.mp hl, rfl⟩
    by_cases h1 : l.val < (s b).val <;> by_cases h2 : configOf s l = 1 <;>
      simp [h1, h2, hmem]
  simp only [hterm]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_map, Fin.card_Iio]

/-- Removing the `b`-th particle. -/
theorem update_zero_configOf {L : ℕ} (q : Fin (L + 1)) (hq : q.val + 1 < L + 1)
    (s : Fin (q.val + 1) ↪o Fin L) (b : Fin (q.val + 1)) :
    Function.update (configOf (n := ⟨q.val + 1, hq⟩) s) (s b) 0 =
      configOf (n := q) ((Fin.succAboveOrderEmb b).trans s) := by
  apply config_ext_one
  intro x
  rw [configOf_apply]
  by_cases hx : x = s b
  · subst hx
    rw [Function.update_self]
    constructor
    · intro h
      exact absurd h (by decide)
    · rintro ⟨a, ha⟩
      have h1 : b.succAbove a = b := s.injective ha
      exact absurd h1 (Fin.succAbove_ne b a)
  · rw [Function.update_of_ne hx, configOf_apply]
    constructor
    · rintro ⟨a, rfl⟩
      have hab : a ≠ b := fun e => hx (by rw [e])
      obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hab
      exact ⟨a', rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨b.succAbove a, rfl⟩

/-! ### Laplace expansion of Slater determinants -/

theorem slater_laplace {L q : ℕ} (W : Matrix (Fin L) (Fin L) ℝ)
    (m' s' : Fin (q + 1) → Fin L) (p : Fin (q + 1)) :
    slater W m' s' = ∑ b : Fin (q + 1), (-1) ^ (p.val + b.val) * W (s' b) (m' p) *
      slater W (m' ∘ p.succAbove) (s' ∘ b.succAbove) := by
  unfold slater
  rw [Matrix.det_succ_row _ p]
  rfl

theorem slater_laplace_zero {L q : ℕ} (W : Matrix (Fin L) (Fin L) ℝ)
    (m : Fin q → Fin L) (s' : Fin (q + 1) → Fin L) (k : Fin L) (hk : ∃ a, m a = k) :
    ∑ b : Fin (q + 1), (-1) ^ b.val * W (s' b) k * slater W m (s' ∘ b.succAbove) = 0 := by
  obtain ⟨a, rfl⟩ := hk
  have h := slater_laplace W (Fin.cons (m a) m) s' 0
  have h0 : slater W (Fin.cons (m a) m) s' = 0 := by
    unfold slater
    apply Matrix.det_zero_of_row_eq (i := 0) (j := a.succ) (Fin.succ_ne_zero a).symm
    funext b
    simp
  rw [h0] at h
  have hcomp : (Fin.cons (m a) m : Fin (q + 1) → Fin L) ∘ (0 : Fin (q + 1)).succAbove = m := by
    funext i
    simp
  simpa [hcomp] using h.symm

/-! ### Intertwining -/

theorem neg_one_pow_mul_self (p : ℕ) : ((-1 : ℂ) ^ p) * (-1) ^ p = 1 := by
  rw [← mul_pow]
  norm_num

/-- Entrywise form of `star U * create k = (∑ x, W x k • create x) * star U`. -/
theorem intertwine_apply {L : ℕ} (v : Fin L → ℝ) (k : Fin L) (c t : Config L) :
    (if t k = 0 then
        jwSign k.val t * (star (dressing v : Op L)) c (Function.update t k 1) else 0) =
      ∑ x, ((labeledBasis v x k : ℝ) : ℂ) * (jwSign x.val c *
        (if c x = 1 then (star (dressing v : Op L)) (Function.update c x 0) t else 0)) := by
  classical
  by_cases hnum : num c = num t + 1
  swap
  · have hLHS : (if t k = 0 then
        jwSign k.val t * (star (dressing v : Op L)) c (Function.update t k 1) else 0) = 0 := by
      split_ifs with h0
      · rw [adjoint_eq_zero_of_num_ne v _ _ (by rw [num_update_one t k h0]; exact hnum), mul_zero]
      · rfl
    rw [hLHS]
    symm
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with h1
    · have hne : num (Function.update c x 0) ≠ num t := by
        have := num_update_zero c x h1
        omega
      rw [adjoint_eq_zero_of_num_ne v _ _ hne, mul_zero, mul_zero]
    · simp
  · obtain ⟨n, s, rfl⟩ := exists_configOf c
    obtain ⟨q, m, rfl⟩ := exists_configOf t
    rw [num_configOf, num_configOf] at hnum
    obtain ⟨nv, hn⟩ := n
    simp only at hnum
    subst hnum
    -- the right-hand side as a sum over the particles of `s`
    have hR : (∑ x, ((labeledBasis v x k : ℝ) : ℂ) *
        (jwSign x.val (configOf (n := ⟨q.val + 1, hn⟩) s) *
          (if configOf (n := ⟨q.val + 1, hn⟩) s x = 1 then
            (star (dressing v : Op L))
              (Function.update (configOf (n := ⟨q.val + 1, hn⟩) s) x 0) (configOf m)
           else 0))) =
        ∑ b : Fin (q.val + 1), ((labeledBasis v (s b) k : ℝ) : ℂ) * ((-1) ^ b.val *
          ((slater (labeledBasis v) m (s ∘ b.succAbove) : ℝ) : ℂ)) := by
      simp only [mul_ite, mul_zero]
      rw [sum_occupied (n := ⟨q.val + 1, hn⟩) s]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [jwSign_configOf (n := ⟨q.val + 1, hn⟩) s b, update_zero_configOf q hn s b,
        adjoint_configOf]
      rfl
    rw [hR]
    by_cases h0 : configOf m k = 0
    · simp only [h0, ↓reduceIte]
      obtain ⟨n2, m2, hm2⟩ := exists_configOf (Function.update (configOf m) k 1)
      have hnum2 : n2.val = q.val + 1 := by
        rw [← num_configOf m2, ← hm2, num_update_one _ _ h0, num_configOf]
      obtain ⟨n2v, hn2⟩ := n2
      simp only at hnum2
      subst hnum2
      have hk : k ∈ Set.range m2 := by
        rw [← configOf_apply (n := ⟨q.val + 1, hn2⟩) m2 k, ← hm2, Function.update_self]
      obtain ⟨p, hp⟩ := hk
      have hm : (Fin.succAboveOrderEmb p).trans m2 = m := by
        apply configOf_injective (n := q)
        rw [← update_zero_configOf q hn2 m2 p, ← hm2, hp, Function.update_idem,
          ← h0, Function.update_eq_self]
      have hjw : jwSign k.val (configOf m) = (-1 : ℂ) ^ p.val := by
        have h1 : jwSign k.val (configOf m) =
            jwSign k.val (Function.update (configOf m) k 1) :=
          jwSign_congr fun l hl =>
            (Function.update_of_ne (fun e => by rw [e] at hl; omega) _ _).symm
        rw [h1, hm2, ← hp]
        exact jwSign_configOf (n := ⟨q.val + 1, hn2⟩) m2 p
      rw [hjw, hm2, adjoint_configOf (n := ⟨q.val + 1, hn⟩) v s m2,
        slater_laplace (labeledBasis v) m2 s p]
      have hmc : (m2 : Fin (q.val + 1) → Fin L) ∘ p.succAbove = m := by
        rw [← hm]
        rfl
      rw [hmc, hp]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pow_add]
      linear_combination
        ((-1 : ℂ) ^ b.val * ((labeledBasis v (s b) k : ℝ) : ℂ) *
          ((slater (labeledBasis v) m (s ∘ b.succAbove) : ℝ) : ℂ)) * neg_one_pow_mul_self p.val
    · simp only [h0, ↓reduceIte]
      have h1 : configOf m k = 1 := by
        generalize configOf m k = b at h0
        fin_cases b <;> simp_all
      have hk : ∃ a, m a = k := (configOf_apply m k).mp h1
      have hz := slater_laplace_zero (labeledBasis v) m s k hk
      have hz' := congrArg (fun r : ℝ => (r : ℂ)) hz
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_zero] at hz'
      rw [← hz']
      refine Finset.sum_congr rfl fun b _ => ?_
      ring

/-- The adjoint dressing rotates creation operators by the orbital matrix. -/
theorem adjoint_mul_create {L : ℕ} (v : Fin L → ℝ) (k : Fin L) :
    star (dressing v : Op L) * create k =
      (∑ x, ((labeledBasis v x k : ℝ) : ℂ) • create x) * star (dressing v : Op L) := by
  ext c t
  rw [mul_create_apply, Finset.sum_mul, Matrix.sum_apply]
  simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, create_mul_apply]
  exact intertwine_apply v k c t

theorem adjoint_mul_self {L : ℕ} (v : Fin L → ℝ) :
    star (dressing v : Op L) * (dressing v : Op L) = 1 :=
  Unitary.coe_star_mul_self (dressing v)

theorem self_mul_adjoint {L : ℕ} (v : Fin L → ℝ) :
    (dressing v : Op L) * star (dressing v : Op L) = 1 :=
  Unitary.coe_mul_star_self (dressing v)

theorem create_conj {L : ℕ} (v : Fin L → ℝ) (k : Fin L) :
    star (dressing v : Op L) * create k * (dressing v : Op L) =
      ∑ x, ((labeledBasis v x k : ℝ) : ℂ) • create x := by
  rw [adjoint_mul_create, mul_assoc, adjoint_mul_self, mul_one]

theorem star_create_conj {L : ℕ} (v : Fin L → ℝ) (k : Fin L) :
    star (dressing v : Op L) * star (create k) * (dressing v : Op L) =
      ∑ x, ((labeledBasis v x k : ℝ) : ℂ) • star (create x) := by
  have h := congrArg star (create_conj v k)
  rw [star_mul, star_mul, star_star, star_sum, ← mul_assoc] at h
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_smul]
  simp

/-- **Majorana rotation.** The Anderson dressing acts on the Jordan–Wigner
Majorana operators by the real orthogonal orbital matrix. -/
theorem majorana_conj {L : ℕ} (v : Fin L → ℝ) (a : Fin 3) (ha : a ≠ 2) (k : Fin L) :
    star (dressing v : Op L) * majorana a k * (dressing v : Op L) =
      ∑ x, ((labeledBasis v x k : ℝ) : ℂ) • majorana a x := by
  have h0 : a = 0 ∨ a = 1 := by
    fin_cases a <;> simp_all
  rcases h0 with rfl | rfl
  · simp only [majorana_zero_eq, mul_add, add_mul, create_conj, star_create_conj, smul_add,
      Finset.sum_add_distrib]
  · simp only [majorana_one_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, create_conj,
      star_create_conj, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_comm Complex.I]

end Anderson

end