import imbrie.ext.weak_link.Blocks

/-!
The interval Hamiltonian as a function of the disorder coordinates of the interval:
locality, linearity, measurability, a norm bound on the cube, and a point of the cube
at which the Hamiltonian is diagonal with well separated entries.
-/

open MBL Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace WeakLink

/-! ### Membership in `intervalCoords` -/

theorem mem_intervalCoords (o m : ℕ) (j : ℕ × Fin 7) :
    j ∈ intervalCoords o m ↔
      ∃ k, j.1 = o + k ∧ ((k < m ∧ j.2.val < 3) ∨ (k + 1 < m ∧ 4 ≤ j.2.val)) := by
  obtain ⟨a, b⟩ := j
  simp only [intervalCoords, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro (⟨k, c, ⟨hk, hc⟩, rfl, rfl⟩ | ⟨k, c, ⟨hk, hc⟩, rfl, rfl⟩)
    · refine ⟨k, rfl, Or.inl ⟨hk, ?_⟩⟩
      rcases hc with rfl | rfl | rfl <;> decide
    · refine ⟨k, rfl, Or.inr ⟨by omega, ?_⟩⟩
      rcases hc with rfl | rfl | rfl <;> decide
  · rintro ⟨k, hak, (⟨hk, hb⟩ | ⟨hk, hb⟩)⟩
    · have h3 : ∀ b : Fin 7, b.val < 3 → b = 0 ∨ b = 1 ∨ b = 2 := by decide
      exact Or.inl ⟨k, b, ⟨hk, h3 b hb⟩, hak.symm, rfl⟩
    · have h4 : ∀ b : Fin 7, 4 ≤ b.val → b = 4 ∨ b = 5 ∨ b = 6 := by decide
      exact Or.inr ⟨k, b, ⟨by omega, h4 b hb⟩, hak.symm, rfl⟩

theorem field_mem_intervalCoords (o m : ℕ) {k : ℕ} (hk : k < m) (α : Fin 3) :
    ((o + k, ⟨α.val, by omega⟩) : ℕ × Fin 7) ∈ intervalCoords o m :=
  (mem_intervalCoords o m _).2 ⟨k, rfl, Or.inl ⟨hk, α.isLt⟩⟩

theorem exchange_mem_intervalCoords (o m : ℕ) {k : ℕ} (hk : k + 1 < m) (α : Fin 3) :
    ((o + k, ⟨4 + α.val, by omega⟩) : ℕ × Fin 7) ∈ intervalCoords o m :=
  (mem_intervalCoords o m _).2 ⟨k, rfl, Or.inr ⟨hk, Nat.le_add_right 4 α.val⟩⟩

theorem bond_not_mem_intervalCoords (o m j : ℕ) :
    ((j, 3) : ℕ × Fin 7) ∉ intervalCoords o m := by
  rw [mem_intervalCoords]
  rintro ⟨k, -, (⟨-, h⟩ | ⟨-, h⟩)⟩
  · exact absurd (show (3 : Fin 7).val < 3 from h) (by decide)
  · exact absurd (show 4 ≤ (3 : Fin 7).val from h) (by decide)

theorem card_intervalCoords_le (o m : ℕ) : (intervalCoords o m).card ≤ 6 * m := by
  unfold intervalCoords
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le
    (s := Finset.range m ×ˢ ({0, 1, 2} : Finset (Fin 7)))
    (f := fun p : ℕ × Fin 7 => (o + p.1, p.2))
  have h2 := Finset.card_image_le
    (s := Finset.range (m - 1) ×ˢ ({4, 5, 6} : Finset (Fin 7)))
    (f := fun p : ℕ × Fin 7 => (o + p.1, p.2))
  rw [Finset.card_product, Finset.card_range] at h1 h2
  have c1 : ({0, 1, 2} : Finset (Fin 7)).card = 3 := by decide
  have c2 : ({4, 5, 6} : Finset (Fin 7)).card = 3 := by decide
  rw [c1] at h1
  rw [c2] at h2
  omega

/-! ### The parameters of a patched sample -/

theorem bondVar_patch (o m : ℕ) (ω : Disorder) (v : intervalCoords o m → ℝ) (j : ℕ) :
    bondVar (patch (intervalCoords o m) ω v) j = bondVar ω j := by
  have h := bond_not_mem_intervalCoords o m j
  simp only [bondVar, patch, h, ↓reduceDIte]

theorem field_patch (o m : ℕ) (ω : Disorder) (v : intervalCoords o m → ℝ) {k : ℕ} (hk : k < m)
    (α : Fin 3) :
    field (patch (intervalCoords o m) ω v) (o + k) α =
      v ⟨(o + k, ⟨α.val, by omega⟩), field_mem_intervalCoords o m hk α⟩ := by
  have h := field_mem_intervalCoords o m hk α
  simp only [field, patch, h, ↓reduceDIte]

theorem exchange_patch (o m : ℕ) (ω : Disorder) (v : intervalCoords o m → ℝ) {k : ℕ}
    (hk : k + 1 < m) (α : Fin 3) :
    exchange (patch (intervalCoords o m) ω v) (o + k) α =
      v ⟨(o + k, ⟨4 + α.val, by omega⟩), exchange_mem_intervalCoords o m hk α⟩ := by
  have h := exchange_mem_intervalCoords o m hk α
  simp only [exchange, patch, h, ↓reduceDIte]

/-- Changing the coordinates of one interval does not affect a disjoint interval. -/
theorem intervalHam_patch_disjoint (o m o' m' : ℕ) (h : o + m ≤ o' ∨ o' + m' ≤ o)
    (ω : Disorder) (v : intervalCoords o m → ℝ) :
    intervalHam (patch (intervalCoords o m) ω v) o' m' = intervalHam ω o' m' := by
  have hout : ∀ k, k < m' → ∀ b : Fin 7, ((o' + k, b) : ℕ × Fin 7) ∉ intervalCoords o m := by
    intro k hk b hmem
    obtain ⟨k', hk', hcase⟩ := (mem_intervalCoords o m _).1 hmem
    dsimp only at hk'
    rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  unfold intervalHam
  refine chainHam_congr m' (fun k hk => ?_) (fun k _ => ?_) (fun k hk => ?_)
  · funext α
    have hn := hout k hk ⟨α.val, by omega⟩
    simp only [field, patch, hn, ↓reduceDIte]
  · rw [bondVar_patch]
  · funext α
    have hn := hout k (by omega) ⟨4 + α.val, by omega⟩
    simp only [exchange, patch, hn, ↓reduceDIte]

/-- The interval Hamiltonian is linear in the coordinates of the interval. -/
theorem intervalHam_patch_add (o m : ℕ) (ω : Disorder) (y v : intervalCoords o m → ℝ) (r : ℝ) :
    intervalHam (patch (intervalCoords o m) ω (y + r • v)) o m =
      intervalHam (patch (intervalCoords o m) ω y) o m +
        (r : ℂ) • intervalHam (patch (intervalCoords o m) ω v) o m := by
  unfold intervalHam
  simp only [bondVar_patch]
  rw [← chainHam_smul m r (fun k => field (patch (intervalCoords o m) ω v) (o + k))
      (fun k => coupling (bondVar ω (o + k)))
      (fun k => exchange (patch (intervalCoords o m) ω v) (o + k)),
    ← chainHam_add]
  refine chainHam_congr m (fun k hk => ?_) (fun k _ => rfl) (fun k hk => ?_)
  · funext α
    simp only [field_patch o m ω _ hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · funext α
    simp only [exchange_patch o m ω _ hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem intervalHam_patch_smul (o m : ℕ) (ω : Disorder) (s : ℝ) (y : intervalCoords o m → ℝ) :
    intervalHam (patch (intervalCoords o m) ω (s • y)) o m =
      (s : ℂ) • intervalHam (patch (intervalCoords o m) ω y) o m := by
  unfold intervalHam
  simp only [bondVar_patch]
  rw [← chainHam_smul m s (fun k => field (patch (intervalCoords o m) ω y) (o + k))
      (fun k => coupling (bondVar ω (o + k)))
      (fun k => exchange (patch (intervalCoords o m) ω y) (o + k))]
  refine chainHam_congr m (fun k hk => ?_) (fun k _ => rfl) (fun k hk => ?_)
  · funext α
    simp only [field_patch o m ω _ hk, Pi.smul_apply, smul_eq_mul]
  · funext α
    simp only [exchange_patch o m ω _ hk, Pi.smul_apply, smul_eq_mul]

/-- Patching with the sample's own coordinates changes nothing. -/
theorem patch_self (I : Finset (ℕ × Fin 7)) (ω : Disorder) :
    patch I ω (fun i => ω i.val) = ω := by
  funext j
  unfold patch
  split_ifs <;> rfl

/-! ### Measurability -/

theorem measurable_coupling : Measurable coupling := by
  unfold coupling
  refine Measurable.ite (measurableSet_eq) measurable_const ?_
  fun_prop

theorem measurable_intervalHam_apply (o m : ℕ) (s t : Config m) :
    Measurable fun ω : Disorder => intervalHam ω o m s t := by
  unfold intervalHam chainHam
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_sum _ fun i _ => Measurable.add ?_ ?_
  · refine Finset.measurable_sum _ fun α _ => Measurable.mul_const ?_ _
    exact Complex.measurable_ofReal.comp (measurable_pi_apply _)
  · by_cases h : i.val + 1 < m
    · simp only [h, ↓reduceDIte, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      refine Measurable.mul ?_ (Finset.measurable_sum _ fun α _ => Measurable.mul_const ?_ _)
      · exact Complex.measurable_ofReal.comp
          (measurable_coupling.comp (measurable_pi_apply _))
      · exact Complex.measurable_ofReal.comp (measurable_pi_apply _)
    · simp only [h, ↓reduceDIte, Matrix.zero_apply]
      exact measurable_const

theorem measurable_intervalHam_patch_apply (o m : ℕ) (ω : Disorder) (s t : Config m) :
    Measurable fun v : intervalCoords o m → ℝ =>
      intervalHam (patch (intervalCoords o m) ω v) o m s t :=
  (measurable_intervalHam_apply o m s t).comp
    ((measurable_patch (intervalCoords o m)).comp (measurable_const.prodMk measurable_id))

/-! ### Norm bound -/

theorem abs_coupling_le_one (l : ℝ) : |coupling l| ≤ 1 := by
  rw [abs_of_nonneg (coupling_nonneg l)]
  unfold coupling
  split_ifs
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos _).le)

theorem norm_intervalHam_patch_le (o m : ℕ) (ω : Disorder) (v : intervalCoords o m → ℝ)
    (hv : ∀ i, |v i| ≤ 1) :
    ‖intervalHam (patch (intervalCoords o m) ω v) o m‖ ≤ 6 * m := by
  unfold intervalHam
  rw [chainHam_congr m
    (f' := fun k α => if k < m then field (patch (intervalCoords o m) ω v) (o + k) α else 0)
    (c' := fun k => coupling (bondVar (patch (intervalCoords o m) ω v) (o + k)))
    (e' := fun k α =>
      if k + 1 < m then exchange (patch (intervalCoords o m) ω v) (o + k) α else 0)
    (fun k hk => by funext α; simp only [hk, ↓reduceIte]) (fun k _ => rfl)
    (fun k hk => by funext α; simp only [hk, ↓reduceIte])]
  refine norm_chainHam_le m _ _ _ (fun k α => ?_) (fun k => abs_coupling_le_one _)
    (fun k α => ?_)
  · by_cases hk : k < m
    · simp only [hk, ↓reduceIte]
      rw [field_patch o m ω v hk]
      exact hv _
    · simp only [hk, ↓reduceIte, abs_zero, zero_le_one]
  · by_cases hk : k + 1 < m
    · simp only [hk, ↓reduceIte]
      rw [exchange_patch o m ω v hk]
      exact hv _
    · simp only [hk, ↓reduceIte, abs_zero, zero_le_one]

/-! ### The diagonal point -/

private theorem sep_aux (d : ℕ → ℝ) (hd : ∀ k, d k = 0 ∨ d k = 2 ∨ d k = -2) :
    ∀ m, (∃ k, k < m ∧ d k ≠ 0) →
      2 * (1 / 2 : ℝ) ^ m ≤ |∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) * d k| := by
  intro m
  induction m with
  | zero =>
    rintro ⟨k, hk, -⟩
    omega
  | succ m ih =>
    intro hex
    rw [Finset.sum_range_succ]
    have hp : (0 : ℝ) < (1 / 2) ^ m := by positivity
    have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) ^ m / 2 := by
      rw [pow_succ]
      ring
    rw [hpow]
    by_cases hA : ∃ k, k < m ∧ d k ≠ 0
    · rcases le_abs.1 (ih hA) with h2 | h2
      · rw [le_abs]
        left
        rcases hd m with h | h | h <;> rw [h] <;> linarith
      · rw [le_abs]
        right
        rcases hd m with h | h | h <;> rw [h] <;> linarith
    · have hS : ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) * d k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have h0 : d k = 0 := by
          by_contra h
          exact hA ⟨k, Finset.mem_range.1 hk, h⟩
        rw [h0, mul_zero]
      have hm : d m ≠ 0 := by
        obtain ⟨k, hk, hk0⟩ := hex
        have hkm : k = m := by
          by_contra hne
          exact hA ⟨k, by omega, hk0⟩
        exact hkm ▸ hk0
      rw [hS, zero_add]
      rcases hd m with h | h | h
      · exact absurd h hm
      · rw [h, le_abs]
        left
        linarith
      · rw [h, le_abs]
        right
        linarith

private theorem fin7_field_eq_two :
    ∀ α : Fin 3, ((⟨α.val, by omega⟩ : Fin 7) = 2) ↔ α = 2 := by decide

private theorem fin7_exchange_ne_two :
    ∀ α : Fin 3, ¬ ((⟨4 + α.val, by omega⟩ : Fin 7) = 2) := by decide

/-- Distinct spin configurations have separated energies in the diagonal
field with dyadic site strengths. -/
theorem dyadic_spin_separation (m : ℕ) :
    ∀ s t : Config m, s ≠ t → (1 / 2 : ℝ) ^ m ≤
      |(∑ k : Fin m, (1 / 2 : ℝ) ^ (k.val + 1) * (if s k = 1 then -1 else 1)) -
       (∑ k : Fin m, (1 / 2 : ℝ) ^ (k.val + 1) * (if t k = 1 then -1 else 1))| := by
  intro s t hst
  let d : ℕ → ℝ := fun k =>
    if h : k < m then
      (if s ⟨k, h⟩ = 1 then (-1 : ℝ) else 1) - (if t ⟨k, h⟩ = 1 then (-1 : ℝ) else 1)
    else 0
  have hd : ∀ k, d k = 0 ∨ d k = 2 ∨ d k = -2 := by
    intro k
    simp only [d]
    split_ifs <;> norm_num
  have hsum : (∑ k : Fin m, (1 / 2 : ℝ) ^ (k.val + 1) * (if s k = 1 then -1 else 1)) -
      (∑ k : Fin m, (1 / 2 : ℝ) ^ (k.val + 1) * (if t k = 1 then -1 else 1)) =
      ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) * d k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1) * d k) m,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [d, k.isLt, ↓reduceDIte, Fin.eta]
    ring
  have hex : ∃ k, k < m ∧ d k ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hst
    refine ⟨k.val, k.isLt, ?_⟩
    have h2 : ∀ a b : Fin 2, a ≠ 1 → b ≠ 1 → a = b := by decide
    simp only [d, k.isLt, ↓reduceDIte, Fin.eta]
    by_cases hs : s k = 1 <;> by_cases ht : t k = 1
    · exact absurd (hs.trans ht.symm) hk
    · simp only [hs, ht, ↓reduceIte]
      norm_num
    · simp only [hs, ht, ↓reduceIte]
      norm_num
    · exact absurd (h2 _ _ hs ht) hk
  rw [hsum]
  have hp : (0 : ℝ) < (1 / 2) ^ m := by positivity
  linarith [sep_aux d hd m hex]

/-- A point of the cube at which the interval Hamiltonian is diagonal with well separated
entries: fields `2^{-(k+1)}` along `z`, no exchange. -/
theorem exists_diagonal_point (o m : ℕ) (ω : Disorder) :
    ∃ v₀ : intervalCoords o m → ℝ, (∀ i, |v₀ i| ≤ 1) ∧
      ∃ f : Config m → ℝ,
        intervalHam (patch (intervalCoords o m) ω v₀) o m =
          Matrix.diagonal (fun s => ((f s : ℝ) : ℂ)) ∧
        ∀ s t, s ≠ t → (1 / 2 : ℝ) ^ m ≤ |f s - f t| := by
  refine ⟨fun i => if i.val.2 = 2 then (1 / 2 : ℝ) ^ (i.val.1 - o + 1) else 0, fun i => ?_,
    fun s => ∑ k : Fin m, (1 / 2 : ℝ) ^ (k.val + 1) * (if s k = 1 then -1 else 1), ?_, ?_⟩
  · dsimp only
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · rw [abs_zero]
      exact zero_le_one
  · rw [← chainHam_diagonal m (fun k => (1 / 2 : ℝ) ^ (k + 1))
      (fun k => coupling (bondVar ω (o + k)))]
    unfold intervalHam
    refine chainHam_congr m (fun k hk => ?_) (fun k _ => ?_) (fun k hk => ?_)
    · funext α
      rw [field_patch o m ω _ hk]
      simp only [fin7_field_eq_two, Nat.add_sub_cancel_left]
    · rw [bondVar_patch]
    · funext α
      rw [exchange_patch o m ω _ hk]
      simp only [fin7_exchange_ne_two, ↓reduceIte]
  · exact dyadic_spin_separation m

end WeakLink