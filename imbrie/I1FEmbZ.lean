import imbrie.I1FTens
import imbrie.I1FCalc
import imbrie.I1FEmb

/-!
# I1FEmbZ: the `Z` basis of a set of sites, spectral resolutions on a set, products of `Z`

Tool file of the `I1F*` family (log `imbrie/I1F_log.md`), continuing `I1FEmb`.

* `zproj n σ`: the `Z`-basis projectors of `n` (rank one on `n`, `atomic_zproj`; a complete family,
  `zproj_isRes`); an operator commuting with every `Z_i`, `i ∈ n`, commutes with them
  (`commute_zproj`).
* `atomic_emb_colQ`: the column projectors of a unitary frame on `Cfg n`, tensor the identity, are
  rank one on `n`; `exists_res_on`: an operator supported on `B` is resolved by rank-one projectors
  on `B` (its spectral decomposition on `ℋ_B`).
* `zprod n = Π_{i ∈ n} Z_i` (the bare atoms are its real multiples): Hermitian, supported on `n`,
  commuting with every `Z_i`.
-/

set_option autoImplicit false

noncomputable section

namespace I1FEmbZ

open Matrix MBL I1FTens I1FCalc I1FEmb

variable {L : ℕ}

/-! ### The `Z` basis, rank-one projectors from a unitary frame, resolutions on a set -/

/-- The projector of a column of a unitary frame on `Cfg n`, tensor the identity, is rank one on
`n`. -/
theorem atomic_emb_colQ (n : Finset (Fin L)) {W : Matrix (Cfg n) (Cfg n) ℂ}
    (hW : W ∈ unitaryGroup (Cfg n) ℂ) (a : Cfg n) : Atomic n (emb n (colQ W a)) where
  herm := by rw [emb_star, colQ_star]
  idem := by rw [emb_mul, (colQ_isRes hW).idem]
  ne := by
    intro h
    have h1 : colQ W a = 0 := emb_injective n (h.trans (emb_zero n).symm)
    have h2 := congrFun (congrFun (unitary_mul' hW).1 a) a
    rw [Matrix.mul_apply, one_apply_eq] at h2
    have h3 : ∀ j, W j a = 0 := fun j => by
      have := congrFun (congrFun h1 j) j
      simp only [colQ, vecMulVec_apply, Matrix.zero_apply] at this
      rcases mul_eq_zero.mp this with h4 | h4
      · exact h4
      · simpa using h4
    simp [conjTranspose_apply, h3] at h2
  loc := loc_emb n _
  min A hA := by
    refine ⟨∑ k, ∑ l, star (W k a) * restr n A k l * W l a, ?_⟩
    conv_lhs => rw [← emb_restr hA]
    rw [emb_mul, emb_mul, ← emb_smul]
    congr 1
    ext i j
    simp only [colQ, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The `Z`-basis projector of `n` at `σ`. -/
def zproj (n : Finset (Fin L)) (σ : Cfg n) : Op L := eU n σ σ

theorem colQ_one (n : Finset (Fin L)) (σ : Cfg n) :
    colQ (1 : Matrix (Cfg n) (Cfg n) ℂ) σ = Matrix.single σ σ 1 := by
  ext a b
  simp only [colQ, vecMulVec_apply, one_apply, single_apply]
  by_cases ha : σ = a
  · subst ha
    by_cases hb : σ = b
    · subst hb
      simp
    · simp [hb, Ne.symm hb]
  · simp [ha, Ne.symm ha]

theorem atomic_zproj (n : Finset (Fin L)) (σ : Cfg n) : Atomic n (zproj n σ) := by
  rw [zproj, eU, ← colQ_one]
  exact atomic_emb_colQ n (one_mem _) σ

theorem zproj_isRes (n : Finset (Fin L)) : IsRes (zproj n) where
  idem σ := (atomic_zproj n σ).idem
  orth σ τ h := by
    unfold zproj
    rw [eU_mul]
    simp [h]
  sum := sum_eU_diag n

theorem zproj_apply (n : Finset (Fin L)) (σ : Cfg n) (s t : Config L) :
    zproj n σ s t = if s = t ∧ rs n s = σ then 1 else 0 := by
  simp only [zproj, eU, emb_apply, single_apply]
  by_cases hst : s = t
  · subst hst
    simp only [implies_true, ↓reduceIte, true_and]
    by_cases h : σ = rs n s
    · simp [h]
    · simp [h, Ne.symm h]
  · have : ¬ (s = t ∧ rs n s = σ) := fun h => hst h.1
    simp only [this, ↓reduceIte]
    by_cases h : ∀ j, j ∉ n → s j = t j
    · simp only [eq_true h, ↓reduceIte]
      rw [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      apply absurd _ hst
      funext j
      by_cases hj : j ∈ n
      · exact (congrFun h1.symm ⟨j, hj⟩).trans (congrFun h2 ⟨j, hj⟩)
      · exact h j hj
    · simp only [eq_false h, ↓reduceIte]

/-- An operator that commutes with `Z_i` has entries only between configurations that agree at
`i`. -/
theorem entry_eq_zero_of_commute_Zs {X : Op L} {i : Fin L} (h : Commute X (Zs i)) {s t : Config L}
    (hst : s i ≠ t i) : X s t = 0 := by
  have h1 := congrFun (congrFun h.eq s) t
  rw [Zs_eq_diagonal, mul_diagonal, diagonal_mul] at h1
  have h2 : (if t i = 0 then (1 : ℂ) else -1) ≠ (if s i = 0 then (1 : ℂ) else -1) := by
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (s i) with hs | hs <;> rcases h01 (t i) with ht | ht
    · exact absurd (hs.trans ht.symm) hst
    · norm_num [hs, ht]
    · norm_num [hs, ht]
    · exact absurd (hs.trans ht.symm) hst
  have h3 : X s t * ((if t i = 0 then (1 : ℂ) else -1) - (if s i = 0 then (1 : ℂ) else -1)) = 0 := by
    rw [mul_sub, h1, mul_comm]
    ring
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact h4
  · exact absurd (sub_eq_zero.mp h4) h2

/-- Commuting with every `Z_i`, `i ∈ n`, is commuting with the `Z` basis of `n`. -/
theorem commute_zproj {n : Finset (Fin L)} {X : Op L} (h : ∀ i ∈ n, Commute X (Zs i)) (σ : Cfg n) :
    Commute X (zproj n σ) := by
  show X * zproj n σ = zproj n σ * X
  ext s t
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single t, Finset.sum_eq_single s]
  · rw [zproj_apply, zproj_apply]
    by_cases hX : X s t = 0
    · simp [hX]
    · have hr : rs n s = rs n t := funext fun i => by
        by_contra hne
        exact hX (entry_eq_zero_of_commute_Zs (h i.1 i.2) hne)
      simp [hr]
  · intro u _ hu
    rw [zproj_apply]
    simp [Ne.symm hu]
  · intro h'
    exact absurd (Finset.mem_univ _) h'
  · intro u _ hu
    rw [zproj_apply]
    simp [hu]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- **An operator on `B` is resolved by rank-one projectors on `B`** (its spectral decomposition
on `ℋ_B`). -/
theorem exists_res_on {B : Finset (Fin L)} {k : Op L} (hk : Loc B k) (hkh : star k = k) :
    ∃ (F : Cfg B → Op L) (lam : Cfg B → ℝ), (∀ a, Atomic B (F a)) ∧ IsRes F ∧
      k = resOp F lam := by
  have hr : (restr B k).IsHermitian := by
    ext σ τ
    simp only [conjTranspose_apply, restr, of_apply]
    have := congrFun (congrFun hkh (glue B σ 0)) (glue B τ 0)
    rw [star_apply] at this
    exact this
  refine ⟨fun a => emb B (colQ (hr.eigenvectorUnitary : Matrix (Cfg B) (Cfg B) ℂ) a),
    hr.eigenvalues, fun a => atomic_emb_colQ B hr.eigenvectorUnitary.2 a, ?_, ?_⟩
  · have h := colQ_isRes hr.eigenvectorUnitary.2
    exact ⟨fun a => by rw [emb_mul, h.idem], fun a b hab => by rw [emb_mul, h.orth a b hab, emb_zero],
      by rw [← emb_sum, h.sum, emb_one]⟩
  · conv_lhs => rw [← emb_restr hk, ← resOp_canQ hr]
    simp only [resOp, canQ, emb_sum, emb_smul]

/-! ### Products of `Z` (the bare atoms) -/

/-- `Π_{i ∈ n} Z_i`. -/
def zprod (n : Finset (Fin L)) : Op L :=
  diagonal fun s => ∏ i ∈ n, (if s i = 0 then (1 : ℂ) else -1)

theorem zprod_star (n : Finset (Fin L)) : star (zprod n) = zprod n := by
  unfold zprod
  rw [star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext s
  rw [Pi.star_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem loc_zprod (n : Finset (Fin L)) : Loc n (zprod n) := by
  apply loc_of_entry
  · intro s t h j _
    unfold zprod at h
    by_contra hne
    exact h (diagonal_apply_ne _ (fun e => hne (congrFun e j)))
  · intro s t j hj b b'
    unfold zprod
    simp only [diagonal_apply]
    have hiff : ∀ c : Fin 2, (Function.update s j c = Function.update t j c) ↔
        (∀ k, k ≠ j → s k = t k) := by
      intro c
      constructor
      · intro h k hk
        have := congrFun h k
        rwa [Function.update_of_ne hk, Function.update_of_ne hk] at this
      · intro h
        funext k
        by_cases hk : k = j
        · subst hk
          simp
        · rw [Function.update_of_ne hk, Function.update_of_ne hk]
          exact h k hk
    have hprod : ∀ c : Fin 2, ∏ i ∈ n, (if Function.update s j c i = 0 then (1 : ℂ) else -1) =
        ∏ i ∈ n, (if s i = 0 then (1 : ℂ) else -1) := by
      intro c
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (fun h => hj (by rw [← h]; exact hi))]
    simp only [hiff, hprod]

theorem commute_Zs_zprod (n : Finset (Fin L)) (i : Fin L) : Commute (Zs i) (zprod n) := by
  rw [Zs_eq_diagonal]
  show diagonal _ * diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

end I1FEmbZ
