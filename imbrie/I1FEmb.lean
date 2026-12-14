import imbrie.I1FTens
import imbrie.I1FCalc

/-!
# I1FEmb: operators of a set of sites, rank-one projectors on it, compression

Tool file of the `I1F*` family (log `imbrie/I1F_log.md`). No statement of the paper is proved here;
these are the facts about the tensor product `ℋ_Λ = ℋ_n ⊗ ℋ_{Λ∖n}` that `i1_structure.md` 4.3
(Lemma Dec, Lemma Ctx, "a complete family of rank-one orthogonal projectors `E_y` on `ℋ_c`") uses
without comment.

* `emb n a = a ⊗ 1` for a matrix `a` on the configurations `Cfg n` of `n` (an algebra
  homomorphism, `*`-preserving); `loc_emb`; `emb_restr`: every operator supported on `n` is one.
* `loc_of_entry`: supports from entries (the converse of `I1FTens.Loc.entry_zero`, `entry_ov`).
* Matrix units `eU n σ τ`, blocks `blk n A σ τ = Σ_ρ e_{ρσ} A e_{τρ}`: `sum_eU_mul_blk`
  (`A = Σ e_{στ} A_{στ}`), `loc_blk` (`A` on `n ∪ m` gives blocks on `m`).
* `Atomic n F`: `F` is a rank-one projector on `ℋ_n` tensor the identity (Hermitian idempotent,
  nonzero, supported on `n`, `F 𝒜_n F = ℂ F`). `Atomic.compress` (`F A F = F a`, `a` on `m`, for `A`
  on `n ∪ m`), `Atomic.mul` (products over disjoint sets), `atomic_emb_colQ`, `atomic_zproj`.
* (in `I1FEmbZ`) `zproj n σ`, the `Z`-basis projectors of `n`; `exists_res_on`, the spectral
  decomposition on `ℋ_B` of an operator on `B`; `zprod n = Π_{i ∈ n} Z_i`.
* `exists_eq_sum_of_commute`, `commute_of_atomic`: an operator on `n` that commutes with a complete
  family of rank-one projectors on `n` is diagonal in it; two such commute (the Corollary of Lemma
  Dec, "the algebra is abelian").
-/

set_option autoImplicit false

noncomputable section

namespace I1FEmb

open Matrix MBL I1FTens I1FCalc

variable {L : ℕ}

/-! ### Configurations of a set of sites -/

/-- Configurations of the sites of `n`. -/
abbrev Cfg (n : Finset (Fin L)) := ↥n → Fin 2

/-- Restriction to `n`. -/
def rs (n : Finset (Fin L)) (s : Config L) : Cfg n := fun i => s i.1

/-- `σ` on `n`, `s` off `n`. -/
def glue (n : Finset (Fin L)) (σ : Cfg n) (s : Config L) : Config L :=
  fun j => if h : j ∈ n then σ ⟨j, h⟩ else s j

theorem rs_glue (n : Finset (Fin L)) (σ : Cfg n) (s : Config L) : rs n (glue n σ s) = σ := by
  funext i
  simp [rs, glue, i.2]

theorem glue_of_not_mem {n : Finset (Fin L)} (σ : Cfg n) (s : Config L) {j : Fin L} (hj : j ∉ n) :
    glue n σ s j = s j := by
  simp [glue, hj]

theorem glue_rs {n : Finset (Fin L)} {u s : Config L} (h : ∀ j, j ∉ n → u j = s j) :
    glue n (rs n u) s = u := by
  funext j
  by_cases hj : j ∈ n
  · simp [glue, rs, hj]
  · rw [glue_of_not_mem _ _ hj, h j hj]

theorem rs_update {n : Finset (Fin L)} (s : Config L) {j : Fin L} (hj : j ∉ n) (b : Fin 2) :
    rs n (Function.update s j b) = rs n s := by
  funext i
  simp only [rs]
  exact Function.update_of_ne (fun h => hj (by rw [← h]; exact i.2)) _ _

theorem glue_eq_ov (n : Finset (Fin L)) (s w : Config L) : glue n (rs n s) w = ov nᶜ w s := by
  funext j
  by_cases hj : j ∈ n
  · rw [ov_of_not_mem _ _ (fun h => (Finset.mem_compl.mp h) hj)]
    simp [glue, rs, hj]
  · rw [glue_of_not_mem _ _ hj, ov_of_mem _ _ (Finset.mem_compl.mpr hj)]

/-- The configurations that agree with `s` off `n` are the `Cfg n`. -/
theorem sum_fiber (n : Finset (Fin L)) (s : Config L) {M : Type*} [AddCommMonoid M]
    (f : Cfg n → M) :
    ∑ u : Config L, (if ∀ j, j ∉ n → u j = s j then f (rs n u) else 0) = ∑ σ, f σ := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (rs n) (fun σ => glue n σ s) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j hj => glue_of_not_mem σ s hj
  · intro u hu
    exact glue_rs (Finset.mem_filter.mp hu).2
  · intro σ _
    exact rs_glue n σ s
  · intro u _
    rfl

/-! ### Supports from entries -/

theorem agree_update_iff {n : Finset (Fin L)} (s t : Config L) (j : Fin L) (b : Fin 2) :
    (∀ k, k ∉ n → Function.update s j b k = Function.update t j b k) ↔
      (∀ k, k ∉ n → k ≠ j → s k = t k) := by
  constructor
  · intro h k hk hkj
    have := h k hk
    rwa [Function.update_of_ne hkj, Function.update_of_ne hkj] at this
  · intro h k hk
    by_cases hkj : k = j
    · subst hkj
      simp
    · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
      exact h k hk hkj

/-- An operator whose entries vanish unless the configurations agree off `n`, and do not change
when both configurations are overwritten off `n` at one site, is supported on `n`. -/
theorem loc_of_entry {n : Finset (Fin L)} {A : Op L}
    (h0 : ∀ s t, A s t ≠ 0 → ∀ j, j ∉ n → s j = t j)
    (h1 : ∀ s t, ∀ j, j ∉ n → ∀ b b' : Fin 2,
      A (Function.update s j b) (Function.update t j b) =
        A (Function.update s j b') (Function.update t j b')) :
    Loc n A := by
  intro j hj P
  show siteOp j P * A = A * siteOp j P
  ext s t
  rw [MFI.siteOp_mul_apply, MFI.mul_siteOp_apply]
  have hL : ∑ b : Fin 2, P (s j) b * A (Function.update s j b) t =
      P (s j) (t j) * A (Function.update s j (t j)) t := by
    refine Finset.sum_eq_single (t j) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    have : A (Function.update s j b) t = 0 := by
      by_contra hne
      exact hb (by simpa using h0 _ _ hne j hj)
    rw [this, mul_zero]
  have hR : ∑ b : Fin 2, A s (Function.update t j b) * P b (t j) =
      A s (Function.update t j (s j)) * P (s j) (t j) := by
    refine Finset.sum_eq_single (s j) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    have : A s (Function.update t j b) = 0 := by
      by_contra hne
      exact hb (by simpa using (h0 _ _ hne j hj).symm)
    rw [this, zero_mul]
  have e := h1 s t j hj (t j) (s j)
  rw [Function.update_eq_self, Function.update_eq_self] at e
  rw [hL, hR, e, mul_comm]

/-! ### The embedding `a ↦ a ⊗ 1` -/

/-- `a ⊗ 1_{Λ∖n}` for a matrix `a` on the configurations of `n`. -/
def emb (n : Finset (Fin L)) (a : Matrix (Cfg n) (Cfg n) ℂ) : Op L :=
  Matrix.of fun s t => if ∀ j, j ∉ n → s j = t j then a (rs n s) (rs n t) else 0

theorem emb_apply (n : Finset (Fin L)) (a : Matrix (Cfg n) (Cfg n) ℂ) (s t : Config L) :
    emb n a s t = if ∀ j, j ∉ n → s j = t j then a (rs n s) (rs n t) else 0 := rfl

theorem loc_emb (n : Finset (Fin L)) (a : Matrix (Cfg n) (Cfg n) ℂ) : Loc n (emb n a) := by
  apply loc_of_entry
  · intro s t h
    by_contra hc
    exact h (by rw [emb_apply]; exact ite_eq_right_iff.mpr fun h' => absurd h' hc)
  · intro s t j hj b b'
    simp only [emb_apply, rs_update _ hj, agree_update_iff]

theorem emb_mul (n : Finset (Fin L)) (a b : Matrix (Cfg n) (Cfg n) ℂ) :
    emb n a * emb n b = emb n (a * b) := by
  ext s t
  rw [Matrix.mul_apply, emb_apply, Matrix.mul_apply]
  by_cases hst : ∀ j, j ∉ n → s j = t j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hst), ← sum_fiber n s (fun σ => a (rs n s) σ * b σ (rs n t))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [emb_apply]
    by_cases hu : ∀ j, j ∉ n → u j = s j
    · have h1 : ∀ j, j ∉ n → s j = u j := fun j hj => (hu j hj).symm
      have h2 : ∀ j, j ∉ n → u j = t j := fun j hj => (hu j hj).trans (hst j hj)
      simp only [eq_true h1, eq_true h2, eq_true hu, ↓reduceIte]
    · have h1 : ¬ ∀ j, j ∉ n → s j = u j := fun h => hu fun j hj => (h j hj).symm
      simp only [eq_false h1, eq_false hu, ↓reduceIte, zero_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hst)]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [emb_apply]
    by_cases h1 : ∀ j, j ∉ n → s j = u j
    · have h2 : ¬ ∀ j, j ∉ n → u j = t j := fun h => hst fun j hj => (h1 j hj).trans (h j hj)
      simp only [eq_false h2, ↓reduceIte, mul_zero]
    · simp only [eq_false h1, ↓reduceIte, zero_mul]

theorem emb_one (n : Finset (Fin L)) : emb n (1 : Matrix (Cfg n) (Cfg n) ℂ) = 1 := by
  ext s t
  rw [emb_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · simp only [hst, ↓reduceIte]
    by_cases h : ∀ j, j ∉ n → s j = t j
    · have hr : rs n s ≠ rs n t := by
        intro hr
        apply hst
        funext j
        by_cases hj : j ∈ n
        · exact congrFun hr ⟨j, hj⟩
        · exact h j hj
      simp only [eq_true h, hr, ↓reduceIte]
    · simp only [eq_false h, ↓reduceIte]

theorem emb_star (n : Finset (Fin L)) (a : Matrix (Cfg n) (Cfg n) ℂ) :
    star (emb n a) = emb n (star a) := by
  ext s t
  rw [star_apply, emb_apply, emb_apply, star_apply]
  by_cases h : ∀ j, j ∉ n → t j = s j
  · have h' : ∀ j, j ∉ n → s j = t j := fun j hj => (h j hj).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
  · have h' : ¬ ∀ j, j ∉ n → s j = t j := fun h' => h fun j hj => (h' j hj).symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h'), star_zero]

theorem emb_add (n : Finset (Fin L)) (a b : Matrix (Cfg n) (Cfg n) ℂ) :
    emb n (a + b) = emb n a + emb n b := by
  ext s t
  simp only [emb_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem emb_smul (n : Finset (Fin L)) (c : ℂ) (a : Matrix (Cfg n) (Cfg n) ℂ) :
    emb n (c • a) = c • emb n a := by
  ext s t
  simp only [emb_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem emb_zero (n : Finset (Fin L)) : emb n (0 : Matrix (Cfg n) (Cfg n) ℂ) = 0 := by
  ext s t
  simp [emb_apply]

/-- `emb` as an algebra homomorphism. -/
def embA (n : Finset (Fin L)) : Matrix (Cfg n) (Cfg n) ℂ →ₐ[ℂ] Op L where
  toFun := emb n
  map_one' := emb_one n
  map_mul' a b := (emb_mul n a b).symm
  map_zero' := emb_zero n
  map_add' := emb_add n
  commutes' c := by
    show emb n (algebraMap ℂ _ c) = algebraMap ℂ _ c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, emb_smul, emb_one]

theorem emb_sum {ι : Type*} (s : Finset ι) (n : Finset (Fin L))
    (a : ι → Matrix (Cfg n) (Cfg n) ℂ) : emb n (∑ i ∈ s, a i) = ∑ i ∈ s, emb n (a i) :=
  map_sum (embA n) a s

/-- The block of an operator at the all-zero configuration off `n`. -/
def restr (n : Finset (Fin L)) (A : Op L) : Matrix (Cfg n) (Cfg n) ℂ :=
  Matrix.of fun σ τ => A (glue n σ 0) (glue n τ 0)

/-- Every operator supported on `n` is `a ⊗ 1`. -/
theorem emb_restr {n : Finset (Fin L)} {A : Op L} (h : Loc n A) : emb n (restr n A) = A := by
  ext s t
  rw [emb_apply]
  by_cases hst : ∀ j, j ∉ n → s j = t j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hst)]
    simp only [restr, of_apply, glue_eq_ov]
    exact h.entry_ov nᶜ disjoint_compl_right 0 s t
      (fun j hj => hst j (Finset.mem_compl.mp hj))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hst)]
    obtain ⟨j, hj, hne⟩ : ∃ j, j ∉ n ∧ s j ≠ t j := by
      by_contra hc
      exact hst fun j hj => by_contra fun hne => hc ⟨j, hj, hne⟩
    exact (h.entry_zero hj hne).symm

theorem restr_emb (n : Finset (Fin L)) (a : Matrix (Cfg n) (Cfg n) ℂ) : restr n (emb n a) = a := by
  ext σ τ
  simp only [restr, of_apply, emb_apply, rs_glue]
  rw [ite_eq_left_of_eq_true _ _ (eq_true fun j hj => by
    rw [glue_of_not_mem _ _ hj, glue_of_not_mem _ _ hj])]

theorem emb_injective (n : Finset (Fin L)) : Function.Injective (emb n) := fun a b h => by
  rw [← restr_emb n a, ← restr_emb n b, h]

/-! ### Matrix units and blocks -/

/-- The matrix unit `|σ⟩⟨τ| ⊗ 1`. -/
def eU (n : Finset (Fin L)) (σ τ : Cfg n) : Op L := emb n (Matrix.single σ τ 1)

theorem eU_mul (n : Finset (Fin L)) (σ τ ρ κ : Cfg n) :
    eU n σ τ * eU n ρ κ = if τ = ρ then eU n σ κ else 0 := by
  unfold eU
  rw [emb_mul]
  by_cases h : τ = ρ
  · subst h
    rw [single_mul_single_same, one_mul]
    simp
  · have h0 : Matrix.single σ τ (1 : ℂ) * Matrix.single ρ κ 1 = 0 := by
      ext a b
      simp only [Matrix.mul_apply, single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : σ = a ∧ τ = c <;> by_cases h2 : ρ = c ∧ κ = b <;> simp_all
    rw [h0, emb_zero]
    simp [h]

theorem sum_eU_diag (n : Finset (Fin L)) : ∑ σ, eU n σ σ = 1 := by
  unfold eU
  rw [← emb_sum, ← emb_one n]
  congr 1
  ext σ τ
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [single_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd (h1.symm.trans h2) h

theorem loc_eq_sum_eU {n : Finset (Fin L)} {X : Op L} (h : Loc n X) :
    X = ∑ σ, ∑ τ, restr n X σ τ • eU n σ τ := by
  conv_lhs => rw [← emb_restr h, matrix_eq_sum_single (restr n X)]
  rw [emb_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [emb_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold eU
  rw [← emb_smul, smul_single, smul_eq_mul, mul_one]

/-- The block `A_{στ} = Σ_ρ e_{ρσ} A e_{τρ}`. -/
def blk (n : Finset (Fin L)) (A : Op L) (σ τ : Cfg n) : Op L := ∑ ρ, eU n ρ σ * A * eU n τ ρ

theorem eU_mul_blk (n : Finset (Fin L)) (A : Op L) (α β σ τ : Cfg n) :
    eU n α β * blk n A σ τ = eU n α σ * A * eU n τ β := by
  unfold blk
  rw [Finset.mul_sum, Finset.sum_eq_single β]
  · rw [← mul_assoc, ← mul_assoc, eU_mul]
    simp
  · intro ρ _ hρ
    rw [← mul_assoc, ← mul_assoc, eU_mul]
    simp [Ne.symm hρ]
  · intro h
    exact absurd (Finset.mem_univ β) h

theorem blk_mul_eU (n : Finset (Fin L)) (A : Op L) (α β σ τ : Cfg n) :
    blk n A σ τ * eU n α β = eU n α σ * A * eU n τ β := by
  unfold blk
  rw [Finset.sum_mul, Finset.sum_eq_single α]
  · rw [mul_assoc, eU_mul]
    simp
  · intro ρ _ hρ
    rw [mul_assoc, eU_mul]
    simp [hρ]
  · intro h
    exact absurd (Finset.mem_univ α) h

theorem commute_eU_blk (n : Finset (Fin L)) (A : Op L) (α β σ τ : Cfg n) :
    Commute (eU n α β) (blk n A σ τ) := by
  show eU n α β * blk n A σ τ = blk n A σ τ * eU n α β
  rw [eU_mul_blk, blk_mul_eU]

/-- Operators on `n` commute with the blocks. -/
theorem commute_blk {n : Finset (Fin L)} {X : Op L} (hX : Loc n X) (A : Op L) (σ τ : Cfg n) :
    Commute X (blk n A σ τ) := by
  rw [loc_eq_sum_eU hX]
  exact Commute.sum_left _ _ _ fun α _ => Commute.sum_left _ _ _ fun β _ =>
    (commute_eU_blk n A α β σ τ).smul_left _

theorem sum_eU_mul_blk (n : Finset (Fin L)) (A : Op L) :
    ∑ σ, ∑ τ, eU n σ τ * blk n A σ τ = A := by
  have h : ∀ σ τ, eU n σ τ * blk n A σ τ = eU n σ σ * A * eU n τ τ := fun σ τ => eU_mul_blk n A σ τ σ τ
  simp only [h]
  rw [← sum_mul_mul_sum' n A]
  rw [sum_eU_diag, one_mul, mul_one]
where
  sum_mul_mul_sum' (n : Finset (Fin L)) (A : Op L) :
      (∑ σ, eU n σ σ) * A * (∑ τ, eU n τ τ) = ∑ σ, ∑ τ, eU n σ σ * A * eU n τ τ := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]

theorem loc_blk {n m : Finset (Fin L)} {A : Op L} (hA : Loc (n ∪ m) A) (hd : Disjoint n m)
    (σ τ : Cfg n) : Loc m (blk n A σ τ) := by
  have h1 : Loc (n ∪ m) (blk n A σ τ) := by
    refine loc_sum _ _ fun ρ _ => ?_
    exact (((loc_emb n _).mono Finset.subset_union_left).mul hA).mul
      ((loc_emb n _).mono Finset.subset_union_left)
  have h2 : Loc nᶜ (blk n A σ τ) := by
    intro j hj P
    have hjn : j ∈ n := by simpa using hj
    exact commute_blk ((loc_siteOp j P).mono (Finset.singleton_subset_iff.mpr hjn)) A σ τ
  have h3 := h1.sdiff h2
  rwa [Finset.union_sdiff_left, Finset.sdiff_eq_self_of_disjoint hd.symm] at h3

/-! ### Rank-one projectors on a set of sites -/

/-- **`F` is a rank-one projector on `ℋ_n`, tensor the identity.** -/
structure Atomic (n : Finset (Fin L)) (F : Op L) : Prop where
  herm : star F = F
  idem : F * F = F
  ne : F ≠ 0
  loc : Loc n F
  min : ∀ A, Loc n A → ∃ c : ℂ, F * A * F = c • F

/-- **Compression.** `F A F = F a` with `a` on `m`, for `F` rank one on `n` and `A` on `n ∪ m`. -/
theorem Atomic.compress {n m : Finset (Fin L)} {F A : Op L} (hF : Atomic n F)
    (hA : Loc (n ∪ m) A) (hd : Disjoint n m) :
    ∃ a : Op L, Loc m a ∧ F * A * F = F * a ∧ Commute F a := by
  choose c hc using fun σ τ => hF.min (eU n σ τ) (loc_emb n _)
  refine ⟨∑ σ, ∑ τ, c σ τ • blk n A σ τ,
    loc_sum _ _ fun σ _ => loc_sum _ _ fun τ _ => (loc_blk hA hd σ τ).smul _, ?_,
    Commute.sum_right _ _ _ fun σ _ => Commute.sum_right _ _ _ fun τ _ =>
      (commute_blk hF.loc A σ τ).smul_right _⟩
  conv_lhs => rw [← sum_eU_mul_blk n A]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_smul_comm, ← mul_assoc, mul_assoc (F * eU n σ τ), ← (commute_blk hF.loc A σ τ).eq,
    ← mul_assoc, hc σ τ, smul_mul_assoc]

/-- The compression of a Hermitian operator can be taken Hermitian. -/
theorem Atomic.compress_herm {n m : Finset (Fin L)} {F A : Op L} (hF : Atomic n F)
    (hA : Loc (n ∪ m) A) (hAh : star A = A) (hd : Disjoint n m) :
    ∃ a : Op L, Loc m a ∧ star a = a ∧ F * A * F = F * a ∧ Commute F a := by
  obtain ⟨a, ha, he, hc⟩ := hF.compress hA hd
  have hc' : Commute F (star a) := by
    have := hc.star_star
    rw [hF.herm] at this
    exact this
  have hFa : F * star a = F * A * F := by
    calc F * star a = star a * star F := by rw [hF.herm, hc'.eq]
      _ = star (F * a) := (star_mul F a).symm
      _ = star (F * A * F) := by rw [he]
      _ = F * A * F := by rw [star_mul, star_mul, hAh, hF.herm, mul_assoc]
  refine ⟨(1 / 2 : ℂ) • (a + star a), ((ha.add ha.conjTranspose).smul _), ?_, ?_, ?_⟩
  · rw [star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  · rw [mul_smul_comm, mul_add, hFa, ← he, ← two_smul ℂ (F * A * F), smul_smul]
    norm_num
  · exact (hc.add_right hc').smul_right _

private theorem atomic_mul_ne {n m : Finset (Fin L)} {F G : Op L} (hF : Atomic n F)
    (hG : Atomic m G) (hd : Disjoint n m) : F * G ≠ 0 := by
  obtain ⟨s, t, hst⟩ : ∃ s t, F s t ≠ 0 := by
    by_contra hc
    exact hF.ne (Matrix.ext fun s t => by_contra fun h => hc ⟨s, t, h⟩)
  obtain ⟨s', t', hst'⟩ : ∃ s t, G s t ≠ 0 := by
    by_contra hc
    exact hG.ne (Matrix.ext fun s t => by_contra fun h => hc ⟨s, t, h⟩)
  have hnm : ∀ j ∈ m, j ∉ n := fun j hj hjn => Finset.disjoint_left.mp hd hjn hj
  -- `s`, `t` agree off `n`; `s'`, `t'` agree off `m`
  have hFst : ∀ j, j ∉ n → s j = t j := fun j hj => by
    by_contra hne
    exact hst (hF.loc.entry_zero hj hne)
  have hGst : ∀ j, j ∉ m → s' j = t' j := fun j hj => by
    by_contra hne
    exact hst' (hG.loc.entry_zero hj hne)
  intro h0
  have hentry := congrFun (congrFun h0 (ov m s' s)) (ov m t' t)
  rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single (ov m s' t)] at hentry
  · have e1 : F (ov m s' s) (ov m s' t) = F s t :=
      hF.loc.entry_ov m hd s' s t fun j hj => hFst j (hnm j hj)
    have e2 : G (ov m s' t) (ov m t' t) = G s' t' := by
      have := hG.loc.entry_ov mᶜ disjoint_compl_right s' (ov m s' t) (ov m t' t)
        (fun j hj => by
          rw [ov_of_not_mem _ _ (Finset.mem_compl.mp hj), ov_of_not_mem _ _ (Finset.mem_compl.mp hj)])
      have h1 : ov mᶜ s' (ov m s' t) = s' := by
        funext j
        by_cases hj : j ∈ m
        · rw [ov_of_not_mem _ _ (fun h => (Finset.mem_compl.mp h) hj), ov_of_mem _ _ hj]
        · rw [ov_of_mem _ _ (Finset.mem_compl.mpr hj)]
      have h2 : ov mᶜ s' (ov m t' t) = t' := by
        funext j
        by_cases hj : j ∈ m
        · rw [ov_of_not_mem _ _ (fun h => (Finset.mem_compl.mp h) hj), ov_of_mem _ _ hj]
        · rw [ov_of_mem _ _ (Finset.mem_compl.mpr hj)]
          exact hGst j hj
      rw [h1, h2] at this
      exact this.symm
    rw [e1, e2] at hentry
    exact mul_ne_zero hst hst' hentry
  · intro v _ hv
    by_cases hF0 : F (ov m s' s) v = 0
    · rw [hF0, zero_mul]
    · by_cases hG0 : G v (ov m t' t) = 0
      · rw [hG0, mul_zero]
      · exfalso
        apply hv
        funext j
        by_cases hj : j ∈ m
        · have := (by_contra fun hne => hF0 (hF.loc.entry_zero (hnm j hj) hne) :
            ov m s' s j = v j)
          rw [ov_of_mem _ _ hj] at this
          rw [ov_of_mem _ _ hj, this]
        · have := (by_contra fun hne => hG0 (hG.loc.entry_zero hj hne) : v j = ov m t' t j)
          rw [ov_of_not_mem _ _ hj] at this
          rw [ov_of_not_mem _ _ hj, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Products** of rank-one projectors on disjoint sets. -/
theorem Atomic.mul {n m : Finset (Fin L)} {F G : Op L} (hF : Atomic n F) (hG : Atomic m G)
    (hd : Disjoint n m) : Atomic (n ∪ m) (F * G) := by
  have hc : Commute F G := hF.loc.commute hG.loc hd
  refine ⟨?_, ?_, atomic_mul_ne hF hG hd, (hF.loc.mono Finset.subset_union_left).mul
    (hG.loc.mono Finset.subset_union_right), ?_⟩
  · rw [star_mul, hF.herm, hG.herm, hc.eq]
  · rw [mul_assoc, ← mul_assoc G F G, ← hc.eq, mul_assoc, hG.idem, ← mul_assoc, hF.idem]
  · intro A hA
    obtain ⟨a, ha, he, hac⟩ := hF.compress hA hd
    obtain ⟨c, hcG⟩ := hG.min a ha
    refine ⟨c, ?_⟩
    calc F * G * A * (F * G) = G * (F * A * F) * G := by
          conv_lhs => rw [show F * G * A = G * F * A by rw [hc.eq]]
          simp only [mul_assoc]
      _ = c • (F * G) := by
          rw [he, ← mul_assoc, ← hc.eq, mul_assoc, mul_assoc, ← mul_assoc G a G, hcG,
            mul_smul_comm]

/-- An operator on `n` that commutes with a complete family of rank-one projectors on `n` is
diagonal in it. -/
theorem exists_eq_sum_of_commute {n : Finset (Fin L)} {ι : Type*} [Fintype ι] {E : ι → Op L}
    (hE : IsRes E) (hEa : ∀ z, Atomic n (E z)) {X : Op L} (hX : Loc n X)
    (hc : ∀ z, Commute X (E z)) : ∃ c : ι → ℂ, X = ∑ z, c z • E z := by
  choose c hcz using fun z => (hEa z).min X hX
  refine ⟨c, ?_⟩
  calc X = (∑ z, E z) * X := by rw [hE.sum, one_mul]
    _ = ∑ z, E z * X * E z := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [mul_assoc, (hc z).eq, ← mul_assoc, hE.idem]
    _ = ∑ z, c z • E z := Finset.sum_congr rfl fun z _ => hcz z

/-- **Two such operators commute** (the algebra `𝔅` of `i1_structure.md` 4.3 is abelian). -/
theorem commute_of_atomic {n : Finset (Fin L)} {ι : Type*} [Fintype ι] {E : ι → Op L}
    (hE : IsRes E) (hEa : ∀ z, Atomic n (E z)) {X Y : Op L} (hX : Loc n X) (hY : Loc n Y)
    (hXc : ∀ z, Commute X (E z)) (hYc : ∀ z, Commute Y (E z)) : Commute X Y := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_of_commute hE hEa hX hXc
  obtain ⟨d, rfl⟩ := exists_eq_sum_of_commute hE hEa hY hYc
  show _ * _ = _ * _
  rw [hE.diag_mul_diag, hE.diag_mul_diag]
  exact Finset.sum_congr rfl fun z _ => by rw [mul_comm]

end I1FEmb
