import imbrie.ext.Definitions
import imbrie.ext.weak_link.Perturbation

/-!
# Sector-wise perturbation theory

An operator *acts only inside* a set of sites `F` (`BoundedMBL.FlipsIn`) if its matrix elements
vanish between configurations that differ at a site outside `F`. The spins outside `F` are
spectators: they label sectors, and the operator is block diagonal with respect to them.

The main result, `BoundedMBL.exists_sector_unitary`, applies `WeakLink.exists_unitary_near` in
every sector. A diagonal Hamiltonian perturbed by a Hermitian `V` acting only inside `F` is
diagonalized by a unitary acting only inside `F` and within `4 · 2^|F| · ν / δ` of the identity,
provided the energies of configurations that differ only inside `F` are `δ` apart and
`8 ‖V‖ ≤ 8 ν ≤ δ`. The bound does not depend on the length of the chain.

Two facts about the operator norm are used: a principal submatrix along an injective map has
norm at most that of the matrix (`norm_submatrix_le`), and a block-diagonal matrix has norm at
most the largest block norm (`norm_blockDiagonal_le`).
-/

namespace BoundedMBL

open Matrix MBL
open scoped Matrix.Norms.L2Operator

/-- `A` acts only inside `F`: its matrix elements vanish between configurations that differ at
a site outside `F`. (It may still depend on the spins outside `F`, which act as spectators.) -/
def FlipsIn {L : ℕ} (F : Finset (Fin L)) (A : Op L) : Prop :=
  ∀ s t : Config L, (∃ j, j ∉ F ∧ s j ≠ t j) → A s t = 0

section FlipsIn

variable {L : ℕ} {F G : Finset (Fin L)} {A B : Op L}

theorem FlipsIn.mono (h : FlipsIn F A) (hFG : F ⊆ G) : FlipsIn G A :=
  fun s t ⟨j, hj, hst⟩ => h s t ⟨j, fun hjF => hj (hFG hjF), hst⟩

theorem flipsIn_diagonal (F : Finset (Fin L)) (d : Config L → ℂ) :
    FlipsIn F (Matrix.diagonal d) := by
  rintro s t ⟨j, -, hst⟩
  exact Matrix.diagonal_apply_ne _ fun h => hst (by rw [h])

theorem flipsIn_one (F : Finset (Fin L)) : FlipsIn F (1 : Op L) := by
  rintro s t ⟨j, -, hst⟩
  exact Matrix.one_apply_ne fun h => hst (by rw [h])

theorem FlipsIn.add (hA : FlipsIn F A) (hB : FlipsIn F B) : FlipsIn F (A + B) := by
  intro s t h
  rw [Matrix.add_apply, hA s t h, hB s t h, add_zero]

theorem FlipsIn.mul (hA : FlipsIn F A) (hB : FlipsIn F B) : FlipsIn F (A * B) := by
  rintro s t ⟨j, hj, hst⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hsu : s j = u j
  · rw [hB u t ⟨j, hj, fun h => hst (hsu.trans h)⟩, mul_zero]
  · rw [hA s u ⟨j, hj, hsu⟩, zero_mul]

theorem FlipsIn.star (hA : FlipsIn F A) : FlipsIn F (star A) := by
  rintro s t ⟨j, hj, hst⟩
  rw [Matrix.star_apply, hA t s ⟨j, hj, Ne.symm hst⟩, star_zero]

end FlipsIn

/-- A principal submatrix along an injective map (a compression, or a reindexing) has operator
norm at most that of the matrix. -/
theorem norm_submatrix_le {m N : Type*} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) (f : m → N) (hf : Function.Injective f) :
    ‖A.submatrix f f‖ ≤ ‖A‖ := by
  set P : Matrix N m ℂ := (1 : Matrix N N ℂ).submatrix id f with hP
  have hPP : Pᴴ * P = 1 := by
    ext a b
    simp [hP, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff]
  have hA : A.submatrix f f = Pᴴ * A * P := by
    ext a b
    simp [hP, Matrix.mul_apply, Matrix.one_apply]
  have h1 : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix m m ℂ)
    rw [conjTranspose_one, Matrix.one_mul] at h
    nlinarith [norm_nonneg (1 : Matrix m m ℂ)]
  have hPn : ‖P‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self P
    rw [hPP] at h
    nlinarith [norm_nonneg P]
  calc ‖A.submatrix f f‖ = ‖Pᴴ * A * P‖ := by rw [hA]
    _ ≤ ‖Pᴴ * A‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Pᴴ‖ * ‖A‖ * ‖P‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖A‖ * 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        gcongr
    _ = ‖A‖ := by ring

/-- The operator norm of a block-diagonal matrix is at most a uniform bound on the block
norms. -/
theorem norm_blockDiagonal_le {n W : Type*} [Fintype n] [DecidableEq n] [Fintype W]
    [DecidableEq W] (M : W → Matrix n n ℂ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ w, ‖M w‖ ≤ c) :
    ‖blockDiagonal M‖ ≤ c := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  let y : W → EuclideanSpace ℂ n := fun w => WithLp.toLp 2 fun i => x (i, w)
  have hval : ∀ w i, (toEuclideanCLM (n := n × W) (𝕜 := ℂ) (blockDiagonal M) x) (i, w)
      = (toEuclideanCLM (n := n) (𝕜 := ℂ) (M w) (y w)) i := by
    intro w i
    rw [ofLp_toEuclideanCLM, ofLp_toEuclideanCLM]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, y]
  have hx : ‖x‖ ^ 2 = ∑ w, ‖y w‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hBx : ‖toEuclideanCLM (n := n × W) (𝕜 := ℂ) (blockDiagonal M) x‖ ^ 2
      = ∑ w, ‖toEuclideanCLM (n := n) (𝕜 := ℂ) (M w) (y w)‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => by rw [hval w i]
  have hw : ∀ w, ‖toEuclideanCLM (n := n) (𝕜 := ℂ) (M w) (y w)‖ ≤ c * ‖y w‖ := by
    intro w
    have hMw := h w
    rw [Matrix.cstar_norm_def] at hMw
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have hsq : ‖toEuclideanCLM (n := n × W) (𝕜 := ℂ) (blockDiagonal M) x‖ ^ 2
      ≤ (c * ‖x‖) ^ 2 := by
    rw [hBx, mul_pow, hx, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hw w) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Block-wise perturbation for an abstract splitting `N ≃ n × W` of the index set into a block
index `n` and a sector label `W`. -/
theorem exists_block_unitary_of_solver {N n W : Type*} [Fintype N] [DecidableEq N] [Fintype n]
    [DecidableEq n] [Fintype W] [DecidableEq W] (φ : N ≃ n × W) (e : N → ℝ) (V : Matrix N N ℂ)
    (hV : V.IsHermitian) (hF : ∀ s t, (φ s).2 ≠ (φ t).2 → V s t = 0) (δ ν : ℝ)
    (hgap : ∀ s t, s ≠ t → (φ s).2 = (φ t).2 → δ ≤ |e s - e t|)
    (hν : ‖V‖ ≤ ν) {price : ℝ} (hp : 0 ≤ price)
    (solve : ∀ (E : n → ℝ) (B : Matrix n n ℂ), B.IsHermitian →
      (∀ a b, a ≠ b → δ ≤ |E a-E b|) → ‖B‖ ≤ ν →
      ∃ U : Matrix.unitaryGroup n ℂ,
        (∃ d : n → ℂ, U.val*(diagonal (fun a => (E a:ℂ))+B)*star U.val = diagonal d) ∧
        ‖U.val-1‖ ≤ price) :
    ∃ S : Matrix.unitaryGroup N ℂ, (∀ s t, (φ s).2 ≠ (φ t).2 → (S : Matrix N N ℂ) s t = 0) ∧
      (∃ D : N → ℂ,
        (S : Matrix N N ℂ) * (Matrix.diagonal (fun s => ((e s : ℝ) : ℂ)) + V)
          * star (S : Matrix N N ℂ) = Matrix.diagonal D) ∧
      ‖(S : Matrix N N ℂ) - 1‖ ≤ price := by
  let Vb : W → Matrix n n ℂ := fun w =>
    V.submatrix (fun a => φ.symm (a, w)) (fun a => φ.symm (a, w))
  let eb : W → n → ℝ := fun w a => e (φ.symm (a, w))
  have hinj : ∀ w, Function.Injective (fun a : n => φ.symm (a, w)) := fun w a b hab =>
    (Prod.mk.inj (φ.symm.injective hab)).1
  -- the Hamiltonian is block diagonal
  have hblock : (Matrix.diagonal (fun s => ((e s : ℝ) : ℂ)) + V).submatrix φ.symm φ.symm
      = blockDiagonal (fun w => Matrix.diagonal (fun a => ((eb w a : ℝ) : ℂ)) + Vb w) := by
    ext ⟨a, w⟩ ⟨b, w'⟩
    rw [submatrix_apply, blockDiagonal_apply, Matrix.add_apply]
    by_cases hw : w = w'
    · subst hw
      simp only [↓reduceIte, Matrix.add_apply, Vb, submatrix_apply]
      congr 1
      by_cases hab : a = b
      · subst hab
        rw [diagonal_apply_eq, diagonal_apply_eq]
      · rw [diagonal_apply_ne _ hab, diagonal_apply_ne _ fun h => hab (hinj w h)]
    · have hne : φ.symm (a, w) ≠ φ.symm (b, w') := fun h =>
        hw (Prod.mk.inj (φ.symm.injective h)).2
      simp only [hw, ↓reduceIte]
      rw [diagonal_apply_ne _ hne, hF _ _ (by simpa using hw), zero_add]
  have hVb : ∀ w, (Vb w).IsHermitian := fun w => hV.submatrix _
  have hex := fun w => solve (eb w) (Vb w) (hVb w)
    (fun a b hab => hgap _ _ (fun h => hab (hinj w h)) (by simp))
    ((norm_submatrix_le V _ (hinj w)).trans hν)
  choose U hUD hUn using hex
  choose D hD using hUD
  let Sm : Matrix N N ℂ := (blockDiagonal (fun w => (U w : Matrix n n ℂ))).submatrix φ φ
  have hstar : star Sm = (blockDiagonal (fun w => star (U w : Matrix n n ℂ))).submatrix φ φ := by
    rw [star_eq_conjTranspose, conjTranspose_submatrix, blockDiagonal_conjTranspose]
    rfl
  have hSS : Sm * star Sm = 1 := by
    have h1 : blockDiagonal (fun w => (U w : Matrix n n ℂ))
        * blockDiagonal (fun w => star (U w : Matrix n n ℂ)) = 1 := by
      rw [← blockDiagonal_mul, ← blockDiagonal_one]
      congr 1
      ext1 w
      exact Unitary.coe_mul_star_self (U w)
    rw [hstar, submatrix_mul_equiv, h1, submatrix_one_equiv]
  refine ⟨⟨Sm, Matrix.mem_unitaryGroup_iff.2 hSS⟩, ?_, ⟨fun s => D (φ s).2 (φ s).1, ?_⟩, ?_⟩
  · intro s t hst
    change (blockDiagonal (fun w => (U w : Matrix n n ℂ))) (φ s) (φ t) = 0
    rw [blockDiagonal_apply]
    simp only [hst, ↓reduceIte]
  · change Sm * _ * star Sm = _
    have hH : Matrix.diagonal (fun s => ((e s : ℝ) : ℂ)) + V
        = (blockDiagonal (fun w => Matrix.diagonal (fun a => ((eb w a : ℝ) : ℂ)) + Vb w)).submatrix
            φ φ := by
      rw [← hblock]
      ext s t
      simp
    have h3 : blockDiagonal (fun w => (U w : Matrix n n ℂ))
        * blockDiagonal (fun w => Matrix.diagonal (fun a => ((eb w a : ℝ) : ℂ)) + Vb w)
        * blockDiagonal (fun w => star (U w : Matrix n n ℂ))
        = blockDiagonal (fun w => Matrix.diagonal (D w)) := by
      rw [← blockDiagonal_mul, ← blockDiagonal_mul]
      congr 1
      ext1 w
      exact hD w
    rw [hstar, hH, submatrix_mul_equiv, submatrix_mul_equiv, h3]
    ext s t
    rw [submatrix_apply, blockDiagonal_apply]
    by_cases hst : s = t
    · subst hst
      simp
    · rw [diagonal_apply_ne _ hst]
      split_ifs with h2
      · exact diagonal_apply_ne _ fun h1 => hst (φ.injective (Prod.ext h1 h2))
      · rfl
  · change ‖Sm - 1‖ ≤ _
    have hS1 : Sm - 1
        = (blockDiagonal (fun w => (U w : Matrix n n ℂ) - 1)).submatrix φ φ := by
      rw [show (fun w => (U w : Matrix n n ℂ) - 1) = (fun w => (U w : Matrix n n ℂ)) - 1 from rfl,
        blockDiagonal_sub, blockDiagonal_one]
      calc Sm - 1 = Sm - (1 : Matrix (n × W) (n × W) ℂ).submatrix φ φ := by
            rw [submatrix_one_equiv]
        _ = _ := rfl
    rw [hS1]
    refine (norm_submatrix_le _ φ φ.injective).trans ?_
    refine norm_blockDiagonal_le _ _ hp fun w => ?_
    simpa using hUn w

theorem exists_block_unitary {N n W : Type*} [Fintype N] [DecidableEq N] [Fintype n]
    [DecidableEq n] [Fintype W] [DecidableEq W] (φ : N ≃ n × W) (e : N → ℝ) (V : Matrix N N ℂ)
    (hV : V.IsHermitian) (hF : ∀ s t, (φ s).2 ≠ (φ t).2 → V s t = 0) (δ ν : ℝ) (hδ : 0 < δ)
    (hgap : ∀ s t, s ≠ t → (φ s).2 = (φ t).2 → δ ≤ |e s - e t|)
    (hν : ‖V‖ ≤ ν) (hνδ : 8 * ν ≤ δ) :
    ∃ S : Matrix.unitaryGroup N ℂ, (∀ s t, (φ s).2 ≠ (φ t).2 → (S : Matrix N N ℂ) s t = 0) ∧
      (∃ D : N → ℂ,
        (S : Matrix N N ℂ) * (Matrix.diagonal (fun s => ((e s : ℝ) : ℂ)) + V)
          * star (S : Matrix N N ℂ) = Matrix.diagonal D) ∧
      ‖(S : Matrix N N ℂ) - 1‖ ≤ 4 * (Fintype.card n : ℝ) * ν / δ := by
  have hv0 := (norm_nonneg _).trans hν
  apply exists_block_unitary_of_solver φ e V hV hF δ ν hgap hν (by positivity)
  intro E B hb sep small
  have dh : (diagonal (fun a => (E a:ℂ))).IsHermitian := by
    rw [Matrix.IsHermitian, diagonal_conjTranspose]
    congr 1; ext; simp
  simpa using WeakLink.exists_unitary_near _ B dh hb 1 E (by simp) δ ν hδ sep small hνδ

/-- Sector-wise perturbation. `e` are diagonal energies, `V` a Hermitian perturbation acting
only inside `F`. If, for every fixed configuration of the spectators, the energies of
configurations differing only inside `F` are `δ` apart and `8 ‖V‖ ≤ δ`, then a unitary acting
only inside `F`, within `4 · 2^|F| · ν / δ` of the identity, diagonalizes `diagonal e + V`.
The bound does not depend on `L`. -/
theorem exists_sector_unitary {L : ℕ} (F : Finset (Fin L)) (e : Config L → ℝ) (V : Op L)
    (hV : V.IsHermitian) (hF : FlipsIn F V) (δ ν : ℝ) (hδ : 0 < δ)
    (hgap : ∀ s t : Config L, s ≠ t → (∀ j, j ∉ F → s j = t j) → δ ≤ |e s - e t|)
    (hν : ‖V‖ ≤ ν) (hνδ : 8 * ν ≤ δ) :
    ∃ S : Matrix.unitaryGroup (Config L) ℂ, FlipsIn F (S : Op L) ∧
      (∃ D : Config L → ℂ,
        (S : Op L) * (Matrix.diagonal (fun s => ((e s : ℝ) : ℂ)) + V) * star (S : Op L)
          = Matrix.diagonal D) ∧
      ‖(S : Op L) - 1‖ ≤ 4 * (2 : ℝ) ^ F.card * ν / δ := by
  let φ : Config L ≃ ({j // j ∈ F} → Fin 2) × ({j // j ∉ F} → Fin 2) :=
    Equiv.piEquivPiSubtypeProd (fun j => j ∈ F) (fun _ => Fin 2)
  have hφ : ∀ (s : Config L) (j : Fin L) (hj : j ∉ F), (φ s).2 ⟨j, hj⟩ = s j := fun _ _ _ => rfl
  obtain ⟨S, hS, hD, hn⟩ := exists_block_unitary φ e V hV
    (fun s t hst => by
      obtain ⟨⟨j, hj⟩, hne⟩ := Function.ne_iff.1 hst
      exact hF s t ⟨j, hj, by rwa [hφ, hφ] at hne⟩)
    δ ν hδ
    (fun s t hst h => hgap s t hst fun j hj => by
      have := congrFun h ⟨j, hj⟩
      rwa [hφ, hφ] at this)
    hν hνδ
  have hcard : (Fintype.card ({j // j ∈ F} → Fin 2) : ℝ) = (2 : ℝ) ^ F.card := by
    simp
  refine ⟨S, ?_, hD, by rwa [hcard] at hn⟩
  rintro s t ⟨j, hj, hst⟩
  refine hS s t fun h => hst ?_
  have := congrFun h ⟨j, hj⟩
  rwa [hφ, hφ] at this

end BoundedMBL
