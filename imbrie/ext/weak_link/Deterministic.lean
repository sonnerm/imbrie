import imbrie.ext.weak_link.Events
import imbrie.ext.weak_link.Decompose
import imbrie.ext.weak_link.Cuts
import imbrie.ext.weak_link.BlockDiag
import imbrie.ext.weak_link.Perturbation
import imbrie.ext.weak_link.Locality
import imbrie.ext.anderson.Exact

/-!
# The deterministic step of the single-scale argument

On the events `E1` (short blocks) and `E3` (separated spectrum of the decoupled chain), the
weak-link chain of length `L` is diagonalized by a unitary which is close to a product of
block unitaries; its dressed Pauli operators are therefore localized on balls of radius
`blockLen L` up to `e^{-L}`.
-/

open MBL Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace WeakLink

open Classical in
/-- The bond terms across the block boundaries of a composition. -/
private def cutPert {L : ℕ} (c : Composition L) (ω : Disorder) : Op L :=
  ∑ j : Fin L,
    (if ∃ h : j.val + 1 < L, c.index j ≠ c.index ⟨j.val + 1, h⟩
      then bondTerm L (fun i => coupling (bondVar ω i)) (exchange ω) j.val else 0)

/-- The decoupled chain along a composition. -/
def blockHam {L : ℕ} (c : Composition L) (ω : Disorder) : Op L :=
  ∑ i : Fin c.length, blockOp c i (intervalHam ω (c.sizeUpTo i) (c.blocksFun i))

private theorem hamiltonian_eq_blockHam_add {L : ℕ} (c : Composition L) (ω : Disorder) :
    hamiltonian L ω = blockHam c ω + cutPert c ω :=
  chainHam_decompose c (field ω) (fun i => coupling (bondVar ω i)) (exchange ω)

private theorem cutPert_isHermitian {L : ℕ} (c : Composition L) (ω : Disorder) :
    (cutPert c ω).IsHermitian := by
  classical
  unfold cutPert
  refine Finset.sum_induction _ (fun A : Op L => A.IsHermitian)
    (fun _ _ ha hb => Matrix.IsHermitian.add ha hb) Matrix.isHermitian_zero fun j _ => ?_
  split_ifs
  · exact bondTerm_isHermitian _ _ _ _
  · exact Matrix.isHermitian_zero

theorem blockHam_isHermitian {L : ℕ} (c : Composition L) (ω : Disorder) :
    (blockHam c ω).IsHermitian := by
  have h : blockHam c ω = hamiltonian L ω - cutPert c ω := by
    rw [hamiltonian_eq_blockHam_add c ω, add_sub_cancel_right]
  have hH : (hamiltonian L ω).IsHermitian := by
    rw [hamiltonian_eq_chainHam]
    exact chainHam_isHermitian L _ _ _
  rw [h]
  exact Matrix.IsHermitian.sub hH (cutPert_isHermitian c ω)

private theorem norm_cutPert_le {L : ℕ} (c : Composition L) (ω : Disorder) (hb : Bounded ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hc : ∀ (j : ℕ) (h : j + 1 < L),
      c.index ⟨j, by omega⟩ ≠ c.index ⟨j + 1, h⟩ → coupling (bondVar ω j) ≤ ε) :
    ‖cutPert c ω‖ ≤ 3 * (L : ℝ) * ε := by
  classical
  unfold cutPert
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin L)),
      ‖(if ∃ h : j.val + 1 < L, c.index j ≠ c.index ⟨j.val + 1, h⟩
        then bondTerm L (fun i => coupling (bondVar ω i)) (exchange ω) j.val else 0)‖ ≤
        3 * ε := by
    intro j _
    split_ifs with h
    · obtain ⟨h1, hne⟩ := h
      have h2 := norm_bondTerm_le L (fun i => coupling (bondVar ω i)) (exchange ω) j.val
        (fun α => hb _)
      have h3 : |coupling (bondVar ω j.val)| ≤ ε := by
        rw [abs_of_nonneg (coupling_nonneg _)]
        exact hc j.val h1 hne
      have h2' : ‖bondTerm L (fun i => coupling (bondVar ω i)) (exchange ω) j.val‖ ≤
          3 * |coupling (bondVar ω j.val)| := h2
      linarith
    · rw [norm_zero]
      positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Removing bonds of strength at most `ε` changes the chain by at most `3 L ε`. -/
theorem norm_sub_blockHam_le {L : ℕ} (c : Composition L) (ω : Disorder) (hb : Bounded ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hc : ∀ (j : ℕ) (h : j + 1 < L),
      c.index ⟨j, by omega⟩ ≠ c.index ⟨j + 1, h⟩ → coupling (bondVar ω j) ≤ ε) :
    ‖hamiltonian L ω - blockHam c ω‖ ≤ 3 * (L : ℝ) * ε := by
  rw [hamiltonian_eq_blockHam_add, add_sub_cancel_left]
  exact norm_cutPert_le c ω hb hε hc

/-- If every block fits in the radius, a site outside the ball lies in a different block. -/
theorem index_ne_of_notMem_ball {L : ℕ} (c : Composition L) (ℓ r : ℕ)
    (hlen : ∀ i : Fin c.length, c.blocksFun i ≤ ℓ) (hr : ℓ ≤ r) (x y : Fin L)
    (hy : y ∉ ball x r) : c.index x ≠ c.index y := by
  intro heq
  apply hy
  have hx1 := c.sizeUpTo_index_le x
  have hx2 := c.lt_sizeUpTo_index_succ x
  have hy1 := c.sizeUpTo_index_le y
  have hy2 := c.lt_sizeUpTo_index_succ y
  rw [Fin.val_succ, c.sizeUpTo_succ'] at hx2 hy2
  rw [← heq] at hy1 hy2
  have hl := hlen (c.index x)
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- An ordered or relabeled diagonalizer of the cut chain can be dressed to conserve
the full Hamiltonian. The estimate preserves its choice of eigenvectors and phases. -/
theorem exists_unitary_near_cut_diagonalizer (L : ℕ) (ω : Disorder) (hb : Bounded ω) (c : Composition L)
    (hc : ∀ (j : ℕ) (h : j + 1 < L),
      c.index ⟨j, by omega⟩ ≠ c.index ⟨j + 1, h⟩ → IsCut L ω j)
    (hlen : ∀ b, c.blocksFun b ≤ blockLen L)
    (h3 : E3 L ω)
    (hcut : ∀ l : ℝ, |l| ≤ cutLevel L → coupling l ≤ epsLevel L)
    (hδ : 0 < crossLevel L)
    (hscale : 192 * (L : ℝ) * 2 ^ L * Real.exp L * epsLevel L ≤ crossLevel L)
    (U₀ : Matrix.unitaryGroup (Config L) ℂ) (σ : Equiv.Perm (Config L))
    (hdiag : (U₀ : Op L) * blockHam c ω * star (U₀ : Op L) =
      Matrix.diagonal (fun s => (blockEnergy c ω (σ s) : ℂ))) :
    ∃ U : Matrix.unitaryGroup (Config L) ℂ,
      (∀ i : Fin L,
        opNorm (hamiltonian L ω * lbit U i 2 - lbit U i 2 * hamiltonian L ω) ≤ 0) ∧
      ‖(U : Op L) - (U₀ : Op L)‖ ≤ Real.exp (-(L : ℝ)) / 4 := by
  -- scales
  have hε : 0 ≤ epsLevel L := (Real.exp_pos _).le
  have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hP : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have hE : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp hL
  have hLε : 0 ≤ (L : ℝ) * epsLevel L := mul_nonneg hL hε
  have hν : ‖cutPert c ω‖ ≤ 3 * (L : ℝ) * epsLevel L :=
    norm_cutPert_le c ω hb hε (fun j hj h => hcut _ (hc j hj h))
  have hνδ : 8 * (3 * (L : ℝ) * epsLevel L) ≤ crossLevel L := by
    have h4 : (L : ℝ) * epsLevel L ≤ (L : ℝ) * epsLevel L * ((2 : ℝ) ^ L * Real.exp L) :=
      le_mul_of_one_le_right hLε (one_le_mul_of_one_le_of_one_le hP hE)
    nlinarith
  obtain ⟨U, ⟨D, hD⟩, hUU₀⟩ := exists_unitary_near (blockHam c ω) (cutPert c ω)
    (blockHam_isHermitian c ω) (cutPert_isHermitian c ω) U₀ (fun s => blockEnergy c ω (σ s)) hdiag
    (crossLevel L) (3 * (L : ℝ) * epsLevel L) hδ (fun s t hst => h3 c hlen _ _ (σ.injective.ne hst)) hν hνδ
  have hnear : ‖(U : Op L) - (U₀ : Op L)‖ ≤ Real.exp (-(L : ℝ)) / 4 := by
    refine hUU₀.trans ?_
    have hcard : (Fintype.card (Config L) : ℝ) = 2 ^ L := by
      simp [Fintype.card_pi]
    rw [hcard, div_le_iff₀ hδ]
    have h48 : 48 * ((L : ℝ) * epsLevel L * 2 ^ L) * Real.exp L ≤ crossLevel L := by
      have h5 : 0 ≤ (L : ℝ) * epsLevel L * 2 ^ L * Real.exp L := by positivity
      nlinarith
    have hexp : Real.exp L * Real.exp (-(L : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hen : 0 ≤ Real.exp (-(L : ℝ)) / 4 := by positivity
    calc 4 * (2 : ℝ) ^ L * (3 * (L : ℝ) * epsLevel L)
        = 48 * ((L : ℝ) * epsLevel L * 2 ^ L) * (Real.exp L * Real.exp (-(L : ℝ))) / 4 := by
          rw [hexp]; ring
      _ = 48 * ((L : ℝ) * epsLevel L * 2 ^ L) * Real.exp L * (Real.exp (-(L : ℝ)) / 4) := by
          ring
      _ ≤ crossLevel L * (Real.exp (-(L : ℝ)) / 4) := mul_le_mul_of_nonneg_right h48 hen
      _ = Real.exp (-(L : ℝ)) / 4 * crossLevel L := by ring
  refine ⟨U, fun i => ?_, hnear⟩
  have hd : ((U : Op L) * hamiltonian L ω * star (U : Op L)).IsDiag := by
    rw [hamiltonian_eq_blockHam_add c ω, hD]
    exact Matrix.isDiag_diagonal D
  rw [(Anderson.commute_lbit_of_diagonal U (hamiltonian L ω) hd i).eq, sub_self]
  simp [opNorm]

/-- A single diagonalizer controls each tail as soon as the ball contains the site's own block. -/
theorem exists_unitary_of_cut_blocks (L : ℕ) (ω : Disorder) (hb : Bounded ω) (c : Composition L)
    (hc : ∀ (j : ℕ) (h : j + 1 < L),
      c.index ⟨j, by omega⟩ ≠ c.index ⟨j + 1, h⟩ → IsCut L ω j)
    (hlen : ∀ b, c.blocksFun b ≤ blockLen L)
    (h3 : E3 L ω)
    (hcut : ∀ l : ℝ, |l| ≤ cutLevel L → coupling l ≤ epsLevel L)
    (hδ : 0 < crossLevel L)
    (hscale : 192 * (L : ℝ) * 2 ^ L * Real.exp L * epsLevel L ≤ crossLevel L) :
    ∃ U : Matrix.unitaryGroup (Config L) ℂ,
      (∀ i : Fin L,
        opNorm (hamiltonian L ω * lbit U i 2 - lbit U i 2 * hamiltonian L ω) ≤ 0) ∧
      ∀ (i : Fin L) (a : Fin 3) (r : ℕ), (∀ y, y ∉ ball i r → c.index i ≠ c.index y) →
        tail U i a r ≤ Real.exp (-(L : ℝ)) := by
  obtain ⟨U₀, hdiag, hcomm⟩ := exists_block_diagonalizer c ω
  obtain ⟨U, hcons, hnear⟩ := exists_unitary_near_cut_diagonalizer L ω hb c hc hlen h3
    hcut hδ hscale U₀ (Equiv.refl _) hdiag
  refine ⟨U, hcons, fun i a r hr => ?_⟩
  have hloc := opNorm_lbit_sub_localize_le U U₀ i a (ball i r) (fun y hy Q =>
    hcomm i y (pauli a) Q (hr y hy))
  have hpos : 0 ≤ Real.exp (-(L : ℝ)) := (Real.exp_pos _).le
  have ht : tail U i a r ≤ 4 * ‖(U : Op L) - (U₀ : Op L)‖ := hloc
  linarith

/-- On the good events, the chain of length `L` has an exactly diagonalizing unitary whose
l-bits are, beyond radius `blockLen L`, localized up to `e^{-L}`. -/
theorem exists_good_unitary (L : ℕ) (ω : Disorder) (hb : Bounded ω) (h1 : E1 L ω)
    (h3 : E3 L ω)
    (hcut : ∀ l : ℝ, |l| ≤ cutLevel L → coupling l ≤ epsLevel L)
    (hδ : 0 < crossLevel L)
    (hscale : 192 * (L : ℝ) * 2 ^ L * Real.exp L * epsLevel L ≤ crossLevel L) :
    ∃ U : Matrix.unitaryGroup (Config L) ℂ,
      (∀ i : Fin L,
        opNorm (hamiltonian L ω * lbit U i 2 - lbit U i 2 * hamiltonian L ω) ≤ 0) ∧
      ∀ (i : Fin L) (a : Fin 3) (r : ℕ), blockLen L ≤ r →
        tail U i a r ≤ Real.exp (-(L : ℝ)) := by
  obtain ⟨c, hc, hlen'⟩ := exists_composition_of_cuts L (IsCut L ω)
  have hlen : ∀ i : Fin c.length, c.blocksFun i ≤ blockLen L :=
    hlen' (blockLen L) (by unfold blockLen; omega) h1
  obtain ⟨U, hcons, htail⟩ := exists_unitary_of_cut_blocks L ω hb c (fun j h => (hc j h).mp)
    hlen h3 hcut hδ hscale
  exact ⟨U, hcons, fun i a r hr =>
    htail i a r (index_ne_of_notMem_ball c (blockLen L) r hlen hr i · ·)⟩

end WeakLink