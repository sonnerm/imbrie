import imbrie.ext.bounded_mbl.Model
import imbrie.ext.bounded_mbl.Stage

/-!
# Transferring an exact box gap to approximate levels

An isometry embeds the trial states of one spectator sector into the standalone box.
The residual is measured against the full box Hamiltonian, including any leakage out
of the embedded sector. The box need not have the same dimension as the sector.
-/

open Matrix MBL
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace BoundedMBL

theorem column_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (R : Matrix m n ℂ) (a : n) : ∑ j, ‖R j a‖ ^ 2 ≤ ‖R‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec R (EuclideanSpace.single a (1 : ℂ))
  have hone : ‖EuclideanSpace.single a (1 : ℂ)‖ = 1 := by simp
  rw [hone, mul_one, EuclideanSpace.norm_eq] at h
  simpa using (Real.sqrt_le_iff.1 h).2

theorem column_sq_eq_one {m n : Type*} [Fintype m] [DecidableEq n] (X : Matrix m n ℂ)
    (hX : Xᴴ*X=1) (a : n) : ∑ j,‖X j a‖^2=1 := by
  have h := congrFun (congrFun hX a) a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have hc : ((∑ j, ‖X j a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    exact Finset.sum_congr rfl fun j _ => (Complex.conj_mul' _).symm
  exact_mod_cast hc

private theorem near_weighted_level {m : Type*} [Fintype m] [Nonempty m] (E : m → ℝ) (e : ℝ)
    (w : m → ℝ) (nn : ∀ j,0 ≤ w j) (mass : ∑ j,w j=1) {η : ℝ} (hη : 0 ≤ η)
    (res : ∑ j,(E j-e)^2*w j ≤ η^2) : ∃ k,|E k-e| ≤ η := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun j => |E j - e|)
    Finset.univ_nonempty
  have hnear : |E k - e| ≤ η := by
    apply (sq_le_sq₀ (abs_nonneg _) hη).1
    calc
      _ = ∑ j, |E k - e| ^ 2 * w j := by rw [← Finset.mul_sum, mass, mul_one]
      _ ≤ ∑ j, (E j - e) ^ 2 * w j := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs (E j - e)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hk j (Finset.mem_univ j)) 2) (nn j)
      _ ≤ _ := res
  exact ⟨k,hnear⟩

/-- An orthonormal family of approximate eigenvectors in the exact eigenbasis matches
injectively to true levels, each within the residual bound. -/
theorem match_levels {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    [DecidableEq m] [DecidableEq n] (E : m → ℝ) (e : n → ℝ) (X : Matrix m n ℂ)
    (hX : Xᴴ * X = 1) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (hsmall : 4 * η ≤ δ)
    (hgap : ∀ j k, j ≠ k → δ ≤ |E j - E k|)
    (hr : ∀ a, ∑ j, (E j - e a) ^ 2 * ‖X j a‖ ^ 2 ≤ η ^ 2) :
    ∃ σ : n ↪ m, ∀ a, |E (σ a) - e a| ≤ η := by
  classical
  have hcol (a : n) := column_sq_eq_one X hX a
  have hrow (k : m) : ∑ a, ‖X k a‖ ^ 2 ≤ 1 := by
    have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self X
    rw [hX] at hnorm
    have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
      rw [conjTranspose_one, Matrix.one_mul] at h
      nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
    have h := column_sq_le Xᴴ k
    simp only [Matrix.conjTranspose_apply, norm_star, Matrix.l2_opNorm_conjTranspose] at h
    nlinarith
  have hmatch (a : n) : ∃ k, |E k - e a| ≤ η ∧ 1 / 2 < ‖X k a‖ ^ 2 := by
    obtain ⟨k,hnear⟩ := near_weighted_level E (e a) (fun j => ‖X j a‖^2)
      (fun j => sq_nonneg _) (hcol a) hη (hr a)
    refine ⟨k, hnear, ?_⟩
    have hmass : (δ / 2) ^ 2 * (∑ j ∈ Finset.univ.erase k, ‖X j a‖ ^ 2) ≤ η ^ 2 := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) (le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ)
          (fun j _ _ => mul_nonneg (sq_nonneg (E j - e a)) (sq_nonneg ‖X j a‖))) (hr a))
      have hsep := hgap j k (Finset.ne_of_mem_erase hj)
      have htri := abs_sub_le (E j) (e a) (E k)
      rw [abs_sub_comm (e a) (E k)] at htri
      have hfar : δ / 2 ≤ |E j - e a| := by linarith
      rw [← sq_abs (E j - e a)]
      gcongr
    have htotal := Finset.add_sum_erase Finset.univ (fun j => ‖X j a‖ ^ 2) (Finset.mem_univ k)
    rw [hcol] at htotal
    by_contra! hhalf
    have htail : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.univ.erase k, ‖X j a‖ ^ 2 := by linarith
    have hsq := mul_le_mul_of_nonneg_left htail (sq_nonneg (δ / 2))
    have hηsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hη) hsmall 2
    nlinarith [sq_pos_of_pos hδ]
  choose σ hnear hmass using hmatch
  refine ⟨⟨σ, ?_⟩, hnear⟩
  intro a b hab
  by_contra hne
  have hpair : ‖X (σ a) a‖ ^ 2 + ‖X (σ a) b‖ ^ 2 ≤ 1 := by
    rw [← Finset.sum_pair (f := fun j => ‖X (σ a) j‖ ^ 2) hne]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)).trans (hrow _)
  have hb := hmass b
  rw [← hab] at hb
  linarith [hmass a]

private theorem box_residual_weights {J Δ η : ℝ} {ω : Disorder} {o m : ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix (Config m) n ℂ) (hT : Tᴴ * T = 1)
    (e : n → ℝ) (hres : ‖boxHam J Δ ω o m * T - T * diagonal (fun a => (e a : ℂ))‖ ≤ η) :
    ∃ X : Matrix (Config m) n ℂ,Xᴴ*X=1 ∧
      ∀ a,∑ j,(boxEig J Δ ω o m j-e a)^2*‖X j a‖^2 ≤ η^2 := by
  let H := boxHam J Δ ω o m
  let hH := boxHam_isHermitian J Δ ω o m
  let U := hH.eigenvectorUnitary
  let E := boxEig J Δ ω o m
  let X := (U : Op m)ᴴ * T
  let R := H * T - T * diagonal (fun a => (e a : ℂ))
  have hη : 0 ≤ η := (norm_nonneg R).trans hres
  have hUU : (U : Op m) * (U : Op m)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hUU' : (U : Op m)ᴴ * (U : Op m) = 1 := Unitary.coe_star_mul_self U
  have hX : Xᴴ * X = 1 := by
    simp only [X, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Op m), hUU, Matrix.one_mul, hT]
  have hspec : H = (U : Op m) * diagonal (fun j => (E j : ℂ)) * (U : Op m)ᴴ := by
    simpa only [H, U, E, boxEig, hH, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
      Matrix.star_eq_conjTranspose, RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using
      (boxHam_isHermitian J Δ ω o m).spectral_theorem
  have hRX : (U : Op m)ᴴ * R =
      diagonal (fun j => (E j : ℂ)) * X - X * diagonal (fun a => (e a : ℂ)) := by
    dsimp only [R, X]
    rw [hspec, Matrix.mul_sub]
    simp only [← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hUR : ‖(U : Op m)ᴴ * R‖ ≤ η := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_mul_of_nonneg_right (WeakLink.norm_unitary_le_one U) (norm_nonneg R)).trans
      (by simpa only [one_mul] using (show ‖R‖ ≤ η from hres))
  have hr (a : n) : ∑ j, (E j - e a) ^ 2 * ‖X j a‖ ^ 2 ≤ η ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) ((column_sq_le
      ((U : Op m)ᴴ * R) a).trans (pow_le_pow_left₀ (norm_nonneg _) hUR 2))
    rw [hRX, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (X j a),
      ← sub_mul, ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  exact ⟨X,hX,hr⟩

/-- A single normalized trial state has a nearby true level, including
when the physical spectrum is degenerate. -/
theorem box_level_of_residual {J Δ η : ℝ} {ω : Disorder} {o m : ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix (Config m) n ℂ) (hT : Tᴴ * T = 1)
    (e : n → ℝ) (hres : ‖boxHam J Δ ω o m * T - T * diagonal (fun a => (e a : ℂ))‖ ≤ η) :
    ∀ a,∃ k,|boxEig J Δ ω o m k-e a| ≤ η := by
  obtain ⟨X,hX,res⟩ := box_residual_weights T hT e hres
  intro a
  exact near_weighted_level _ _ _ (fun _ => sq_nonneg _) (column_sq_eq_one X hX a)
    ((norm_nonneg _).trans hres) (res a)

/-- Match each orthonormal trial state to a distinct exact box energy within the residual bound. -/
theorem BoxSep.match_of_residual {J Δ δ η : ℝ} {ω : Disorder} {o m : ℕ}
    (hbox : BoxSep J Δ ω o m δ) (hδ : 0 < δ) (hsmall : 4 * η ≤ δ)
    {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix (Config m) n ℂ) (hT : Tᴴ * T = 1)
    (e : n → ℝ) (hres : ‖boxHam J Δ ω o m * T - T * diagonal (fun a => (e a : ℂ))‖ ≤ η) :
    ∃ σ : n ↪ Config m, ∀ a, |boxEig J Δ ω o m (σ a) - e a| ≤ η := by
  obtain ⟨X,hX,res⟩ := box_residual_weights T hT e hres
  exact match_levels _ e X hX hδ ((norm_nonneg _).trans hres) hsmall hbox res

/-- If the exact box has gap `δ`, trial states embedded isometrically with full
Hamiltonian residual at most `η ≤ δ / 4` have energy differences at least `δ - 2η`. -/
theorem BoxSep.gap_of_residual {J Δ δ η : ℝ} {ω : Disorder} {o m : ℕ}
    (hbox : BoxSep J Δ ω o m δ) (hδ : 0 < δ) (hsmall : 4 * η ≤ δ)
    {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix (Config m) n ℂ) (hT : Tᴴ * T = 1)
    (e : n → ℝ) (hres : ‖boxHam J Δ ω o m * T - T * diagonal (fun a => (e a : ℂ))‖ ≤ η) :
    ∀ a b, a ≠ b → δ - 2 * η ≤ |e a - e b| := by
  let E := boxEig J Δ ω o m
  obtain ⟨σ, hσ⟩ := hbox.match_of_residual hδ hsmall T hT e hres
  change ∀ a, |E (σ a) - e a| ≤ η at hσ
  intro a b hab
  have hg := hbox (σ a) (σ b) (σ.injective.ne hab)
  change δ ≤ |E (σ a) - E (σ b)| at hg
  have ha := hσ a
  have hb := hσ b
  rw [abs_sub_comm] at hb
  linarith [abs_sub_le (E (σ a)) (e a) (E (σ b)), abs_sub_le (e a) (e b) (E (σ b))]

/-- Configurations with the same spectators as `z`. -/
abbrev SpectatorSector {l : ℕ} (F : Finset (Fin l)) (z : Config l) :=
  {s : Config l // ∀ j, j ∉ F → s j = z j}

open Classical in
/-- One stage using an exact standalone box gap. Each spectator sector may have its
own comparison isometry and additive energy shift. -/
theorem exists_window_unitary_of_boxSep {L : ℕ} (c : Composition L) (i : Fin c.length)
    (F : Finset (Fin (c.blocksFun i))) (e : Config (c.blocksFun i) → ℝ)
    (V : Op (c.blocksFun i)) (hV : V.IsHermitian) (hF : FlipsIn F V)
    {J Δ δ η ν : ℝ} {ω : Disorder} {o m : ℕ} (hbox : BoxSep J Δ ω o m δ)
    (hδ : 0 < δ) (hsmall : 4 * η ≤ δ)
    (hcompare : ∀ z, ∃ (T : Matrix (Config m) (SpectatorSector F z) ℂ) (shift : ℝ),
      Tᴴ * T = 1 ∧
      ‖boxHam J Δ ω o m * T - T * diagonal (fun a => ((e a.val + shift : ℝ) : ℂ))‖ ≤ η)
    (hν : ‖V‖ ≤ ν) (hνδ : 8 * ν ≤ δ - 2 * η) :
    ∃ S : Matrix.unitaryGroup (Config L) ℂ,
      ControlledOn (F.map (c.embedding i).toEmbedding) (HeavyTail.blockSites c i) (S : Op L) ∧
      (∃ d : Config (c.blocksFun i) → ℂ,
        (S : Op L) * WeakLink.blockOp c i (diagonal (fun s => (e s : ℂ)) + V) * star (S : Op L)
          = diagonal (fun s => d (WeakLink.blockRes c i s))) ∧
      ‖(S : Op L) - 1‖ ≤ 4 * (2 : ℝ) ^ F.card * ν / (δ - 2 * η) := by
  apply exists_window_unitary c i F e V hV hF (δ - 2 * η) ν (by linarith) _ hν hνδ
  intro s t hne hsame
  obtain ⟨T, shift, hT, hr⟩ := hcompare s
  let a : SpectatorSector F s := ⟨s, fun _ _ => rfl⟩
  let b : SpectatorSector F s := ⟨t, fun j hj => (hsame j hj).symm⟩
  have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
  simpa only [a, b, add_sub_add_right_eq_sub] using
    hbox.gap_of_residual hδ hsmall T hT (fun x => e x.val + shift) hr a b hab

end BoundedMBL
