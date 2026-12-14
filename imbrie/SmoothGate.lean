import Mathlib
import imbrie.ext.bounded_mbl.OrderedHermitianWeyl

/-! # A piecewise-linear gate on the gaps of a finite family of Hermitian matrices

`chi p K g = cut (S p K g)` with `S p K g = ∑_η ∑_{a ≠ b} f_p ((λ_a(K η) − λ_b(K η)) / g)`,
`f_p t = 1/(1 + t^(2p))`, `cut` the piecewise-linear cutoff (1 up to `1/4`, 0 from `1/2`).
The manuscript's cutoff is smooth; this one is only piecewise linear.

Ordered eigenvalues: `lam K a = hK.eigenvalues₀ a` (Mathlib, `Fin (Fintype.card (Fin d))`
transported to `Fin d`), which is in DESCENDING order (the briefing said increasing; `S` and
the gate only see differences, so nothing changes), and `0` if `K` is not Hermitian.
The 1-Lipschitz bound `|lam K a − lam K' a| ≤ ‖K − K'‖` (operator norm) is
`lam_sub_le`, a direct corollary of `BoundedMBL.OrderedHermitianWeyl.sorted_sub_le`.

Proved here: `chi_eq_one`, `chi_eq_zero`, `chi_smul`, `chi_lipschitz_crude` (constant
with the factor `m·d·(d−1)`), and two witnesses.
NOT proved here: the dimension-free `chi_lipschitz` (constant independent of `d` and `m`).
-/

noncomputable section
open Matrix Polynomial
open scoped Matrix.Norms.L2Operator
namespace ImbrieModel.SmoothGate

/-- `f_p t = 1/(1 + t^(2p))`. -/
def f (p : ℕ) (t : ℝ) : ℝ := 1 / (1 + t ^ (2 * p))

/-- Ordered (descending) eigenvalues of a Hermitian matrix, indexed by `Fin d`. -/
def lam {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) (a : Fin d) : ℝ :=
  if h : K.IsHermitian then h.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm a) else 0

/-- The sum of the `f_p` of the normalized gaps over all families members and ordered pairs. -/
def S {d : ℕ} {H : Type*} [Fintype H] (p : ℕ) (K : H → Matrix (Fin d) (Fin d) ℂ) (g : ℝ) : ℝ :=
  ∑ η, ∑ ab ∈ (Finset.univ : Finset (Fin d)).offDiag,
    f p ((lam (K η) ab.1 - lam (K η) ab.2) / g)

/-- Piecewise-linear cutoff: 1 for `s ≤ 1/4`, 0 for `s ≥ 1/2`, linear in between. -/
def cut (s : ℝ) : ℝ := max 0 (min 1 (2 - 4 * s))

def chi {d : ℕ} {H : Type*} [Fintype H] (p : ℕ) (K : H → Matrix (Fin d) (Fin d) ℂ) (g : ℝ) : ℝ :=
  cut (S p K g)

/-! ## Basic facts -/

theorem f_pos (p : ℕ) (t : ℝ) : 0 < f p t := by
  unfold f
  have : 0 ≤ t ^ (2 * p) := by rw [pow_mul]; positivity
  positivity

theorem f_le_one (p : ℕ) (t : ℝ) : f p t ≤ 1 := by
  unfold f
  have : 0 ≤ t ^ (2 * p) := by rw [pow_mul]; positivity
  rw [div_le_one (by positivity)]
  linarith

theorem f_neg (p : ℕ) (t : ℝ) : f p (-t) = f p t := by
  unfold f
  rw [Even.neg_pow (by simp)]

theorem cut_of_le {s : ℝ} (h : s ≤ 1 / 4) : cut s = 1 := by
  unfold cut
  have : 1 ≤ 2 - 4 * s := by linarith
  rw [min_eq_left this]; simp

theorem cut_of_ge {s : ℝ} (h : 1 / 2 ≤ s) : cut s = 0 := by
  unfold cut
  have : 2 - 4 * s ≤ 0 := by linarith
  have h2 : min 1 (2 - 4 * s) ≤ 0 := (min_le_right _ _).trans this
  exact max_eq_left h2

theorem cut_lipschitz (s s' : ℝ) : |cut s - cut s'| ≤ 4 * |s - s'| := by
  unfold cut
  have hm := abs_max_sub_max_le_abs (min 1 (2 - 4 * s)) (min 1 (2 - 4 * s')) 0
  rw [max_comm _ (0 : ℝ), max_comm (min 1 (2 - 4 * s')) (0 : ℝ)] at hm
  refine hm.trans ?_
  have h := abs_min_sub_min_le_max 1 (2 - 4 * s) 1 (2 - 4 * s')
  simp only [sub_self, abs_zero] at h
  refine h.trans ?_
  have : |2 - 4 * s - (2 - 4 * s')| = 4 * |s - s'| := by
    rw [show 2 - 4 * s - (2 - 4 * s') = -4 * (s - s') by ring, abs_mul]; norm_num
  rw [this]
  exact max_le (by positivity) le_rfl

/-! ## Ordered eigenvalues -/

theorem lam_sub_le {d : ℕ} {K K' : Matrix (Fin d) (Fin d) ℂ} (hK : K.IsHermitian)
    (hK' : K'.IsHermitian) (a : Fin d) : |lam K a - lam K' a| ≤ ‖K - K'‖ := by
  simp only [lam, hK, hK', dite_true]
  exact BoundedMBL.OrderedHermitianWeyl.sorted_sub_le hK hK' _

/-- Scaling a Hermitian matrix by `u > 0` scales its ordered eigenvalues. -/
theorem eigenvalues₀_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}
    (hK : K.IsHermitian) {u : ℝ} (hu : 0 < u) (hK' : ((u : ℂ) • K).IsHermitian)
    (i : Fin (Fintype.card ι)) : hK'.eigenvalues₀ i = u * hK.eigenvalues₀ i := by
  have hcp : ((u : ℂ) • K).charpoly =
      ∏ i, (X - C (((u * hK.eigenvalues i : ℝ)) : ℂ)) := by
    have e : (u : ℂ) • K = Unitary.conjStarAlgAut ℂ _ hK.eigenvectorUnitary
        (diagonal (fun i => (((u * hK.eigenvalues i : ℝ)) : ℂ))) := by
      conv_lhs => rw [hK.spectral_theorem]
      rw [← map_smul]
      congr 1
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [e, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
    simp [charpoly_diagonal]
  have hr : ((u : ℂ) • K).charpoly.roots =
      (K.charpoly.roots).map (fun z => (u : ℂ) * z) := by
    rw [hcp, hK.roots_charpoly_eq_eigenvalues, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.map_map]
      rw [Multiset.bind_singleton]
      congr 1
      ext i
      simp
    · rw [Finset.prod_ne_zero_iff]
      exact fun i _ => Polynomial.X_sub_C_ne_zero _
  have hm : (Finset.univ : Finset (Fin (Fintype.card ι))).val.map hK'.eigenvalues₀ =
      (Finset.univ : Finset (Fin (Fintype.card ι))).val.map (fun i => u * hK.eigenvalues₀ i) := by
    apply Multiset.map_injective Complex.ofReal_injective
    have h1 := hK'.roots_charpoly_eq_eigenvalues₀
    have h2 := hK.roots_charpoly_eq_eigenvalues₀
    rw [hr, h2] at h1
    have h3 : Multiset.map Complex.ofReal (Multiset.map (fun i => u * hK.eigenvalues₀ i)
        (Finset.univ : Finset (Fin (Fintype.card ι))).val) =
        Multiset.map (fun z => (u : ℂ) * z) (Multiset.map (RCLike.ofReal ∘ hK.eigenvalues₀)
          (Finset.univ : Finset (Fin (Fintype.card ι))).val) := by
      rw [Multiset.map_map, Multiset.map_map]
      congr 1
      ext i
      simp
    rw [h3, h1, Multiset.map_map]
    rfl
  have hp : (List.ofFn hK'.eigenvalues₀).Perm (List.ofFn (fun i => u * hK.eigenvalues₀ i)) := by
    rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Fin.univ_val_map]
    exact hm
  have s1 : (List.ofFn hK'.eigenvalues₀).Pairwise (· ≥ ·) :=
    List.sortedGE_iff_pairwise.mp hK'.eigenvalues₀_antitone.sortedGE_ofFn
  have s2 : (List.ofFn (fun i => u * hK.eigenvalues₀ i)).Pairwise (· ≥ ·) := by
    have anti : Antitone (fun i => u * hK.eigenvalues₀ i) :=
      fun i j hij => mul_le_mul_of_nonneg_left (hK.eigenvalues₀_antitone hij) hu.le
    exact List.sortedGE_iff_pairwise.mp anti.sortedGE_ofFn
  have := List.Perm.eq_of_pairwise' s1 s2 hp
  have := congrArg (fun l => l[i]?) this
  simpa using this

theorem lam_smul {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.IsHermitian) {u : ℝ}
    (hu : 0 < u) (a : Fin d) : lam ((u : ℂ) • K) a = u * lam K a := by
  have hK' : ((u : ℂ) • K).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hK.eq]; simp
  simp only [lam, hK, hK', dite_true]
  exact eigenvalues₀_smul hK hu hK' _

/-! ## `chi = 1` and `chi = 0` -/

theorem chi_eq_one {d : ℕ} {H : Type*} [Fintype H] {p : ℕ} (hp : 4 * (Fintype.card H * (d * (d - 1))) ≤ 4 ^ p)
    {K : H → Matrix (Fin d) (Fin d) ℂ} {g : ℝ} (hg : 0 < g)
    (hgap : ∀ η, ∀ a b : Fin d, a ≠ b → 2 * g ≤ |lam (K η) a - lam (K η) b|) :
    chi p K g = 1 := by
  unfold chi
  apply cut_of_le
  have hterm : ∀ η, ∀ ab ∈ (Finset.univ : Finset (Fin d)).offDiag,
      f p ((lam (K η) ab.1 - lam (K η) ab.2) / g) ≤ 1 / 4 ^ p := by
    intro η ab hab
    have hne : ab.1 ≠ ab.2 := (Finset.mem_offDiag.mp hab).2.2
    have h2 : 2 ≤ |(lam (K η) ab.1 - lam (K η) ab.2) / g| := by
      rw [abs_div, abs_of_pos hg, le_div_iff₀ hg]; linarith [hgap η _ _ hne]
    unfold f
    have : (4 : ℝ) ^ p ≤ ((lam (K η) ab.1 - lam (K η) ab.2) / g) ^ (2 * p) := by
      rw [pow_mul]
      have : (4 : ℝ) ≤ ((lam (K η) ab.1 - lam (K η) ab.2) / g) ^ 2 := by
        nlinarith [sq_abs ((lam (K η) ab.1 - lam (K η) ab.2) / g)]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) this p
      exact this
    have h4 : (0 : ℝ) < 4 ^ p := by positivity
    rw [div_le_div_iff₀ (by linarith) h4]
    linarith
  have hS : S p K g ≤ (Fintype.card H * (d * (d - 1)) : ℕ) * (1 / 4 ^ p) := by
    unfold S
    calc _ ≤ ∑ _η : H, ((d * (d - 1) : ℕ) : ℝ) * (1 / 4 ^ p) := by
          apply Finset.sum_le_sum
          intro η _
          calc _ ≤ ∑ _ab ∈ (Finset.univ : Finset (Fin d)).offDiag, (1 / 4 ^ p : ℝ) :=
                Finset.sum_le_sum (hterm η)
            _ = _ := by
              rw [Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul]
              simp [Nat.mul_sub_one]
      _ = _ := by simp; ring
  have hpr : (4 : ℝ) * (Fintype.card H * (d * (d - 1)) : ℕ) ≤ 4 ^ p := by exact_mod_cast hp
  have h4 : (0 : ℝ) < 4 ^ p := by positivity
  calc S p K g ≤ _ := hS
    _ ≤ 1 / 4 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ h4]; linarith

theorem chi_eq_zero {d : ℕ} {H : Type*} [Fintype H] {p : ℕ}
    {K : H → Matrix (Fin d) (Fin d) ℂ} {g : ℝ} (hg : 0 < g)
    (hsmall : ∃ η, ∃ a b : Fin d, a ≠ b ∧ |lam (K η) a - lam (K η) b| ≤ g) :
    chi p K g = 0 := by
  unfold chi
  apply cut_of_ge
  obtain ⟨η, a, b, hab, hle⟩ := hsmall
  have hhalf : ∀ x y : Fin d, |lam (K η) x - lam (K η) y| ≤ g → 1 / 2 ≤ f p ((lam (K η) x - lam (K η) y) / g) := by
    intro x y h
    have h1 : |(lam (K η) x - lam (K η) y) / g| ≤ 1 := by
      rw [abs_div, abs_of_pos hg, div_le_one hg]; exact h
    unfold f
    have hsq : ((lam (K η) x - lam (K η) y) / g) ^ 2 ≤ 1 := by
      nlinarith [sq_abs ((lam (K η) x - lam (K η) y) / g), abs_nonneg ((lam (K η) x - lam (K η) y) / g)]
    have h0 : 0 ≤ ((lam (K η) x - lam (K η) y) / g) ^ (2 * p) := by
      rw [pow_mul]; positivity
    have : ((lam (K η) x - lam (K η) y) / g) ^ (2 * p) ≤ 1 := by
      rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) hsq
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hba : |lam (K η) b - lam (K η) a| ≤ g := by rw [abs_sub_comm]; exact hle
  have hnn : ∀ η', ∀ ab ∈ (Finset.univ : Finset (Fin d)).offDiag,
      0 ≤ f p ((lam (K η') ab.1 - lam (K η') ab.2) / g) := fun η' _ _ => (f_pos _ _).le
  unfold S
  have h1 : ∑ ab ∈ (Finset.univ : Finset (Fin d)).offDiag,
      f p ((lam (K η) ab.1 - lam (K η) ab.2) / g) ≥ f p ((lam (K η) a - lam (K η) b) / g)
        + f p ((lam (K η) b - lam (K η) a) / g) := by
    have hsub : ({(a, b), (b, a)} : Finset (Fin d × Fin d)) ⊆ (Finset.univ : Finset (Fin d)).offDiag := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Finset.mem_offDiag, hab, hab.symm]
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun ab : Fin d × Fin d => f p ((lam (K η) ab.1 - lam (K η) ab.2) / g))
      (fun x hx _ => hnn η x hx)
    rw [Finset.sum_pair (by simp [hab])] at this
    exact this
  have h2 := hhalf a b hle
  have h3 := hhalf b a hba
  have h4 : ∑ ab ∈ (Finset.univ : Finset (Fin d)).offDiag,
      f p ((lam (K η) ab.1 - lam (K η) ab.2) / g) ≤ S p K g := by
    unfold S
    exact Finset.single_le_sum (f := fun η' => ∑ ab ∈ (Finset.univ : Finset (Fin d)).offDiag,
      f p ((lam (K η') ab.1 - lam (K η') ab.2) / g))
      (fun η' _ => Finset.sum_nonneg (hnn η')) (Finset.mem_univ η)
  unfold S at h4
  linarith

/-! ## Scale invariance -/

theorem chi_smul {d : ℕ} {H : Type*} [Fintype H] {p : ℕ} {K : H → Matrix (Fin d) (Fin d) ℂ}
    {g : ℝ} (hK : ∀ η, (K η).IsHermitian) {u : ℝ} (hu : 0 < u) :
    chi p (u • K) (u * g) = chi p K g := by
  unfold chi S
  congr 1
  refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun ab _ => ?_
  have e : (u • K) η = (u : ℂ) • K η := by simp [Complex.coe_smul]
  rw [e, lam_smul (hK η) hu, lam_smul (hK η) hu]
  rw [← mul_sub, mul_div_mul_left _ _ hu.ne']

/-! ## The crude Lipschitz bound -/

/-- Algebraic Lipschitz estimate for `x ↦ 1/(1+x^n)` on `x ≥ 0`: if `|x - y| ≤ c + e*y` then
the values differ by at most `n * (c + e)`. (So `f_p` is `2p`-Lipschitz, and
`|t f_p'(t)| ≤ 2p` in the multiplicative form.) -/
theorem F_diff (n : ℕ) (hn : 1 ≤ n) {x y c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (he : 0 ≤ e) (h : |x - y| ≤ c + e * y) :
    |1 / (1 + x ^ n) - 1 / (1 + y ^ n)| ≤ n * (c + e) := by
  set r := max x y with hr
  have hr0 : 0 ≤ r := le_max_of_le_left hx
  have hxr : x ≤ r := le_max_left _ _
  have hyr : y ≤ r := le_max_right _ _
  have hxn : 0 ≤ x ^ n := by positivity
  have hyn : 0 ≤ y ^ n := by positivity
  have hrn : 0 ≤ r ^ n := by positivity
  have h1 := abs_pow_sub_pow_le (a := x) (b := y) (n := n)
  rw [abs_of_nonneg hx, abs_of_nonneg hy, ← hr] at h1
  have hden : 1 + r ^ n ≤ (1 + x ^ n) * (1 + y ^ n) := by
    rcases max_cases x y with ⟨h', _⟩ | ⟨h', _⟩
    · rw [hr, h']; nlinarith
    · rw [hr, h']; nlinarith
  have hkey : |1 / (1 + x ^ n) - 1 / (1 + y ^ n)| =
      |x ^ n - y ^ n| / ((1 + x ^ n) * (1 + y ^ n)) := by
    have hA : 0 < 1 + x ^ n := by linarith
    have hB : 0 < 1 + y ^ n := by linarith
    rw [div_sub_div _ _ hA.ne' hB.ne', abs_div, abs_of_pos (mul_pos hA hB)]
    congr 1
    rw [← abs_neg]
    congr 1
    ring
  have hpow : r ^ (n - 1) ≤ 1 + r ^ n := by
    by_cases h1r : r ≤ 1
    · have := pow_le_one₀ hr0 h1r (n := n - 1); linarith
    · have h1r' : 1 ≤ r := by linarith
      have := pow_le_pow_right₀ h1r' (Nat.sub_le n 1); linarith
  have hpow2 : y * r ^ (n - 1) ≤ 1 + r ^ n := by
    have : y * r ^ (n - 1) ≤ r * r ^ (n - 1) := mul_le_mul_of_nonneg_right hyr (by positivity)
    have e2 : r * r ^ (n - 1) = r ^ n := by
      rw [← pow_succ']; congr 1; omega
    linarith
  have hD : |x ^ n - y ^ n| ≤ n * ((c + e * y) * r ^ (n - 1)) := by
    calc _ ≤ |x - y| * n * r ^ (n - 1) := h1
      _ ≤ (c + e * y) * n * r ^ (n - 1) := by gcongr
      _ = _ := by ring
  rw [hkey]
  have hpos : 0 < 1 + r ^ n := by linarith
  calc |x ^ n - y ^ n| / ((1 + x ^ n) * (1 + y ^ n))
      ≤ |x ^ n - y ^ n| / (1 + r ^ n) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hpos hden
    _ ≤ n * (c + e) := by
        rw [div_le_iff₀ hpos]
        have : (c + e * y) * r ^ (n - 1) ≤ (c + e) * (1 + r ^ n) := by
          have a1 := mul_le_mul_of_nonneg_left hpow hc
          have a2 := mul_le_mul_of_nonneg_left hpow2 he
          nlinarith
        calc _ ≤ (n : ℝ) * ((c + e * y) * r ^ (n - 1)) := hD
          _ ≤ (n : ℝ) * ((c + e) * (1 + r ^ n)) := by gcongr
          _ = _ := by ring

theorem f_eq_F (p : ℕ) (t : ℝ) : f p t = 1 / (1 + |t| ^ (2 * p)) := by
  unfold f
  rw [pow_mul, pow_mul, sq_abs]

/-- A single term of `S`: Lipschitz in the matrix and in the scale, with constant `4p/g₀`
(in the sum `δ + |g - g'|`, up to the factor `2` from `2δ + |g-g'|`). -/
theorem term_lipschitz {d : ℕ} {p : ℕ} (hp : 1 ≤ p) {K K' : Matrix (Fin d) (Fin d) ℂ}
    (hK : K.IsHermitian) (hK' : K'.IsHermitian) {δ g g' g₀ : ℝ} (hg₀ : 0 < g₀) (hg : g₀ ≤ g)
    (hg' : g₀ ≤ g') (hδ : ‖K - K'‖ ≤ δ) (a b : Fin d) :
    |f p ((lam K a - lam K b) / g) - f p ((lam K' a - lam K' b) / g')| ≤
      2 * p * (2 * δ + |g - g'|) / g₀ := by
  have hgpos : 0 < g := lt_of_lt_of_le hg₀ hg
  have hg'pos : 0 < g' := lt_of_lt_of_le hg₀ hg'
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  set t := (lam K a - lam K b) / g with ht
  set t' := (lam K' a - lam K' b) / g' with ht'
  have hD : |(lam K a - lam K b) - (lam K' a - lam K' b)| ≤ 2 * δ := by
    have h1 := lam_sub_le hK hK' a
    have h2 := lam_sub_le hK hK' b
    have : (lam K a - lam K b) - (lam K' a - lam K' b) =
        (lam K a - lam K' a) - (lam K b - lam K' b) := by ring
    rw [this]
    calc _ ≤ |lam K a - lam K' a| + |lam K b - lam K' b| := abs_sub _ _
      _ ≤ 2 * δ := by linarith
  have hts : t - t' = ((lam K a - lam K b) - (lam K' a - lam K' b)) / g + t' * (g' - g) / g := by
    rw [ht, ht']; field_simp; ring
  have hxy : abs (|t| - |t'|) ≤ 2 * δ / g₀ + (|g - g'| / g₀) * |t'| := by
    refine (abs_abs_sub_abs_le_abs_sub t t').trans ?_
    rw [hts]
    refine (abs_add_le _ _).trans ?_
    have e1 : |((lam K a - lam K b) - (lam K' a - lam K' b)) / g| ≤ 2 * δ / g₀ := by
      rw [abs_div, abs_of_pos hgpos]
      calc _ ≤ 2 * δ / g := div_le_div_of_nonneg_right hD hgpos.le
        _ ≤ 2 * δ / g₀ := div_le_div_of_nonneg_left (by positivity) hg₀ hg
    have e2 : |t' * (g' - g) / g| ≤ (|g - g'| / g₀) * |t'| := by
      rw [abs_div, abs_mul, abs_of_pos hgpos, abs_sub_comm g' g]
      calc _ ≤ |t'| * |g - g'| / g₀ := div_le_div_of_nonneg_left (by positivity) hg₀ hg
        _ = _ := by ring
    linarith
  have := F_diff (2 * p) (by omega) (abs_nonneg t) (abs_nonneg t') (c := 2 * δ / g₀)
    (e := |g - g'| / g₀) (by positivity) (by positivity) hxy
  rw [f_eq_F, f_eq_F]
  refine this.trans (le_of_eq ?_)
  push_cast
  field_simp

/-- Number of terms of `S` is `m * (d*(d-1))`. -/
theorem S_lipschitz {d : ℕ} {H : Type*} [Fintype H] {p : ℕ} (hp : 1 ≤ p)
    {K K' : H → Matrix (Fin d) (Fin d) ℂ} (hK : ∀ η, (K η).IsHermitian)
    (hK' : ∀ η, (K' η).IsHermitian) {δ g g' g₀ : ℝ} (hg₀ : 0 < g₀) (hg : g₀ ≤ g) (hg' : g₀ ≤ g')
    (hδ : ∀ η, ‖K η - K' η‖ ≤ δ) :
    |S p K g - S p K' g'| ≤
      ((Fintype.card H * (d * (d - 1)) : ℕ) : ℝ) * (2 * p * (2 * δ + |g - g'|) / g₀) := by
  unfold S
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _η : H, ((d * (d - 1) : ℕ) : ℝ) * (2 * p * (2 * δ + |g - g'|) / g₀) := by
        apply Finset.sum_le_sum
        intro η _
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _ab ∈ (Finset.univ : Finset (Fin d)).offDiag,
              (2 * p * (2 * δ + |g - g'|) / g₀) :=
              Finset.sum_le_sum fun ab _ => term_lipschitz hp (hK η) (hK' η) hg₀ hg hg' (hδ η) _ _
          _ = _ := by
            rw [Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul]
            simp [Nat.mul_sub_one]
    _ = _ := by simp [mul_assoc]

/-- The constant of the crude Lipschitz bound: `16 · p · (m · d · (d-1)) / g₀`. -/
def Ccrude (m d p : ℕ) (g₀ : ℝ) : ℝ := 16 * p * ((m * (d * (d - 1)) : ℕ) : ℝ) / g₀

/-- Crude Lipschitz bound, with the factor `m·d·(d−1)` (the number of terms of `S`) in the
constant. `δ` is any common bound for `max_η ‖K η − K' η‖` (take `δ` equal to the max). -/
theorem chi_lipschitz_crude {d : ℕ} {H : Type*} [Fintype H] {p : ℕ} (hp : 1 ≤ p)
    {K K' : H → Matrix (Fin d) (Fin d) ℂ} (hK : ∀ η, (K η).IsHermitian)
    (hK' : ∀ η, (K' η).IsHermitian) {δ g g' g₀ : ℝ} (hg₀ : 0 < g₀) (hg : g₀ ≤ g) (hg' : g₀ ≤ g')
    (hδ : ∀ η, ‖K η - K' η‖ ≤ δ) :
    |chi p K g - chi p K' g'| ≤ Ccrude (Fintype.card H) d p g₀ * (δ + |g - g'|) := by
  unfold chi
  refine (cut_lipschitz _ _).trans ?_
  have h := S_lipschitz hp hK hK' hg₀ hg hg' hδ
  unfold Ccrude
  set N : ℝ := ((Fintype.card H * (d * (d - 1)) : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have h4 : 4 * |S p K g - S p K' g'| ≤ 4 * (N * (2 * p * (2 * δ + |g - g'|) / g₀)) := by
    linarith
  refine h4.trans ?_
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have e : 4 * (N * (2 * p * (2 * δ + |g - g'|) / g₀)) =
      (8 * p * N / g₀) * (2 * δ + |g - g'|) := by ring
  rw [e]
  have e2 : 16 * (p : ℝ) * N / g₀ * (δ + |g - g'|) = (8 * p * N / g₀) * (2 * δ + 2 * |g - g'|) := by
    ring
  rw [e2]
  have : 0 ≤ 8 * (p : ℝ) * N / g₀ := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (g - g')]) this

/-! ## Witnesses: `d = 2`, one matrix `diag(0, x)`, `g = 1`, `p = 2` -/

/-- The family indexed by `Unit` consisting of `diag(0, x)`. -/
def W (x : ℝ) : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ => diagonal ![0, (x : ℂ)]

theorem W_herm (x : ℝ) (η : Unit) : (W x η).IsHermitian := by
  unfold W
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

theorem lam_sum_cast {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.IsHermitian) :
    (((∑ a, lam K a : ℝ)) : ℂ) = K.trace := by
  rw [hK.trace_eq_sum_eigenvalues]
  simp only [lam, hK, dite_true, Complex.ofReal_sum]
  have h1 : ∑ a : Fin d, (hK.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm a) : ℂ) =
      ∑ j : Fin (Fintype.card (Fin d)), (hK.eigenvalues₀ j : ℂ) :=
    Equiv.sum_comp (finCongr (Fintype.card_fin d).symm) (fun j => (hK.eigenvalues₀ j : ℂ))
  have h2 : ∑ i : Fin d, (hK.eigenvalues i : ℂ) =
      ∑ j : Fin (Fintype.card (Fin d)), (hK.eigenvalues₀ j : ℂ) :=
    Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      (fun j => (hK.eigenvalues₀ j : ℂ))
  rw [h1, ← h2]
  rfl

theorem lam_prod_cast {d : ℕ} {K : Matrix (Fin d) (Fin d) ℂ} (hK : K.IsHermitian) :
    (((∏ a, lam K a : ℝ)) : ℂ) = K.det := by
  rw [hK.det_eq_prod_eigenvalues]
  simp only [lam, hK, dite_true, Complex.ofReal_prod]
  have h1 : ∏ a : Fin d, (hK.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm a) : ℂ) =
      ∏ j : Fin (Fintype.card (Fin d)), (hK.eigenvalues₀ j : ℂ) :=
    Equiv.prod_comp (finCongr (Fintype.card_fin d).symm) (fun j => (hK.eigenvalues₀ j : ℂ))
  have h2 : ∏ i : Fin d, (hK.eigenvalues i : ℂ) =
      ∏ j : Fin (Fintype.card (Fin d)), (hK.eigenvalues₀ j : ℂ) :=
    Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      (fun j => (hK.eigenvalues₀ j : ℂ))
  rw [h1, ← h2]
  rfl

theorem lam_W_sq (x : ℝ) : (lam (W x ()) 0 - lam (W x ()) 1) ^ 2 = x ^ 2 := by
  have hs := lam_sum_cast (W_herm x ())
  have hp := lam_prod_cast (W_herm x ())
  rw [Fin.sum_univ_two] at hs
  rw [Fin.prod_univ_two] at hp
  have hs' : lam (W x ()) 0 + lam (W x ()) 1 = x := by
    have : (((lam (W x ()) 0 + lam (W x ()) 1 : ℝ)) : ℂ) = (x : ℂ) := by
      rw [hs]; simp [W, Matrix.trace]
    exact_mod_cast this
  have hp' : lam (W x ()) 0 * lam (W x ()) 1 = 0 := by
    have : (((lam (W x ()) 0 * lam (W x ()) 1 : ℝ)) : ℂ) = 0 := by
      rw [hp]; simp [W]
    exact_mod_cast this
  have e : (lam (W x ()) 0 - lam (W x ()) 1) ^ 2 =
      (lam (W x ()) 0 + lam (W x ()) 1) ^ 2 - 4 * (lam (W x ()) 0 * lam (W x ()) 1) := by ring
  rw [e, hs', hp']; ring

theorem abs_lam_W (x : ℝ) : |lam (W x ()) 0 - lam (W x ()) 1| = |x| := by
  have := lam_W_sq x
  have h2 := sq_eq_sq_iff_abs_eq_abs _ _ |>.mp this
  exact h2

theorem S_W (p : ℕ) (x : ℝ) : S p (W x) 1 = 2 / (1 + |x| ^ (2 * p)) := by
  have hoff : (Finset.univ : Finset (Fin 2)).offDiag = {(0, 1), (1, 0)} := by decide
  have h01 := abs_lam_W x
  have h10 : |lam (W x ()) 1 - lam (W x ()) 0| = |x| := by rw [abs_sub_comm]; exact h01
  unfold S
  rw [Fintype.sum_unique, hoff, Finset.sum_pair (by simp)]
  simp only [div_one, f_eq_F, h01, h10]
  ring

/-- The gate is `1` when `|x| ≥ 2`. -/
theorem W_chi_one {x : ℝ} (hx : 2 ≤ |x|) : chi 2 (W x) 1 = 1 := by
  apply chi_eq_one (by norm_num) (by norm_num)
  intro η a b hab
  have h01 := abs_lam_W x
  fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · rw [h01]; linarith
  · rw [abs_sub_comm]; rw [h01]; linarith

/-- The gate is `0` when `|x| ≤ 1`. -/
theorem W_chi_zero {x : ℝ} (hx : |x| ≤ 1) : chi 2 (W x) 1 = 0 :=
  chi_eq_zero (by norm_num) ⟨(), 0, 1, by simp, by rw [abs_lam_W]; exact hx⟩

/-- The gate takes a value strictly between `0` and `1`: `chi = 66/97` at `x = 3/2`. -/
theorem W_chi_mid : chi 2 (W (3 / 2)) 1 = 66 / 97 := by
  unfold chi
  rw [S_W]
  have : |(3 / 2 : ℝ)| ^ (2 * 2) = 81 / 16 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  rw [this]
  unfold cut
  norm_num

end ImbrieModel.SmoothGate
