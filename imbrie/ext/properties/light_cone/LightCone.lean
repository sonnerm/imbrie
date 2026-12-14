import imbrie.ext.properties.light_cone.Local

/-!
# The light cone of a local Hamiltonian with quasi-local l-bits (deterministic part)

Fix a chain, a site `i`, a dressing `U` that diagonalises a local Hamiltonian `H`, and
suppose the forward tails satisfy

    tail U l b n ≤ m θ^(32 n - |l - i|)        for all sites `l`, axes `b`, radii `n`,

with `0 < θ < 1 ≤ m`: decay `θ^32` per site, and constants that may grow like `θ^(-1)` per
site away from `i`. Then (`MBL.LightCone.Setup.spread_le`)

    spread H i a t r ≤ (32 + 192 J |t|) m θ^(2r - 32 R₀ - 20) / (1 - θ)^3.

Proof. In the frame of `U` the Hamiltonian is a diagonal `D = ∑ g_k`, `g_k = U h_k U†`, and
`σ^a_i`, `σ^b_j` become `A`, `B`. The forward tails of the l-bits outside a ball bound
the truncation errors of `A`, `B` and `g_k` (as in `relations/ImbrieFromLIOM.lean`). With `d` the
distance from `i` to `j` and `s = d / 8`, truncate `A` to radius `s` about `i`, `B` to
radius `s` about `j`, and split `D = D₁ + D₂` with `D₁` the partial trace of `D` onto the
ball of radius `6s` about `i`. `D₁` and `D₂` are diagonal, so they evolve one after the
other; `D₁` moves the truncated `A` inside its ball, where it commutes with the truncated
`B`, and `D₂` changes the truncated `A` by at most `|t|` times its commutator with it.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace MBL.LightCone

open MBL.Imbrie

variable {L : ℕ}

/-! ### Arithmetic -/

theorem zpow_anti {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {a b : ℤ} (h : a ≤ b) : θ ^ b ≤ θ ^ a :=
  zpow_le_zpow_right_of_le_one₀ h0 h1.le h

theorem succ_mul_pow_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (n : ℕ) :
    ((n : ℝ) + 1) * θ ^ n ≤ 1 / (1 - θ) := by
  have h := Finset.card_nsmul_le_sum (Finset.range (n + 1)) (fun k => θ ^ k) (θ ^ n)
    (fun k hk => pow_le_pow_of_le_one h0.le h1.le
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  rw [Finset.card_range, nsmul_eq_mul, Finset.range_eq_Ico] at h
  have h2 := geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) h0.le h1
  rw [pow_zero] at h2
  push_cast at h
  exact h.trans h2

theorem sum_compl_ball_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (c : Fin L) (ρ : ℕ)
    (f : Fin L → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j, j ∉ ball c ρ → f j ≤ C * θ ^ depth c j ρ) :
    ∑ j ∈ (ball c ρ)ᶜ, f j ≤ 2 * C / (1 - θ) := by
  calc
    _ ≤ ∑ j ∈ (ball c ρ)ᶜ, C * θ ^ depth c j ρ :=
      Finset.sum_le_sum fun j hj => hf j (Finset.mem_compl.mp hj)
    _ = C * ∑ j ∈ (ball c ρ)ᶜ, θ ^ depth c j ρ := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2 * (θ ^ (ρ - ρ) / (1 - θ))) :=
      mul_le_mul_of_nonneg_left (sum_depth_pow_le c le_rfl h0.le h1) hC
    _ = _ := by
      rw [Nat.sub_self, pow_zero]
      ring

/-! ### Balls -/

theorem disjoint_ball {i j : Fin L} {R n : ℕ} (h : n + R < Nat.dist i j) :
    Disjoint (ball i R) (ball j n) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  unfold Nat.dist at h
  omega

theorem ball_subset_ball {i k : Fin L} {R ρ : ℕ} (h : Nat.dist k i + ρ ≤ R) :
    ball k ρ ⊆ ball i R := by
  intro l hl
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  unfold Nat.dist at h
  omega

/-! ### The rotated frame -/

theorem norm_inEigenbasis (U : Matrix.unitaryGroup (Config L) ℂ) (A : Op L) :
    ‖inEigenbasis U A‖ = ‖A‖ := by
  unfold inEigenbasis
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

theorem inEigenbasis_mul (U : Matrix.unitaryGroup (Config L) ℂ) (A B : Op L) :
    inEigenbasis U (A * B) = inEigenbasis U A * inEigenbasis U B := by
  have h1 : star (U : Op L) * (U : Op L) = 1 := Unitary.coe_star_mul_self U
  unfold inEigenbasis
  calc
    _ = (U : Op L) * A * (1 * (B * star (U : Op L))) := by simp only [one_mul, mul_assoc]
    _ = _ := by
      rw [← h1]
      simp only [mul_assoc]

theorem inEigenbasis_sub (U : Matrix.unitaryGroup (Config L) ℂ) (A B : Op L) :
    inEigenbasis U (A - B) = inEigenbasis U A - inEigenbasis U B := by
  simp only [inEigenbasis, mul_sub, sub_mul]

theorem inEigenbasis_sum (U : Matrix.unitaryGroup (Config L) ℂ) (h : Fin L → Op L) :
    inEigenbasis U (∑ k, h k) = ∑ k, inEigenbasis U (h k) := by
  simp only [inEigenbasis, Finset.mul_sum, Finset.sum_mul]

/-- Conservation of the l-bits makes the rotated Hamiltonian diagonal. -/
theorem isDiag_inEigenbasis {U : Matrix.unitaryGroup (Config L) ℂ} {H : Op L}
    (hc : ∀ i, Commute H (lbit U i 2)) : (inEigenbasis U H).IsDiag := by
  let e := Unitary.conjStarAlgAut ℂ (Op L) U
  change (e H).IsDiag
  intro σ τ hστ
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
    by_contra! heq
    exact hστ (funext heq)
  have h := (hc i).map e.toRingEquiv.toRingHom
  change Commute (e H) (e (e.symm (siteOp i (pauli 2)))) at h
  rw [e.apply_symm_apply, Anderson.siteOp_pauli_two] at h
  have he := congrArg (fun A : Op L => A σ τ) h.eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  have hsign : Anderson.zsign (τ i) ≠ Anderson.zsign (σ i) := by
    generalize σ i = a, τ i = b at hi ⊢
    fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign] at *
  apply (mul_eq_zero.mp (show (e H) σ τ *
      (Anderson.zsign (τ i) - Anderson.zsign (σ i)) = 0 by linear_combination he)).resolve_right
  exact sub_ne_zero.mpr hsign

theorem isHermitian_inEigenbasis {U : Matrix.unitaryGroup (Config L) ℂ} {H : Op L}
    (hH : H.IsHermitian) : (inEigenbasis U H).IsHermitian := by
  unfold inEigenbasis Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq, ← star_eq_conjTranspose,
    ← star_eq_conjTranspose, star_star, mul_assoc]

/-! ### Truncation errors from exterior commutators -/

/-- An operator in the radius-`R` ball about `i` almost commutes with a forward l-bit
whose site is farther than `n + R` from `i`. -/
theorem norm_bracket_lbit_le' (U : Matrix.unitaryGroup (Config L) ℂ) (i j : Fin L)
    (b : Fin 3) {R n : ℕ} (hn : n + R < Nat.dist i j) {A : Op L}
    (hA : localize (ball i R) A = A) :
    ‖A * lbit U j b - lbit U j b * A‖ ≤ 2 * ‖A‖ * tail U j b n := by
  have hc : Commute A (localize (ball j n) (lbit U j b)) :=
    commute_of_fixed_disjoint (disjoint_ball hn) hA (localize_idem _ _)
  have e : A * lbit U j b - lbit U j b * A =
      A * (lbit U j b - localize (ball j n) (lbit U j b)) -
        (lbit U j b - localize (ball j n) (lbit U j b)) * A := by
    rw [mul_sub, sub_mul, hc.eq]
    abel
  rw [e]
  exact norm_comm_le _ _

theorem observableTail_le_sum' (U : Matrix.unitaryGroup (Config L) ℂ) (i : Fin L) (r : ℕ)
    (f : Fin L → ℝ) (A : Op L)
    (hf : ∀ j, j ∉ ball i r → ∀ b, ‖A * lbit U j b - lbit U j b * A‖ ≤ f j) :
    observableTail U i A r ≤ ∑ j ∈ (ball i r)ᶜ, f j := by
  unfold observableTail
  refine Anderson.opNorm_sub_localize_le (ball i r) (inEigenbasis U A) f fun j hj => ?_
  constructor <;>
  · rw [opNorm_inEigenbasis_bracket]
    exact hf j hj _

/-- The hypothesis on the forward tails, seen from the site `i`. -/
structure Setup (U : Matrix.unitaryGroup (Config L) ℂ) (i : Fin L) (θ m : ℝ) : Prop where
  θ_pos : 0 < θ
  θ_lt_one : θ < 1
  one_le_m : 1 ≤ m
  tails : ∀ (l : Fin L) (b : Fin 3) (n : ℕ),
    tail U l b n ≤ m * θ ^ (32 * (n : ℤ) - (Nat.dist l i : ℤ))

variable {U : Matrix.unitaryGroup (Config L) ℂ} {i : Fin L} {θ m : ℝ}

/-- Truncation error of the rotated operator `U h U†` of a term `h` near the site `k`. -/
theorem Setup.term_tail (hs : Setup U i θ m) {J : ℝ} {R₀ : ℕ} (k : Fin L) {h : Op L}
    (hfix : localize (ball k R₀) h = h) (hJ : ‖h‖ ≤ J) (ρ : ℕ) :
    observableTail U k h ρ ≤
      4 * J * m * θ ^ (31 * ((ρ : ℤ) - R₀) - R₀ - 1 - (Nat.dist k i : ℤ)) / (1 - θ) := by
  have h0 := hs.θ_pos
  have h1 := hs.θ_lt_one
  have hm := hs.one_le_m
  have hJ0 : 0 ≤ J := (norm_nonneg h).trans hJ
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = 31 * ((ρ : ℤ) - R₀) - R₀ - 1 - (Nat.dist k i : ℤ) := ⟨_, rfl⟩
  rw [← hE]
  have hθE : 0 < θ ^ E := zpow_pos h0 E
  by_cases hρ : R₀ ≤ ρ
  · have hC : 0 ≤ 2 * J * m * θ ^ E := by positivity
    have hsum := observableTail_le_sum' U k ρ (fun j => 2 * J * m * θ ^ E * θ ^ depth k j ρ) h
      (by
        intro j hj b
        have hn : depth k j R₀ + R₀ < Nat.dist k j := by
          simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          unfold depth Nat.dist
          omega
        have hb := norm_bracket_lbit_le' U k j b hn hfix
        have ht := hs.tails j b (depth k j R₀)
        have ht0 : 0 ≤ tail U j b (depth k j R₀) := norm_nonneg _
        have hexp : θ ^ (32 * (depth k j R₀ : ℤ) - (Nat.dist j i : ℤ)) ≤
            θ ^ E * θ ^ depth k j ρ := by
          rw [← zpow_natCast, ← zpow_add₀ h0.ne']
          apply zpow_anti h0 h1
          simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [hE]
          unfold depth Nat.dist
          omega
        calc
          _ ≤ 2 * ‖h‖ * tail U j b (depth k j R₀) := hb
          _ ≤ 2 * J * (m * θ ^ (32 * (depth k j R₀ : ℤ) - (Nat.dist j i : ℤ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hJ (by norm_num)) ht ht0 (by positivity)
          _ ≤ 2 * J * (m * (θ ^ E * θ ^ depth k j ρ)) := by gcongr
          _ = _ := by ring)
    refine hsum.trans ((sum_compl_ball_le h0 h1 k ρ _ hC fun j _ => le_rfl).trans_eq ?_)
    ring
  · have hE0 : E ≤ 0 := by
      rw [hE]
      omega
    have hθ1 : 1 ≤ θ ^ E := by
      have := zpow_anti h0 h1 hE0
      rwa [zpow_zero] at this
    have htriv : observableTail U k h ρ ≤ 2 * J := by
      unfold observableTail
      have := WeakLink.norm_sub_localize_le (ball k ρ) (inEigenbasis U h)
      rw [norm_inEigenbasis] at this
      exact this.trans (by linarith)
    rw [le_div_iff₀ h1θ]
    have a1 : J ≤ J * m := le_mul_of_one_le_right hJ0 hm
    have a2 : J * m ≤ J * m * θ ^ E := le_mul_of_one_le_right (by positivity) hθ1
    have a3 : 0 ≤ observableTail U k h ρ := norm_nonneg _
    nlinarith

/-- Truncation error of an inversely dressed Pauli operator. -/
theorem Setup.site_tail (hs : Setup U i θ m) (x : Fin L) (a : Fin 3) (ρ : ℕ) :
    observableTail U x (siteOp x (pauli a)) ρ ≤
      4 * m * θ ^ (31 * (ρ : ℤ) - 1 - (Nat.dist x i : ℤ)) / (1 - θ) := by
  have h := hs.term_tail (J := 1) (R₀ := 0) x (localize_ball_siteOp x 0 (pauli a))
    (Anderson.norm_siteOp_pauli_le x a) ρ
  simpa using h

/-! ### The part of the Hamiltonian outside the big ball -/

/-- A term close to `i` lies inside the big ball up to a small error. -/
theorem Setup.near_term (hs : Setup U i θ m) {J : ℝ} {R₀ : ℕ} (k : Fin L) {h : Op L}
    (hfix : localize (ball k R₀) h = h) (hJ : ‖h‖ ≤ J) (s : ℕ) (hx : Nat.dist k i ≤ 3 * s)
    (A' : Op L) (hA' : ‖A'‖ ≤ 1) :
    ‖(inEigenbasis U h - localize (ball i (6 * s)) (inEigenbasis U h)) * A' -
        A' * (inEigenbasis U h - localize (ball i (6 * s)) (inEigenbasis U h))‖ ≤
      16 * J * m * θ ^ (90 * (s : ℤ) - 32 * R₀ - 1) / (1 - θ) := by
  have h0 := hs.θ_pos
  have h1 := hs.θ_lt_one
  have hm := hs.one_le_m
  have hJ0 : 0 ≤ J := (norm_nonneg h).trans hJ
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = 6 * s - Nat.dist k i := ⟨_, rfl⟩
  have ht := hs.term_tail k hfix hJ ρ
  have hexp : θ ^ (31 * ((ρ : ℤ) - R₀) - R₀ - 1 - (Nat.dist k i : ℤ)) ≤
      θ ^ (90 * (s : ℤ) - 32 * R₀ - 1) := by
    apply zpow_anti h0 h1
    omega
  obtain ⟨g, hg⟩ : ∃ g : Op L, g = inEigenbasis U h := ⟨_, rfl⟩
  rw [← hg]
  have ht2 : ‖g - localize (ball k ρ) g‖ ≤
      4 * J * m * θ ^ (90 * (s : ℤ) - 32 * R₀ - 1) / (1 - θ) := by
    rw [hg]
    exact ht.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity)) h1θ.le)
  have hsub : ball k ρ ⊆ ball i (6 * s) := ball_subset_ball (by omega)
  have hmono := norm_sub_localize_mono hsub g
  have hc := norm_comm_le (g - localize (ball i (6 * s)) g) A'
  have hg0 := norm_nonneg (g - localize (ball i (6 * s)) g)
  calc
    _ ≤ 2 * ‖g - localize (ball i (6 * s)) g‖ * ‖A'‖ := hc
    _ ≤ 2 * ‖g - localize (ball i (6 * s)) g‖ * 1 :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    _ ≤ 2 * (2 * (4 * J * m * θ ^ (90 * (s : ℤ) - 32 * R₀ - 1) / (1 - θ))) * 1 := by
      linarith
    _ = _ := by ring

/-- A term far from `i` almost commutes with an operator in the small ball about `i`, and
so does its partial trace onto the big ball. -/
theorem Setup.far_term (hs : Setup U i θ m) {J : ℝ} {R₀ : ℕ} (k : Fin L) {h : Op L}
    (hfix : localize (ball k R₀) h = h) (hJ : ‖h‖ ≤ J) (s : ℕ) (hx : 3 * s < Nat.dist k i)
    (A' : Op L) (hA' : ‖A'‖ ≤ 1) (hA'fix : localize (ball i s) A' = A') :
    ‖(inEigenbasis U h - localize (ball i (6 * s)) (inEigenbasis U h)) * A' -
        A' * (inEigenbasis U h - localize (ball i (6 * s)) (inEigenbasis U h))‖ ≤
      16 * J * m * θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) / (1 - θ) * θ ^ depth i k (3 * s) := by
  have h0 := hs.θ_pos
  have h1 := hs.θ_lt_one
  have hm := hs.one_le_m
  have hJ0 : 0 ≤ J := (norm_nonneg h).trans hJ
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = Nat.dist k i - s - 1 := ⟨_, rfl⟩
  have ht := hs.term_tail k hfix hJ ρ
  have hexp : θ ^ (31 * ((ρ : ℤ) - R₀) - R₀ - 1 - (Nat.dist k i : ℤ)) ≤
      θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) * θ ^ depth i k (3 * s) := by
    rw [← zpow_natCast, ← zpow_add₀ h0.ne']
    apply zpow_anti h0 h1
    unfold depth
    unfold Nat.dist at hρ hx ⊢
    omega
  obtain ⟨g, hg⟩ : ∃ g : Op L, g = inEigenbasis U h := ⟨_, rfl⟩
  rw [← hg]
  have ht2 : ‖g - localize (ball k ρ) g‖ ≤ 4 * J * m *
      (θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) * θ ^ depth i k (3 * s)) / (1 - θ) := by
    rw [hg]
    exact ht.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity)) h1θ.le)
  have hS : localize (ball i (6 * s)) A' = A' :=
    localize_fixed_of_subset (ball_subset_ball (by rw [Nat.dist_self]; omega)) hA'fix
  have hsupp : MFI.SupportedOn (ball i (6 * s)) A' := by
    rw [← hS]
    exact MFI.supportedOn_localize _ _
  obtain ⟨X, hX⟩ : ∃ X : Op L, X = g * A' - A' * g := ⟨_, rfl⟩
  have e : (g - localize (ball i (6 * s)) g) * A' - A' * (g - localize (ball i (6 * s)) g) =
      X - localize (ball i (6 * s)) X := by
    rw [hX, Anderson.localize_sub, localize_mul_of_supportedOn hsupp,
      localize_mul_of_supportedOn' hsupp]
    simp only [sub_mul, mul_sub]
    abel
  have hd : Disjoint (ball k ρ) (ball i s) := disjoint_ball (by omega)
  have hcomm : Commute (localize (ball k ρ) g) A' :=
    commute_of_fixed_disjoint hd (localize_idem _ _) hA'fix
  have e2 : X = (g - localize (ball k ρ) g) * A' - A' * (g - localize (ball k ρ) g) := by
    rw [hX, sub_mul, mul_sub, hcomm.eq]
    abel
  have hX1 := norm_comm_le (g - localize (ball k ρ) g) A'
  have hX2 := WeakLink.norm_sub_localize_le (ball i (6 * s)) X
  have hg0 := norm_nonneg (g - localize (ball k ρ) g)
  have b1 : ‖X‖ ≤ 2 * ‖g - localize (ball k ρ) g‖ := by
    rw [e2]
    exact hX1.trans (by nlinarith)
  rw [e]
  calc
    _ ≤ 2 * ‖X‖ := hX2
    _ ≤ 2 * (2 * (4 * J * m *
        (θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) * θ ^ depth i k (3 * s)) / (1 - θ))) := by
      linarith
    _ = _ := by ring

/-- The commutator of an operator in the small ball with the part of the rotated
Hamiltonian outside the big ball. -/
theorem Setup.sum_terms (hs : Setup U i θ m) {J : ℝ} {R₀ : ℕ} (h : Fin L → Op L)
    (hfix : ∀ k, localize (ball k R₀) (h k) = h k) (hJ : ∀ k, ‖h k‖ ≤ J) (s : ℕ)
    (A' : Op L) (hA' : ‖A'‖ ≤ 1) (hA'fix : localize (ball i s) A' = A') :
    ∑ k, ‖(inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k))) * A' -
        A' * (inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k)))‖ ≤
      48 * J * m * θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) / (1 - θ) ^ 2 := by
  classical
  have h0 := hs.θ_pos
  have h1 := hs.θ_lt_one
  have hm := hs.one_le_m
  have hJ0 : 0 ≤ J := (norm_nonneg (h i)).trans (hJ i)
  have h1θ : 0 < 1 - θ := by linarith
  rw [← Finset.sum_add_sum_compl (ball i (3 * s))]
  have hnear : ∑ k ∈ ball i (3 * s),
      ‖(inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k))) * A' -
        A' * (inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k)))‖ ≤
      16 * J * m * θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) / (1 - θ) ^ 2 := by
    have hc := Finset.sum_le_card_nsmul (ball i (3 * s)) _
      (16 * J * m * θ ^ (90 * (s : ℤ) - 32 * R₀ - 1) / (1 - θ))
      (fun k hk => hs.near_term k (hfix k) (hJ k) s (by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        unfold Nat.dist
        omega) A' hA')
    rw [nsmul_eq_mul] at hc
    have hcard : ((ball i (3 * s)).card : ℝ) ≤ ((6 * s : ℕ) : ℝ) + 1 := by
      exact_mod_cast (MFI.card_ball_le i (3 * s)).trans (by omega)
    have hsplit : θ ^ (90 * (s : ℤ) - 32 * R₀ - 1) =
        θ ^ (6 * s) * θ ^ (84 * (s : ℤ) - 32 * R₀ - 1) := by
      rw [← zpow_natCast, ← zpow_add₀ h0.ne']
      congr 1
      push_cast
      ring
    have hpoly := succ_mul_pow_le h0 h1 (6 * s)
    have hmon : θ ^ (84 * (s : ℤ) - 32 * R₀ - 1) ≤ θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) :=
      zpow_anti h0 h1 (by omega)
    have hz0 : 0 < θ ^ (84 * (s : ℤ) - 32 * R₀ - 1) := zpow_pos h0 _
    calc
      _ ≤ ((ball i (3 * s)).card : ℝ) *
          (16 * J * m * θ ^ (90 * (s : ℤ) - 32 * R₀ - 1) / (1 - θ)) := hc
      _ ≤ (((6 * s : ℕ) : ℝ) + 1) *
          (16 * J * m * θ ^ (90 * (s : ℤ) - 32 * R₀ - 1) / (1 - θ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 16 * J * m / (1 - θ) * ((((6 * s : ℕ) : ℝ) + 1) * θ ^ (6 * s) *
          θ ^ (84 * (s : ℤ) - 32 * R₀ - 1)) := by
        rw [hsplit]
        ring
      _ ≤ 16 * J * m / (1 - θ) * (1 / (1 - θ) * θ ^ (59 * (s : ℤ) - 32 * R₀ - 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hpoly hmon hz0.le (by positivity)) (by positivity)
      _ = _ := by
        rw [pow_two, ← div_div]
        ring
  have hfar : ∑ k ∈ (ball i (3 * s))ᶜ,
      ‖(inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k))) * A' -
        A' * (inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k)))‖ ≤
      2 * (16 * J * m * θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) / (1 - θ)) / (1 - θ) :=
    sum_compl_ball_le h0 h1 i (3 * s) _ (by positivity) (fun k hk =>
      hs.far_term k (hfix k) (hJ k) s (by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        unfold Nat.dist
        omega) A' hA' hA'fix)
  calc
    _ ≤ 16 * J * m * θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) / (1 - θ) ^ 2 +
        2 * (16 * J * m * θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) / (1 - θ)) / (1 - θ) :=
      add_le_add hnear hfar
    _ = _ := by
      rw [pow_two, ← div_div, ← div_div]
      ring

/-! ### The light cone -/

/-- Lieb–Robinson form: the commutator of `σ^a_i(t)` with a Pauli operator at `j`. -/
theorem Setup.pair_bound (hs : Setup U i θ m) {H : Op L} {J : ℝ} {R₀ : ℕ}
    (hH : H.IsHermitian) (hcons : ∀ k, Commute H (lbit U k 2)) (h : Fin L → Op L)
    (hsum : H = ∑ k, h k) (hfix : ∀ k, localize (ball k R₀) (h k) = h k)
    (hJ : ∀ k, ‖h k‖ ≤ J) (a b : Fin 3) (t : ℝ) (j : Fin L) (hij : 0 < Nat.dist i j) :
    ‖evolve H t (siteOp i (pauli a)) * siteOp j (pauli b) -
        siteOp j (pauli b) * evolve H t (siteOp i (pauli a))‖ ≤
      (16 + 96 * J * |t|) * m * θ ^ (2 * (Nat.dist i j : ℤ) - 32 * R₀ - 22) / (1 - θ) ^ 2 := by
  have h0 := hs.θ_pos
  have h1 := hs.θ_lt_one
  have hm := hs.one_le_m
  have hJ0 : 0 ≤ J := (norm_nonneg (h i)).trans (hJ i)
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ, s = Nat.dist i j / 8 := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : Op L, A = inEigenbasis U (siteOp i (pauli a)) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Op L, B = inEigenbasis U (siteOp j (pauli b)) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : Op L, D = inEigenbasis U H := ⟨_, rfl⟩
  have hnorm : ‖evolve H t (siteOp i (pauli a)) * siteOp j (pauli b) -
      siteOp j (pauli b) * evolve H t (siteOp i (pauli a))‖ =
      ‖evolve D t A * B - B * evolve D t A‖ := by
    rw [← norm_inEigenbasis U, inEigenbasis_sub, inEigenbasis_mul, inEigenbasis_mul,
      inEigenbasis_evolve, hAdef, hBdef, hDdef]
  rw [hnorm]
  have hA : ‖A‖ ≤ 1 := by
    rw [hAdef, norm_inEigenbasis]
    exact Anderson.norm_siteOp_pauli_le i a
  have hB : ‖B‖ ≤ 1 := by
    rw [hBdef, norm_inEigenbasis]
    exact Anderson.norm_siteOp_pauli_le j b
  have hDH : D.IsHermitian := by
    rw [hDdef]
    exact isHermitian_inEigenbasis hH
  have hDd : D.IsDiag := by
    rw [hDdef]
    exact isDiag_inEigenbasis hcons
  have hDsum : D = ∑ k, inEigenbasis U (h k) := by
    rw [hDdef, hsum, inEigenbasis_sum]
  have hmain := norm_commutator_evolve_diag_le hDH hDd (fun k => inEigenbasis U (h k)) hDsum
    (S₁ := ball i s) (S := ball i (6 * s)) (T := ball j s)
    (ball_subset_ball (by rw [Nat.dist_self]; omega)) (disjoint_ball (by omega)) A B hA hB t
  have tA : ‖A - localize (ball i s) A‖ ≤
      4 * m * θ ^ (31 * (s : ℤ) - 1 - (Nat.dist i i : ℤ)) / (1 - θ) := by
    rw [hAdef]
    exact hs.site_tail i a s
  have tB : ‖B - localize (ball j s) B‖ ≤
      4 * m * θ ^ (31 * (s : ℤ) - 1 - (Nat.dist j i : ℤ)) / (1 - θ) := by
    rw [hBdef]
    exact hs.site_tail j b s
  have tS := hs.sum_terms h hfix hJ s (localize (ball i s) A)
    ((WeakLink.norm_localize_le _ _).trans hA) (localize_idem _ _)
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℤ, e₀ = 2 * (Nat.dist i j : ℤ) - 32 * R₀ - 22 := ⟨_, rfl⟩
  rw [← he₀]
  have x1 : θ ^ (31 * (s : ℤ) - 1 - (Nat.dist i i : ℤ)) ≤ θ ^ e₀ := by
    apply zpow_anti h0 h1
    rw [Nat.dist_self]
    omega
  have x2 : θ ^ (31 * (s : ℤ) - 1 - (Nat.dist j i : ℤ)) ≤ θ ^ e₀ := by
    apply zpow_anti h0 h1
    rw [Nat.dist_comm j i]
    omega
  have x3 : θ ^ (59 * (s : ℤ) - 32 * R₀ - 2) ≤ θ ^ e₀ := by
    apply zpow_anti h0 h1
    omega
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = m * θ ^ e₀ / (1 - θ) ^ 2 := ⟨_, rfl⟩
  have hz : 0 < θ ^ e₀ := zpow_pos h0 _
  have hsq : (1 - θ) ^ 2 ≤ 1 - θ := by nlinarith
  have hV0 : 0 ≤ V := by
    rw [hV]
    positivity
  have y1 : ‖A - localize (ball i s) A‖ ≤ 4 * V := by
    refine tA.trans ?_
    rw [hV]
    calc
      _ ≤ 4 * m * θ ^ e₀ / (1 - θ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left x1 (by positivity)) h1θ.le
      _ ≤ 4 * m * θ ^ e₀ / (1 - θ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = _ := by ring
  have y2 : ‖B - localize (ball j s) B‖ ≤ 4 * V := by
    refine tB.trans ?_
    rw [hV]
    calc
      _ ≤ 4 * m * θ ^ e₀ / (1 - θ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left x2 (by positivity)) h1θ.le
      _ ≤ 4 * m * θ ^ e₀ / (1 - θ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = _ := by ring
  have y3 := tS.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left x3 (by positivity : (0 : ℝ) ≤ 48 * J * m))
    (by positivity : (0 : ℝ) ≤ (1 - θ) ^ 2))
  have y3' := mul_le_mul_of_nonneg_left y3 (abs_nonneg t)
  have hfin : (16 + 96 * J * |t|) * m * θ ^ e₀ / (1 - θ) ^ 2 =
      2 * (4 * V) + 2 * (4 * V) + 2 * (|t| * (48 * J * m * θ ^ e₀ / (1 - θ) ^ 2)) := by
    rw [hV]
    ring
  rw [hfin]
  linarith

/-- The light cone: the weight of `σ^a_i(t)` beyond distance `r`. -/
theorem Setup.spread_le (hs : Setup U i θ m) {H : Op L} {J : ℝ} {R₀ : ℕ}
    (hH : H.IsHermitian) (hcons : ∀ k, Commute H (lbit U k 2)) (h : Fin L → Op L)
    (hsum : H = ∑ k, h k) (hfix : ∀ k, localize (ball k R₀) (h k) = h k)
    (hJ : ∀ k, ‖h k‖ ≤ J) (a : Fin 3) (t : ℝ) (r : ℕ) :
    spread H i a t r ≤
      (32 + 192 * J * |t|) * m * θ ^ (2 * (r : ℤ) - 32 * R₀ - 20) / (1 - θ) ^ 3 := by
  have h0 := hs.θ_pos
  have h1 := hs.θ_lt_one
  have hm := hs.one_le_m
  have hJ0 : 0 ≤ J := (norm_nonneg (h i)).trans (hJ i)
  have h1θ : 0 < 1 - θ := by linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (16 + 96 * J * |t|) * m *
      θ ^ (2 * (r : ℤ) - 32 * R₀ - 20) / (1 - θ) ^ 2 := ⟨_, rfl⟩
  have hz : 0 < θ ^ (2 * (r : ℤ) - 32 * R₀ - 20) := zpow_pos h0 _
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  unfold spread
  have hle := Anderson.opNorm_sub_localize_le (ball i r) (evolve H t (siteOp i (pauli a)))
    (fun j => C * θ ^ depth i j r) (fun j hj => by
      have hd : 0 < Nat.dist i j := by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        unfold Nat.dist
        omega
      have hexp : θ ^ (2 * (Nat.dist i j : ℤ) - 32 * R₀ - 22) ≤
          θ ^ (2 * (r : ℤ) - 32 * R₀ - 20) * θ ^ depth i j r := by
        rw [← zpow_natCast, ← zpow_add₀ h0.ne']
        apply zpow_anti h0 h1
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        unfold depth Nat.dist
        omega
      have key : ∀ b : Fin 3,
          opNorm (evolve H t (siteOp i (pauli a)) * siteOp j (pauli b) -
            siteOp j (pauli b) * evolve H t (siteOp i (pauli a))) ≤ C * θ ^ depth i j r := by
        intro b
        refine (hs.pair_bound hH hcons h hsum hfix hJ a b t j hd).trans ?_
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
          (by positivity)).trans_eq ?_
        rw [hC]
        ring
      exact ⟨key 0, key 2⟩)
  refine hle.trans ((sum_compl_ball_le h0 h1 i r _ hC0 fun j _ => le_rfl).trans_eq ?_)
  have e3 : (1 - θ) ^ 3 = (1 - θ) ^ 2 * (1 - θ) := by ring
  rw [hC, e3, ← div_div]
  ring

end MBL.LightCone
