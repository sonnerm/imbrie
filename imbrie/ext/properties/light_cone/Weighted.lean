import imbrie.ext.properties.light_cone.LightCone

/-!
# The light cone for a general decay profile (deterministic part)

`properties/light_cone/LightCone.lean` with the geometric profile `θ^n` replaced by a weight `w n` that is
positive, at most one, decreasing, supermultiplicative (`w a * w b ≤ w (a + b)`) and
summable (`∑ w ≤ S`). Stretched exponentials `e^{-c (n/ξ)^β}`, `0 < β ≤ 1`, are such
weights. If the forward tails satisfy

    tail U l b n ≤ m (w n)^32 / w |l - i|        for all sites `l`, axes `b`, radii `n`,

and `H` is a local Hamiltonian diagonalised by `U`, then (`MBL.Weighted.Setup.spread_le`)

    spread H i a t r ≤ (32 + 192 J |t|) m S^3 w r / u^34,      u = w (R₀ + 7).

The proof is that of `LightCone.lean`; only the bookkeeping of the exponents changes, from
integer arithmetic to products of values of `w`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace MBL.Weighted

open MBL.Imbrie MBL.LightCone

variable {L : ℕ}

/-- A decay profile with partial sums bounded by `S`. -/
structure Weight (w : ℕ → ℝ) (S : ℝ) : Prop where
  pos : ∀ n, 0 < w n
  zero_eq : w 0 = 1
  le_one : ∀ n, w n ≤ 1
  anti : ∀ {a b : ℕ}, a ≤ b → w b ≤ w a
  mul_le : ∀ a b, w a * w b ≤ w (a + b)
  sum_le : ∀ N, ∑ n ∈ Finset.range N, w n ≤ S
  one_le_S : 1 ≤ S

variable {w : ℕ → ℝ} {S : ℝ}

theorem Weight.pow_le (hw : Weight w S) (n s : ℕ) : w s ^ n ≤ w (n * s) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.zero_mul, hw.zero_eq]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_le_mul_of_nonneg_right ih (hw.pos s).le).trans (hw.mul_le _ _)

theorem Weight.succ_mul_le (hw : Weight w S) (n : ℕ) : ((n : ℝ) + 1) * w n ≤ S := by
  have h := Finset.card_nsmul_le_sum (Finset.range (n + 1)) w (w n)
    (fun k hk => hw.anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  rw [Finset.card_range, nsmul_eq_mul] at h
  push_cast at h
  exact h.trans (hw.sum_le _)

/-- At most two exterior sites have each depth. -/
theorem Weight.sum_depth_le (hw : Weight w S) (c : Fin L) (ρ : ℕ) :
    ∑ j ∈ (ball c ρ)ᶜ, w (depth c j ρ) ≤ 2 * S := by
  classical
  have key : ∀ F : Finset (Fin L),
      (∀ j ∈ F, ∀ k ∈ F, depth c j ρ = depth c k ρ → j = k) →
      ∑ j ∈ F, w (depth c j ρ) ≤ S := by
    intro F hinj
    calc ∑ j ∈ F, w (depth c j ρ) = ∑ n ∈ F.image (fun j => depth c j ρ), w n :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ n ∈ Finset.range L, w n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
            rw [Finset.mem_range]
            have := c.isLt
            have := j.isLt
            unfold depth Nat.dist
            omega
          · intro n _ _
            exact (hw.pos n).le
      _ ≤ S := hw.sum_le L
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => j.val < c.val), two_mul]
  refine add_le_add (key _ ?_) (key _ ?_)
  · intro j hj k hk hjk
    simp only [Finset.mem_filter, Finset.mem_compl, ball, Finset.mem_univ, true_and] at hj hk
    unfold depth Nat.dist at hjk
    apply Fin.ext
    omega
  · intro j hj k hk hjk
    simp only [Finset.mem_filter, Finset.mem_compl, ball, Finset.mem_univ, true_and] at hj hk
    unfold depth Nat.dist at hjk
    apply Fin.ext
    omega

theorem Weight.sum_compl_ball_le (hw : Weight w S) (c : Fin L) (ρ : ℕ) (f : Fin L → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ j, j ∉ ball c ρ → f j ≤ C * w (depth c j ρ)) :
    ∑ j ∈ (ball c ρ)ᶜ, f j ≤ 2 * C * S := by
  calc
    _ ≤ ∑ j ∈ (ball c ρ)ᶜ, C * w (depth c j ρ) :=
      Finset.sum_le_sum fun j hj => hf j (Finset.mem_compl.mp hj)
    _ = C * ∑ j ∈ (ball c ρ)ᶜ, w (depth c j ρ) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2 * S) := mul_le_mul_of_nonneg_left (hw.sum_depth_le c ρ) hC
    _ = _ := by ring

/-- The sum of the weight over all sites, by distance from `i`. -/
theorem Weight.sum_dist_le (hw : Weight w S) (i : Fin L) :
    ∑ l : Fin L, w (Nat.dist l i) ≤ 3 * S := by
  classical
  rw [← Finset.sum_add_sum_compl (ball i 0)]
  have hnear : ∑ l ∈ ball i 0, w (Nat.dist l i) ≤ S := by
    have hc := Finset.sum_le_card_nsmul (ball i 0) (fun l => w (Nat.dist l i)) 1
      (fun l _ => hw.le_one _)
    rw [nsmul_eq_mul, mul_one] at hc
    have hcard : ((ball i 0).card : ℝ) ≤ 1 := by
      exact_mod_cast MFI.card_ball_le i 0
    linarith [hw.one_le_S]
  have hfar : ∑ l ∈ (ball i 0)ᶜ, w (Nat.dist l i) ≤ 2 * S := by
    refine (Finset.sum_le_sum fun l _ => ?_).trans (hw.sum_depth_le i 0)
    apply hw.anti
    unfold depth Nat.dist
    omega
  linarith

/-- The hypothesis on the forward tails, seen from the site `i`. -/
structure Setup (U : Matrix.unitaryGroup (Config L) ℂ) (i : Fin L) (w : ℕ → ℝ) (S m : ℝ) :
    Prop where
  weight : Weight w S
  one_le_m : 1 ≤ m
  tails : ∀ (l : Fin L) (b : Fin 3) (n : ℕ),
    tail U l b n ≤ m * w n ^ 32 / w (Nat.dist l i)

variable {U : Matrix.unitaryGroup (Config L) ℂ} {i : Fin L} {m : ℝ}

/-- Truncation error of the rotated operator `U h U†` of a term `h` near the site `k`. -/
theorem Setup.term_tail (hs : Setup U i w S m) {J u : ℝ} {R₀ : ℕ} (hu0 : 0 < u)
    (hu : u ≤ w (R₀ + 1)) (k : Fin L) {h : Op L} (hfix : localize (ball k R₀) h = h)
    (hJ : ‖h‖ ≤ J) (ρ : ℕ) :
    observableTail U k h ρ ≤ 4 * J * m * S * w ρ ^ 30 / (u ^ 31 * w (Nat.dist k i)) := by
  have hw := hs.weight
  have hm := hs.one_le_m
  have hS := hw.one_le_S
  have hJ0 : 0 ≤ J := (norm_nonneg h).trans hJ
  have hu1 : u ≤ 1 := hu.trans (hw.le_one _)
  have huR : u ≤ w R₀ := hu.trans (hw.anti (Nat.le_succ R₀))
  have hx := hw.pos (Nat.dist k i)
  have hρ0 := hw.pos ρ
  have hden : 0 < u ^ 31 * w (Nat.dist k i) := by positivity
  by_cases hρ : R₀ ≤ ρ
  · obtain ⟨C, hCdef⟩ : ∃ C : ℝ,
        C = 2 * J * m * w ρ ^ 30 / (u ^ 31 * w (Nat.dist k i)) := ⟨_, rfl⟩
    have hC : 0 ≤ C := by
      rw [hCdef]
      positivity
    have hsum := observableTail_le_sum' U k ρ (fun j => C * w (depth k j ρ)) h
      (by
        intro j hj b
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨n, hn⟩ : ∃ n : ℕ, n = depth k j R₀ := ⟨_, rfl⟩
        obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, δ = depth k j ρ := ⟨_, rfl⟩
        have hlt : n + R₀ < Nat.dist k j := by
          rw [hn]
          unfold depth Nat.dist
          omega
        have hb := norm_bracket_lbit_le' U k j b hlt hfix
        have ht := hs.tails j b n
        have ht0 : 0 ≤ tail U j b n := norm_nonneg _
        have hn0 := hw.pos n
        have hδ0 := hw.pos δ
        have hji := hw.pos (Nat.dist j i)
        have hkj := hw.pos (Nat.dist k j)
        -- the four monotonicity facts
        have a1 : w n * u ≤ w ρ := by
          have h1 : w n * w R₀ ≤ w (n + R₀) := hw.mul_le _ _
          have h2 : w (n + R₀) ≤ w ρ := hw.anti (by
            rw [hn]
            unfold depth Nat.dist
            omega)
          have h3 : w n * u ≤ w n * w R₀ := mul_le_mul_of_nonneg_left huR hn0.le
          linarith
        have a2 : w n ≤ w δ := hw.anti (by
          rw [hn, hδ]
          unfold depth
          omega)
        have a3 : w n * u ≤ w (Nat.dist k j) := by
          have h1 : w n * w (R₀ + 1) ≤ w (n + (R₀ + 1)) := hw.mul_le _ _
          have h2 : w (n + (R₀ + 1)) ≤ w (Nat.dist k j) := hw.anti (by
            rw [hn]
            unfold depth Nat.dist
            omega)
          have h3 : w n * u ≤ w n * w (R₀ + 1) := mul_le_mul_of_nonneg_left hu hn0.le
          linarith
        have a4 : w (Nat.dist k j) * w (Nat.dist k i) ≤ w (Nat.dist j i) :=
          (hw.mul_le _ _).trans (hw.anti (by
            unfold Nat.dist
            omega))
        have hnu : 0 ≤ w n * u := by positivity
        have key : w n ^ 32 * (u ^ 31 * w (Nat.dist k i)) ≤
            w ρ ^ 30 * w δ * w (Nat.dist j i) := by
          calc
            _ = (w n * u) ^ 30 * w n * (w n * u * w (Nat.dist k i)) := by ring
            _ ≤ w ρ ^ 30 * w δ * (w (Nat.dist k j) * w (Nat.dist k i)) :=
              mul_le_mul (mul_le_mul (pow_le_pow_left₀ hnu a1 30) a2 hn0.le (by positivity))
                (mul_le_mul_of_nonneg_right a3 hx.le) (by positivity) (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left a4 (by positivity)
        have key' : w n ^ 32 / w (Nat.dist j i) ≤
            w ρ ^ 30 * w δ / (u ^ 31 * w (Nat.dist k i)) := by
          rw [div_le_div_iff₀ hji hden]
          exact key
        rw [← hδ]
        calc
          _ ≤ 2 * ‖h‖ * tail U j b n := hb
          _ ≤ 2 * J * (m * w n ^ 32 / w (Nat.dist j i)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hJ (by norm_num)) ht ht0 (by positivity)
          _ = 2 * J * m * (w n ^ 32 / w (Nat.dist j i)) := by ring
          _ ≤ 2 * J * m * (w ρ ^ 30 * w δ / (u ^ 31 * w (Nat.dist k i))) :=
            mul_le_mul_of_nonneg_left key' (by positivity)
          _ = _ := by
            rw [hCdef]
            ring)
    refine hsum.trans ((hw.sum_compl_ball_le k ρ _ hC fun j _ => le_rfl).trans_eq ?_)
    rw [hCdef]
    ring
  · have huρ : u ≤ w ρ := huR.trans (hw.anti (by omega))
    have htriv : observableTail U k h ρ ≤ 2 * J := by
      unfold observableTail
      have := WeakLink.norm_sub_localize_le (ball k ρ) (inEigenbasis U h)
      rw [norm_inEigenbasis] at this
      exact this.trans (by linarith)
    have hq : 1 ≤ w ρ ^ 30 / (u ^ 31 * w (Nat.dist k i)) := by
      rw [le_div_iff₀ hden, one_mul]
      calc
        _ = u ^ 30 * (u * w (Nat.dist k i)) := by ring
        _ ≤ w ρ ^ 30 * 1 :=
          mul_le_mul (pow_le_pow_left₀ hu0.le huρ 30)
            (by nlinarith [hw.le_one (Nat.dist k i)]) (by positivity) (by positivity)
        _ = _ := mul_one _
    have a1 : J ≤ J * m := le_mul_of_one_le_right hJ0 hm
    have a2 : J * m ≤ J * m * S := le_mul_of_one_le_right (by positivity) hS
    have a3 : J * m * S ≤ J * m * S * (w ρ ^ 30 / (u ^ 31 * w (Nat.dist k i))) :=
      le_mul_of_one_le_right (by positivity) hq
    have e : 4 * J * m * S * w ρ ^ 30 / (u ^ 31 * w (Nat.dist k i)) =
        4 * (J * m * S * (w ρ ^ 30 / (u ^ 31 * w (Nat.dist k i)))) := by ring
    rw [e]
    linarith

/-- Truncation error of an inversely dressed Pauli operator. -/
theorem Setup.site_tail (hs : Setup U i w S m) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ w 1)
    (x : Fin L) (a : Fin 3) (ρ : ℕ) :
    observableTail U x (siteOp x (pauli a)) ρ ≤
      4 * m * S * w ρ ^ 30 / (u ^ 31 * w (Nat.dist x i)) := by
  have h := hs.term_tail (J := 1) (R₀ := 0) hu0 hu x (localize_ball_siteOp x 0 (pauli a))
    (Anderson.norm_siteOp_pauli_le x a) ρ
  simpa using h

/-! ### The part of the Hamiltonian outside the big ball -/

/-- A term close to `i` lies inside the big ball up to a small error. -/
theorem Setup.near_term (hs : Setup U i w S m) {J u : ℝ} {R₀ : ℕ} (hu0 : 0 < u)
    (hu : u ≤ w (R₀ + 1)) (k : Fin L) {h : Op L} (hfix : localize (ball k R₀) h = h)
    (hJ : ‖h‖ ≤ J) (s : ℕ) (hx : Nat.dist k i ≤ 3 * s) (A' : Op L) (hA' : ‖A'‖ ≤ 1) :
    ‖(inEigenbasis U h - localize (ball i (6 * s)) (inEigenbasis U h)) * A' -
        A' * (inEigenbasis U h - localize (ball i (6 * s)) (inEigenbasis U h))‖ ≤
      16 * J * m * S * w (3 * s) ^ 29 / u ^ 31 := by
  have hw := hs.weight
  have hm := hs.one_le_m
  have hS := hw.one_le_S
  have hJ0 : 0 ≤ J := (norm_nonneg h).trans hJ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = 6 * s - Nat.dist k i := ⟨_, rfl⟩
  have ht := hs.term_tail hu0 hu k hfix hJ ρ
  have hx0 := hw.pos (Nat.dist k i)
  have hρ0 := hw.pos ρ
  have h3 := hw.pos (3 * s)
  have b1 : w ρ ≤ w (3 * s) := hw.anti (by omega)
  have b2 : w (3 * s) ≤ w (Nat.dist k i) := hw.anti hx
  have hq : w ρ ^ 30 / (u ^ 31 * w (Nat.dist k i)) ≤ w (3 * s) ^ 29 / u ^ 31 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ w (3 * s) ^ 29 * w (Nat.dist k i) * u ^ 31 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc
          w ρ ^ 30 ≤ w (3 * s) ^ 30 := pow_le_pow_left₀ hρ0.le b1 30
          _ = w (3 * s) ^ 29 * w (3 * s) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
      _ = _ := by ring
  obtain ⟨g, hg⟩ : ∃ g : Op L, g = inEigenbasis U h := ⟨_, rfl⟩
  rw [← hg]
  have ht2 : ‖g - localize (ball k ρ) g‖ ≤ 4 * J * m * S * (w (3 * s) ^ 29 / u ^ 31) := by
    rw [hg]
    exact (ht.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have hsub : ball k ρ ⊆ ball i (6 * s) := ball_subset_ball (by omega)
  have hmono := norm_sub_localize_mono hsub g
  have hc := norm_comm_le (g - localize (ball i (6 * s)) g) A'
  have hg0 := norm_nonneg (g - localize (ball i (6 * s)) g)
  calc
    _ ≤ 2 * ‖g - localize (ball i (6 * s)) g‖ * ‖A'‖ := hc
    _ ≤ 2 * ‖g - localize (ball i (6 * s)) g‖ * 1 :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    _ ≤ 2 * (2 * (4 * J * m * S * (w (3 * s) ^ 29 / u ^ 31))) * 1 := by linarith
    _ = _ := by ring

/-- A term far from `i` almost commutes with an operator in the small ball about `i`, and
so does its partial trace onto the big ball. -/
theorem Setup.far_term (hs : Setup U i w S m) {J u : ℝ} {R₀ : ℕ} (hu0 : 0 < u)
    (hu : u ≤ w (R₀ + 1)) (k : Fin L) {h : Op L} (hfix : localize (ball k R₀) h = h)
    (hJ : ‖h‖ ≤ J) (s : ℕ) (hx : 3 * s < Nat.dist k i) (A' : Op L) (hA' : ‖A'‖ ≤ 1)
    (hA'fix : localize (ball i s) A' = A') :
    ‖(inEigenbasis U h - localize (ball i (6 * s)) (inEigenbasis U h)) * A' -
        A' * (inEigenbasis U h - localize (ball i (6 * s)) (inEigenbasis U h))‖ ≤
      16 * J * m * S * w s ^ 27 / u ^ 32 * w (depth i k (3 * s)) := by
  have hw := hs.weight
  have hm := hs.one_le_m
  have hS := hw.one_le_S
  have hJ0 : 0 ≤ J := (norm_nonneg h).trans hJ
  have hu1 : u ≤ w 1 := hu.trans (hw.anti (by omega))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = Nat.dist k i - s - 1 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, δ = depth i k (3 * s) := ⟨_, rfl⟩
  rw [← hδ]
  have ht := hs.term_tail hu0 hu k hfix hJ ρ
  have hx0 := hw.pos (Nat.dist k i)
  have hρ0 := hw.pos ρ
  have hs0 := hw.pos s
  have hδ0 := hw.pos δ
  have b1 : w ρ * w s * u ≤ w (Nat.dist k i) := by
    have h1 : w ρ * w (s + 1) ≤ w (ρ + (s + 1)) := hw.mul_le _ _
    have h2 : w (ρ + (s + 1)) ≤ w (Nat.dist k i) := hw.anti (by omega)
    have h3 : w s * w 1 ≤ w (s + 1) := hw.mul_le _ _
    have h4 : w s * u ≤ w s * w 1 := mul_le_mul_of_nonneg_left hu1 hs0.le
    have h5 : w ρ * (w s * u) ≤ w ρ * w (s + 1) :=
      mul_le_mul_of_nonneg_left (h4.trans h3) hρ0.le
    linarith
  have b2 : w ρ ≤ w s := hw.anti (by omega)
  have b3 : w ρ ≤ w δ := hw.anti (by
    rw [hδ]
    unfold depth
    unfold Nat.dist at hρ hx ⊢
    omega)
  have hq : w ρ ^ 30 / (u ^ 31 * w (Nat.dist k i)) ≤ w s ^ 27 * w δ / u ^ 32 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = w ρ ^ 28 * w ρ * (w ρ * u * u ^ 31) := by ring
      _ ≤ w s ^ 28 * w δ * (w ρ * u * u ^ 31) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hρ0.le b2 28) b3 hρ0.le (by positivity))
          (by positivity)
      _ = w s ^ 27 * w δ * (u ^ 31 * (w ρ * w s * u)) := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 (by positivity))
          (by positivity)
  obtain ⟨g, hg⟩ : ∃ g : Op L, g = inEigenbasis U h := ⟨_, rfl⟩
  rw [← hg]
  have ht2 : ‖g - localize (ball k ρ) g‖ ≤ 4 * J * m * S * (w s ^ 27 * w δ / u ^ 32) := by
    rw [hg]
    exact (ht.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hq (by positivity))
  have hSfix : localize (ball i (6 * s)) A' = A' :=
    localize_fixed_of_subset (ball_subset_ball (by rw [Nat.dist_self]; omega)) hA'fix
  have hsupp : MFI.SupportedOn (ball i (6 * s)) A' := by
    rw [← hSfix]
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
  have c1 : ‖X‖ ≤ 2 * ‖g - localize (ball k ρ) g‖ := by
    rw [e2]
    exact hX1.trans (by nlinarith)
  rw [e]
  calc
    _ ≤ 2 * ‖X‖ := hX2
    _ ≤ 2 * (2 * (4 * J * m * S * (w s ^ 27 * w δ / u ^ 32))) := by linarith
    _ = _ := by ring

/-- The commutator of an operator in the small ball with the part of the rotated
Hamiltonian outside the big ball. -/
theorem Setup.sum_terms (hs : Setup U i w S m) {J u : ℝ} {R₀ : ℕ} (hu0 : 0 < u)
    (hu : u ≤ w (R₀ + 1)) (h : Fin L → Op L)
    (hfix : ∀ k, localize (ball k R₀) (h k) = h k) (hJ : ∀ k, ‖h k‖ ≤ J) (s : ℕ)
    (A' : Op L) (hA' : ‖A'‖ ≤ 1) (hA'fix : localize (ball i s) A' = A') :
    ∑ k, ‖(inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k))) * A' -
        A' * (inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k)))‖ ≤
      48 * J * m * S ^ 2 * w s ^ 27 / u ^ 32 := by
  classical
  have hw := hs.weight
  have hm := hs.one_le_m
  have hS := hw.one_le_S
  have hJ0 : 0 ≤ J := (norm_nonneg (h i)).trans (hJ i)
  have hu1 : u ≤ 1 := hu.trans (hw.le_one _)
  have hs0 := hw.pos s
  have h3 := hw.pos (3 * s)
  rw [← Finset.sum_add_sum_compl (ball i (3 * s))]
  have hnear : ∑ k ∈ ball i (3 * s),
      ‖(inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k))) * A' -
        A' * (inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k)))‖ ≤
      16 * J * m * S ^ 2 * w s ^ 27 / u ^ 32 := by
    have hc := Finset.sum_le_card_nsmul (ball i (3 * s)) _
      (16 * J * m * S * w (3 * s) ^ 29 / u ^ 31)
      (fun k hk => hs.near_term hu0 hu k (hfix k) (hJ k) s (by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        unfold Nat.dist
        omega) A' hA')
    rw [nsmul_eq_mul] at hc
    have hcard : ((ball i (3 * s)).card : ℝ) ≤ ((6 * s : ℕ) : ℝ) + 1 := by
      exact_mod_cast (MFI.card_ball_le i (3 * s)).trans (by omega)
    have hpoly := hw.succ_mul_le (6 * s)
    have h66 : w (3 * s) ^ 2 ≤ w (6 * s) := by
      rw [pow_two]
      exact (hw.mul_le _ _).trans (hw.anti (by omega))
    have n1 : (((6 * s : ℕ) : ℝ) + 1) * w (3 * s) ^ 29 ≤ S * w s ^ 27 := by
      calc
        _ = (((6 * s : ℕ) : ℝ) + 1) * w (3 * s) ^ 2 * w (3 * s) ^ 27 := by ring
        _ ≤ S * w s ^ 27 :=
          mul_le_mul
            ((mul_le_mul_of_nonneg_left h66 (by positivity)).trans hpoly)
            (pow_le_pow_left₀ h3.le (hw.anti (by omega)) 27) (by positivity) (by positivity)
    have n2 : 16 * J * m * S * (S * w s ^ 27) / u ^ 31 ≤
        16 * J * m * S * (S * w s ^ 27) / u ^ 32 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one hu0.le hu1 (by norm_num))
    calc
      _ ≤ ((ball i (3 * s)).card : ℝ) * (16 * J * m * S * w (3 * s) ^ 29 / u ^ 31) := hc
      _ ≤ (((6 * s : ℕ) : ℝ) + 1) * (16 * J * m * S * w (3 * s) ^ 29 / u ^ 31) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 16 * J * m * S * ((((6 * s : ℕ) : ℝ) + 1) * w (3 * s) ^ 29) / u ^ 31 := by ring
      _ ≤ 16 * J * m * S * (S * w s ^ 27) / u ^ 31 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left n1 (by positivity))
          (by positivity)
      _ ≤ 16 * J * m * S * (S * w s ^ 27) / u ^ 32 := n2
      _ = _ := by ring
  have hfar : ∑ k ∈ (ball i (3 * s))ᶜ,
      ‖(inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k))) * A' -
        A' * (inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k)))‖ ≤
      2 * (16 * J * m * S * w s ^ 27 / u ^ 32) * S :=
    hw.sum_compl_ball_le i (3 * s) _ (by positivity) (fun k hk =>
      hs.far_term hu0 hu k (hfix k) (hJ k) s (by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        unfold Nat.dist
        omega) A' hA' hA'fix)
  calc
    _ ≤ 16 * J * m * S ^ 2 * w s ^ 27 / u ^ 32 +
        2 * (16 * J * m * S * w s ^ 27 / u ^ 32) * S := add_le_add hnear hfar
    _ = _ := by ring

/-! ### The light cone -/

/-- Lieb–Robinson form: the commutator of `σ^a_i(t)` with a Pauli operator at `j`. -/
theorem Setup.pair_bound (hs : Setup U i w S m) {H : Op L} {J u : ℝ} {R₀ : ℕ}
    (hu0 : 0 < u) (hu7 : u ≤ w (R₀ + 7)) (hH : H.IsHermitian)
    (hcons : ∀ k, Commute H (lbit U k 2)) (h : Fin L → Op L) (hsum : H = ∑ k, h k)
    (hfix : ∀ k, localize (ball k R₀) (h k) = h k) (hJ : ∀ k, ‖h k‖ ≤ J) (a b : Fin 3)
    (t : ℝ) (j : Fin L) (hij : 0 < Nat.dist i j) :
    ‖evolve H t (siteOp i (pauli a)) * siteOp j (pauli b) -
        siteOp j (pauli b) * evolve H t (siteOp i (pauli a))‖ ≤
      (16 + 96 * J * |t|) * m * S ^ 2 * w (Nat.dist i j) ^ 2 / u ^ 34 := by
  have hw := hs.weight
  have hm := hs.one_le_m
  have hS := hw.one_le_S
  have hJ0 : 0 ≤ J := (norm_nonneg (h i)).trans (hJ i)
  have hu : u ≤ w (R₀ + 1) := hu7.trans (hw.anti (by omega))
  have hu1 : u ≤ w 1 := hu7.trans (hw.anti (by omega))
  have hu7' : u ≤ w 7 := hu7.trans (hw.anti (by omega))
  have hule : u ≤ 1 := hu7.trans (hw.le_one _)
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
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = w s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = w (Nat.dist i j) := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    exact hw.pos s
  have hp1 : p ≤ 1 := by
    rw [hp]
    exact hw.le_one s
  have hq0 : 0 < q := by
    rw [hq]
    exact hw.pos _
  have tA : ‖A - localize (ball i s) A‖ ≤ 4 * m * S * p ^ 30 / u ^ 31 := by
    have := hs.site_tail hu0 hu1 i a s
    rw [Nat.dist_self, hw.zero_eq, mul_one, ← hp] at this
    rw [hAdef]
    exact this
  have tB : ‖B - localize (ball j s) B‖ ≤ 4 * m * S * p ^ 30 / (u ^ 31 * q) := by
    have := hs.site_tail hu0 hu1 j b s
    rw [Nat.dist_comm j i, ← hp, ← hq] at this
    rw [hBdef]
    exact this
  have tS := hs.sum_terms hu0 hu h hfix hJ s (localize (ball i s) A)
    ((WeakLink.norm_localize_le _ _).trans hA) (localize_idem _ _)
  rw [← hp] at tS
  rw [← hq]
  have hz : p ^ 8 * u ≤ q := by
    have h1 : w s ^ 8 ≤ w (8 * s) := hw.pow_le 8 s
    have h2 : w (8 * s) * w 7 ≤ w (8 * s + 7) := hw.mul_le _ _
    have h3 : w (8 * s + 7) ≤ w (Nat.dist i j) := hw.anti (by omega)
    have h4 : p ^ 8 * u ≤ w (8 * s) * w 7 := by
      rw [hp]
      exact mul_le_mul h1 hu7' hu0.le (hw.pos _).le
    rw [hq]
    linarith
  have hpu : 0 ≤ p ^ 8 * u := by positivity
  have hz2 : p ^ 16 * u ^ 2 ≤ q ^ 2 := by
    calc
      _ = (p ^ 8 * u) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ hpu hz 2
  have hz3 : p ^ 24 * u ^ 3 ≤ q ^ 3 := by
    calc
      _ = (p ^ 8 * u) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ hpu hz 3
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = m * S ^ 2 * q ^ 2 / u ^ 34 := ⟨_, rfl⟩
  have y1 : ‖A - localize (ball i s) A‖ ≤ 4 * V := by
    refine tA.trans ?_
    have e : 4 * V = 4 * m * S ^ 2 * q ^ 2 / u ^ 34 := by
      rw [hV]
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : p ^ 30 * u ^ 3 ≤ q ^ 2 * S := by
      calc
        _ = p ^ 16 * u ^ 2 * (p ^ 14 * u) := by ring
        _ ≤ q ^ 2 * S :=
          mul_le_mul hz2 ((mul_le_mul (pow_le_one₀ hp0.le hp1) hule hu0.le
            zero_le_one).trans ((one_mul (1 : ℝ)).le.trans hS))
            (by positivity) (by positivity)
    calc
      _ = 4 * m * S * u ^ 31 * (p ^ 30 * u ^ 3) := by ring
      _ ≤ 4 * m * S * u ^ 31 * (q ^ 2 * S) := mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = _ := by ring
  have y2 : ‖B - localize (ball j s) B‖ ≤ 4 * V := by
    refine tB.trans ?_
    have e : 4 * V = 4 * m * S ^ 2 * q ^ 2 / u ^ 34 := by
      rw [hV]
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : p ^ 30 * u ^ 3 ≤ q ^ 3 * S := by
      calc
        _ = p ^ 24 * u ^ 3 * p ^ 6 := by ring
        _ ≤ q ^ 3 * S :=
          mul_le_mul hz3 ((pow_le_one₀ hp0.le hp1).trans hS) (by positivity) (by positivity)
    calc
      _ = 4 * m * S * u ^ 31 * (p ^ 30 * u ^ 3) := by ring
      _ ≤ 4 * m * S * u ^ 31 * (q ^ 3 * S) := mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = _ := by ring
  have y3 : ∑ k, ‖(inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k))) *
        localize (ball i s) A - localize (ball i s) A *
        (inEigenbasis U (h k) - localize (ball i (6 * s)) (inEigenbasis U (h k)))‖ ≤
      48 * J * V := by
    refine tS.trans ?_
    have e : 48 * J * V = 48 * J * m * S ^ 2 * q ^ 2 / u ^ 34 := by
      rw [hV]
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : p ^ 27 * u ^ 2 ≤ q ^ 2 := by
      calc
        _ = p ^ 16 * u ^ 2 * p ^ 11 := by ring
        _ ≤ q ^ 2 * 1 :=
          mul_le_mul hz2 (pow_le_one₀ hp0.le hp1) (by positivity) (by positivity)
        _ = _ := mul_one _
    calc
      _ = 48 * J * m * S ^ 2 * u ^ 32 * (p ^ 27 * u ^ 2) := by ring
      _ ≤ 48 * J * m * S ^ 2 * u ^ 32 * q ^ 2 := mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = _ := by ring
  have y3' := mul_le_mul_of_nonneg_left y3 (abs_nonneg t)
  have hfin : (16 + 96 * J * |t|) * m * S ^ 2 * q ^ 2 / u ^ 34 =
      2 * (4 * V) + 2 * (4 * V) + 2 * (|t| * (48 * J * V)) := by
    rw [hV]
    ring
  rw [hfin]
  linarith

/-- The light cone: the weight of `σ^a_i(t)` beyond distance `r`. -/
theorem Setup.spread_le (hs : Setup U i w S m) {H : Op L} {J u : ℝ} {R₀ : ℕ}
    (hu0 : 0 < u) (hu7 : u ≤ w (R₀ + 7)) (hH : H.IsHermitian)
    (hcons : ∀ k, Commute H (lbit U k 2)) (h : Fin L → Op L) (hsum : H = ∑ k, h k)
    (hfix : ∀ k, localize (ball k R₀) (h k) = h k) (hJ : ∀ k, ‖h k‖ ≤ J) (a : Fin 3)
    (t : ℝ) (r : ℕ) :
    spread H i a t r ≤ (32 + 192 * J * |t|) * m * S ^ 3 * w r / u ^ 34 := by
  have hw := hs.weight
  have hm := hs.one_le_m
  have hS := hw.one_le_S
  have hJ0 : 0 ≤ J := (norm_nonneg (h i)).trans (hJ i)
  have hr0 := hw.pos r
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (16 + 96 * J * |t|) * m * S ^ 2 * w r / u ^ 34 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  unfold spread
  have hle := Anderson.opNorm_sub_localize_le (ball i r) (evolve H t (siteOp i (pauli a)))
    (fun j => C * w (depth i j r)) (fun j hj => by
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hd : 0 < Nat.dist i j := by
        unfold Nat.dist
        omega
      have hd0 := hw.pos (Nat.dist i j)
      have c1 : w (Nat.dist i j) ≤ w r := hw.anti (by
        unfold Nat.dist
        omega)
      have c2 : w (Nat.dist i j) ≤ w (depth i j r) := hw.anti (by
        unfold depth
        omega)
      have c3 : w (Nat.dist i j) ^ 2 ≤ w r * w (depth i j r) := by
        rw [pow_two]
        exact mul_le_mul c1 c2 hd0.le hr0.le
      have key : ∀ b : Fin 3,
          opNorm (evolve H t (siteOp i (pauli a)) * siteOp j (pauli b) -
            siteOp j (pauli b) * evolve H t (siteOp i (pauli a))) ≤
            C * w (depth i j r) := by
        intro b
        refine (hs.pair_bound hu0 hu7 hH hcons h hsum hfix hJ a b t j hd).trans ?_
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c3 (by positivity))
          (by positivity)).trans_eq ?_
        rw [hC]
        ring
      exact ⟨key 0, key 2⟩)
  refine hle.trans ((hw.sum_compl_ball_le i r _ hC0 fun j _ => le_rfl).trans_eq ?_)
  rw [hC]
  ring

end MBL.Weighted
