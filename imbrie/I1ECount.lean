import Mathlib.Analysis.SpecificLimits.Normed

/-!
# I1ECount: Proposition R of `i1z_shells_nr.md` — the counts (R-a), (R-b) of S 6.41

Round of 2026-12-07, worker B2 (stage B2-2). Source at the tip: `imbrie/i1z_shells_nr.md` (NR) §2.1
l.275–332 (Proposition R, steps 1–4, (T0)–(T2′)), with its judge `judge_i1z_shells_nr.md` §2.1
(confirmed, no change to Proposition R). LEAN-abs: finite sets, real numbers; no matrix.

**Setting** (NR l.277–291). A selected principal of grade `n ≥ 1` and anchor `y`, `M_g ≥ 0`; its
accepted shells `T` (a `Finset τ`), each with its list of connectors `conns t` (at most two), a
connector `C` with weight `α_C ≥ 0`, grade `p_C ≥ 1`, anchor `anc C`; the shell has
`M_t = K_sh M_g Π_{C}(α_CΓ^{p_C})` and `p_t = n + Σ_C p_C`. Hypotheses:
(h4) `|anc C − y| ≤ C_ph p_t − 1` for every connector of an accepted shell (its interval `I(Σ_t)`
has at most `C_ph p_t` sites and contains `y` and the anchors); (h5) at most `K_e(p_t + 1)²` accepted
shells per list of connectors; (h6) per anchor and grade `i` the weights of the connectors are
`≤ D^i`, and `DΓ ≤ θ_0 < 1`; (h8) `C_ph ≥ 2`.

* `Xi m θ = Σ_{j₁,j₂ ≥ 0}(1 + j₁ + j₂)^m θ^{j₁+j₂}` (`summable_Xi`, `sum_le_Xi`).
* `sum_window`: the connectors of grade `j` within `R` of `y` weigh `≤ (2R + 1)D^j`.
* `T_ineq`: (T0)–(T2) and (T0′)–(T2′) of NR l.315–323 in one statement.
* **`propR`**: `Σ_{t ∈ T} M_t p_t^a ≤ K_shK_eC_ph²Ξ_{4+a}(θ_0)·n^{a−1}(1+n)^5 M_g` for `a = 1` ((R-a))
  and `a = 2` ((R-b)).
-/

set_option autoImplicit false

noncomputable section

namespace I1ECount

open Finset

/-! ## 1. The series `Ξ_m` -/

/-- `Ξ_m(θ) = Σ_{j₁, j₂ ≥ 0} (1 + j₁ + j₂)^m θ^{j₁+j₂}` (NR l.279). -/
def Xi (m : ℕ) (θ : ℝ) : ℝ := ∑' p : ℕ × ℕ, ((1 : ℝ) + p.1 + p.2) ^ m * θ ^ (p.1 + p.2)

theorem summable_one_add_pow_geom (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Summable (fun j : ℕ => ((1 : ℝ) + j) ^ m * θ ^ j) := by
  have hA : Summable (fun j : ℕ => (j : ℝ) ^ m * θ ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by rw [Real.norm_of_nonneg h0]; exact h1)
  have hB : Summable (fun j : ℕ => θ ^ j) := summable_geometric_of_lt_one h0 h1
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((hA.add hB).mul_left (2 ^ m))
  have hθj : 0 ≤ θ ^ j := pow_nonneg h0 j
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    simp only [Nat.cast_zero, add_zero, one_pow, pow_zero, one_mul, zero_pow_eq]
    split_ifs <;> linarith only [h2m]
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h2 : ((1 : ℝ) + j) ^ m ≤ (2 * j) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hj']) m
    have hstep1 : ((1 : ℝ) + j) ^ m * θ ^ j ≤ (2 * j) ^ m * θ ^ j :=
      mul_le_mul_of_nonneg_right h2 hθj
    have hstep2 : (2 * (j : ℝ)) ^ m * θ ^ j = 2 ^ m * ((j : ℝ) ^ m * θ ^ j) := by
      rw [mul_pow]; ring
    rw [hstep2] at hstep1
    exact hstep1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hθj) (by positivity))

theorem summable_Xi (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Summable (fun p : ℕ × ℕ => ((1 : ℝ) + p.1 + p.2) ^ m * θ ^ (p.1 + p.2)) := by
  have hs := summable_one_add_pow_geom m h0 h1
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    (hs.mul_of_nonneg hs (fun j => by positivity) (fun j => by positivity))
  have hle : (1 : ℝ) + p.1 + p.2 ≤ (1 + p.1) * (1 + p.2) := by
    have hmul : (0 : ℝ) ≤ p.1 * p.2 := by positivity
    have hexp : (1 + (p.1 : ℝ)) * (1 + p.2) = 1 + p.1 + p.2 + p.1 * p.2 := by ring
    linarith only [hmul, hexp]
  have h3 : ((1 : ℝ) + p.1 + p.2) ^ m ≤ ((1 + p.1) * (1 + p.2)) ^ m :=
    pow_le_pow_left₀ (by positivity) hle m
  have hstep1 := mul_le_mul_of_nonneg_right h3 (pow_nonneg h0 (p.1 + p.2))
  have hstep2 : ((1 + (p.1 : ℝ)) * (1 + p.2)) ^ m * θ ^ (p.1 + p.2) =
      ((1 : ℝ) + p.1) ^ m * θ ^ p.1 * (((1 : ℝ) + p.2) ^ m * θ ^ p.2) := by
    rw [mul_pow, pow_add]; ring
  exact hstep2 ▸ hstep1

theorem sum_le_Xi (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (s : Finset (ℕ × ℕ)) :
    ∑ p ∈ s, ((1 : ℝ) + p.1 + p.2) ^ m * θ ^ (p.1 + p.2) ≤ Xi m θ :=
  (summable_Xi m h0 h1).sum_le_tsum s fun p _ => by positivity

theorem Xi_nonneg (m : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) : 0 ≤ Xi m θ :=
  tsum_nonneg fun p => by positivity

/-! ## 2. The window -/

/-- The connectors of grade `j` whose anchors lie within `R` of `y` weigh at most `(2R + 1)D^j`
(NR step 2: at most `2⌊R⌋ + 1` anchors, each carrying `≤ D^j` by (h6)). -/
theorem sum_window {ι : Type*} (α : ι → ℝ) (anc : ι → ℤ) (p : ι → ℕ) (D : ℝ)
    (h6 : ∀ (s : Finset ι) (z : ℤ) (i : ℕ), (∀ C ∈ s, anc C = z ∧ p C = i) →
      ∑ C ∈ s, α C ≤ D ^ i)
    (s : Finset ι) (y : ℤ) {R : ℝ} (hR : 0 ≤ R) (hs : ∀ C ∈ s, (|anc C - y| : ℝ) ≤ R)
    (j : ℕ) (hj : ∀ C ∈ s, p C = j) : ∑ C ∈ s, α C ≤ (2 * R + 1) * D ^ j := by
  classical
  set W : Finset ℤ := Icc (y - ⌊R⌋) (y + ⌊R⌋) with hW
  have hD : 0 ≤ D ^ j := by simpa using h6 ∅ 0 j (by simp)
  have hmaps : ∀ C ∈ s, anc C ∈ W := by
    intro C hC
    have h := hs C hC
    have h' : |anc C - y| ≤ ⌊R⌋ := by
      rw [Int.le_floor]
      push_cast
      exact h
    rw [abs_le] at h'
    rw [hW, mem_Icc]
    constructor <;> linarith only [h'.1, h'.2]
  rw [← sum_fiberwise_of_maps_to hmaps]
  have h1 : ∑ z ∈ W, ∑ C ∈ s with anc C = z, α C ≤ ∑ _z ∈ W, D ^ j := by
    refine sum_le_sum fun z _ => h6 _ z j fun C hC => ?_
    rw [mem_filter] at hC
    exact ⟨hC.2, hj C hC.1⟩
  rw [sum_const, nsmul_eq_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hD)
  have hfl : (0 : ℤ) ≤ ⌊R⌋ := Int.floor_nonneg.2 hR
  have hc : (W.card : ℤ) = 2 * ⌊R⌋ + 1 := by
    rw [hW, Int.card_Icc_of_le _ _ (by linarith only [hfl])]
    ring
  have hc' : (W.card : ℝ) = 2 * (⌊R⌋ : ℝ) + 1 := by exact_mod_cast hc
  rw [hc']
  linarith only [Int.floor_le R]

/-! ## 3. (T0)–(T2′) -/

private theorem T_ineq_base {x j q P Cph : ℝ} (hx1 : 1 ≤ x) (hj0 : 0 ≤ j) (hC : 2 ≤ Cph)
    (hq : q = x + j) (hP : P = (1 + x) * (1 + j))
    (c : ℕ) (hc : c = 0 ∨ c = 1 ∨ c = 2 ∧ 2 ≤ j) :
    (q + 1) ^ 2 * q * (2 * Cph * q - 1) ^ c ≤ Cph ^ 2 * P ^ 5 := by
  have hq1 : 1 ≤ q := by linarith only [hq, hx1, hj0]
  have hq1_0 : 0 ≤ q + 1 := by linarith only [hq1]
  have hqA : q + 1 ≤ P := by
    have hmul : 0 ≤ x * j := mul_nonneg (by linarith only [hx1]) hj0
    have hexp : P = 1 + x + j + x * j := by rw [hP]; ring
    linarith only [hq, hmul, hexp]
  have hCq : 4 ≤ 2 * Cph * q := by
    have h2 := mul_le_mul (by linarith only [hC] : (4 : ℝ) ≤ 2 * Cph) hq1 zero_le_one
      (by linarith only [hC])
    linarith only [h2]
  have hN0 : 0 ≤ 2 * Cph * q - 1 := by linarith only [hCq]
  have hN : 2 * Cph * q - 1 ≤ 2 * Cph * (q + 1) := by
    have : 2 * Cph * (q + 1) = 2 * Cph * q + 2 * Cph := by ring
    linarith only [this, hC]
  have hCC : 2 * Cph ≤ Cph ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hC (by linarith only [hC])
  have hC1 : 1 ≤ Cph ^ 2 := by linarith only [hC, hCC]
  have hxj : 1 ≤ P :=
    hP ▸ one_le_mul_of_one_le_of_one_le (by linarith only [hx1]) (by linarith only [hj0])
  have hP0 : 0 ≤ P := by linarith only [hxj]
  have hq5 : (q + 1) ^ 5 ≤ P ^ 5 := pow_le_pow_left₀ hq1_0 hqA 5
  have hP5 : 0 ≤ P ^ 5 := pow_nonneg hP0 5
  rcases hc with rfl | rfl | ⟨rfl, hj2⟩
  · rw [pow_zero, mul_one]
    have hq3 : q ≤ (q + 1) ^ 3 := (by linarith only : q ≤ q + 1).trans
      (le_self_pow₀ (by linarith only [hq1] : (1 : ℝ) ≤ q + 1) (by norm_num))
    have h3 : (q + 1) ^ 2 * q ≤ (q + 1) ^ 5 := by
      have h := mul_le_mul_of_nonneg_left hq3 (sq_nonneg (q + 1))
      have heq : (q + 1) ^ 2 * (q + 1) ^ 3 = (q + 1) ^ 5 := by ring
      exact heq ▸ h
    exact (h3.trans hq5).trans (le_mul_of_one_le_left hP5 hC1)
  · rw [pow_one]
    have h3a : q * (2 * Cph * q - 1) ≤ (q + 1) * (2 * Cph * (q + 1)) :=
      mul_le_mul (by linarith only) hN hN0 hq1_0
    have h3 : (q + 1) ^ 2 * q * (2 * Cph * q - 1) ≤ 2 * Cph * (q + 1) ^ 4 := by
      have h := mul_le_mul_of_nonneg_left h3a (sq_nonneg (q + 1))
      have heq1 : (q + 1) ^ 2 * q * (2 * Cph * q - 1) =
          (q + 1) ^ 2 * (q * (2 * Cph * q - 1)) := by ring
      have heq2 : (q + 1) ^ 2 * ((q + 1) * (2 * Cph * (q + 1))) = 2 * Cph * (q + 1) ^ 4 := by ring
      rw [heq1, ← heq2]; exact h
    have h4 : (q + 1) ^ 4 ≤ P ^ 5 :=
      (pow_le_pow_left₀ hq1_0 hqA 4).trans (pow_le_pow_right₀ hxj (by norm_num))
    exact h3.trans (mul_le_mul hCC h4 (pow_nonneg hq1_0 4) (sq_nonneg Cph))
  · have h3q : 3 * (q + 1) ≤ 2 * P := by
      have hmul : 0 ≤ (x - 1) * (j - 1) :=
        mul_nonneg (by linarith only [hx1]) (by linarith only [hj2])
      have hexp : 2 * P - 3 * (q + 1) = 2 * ((x - 1) * (j - 1)) + (x - 1) + (j - 2) := by
        rw [hP, hq]; ring
      linarith only [hmul, hexp, hx1, hj2]
    have hNN : (2 * Cph * q - 1) ^ 2 ≤ (2 * Cph * (q + 1)) ^ 2 := pow_le_pow_left₀ hN0 hN 2
    have h3 : (q + 1) ^ 2 * q * (2 * Cph * q - 1) ^ 2 ≤ 4 * Cph ^ 2 * (q + 1) ^ 5 := by
      have h := mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith only : q ≤ q + 1) (sq_nonneg (q + 1)))
        hNN (sq_nonneg _) (mul_nonneg (sq_nonneg _) hq1_0)
      have heq : (q + 1) ^ 2 * (q + 1) * (2 * Cph * (q + 1)) ^ 2 =
          4 * Cph ^ 2 * (q + 1) ^ 5 := by ring
      exact heq ▸ h
    have h5 : (3 * (q + 1)) ^ 5 ≤ (2 * P) ^ 5 := pow_le_pow_left₀ (by linarith only [hq1_0]) h3q 5
    have e3 : (3 * (q + 1)) ^ 5 = 243 * (q + 1) ^ 5 := by ring
    have e4 : (2 * P) ^ 5 = 32 * P ^ 5 := by ring
    rw [e3, e4] at h5
    have hA0 : 0 ≤ (q + 1) ^ 5 := pow_nonneg hq1_0 5
    have h6 : 4 * (q + 1) ^ 5 ≤ P ^ 5 := by linarith only [h5, hA0]
    have heq : 4 * Cph ^ 2 * (q + 1) ^ 5 = Cph ^ 2 * (4 * (q + 1) ^ 5) := by ring
    exact h3.trans (heq ▸ mul_le_mul_of_nonneg_left h6 (sq_nonneg Cph))

/-- (T0)–(T2) (`a = 1`) and (T0′)–(T2′) (`a = 2`) of NR l.315–323: with `q = n + j₁ + j₂`,
`N = 2C_phq − 1` and `c` the number of nonzero `j_i` (connectors):
`(q+1)²q^a N^c ≤ C_ph² n^{a−1}(1+n)^5(1+j₁+j₂)^{4+a}`, `c = 2` only for `j₁, j₂ ≥ 1`. -/
theorem T_ineq (a : ℕ) (ha : a = 1 ∨ a = 2) {n j₁ j₂ : ℕ} (hn : 1 ≤ n) {Cph : ℝ} (hC : 2 ≤ Cph)
    (c : ℕ) (hc : c = 0 ∧ j₁ = 0 ∧ j₂ = 0 ∨ c = 1 ∧ 1 ≤ j₁ + j₂ ∨ c = 2 ∧ 1 ≤ j₁ ∧ 1 ≤ j₂) :
    ((n : ℝ) + j₁ + j₂ + 1) ^ 2 * ((n : ℝ) + j₁ + j₂) ^ a *
        (2 * Cph * ((n : ℝ) + j₁ + j₂) - 1) ^ c ≤
      Cph ^ 2 * (n : ℝ) ^ (a - 1) * (1 + (n : ℝ)) ^ 5 * (1 + (j₁ : ℝ) + j₂) ^ (4 + a) := by
  set x : ℝ := (n : ℝ)
  set j : ℝ := (j₁ : ℝ) + j₂
  set q : ℝ := x + j
  set P : ℝ := (1 + x) * (1 + j)
  have hx1 : 1 ≤ x := Nat.one_le_cast.2 hn
  have hj0 : 0 ≤ j := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have e1 : (n : ℝ) + j₁ + j₂ = q := by ring
  have e2 : (1 : ℝ) + j₁ + j₂ = 1 + j := by ring
  rw [e1, e2]
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∧ 2 ≤ j := by
    rcases hc with ⟨h, -, -⟩ | ⟨h, -⟩ | ⟨h, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      have h1' : (1 : ℝ) ≤ j₁ := by exact_mod_cast h1
      have h2' : (1 : ℝ) ≤ j₂ := by exact_mod_cast h2
      change 2 ≤ (j₁ : ℝ) + j₂
      linarith only [h1', h2']
  have base0 := T_ineq_base hx1 hj0 hC rfl rfl c hc'
  have ePP : Cph ^ 2 * P ^ 5 = Cph ^ 2 * (1 + x) ^ 5 * (1 + j) ^ 5 := by
    change Cph ^ 2 * ((1 + x) * (1 + j)) ^ 5 = _
    rw [mul_pow, mul_assoc]
  rw [ePP] at base0
  rcases ha with rfl | rfl
  · simpa only [Nat.sub_self, pow_zero, mul_one, pow_one] using base0
  · have hqB : q ≤ x * (1 + j) := by
      have hmul := mul_le_mul_of_nonneg_right hx1 hj0
      have hexp : x * (1 + j) = x + x * j := by ring
      change x + j ≤ x * (1 + j)
      linarith only [hmul, hexp]
    have hq1 : 1 ≤ q := by change 1 ≤ x + j; linarith only [hx1, hj0]
    have hN0 : 0 ≤ 2 * Cph * q - 1 := by
      have h2 := mul_le_mul (by linarith only [hC] : (4 : ℝ) ≤ 2 * Cph) hq1 zero_le_one
        (by linarith only [hC])
      linarith only [h2]
    have hbase0 : 0 ≤ (q + 1) ^ 2 * q * (2 * Cph * q - 1) ^ c :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hq1])) (pow_nonneg hN0 c)
    have hmul :=
      mul_le_mul hqB base0 hbase0 (mul_nonneg (by linarith only [hx1]) (by linarith only [hj0]))
    have hlhs : (q + 1) ^ 2 * q ^ 2 * (2 * Cph * q - 1) ^ c =
        q * ((q + 1) ^ 2 * q * (2 * Cph * q - 1) ^ c) := by ring
    have hrhs : x * (1 + j) * (Cph ^ 2 * (1 + x) ^ 5 * (1 + j) ^ 5) =
        Cph ^ 2 * x ^ (2 - 1) * (1 + x) ^ 5 * (1 + j) ^ (4 + 2) := by
      simp only [Nat.reduceSub, Nat.reduceAdd, pow_one]
      rw [show (1 + j) ^ 6 = (1 + j) * (1 + j) ^ 5 from pow_succ' _ 5]
      ac_rfl
    rw [hlhs, ← hrhs]
    exact hmul

/-! ## 4. Proposition R -/

section PropR

variable {τ ι : Type*} [DecidableEq ι]

/-- The grades `(j₁, j₂)` of the (at most two) connectors of a list. -/
def gp (p : ι → ℕ) : List ι → ℕ × ℕ
  | [] => (0, 0)
  | [C] => (p C, 0)
  | C₁ :: C₂ :: _ => (p C₁, p C₂)

/-- The number of connectors, as seen by the grades. -/
def cnt (g : ℕ × ℕ) : ℕ := (if g.1 = 0 then 0 else 1) + (if g.2 = 0 then 0 else 1)

omit [DecidableEq ι] in
theorem sum_gp (p : ι → ℕ) (cs : List ι) (h : cs.length ≤ 2) :
    (cs.map p).sum = (gp p cs).1 + (gp p cs).2 := by
  match cs, h with
  | [], _ => rfl
  | [C], _ => simp [gp]
  | [C₁, C₂], _ => simp [gp]
  | _ :: _ :: _ :: _, h => simp at h

omit [DecidableEq ι] in
theorem prod_map_weight (α : ι → ℝ) (p : ι → ℕ) (Γ : ℝ) (cs : List ι) :
    (cs.map fun C => α C * Γ ^ p C).prod = (cs.map α).prod * Γ ^ (cs.map p).sum := by
  induction cs with
  | nil => simp
  | cons C cs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    ring

/-- **The fibre of a grade pair**: the lists of connectors with grades `(j₁, j₂)` weigh at most
`N^c D^{j₁+j₂}`, `N = 2C_ph(n + j₁ + j₂) − 1`, `c` the number of connectors (NR step 2). -/
theorem fiber_le (α : ι → ℝ) (p : ι → ℕ) (anc : ι → ℤ) (n : ℕ) (y : ℤ) {Cph D : ℝ}
    (hC : 2 ≤ Cph) (hn : 1 ≤ n) (hα : ∀ C, 0 ≤ α C)
    (h6 : ∀ (s : Finset ι) (z : ℤ) (i : ℕ), (∀ C ∈ s, anc C = z ∧ p C = i) →
      ∑ C ∈ s, α C ≤ D ^ i)
    (L : Finset (List ι))
    (hL : ∀ cs ∈ L, cs.length ≤ 2 ∧ (∀ C ∈ cs, 1 ≤ p C) ∧
      ∀ C ∈ cs, (|anc C - y| : ℝ) ≤ Cph * ((n : ℝ) + ((cs.map p).sum : ℕ)) - 1)
    (g : ℕ × ℕ) :
    ∑ cs ∈ L with gp p cs = g, (cs.map α).prod ≤
      (2 * Cph * ((n : ℝ) + g.1 + g.2) - 1) ^ cnt g * D ^ (g.1 + g.2) := by
  have hD : ∀ i, 0 ≤ D ^ i := fun i => by simpa using h6 ∅ 0 i (by simp)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set A : Finset ι := L.biUnion List.toFinset with hA
  have hmemA : ∀ cs ∈ L, ∀ C ∈ cs, C ∈ A := fun cs hcs C hC =>
    mem_biUnion.2 ⟨cs, hcs, List.mem_toFinset.2 hC⟩
  have hprod0 : ∀ cs : List ι, 0 ≤ (cs.map α).prod := fun cs =>
    List.prod_nonneg fun x hx => by
      obtain ⟨C, -, rfl⟩ := List.mem_map.1 hx
      exact hα C
  -- the window of the fibre
  set q : ℝ := (n : ℝ) + g.1 + g.2 with hq
  have hR : 0 ≤ Cph * q - 1 := by
    have : (1 : ℝ) ≤ q := by
      rw [hq]
      have := (Nat.cast_nonneg g.1 : (0 : ℝ) ≤ (g.1 : ℝ))
      have := (Nat.cast_nonneg g.2 : (0 : ℝ) ≤ (g.2 : ℝ))
      linarith
    have h2 : 2 * 1 ≤ Cph * q := mul_le_mul hC this zero_le_one (by linarith)
    linarith
  have hwin : ∀ cs ∈ L, gp p cs = g → ∀ C ∈ cs, (|anc C - y| : ℝ) ≤ Cph * q - 1 := by
    intro cs hcs hg C hCm
    have h := (hL cs hcs).2.2 C hCm
    rw [sum_gp p cs (hL cs hcs).1, hg] at h
    rw [hq]
    push_cast at h
    linarith
  obtain ⟨j₁, j₂⟩ := g
  simp only at hq hwin ⊢
  rcases Nat.eq_zero_or_pos j₁ with h1 | h1 <;> rcases Nat.eq_zero_or_pos j₂ with h2 | h2
  · -- no connector
    subst h1 h2
    have hsub : (L.filter fun cs => gp p cs = (0, 0)) ⊆ {[]} := by
      intro cs hcs
      rw [mem_filter] at hcs
      obtain ⟨hcs, hg⟩ := hcs
      rw [mem_singleton]
      match cs, hcs, hg with
      | [], _, _ => rfl
      | [C], hc, hg =>
        have := (hL _ hc).2.1 C (by simp)
        simp [gp] at hg
        omega
      | C₁ :: C₂ :: _, hc, hg =>
        have := (hL _ hc).2.1 C₁ (by simp)
        simp [gp] at hg
        omega
    calc ∑ cs ∈ L with gp p cs = (0, 0), (cs.map α).prod
        ≤ ∑ cs ∈ ({[]} : Finset (List ι)), (cs.map α).prod :=
          sum_le_sum_of_subset_of_nonneg hsub fun cs _ _ => hprod0 cs
      _ = (2 * Cph * ((n : ℝ) + ((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) - 1) ^ cnt (0, 0) *
          D ^ (0 + 0) := by simp [cnt]
  · -- impossible: a second connector without a first
    subst h1
    have hempty : (L.filter fun cs => gp p cs = (0, j₂)) = ∅ := by
      refine filter_eq_empty_iff.2 fun cs hcs hg => ?_
      match cs, hcs, hg with
      | [], _, hg => simp [gp] at hg; omega
      | [C], _, hg => simp [gp] at hg; omega
      | C₁ :: C₂ :: _, hc, hg =>
        have := (hL _ hc).2.1 C₁ (by simp)
        simp [gp] at hg
        omega
    rw [hempty, sum_empty]
    have hj : (0 : ℝ) ≤ (j₂ : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ 2 * Cph * ((n : ℝ) + ((0 : ℕ) : ℝ) + j₂) - 1 := by
      have hC0 : 0 ≤ Cph * q := by linarith
      rw [hq] at hR hC0
      push_cast at hR hC0 ⊢
      linarith
    exact mul_nonneg (pow_nonneg hb _) (hD _)
  · -- one connector
    subst h2
    set B : Finset ι := A.filter fun C => p C = j₁ ∧ (|anc C - y| : ℝ) ≤ Cph * q - 1 with hB
    have hsub : (L.filter fun cs => gp p cs = (j₁, 0)) ⊆ B.image fun C => [C] := by
      intro cs hcs
      rw [mem_filter] at hcs
      obtain ⟨hcs, hg⟩ := hcs
      match cs, hcs, hg with
      | [], _, hg => simp [gp] at hg; omega
      | [C], hc, hg =>
        simp only [gp, Prod.mk.injEq, and_true] at hg
        refine mem_image.2 ⟨C, ?_, rfl⟩
        rw [hB, mem_filter]
        exact ⟨hmemA _ hc C (by simp), hg, hwin _ hc (by simp [gp, hg]) C (by simp)⟩
      | C₁ :: C₂ :: _, hc, hg =>
        have := (hL _ hc).2.1 C₂ (by simp)
        simp [gp] at hg
        omega
    have hinj : Set.InjOn (fun C : ι => [C]) B := fun a _ b _ h => by
      simpa using h
    calc ∑ cs ∈ L with gp p cs = (j₁, 0), (cs.map α).prod
        ≤ ∑ cs ∈ B.image (fun C => [C]), (cs.map α).prod :=
          sum_le_sum_of_subset_of_nonneg hsub fun cs _ _ => hprod0 cs
      _ = ∑ C ∈ B, α C := by
          rw [sum_image hinj]
          simp
      _ ≤ (2 * (Cph * q - 1) + 1) * D ^ j₁ :=
          sum_window α anc p D h6 B y hR (fun C hC => (mem_filter.1 hC).2.2) j₁
            (fun C hC => (mem_filter.1 hC).2.1)
      _ = (2 * Cph * ((n : ℝ) + j₁ + ((0 : ℕ) : ℝ)) - 1) ^ cnt (j₁, 0) * D ^ (j₁ + 0) := by
          have hc : cnt (j₁, 0) = 1 := by simp [cnt, Nat.pos_iff_ne_zero.1 h1]
          rw [hc, pow_one, add_zero, hq]
          push_cast
          ring
  · -- two connectors
    set B₁ : Finset ι := A.filter fun C => p C = j₁ ∧ (|anc C - y| : ℝ) ≤ Cph * q - 1 with hB₁
    set B₂ : Finset ι := A.filter fun C => p C = j₂ ∧ (|anc C - y| : ℝ) ≤ Cph * q - 1 with hB₂
    have hsub : (L.filter fun cs => gp p cs = (j₁, j₂)) ⊆
        (B₁ ×ˢ B₂).image fun ab => [ab.1, ab.2] := by
      intro cs hcs
      rw [mem_filter] at hcs
      obtain ⟨hcs, hg⟩ := hcs
      match cs, hcs, hg with
      | [], _, hg => simp [gp] at hg; omega
      | [C], _, hg => simp [gp] at hg; omega
      | [C₁, C₂], hc, hg =>
        simp only [gp, Prod.mk.injEq] at hg
        refine mem_image.2 ⟨(C₁, C₂), ?_, rfl⟩
        rw [mem_product, hB₁, hB₂, mem_filter, mem_filter]
        have hw := hwin _ hc (by simp [gp, hg.1, hg.2])
        exact ⟨⟨hmemA _ hc C₁ (by simp), hg.1, hw C₁ (by simp)⟩,
          ⟨hmemA _ hc C₂ (by simp), hg.2, hw C₂ (by simp)⟩⟩
      | _ :: _ :: _ :: _, hc, _ =>
        have := (hL _ hc).1
        simp at this
    have hinj : Set.InjOn (fun ab : ι × ι => [ab.1, ab.2]) (B₁ ×ˢ B₂ : Finset (ι × ι)) :=
      fun a _ b _ h => by
        simp only [List.cons.injEq, and_true] at h
        exact Prod.ext h.1 h.2
    have hw₁ := sum_window α anc p D h6 B₁ y hR (fun C hC => (mem_filter.1 hC).2.2) j₁
      (fun C hC => (mem_filter.1 hC).2.1)
    have hw₂ := sum_window α anc p D h6 B₂ y hR (fun C hC => (mem_filter.1 hC).2.2) j₂
      (fun C hC => (mem_filter.1 hC).2.1)
    have hs₁ : 0 ≤ ∑ C ∈ B₁, α C := sum_nonneg fun C _ => hα C
    have hs₂ : 0 ≤ ∑ C ∈ B₂, α C := sum_nonneg fun C _ => hα C
    calc ∑ cs ∈ L with gp p cs = (j₁, j₂), (cs.map α).prod
        ≤ ∑ cs ∈ (B₁ ×ˢ B₂).image (fun ab => [ab.1, ab.2]), (cs.map α).prod :=
          sum_le_sum_of_subset_of_nonneg hsub fun cs _ _ => hprod0 cs
      _ = ∑ ab ∈ B₁ ×ˢ B₂, α ab.1 * α ab.2 := by
          rw [sum_image hinj]
          simp
      _ = (∑ C ∈ B₁, α C) * (∑ C ∈ B₂, α C) := by rw [sum_mul_sum, sum_product]
      _ ≤ ((2 * (Cph * q - 1) + 1) * D ^ j₁) * ((2 * (Cph * q - 1) + 1) * D ^ j₂) :=
          mul_le_mul hw₁ hw₂ hs₂ (by have := hD j₁; positivity)
      _ = (2 * Cph * ((n : ℝ) + j₁ + j₂) - 1) ^ cnt (j₁, j₂) * D ^ (j₁ + j₂) := by
          have hc : cnt (j₁, j₂) = 2 := by
            simp [cnt, Nat.pos_iff_ne_zero.1 h1, Nat.pos_iff_ne_zero.1 h2]
          rw [hc, hq, pow_add]
          ring

/-- **Proposition R** (NR l.282–296): `Σ_{t∈T} M_t p_t^a ≤ K_shK_eC_ph²Ξ_{4+a}(θ_0)n^{a−1}(1+n)^5M_g`,
i.e. (R-a) for `a = 1` and (R-b) for `a = 2`, with `M_t = K_shM_gΠ_C α_CΓ^{p_C}`, `p_t = n + Σ_C p_C`. -/
theorem propR (a : ℕ) (ha : a = 1 ∨ a = 2) (T : Finset τ) (conns : τ → List ι) (α : ι → ℝ)
    (p : ι → ℕ) (anc : ι → ℤ) (n : ℕ) (y : ℤ) {Mg Γ Ksh Ke Cph D θ : ℝ}
    (hn : 1 ≤ n) (hMg : 0 ≤ Mg) (hΓ : 0 ≤ Γ) (hKsh : 0 ≤ Ksh) (hC : 2 ≤ Cph) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hDΓ : D * Γ ≤ θ) (hα : ∀ C, 0 ≤ α C)
    (hlen : ∀ t ∈ T, (conns t).length ≤ 2)
    (hp1 : ∀ t ∈ T, ∀ C ∈ conns t, 1 ≤ p C)
    (h4 : ∀ t ∈ T, ∀ C ∈ conns t,
      (|anc C - y| : ℝ) ≤ Cph * ((n : ℝ) + (((conns t).map p).sum : ℕ)) - 1)
    (h5 : ∀ cs, ((T.filter fun t => conns t = cs).card : ℝ) ≤
      Ke * ((n : ℝ) + ((cs.map p).sum : ℕ) + 1) ^ 2)
    (h6 : ∀ (s : Finset ι) (z : ℤ) (i : ℕ), (∀ C ∈ s, anc C = z ∧ p C = i) →
      ∑ C ∈ s, α C ≤ D ^ i) :
    ∑ t ∈ T, Ksh * Mg * ((conns t).map fun C => α C * Γ ^ p C).prod *
        ((n : ℝ) + (((conns t).map p).sum : ℕ)) ^ a ≤
      Ksh * Ke * Cph ^ 2 * Xi (4 + a) θ * (n : ℝ) ^ (a - 1) * (1 + (n : ℝ)) ^ 5 * Mg := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKe : 0 ≤ Ke := by
    have h := h5 []
    have hpos : (0 : ℝ) < ((n : ℝ) + (([] : List ι).map p).sum + 1) ^ 2 := by positivity
    have hc : (0 : ℝ) ≤ ((T.filter fun t => conns t = []).card : ℝ) := Nat.cast_nonneg _
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hpos
    push_cast at h this
    linarith
  have hD0 : 0 ≤ D := by simpa using h6 ∅ 0 1 (by simp)
  have hDG : 0 ≤ D * Γ := mul_nonneg hD0 hΓ
  set F : List ι → ℝ := fun cs => Ksh * Mg * (cs.map fun C => α C * Γ ^ p C).prod *
    ((n : ℝ) + ((cs.map p).sum : ℕ)) ^ a with hF
  have hprod0 : ∀ cs : List ι, 0 ≤ (cs.map α).prod := fun cs =>
    List.prod_nonneg fun x hx => by
      obtain ⟨C, -, rfl⟩ := List.mem_map.1 hx
      exact hα C
  have hF0 : ∀ cs, 0 ≤ F cs := by
    intro cs
    simp only [hF]
    rw [prod_map_weight]
    have := hprod0 cs
    positivity
  set L : Finset (List ι) := T.image conns with hLdef
  have hL : ∀ cs ∈ L, cs.length ≤ 2 ∧ (∀ C ∈ cs, 1 ≤ p C) ∧
      ∀ C ∈ cs, (|anc C - y| : ℝ) ≤ Cph * ((n : ℝ) + ((cs.map p).sum : ℕ)) - 1 := by
    intro cs hcs
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hcs
    exact ⟨hlen t ht, hp1 t ht, h4 t ht⟩
  set G : List ι → ℝ := fun cs => Ke * ((n : ℝ) + ((cs.map p).sum : ℕ) + 1) ^ 2 * F cs with hG
  set K' : ℝ := Ksh * Ke * Cph ^ 2 * (n : ℝ) ^ (a - 1) * (1 + (n : ℝ)) ^ 5 * Mg with hK'
  have hK'0 : 0 ≤ K' := by positivity
  -- step 1, 2: group by the connector list, the multiplicity (h5)
  have s12 : ∑ t ∈ T, F (conns t) ≤ ∑ cs ∈ L, G cs := by
    rw [sum_comp F conns]
    refine sum_le_sum fun cs _ => ?_
    rw [nsmul_eq_mul, hG]
    exact mul_le_mul_of_nonneg_right (h5 cs) (hF0 cs)
  -- step 3: regroup by the grades
  have s3 : ∑ cs ∈ L, G cs = ∑ g ∈ L.image (gp p), ∑ cs ∈ L with gp p cs = g, G cs :=
    (sum_fiberwise_of_maps_to (fun cs hcs => mem_image_of_mem _ hcs) G).symm
  -- step 4: one grade pair
  have s4 : ∀ g : ℕ × ℕ, ∑ cs ∈ L with gp p cs = g, G cs ≤
      K' * (((1 : ℝ) + g.1 + g.2) ^ (4 + a) * θ ^ (g.1 + g.2)) := by
    intro g
    have hfib := fiber_le α p anc n y hC hn hα h6 L hL g
    have eG : ∀ cs ∈ L.filter (fun cs => gp p cs = g), G cs = (Ke * ((n : ℝ) + g.1 + g.2 + 1) ^ 2 * Ksh * Mg *
        Γ ^ (g.1 + g.2) * ((n : ℝ) + g.1 + g.2) ^ a) * (cs.map α).prod := by
      intro cs hcs
      rw [mem_filter] at hcs
      have hs := sum_gp p cs (hL cs hcs.1).1
      rw [hcs.2] at hs
      simp only [hG, hF]
      rw [prod_map_weight, hs]
      push_cast
      ring
    rw [sum_congr rfl eG, ← mul_sum]
    set N : ℝ := 2 * Cph * ((n : ℝ) + g.1 + g.2) - 1 with hN
    have hcoef0 : 0 ≤ Ke * ((n : ℝ) + g.1 + g.2 + 1) ^ 2 * Ksh * Mg * Γ ^ (g.1 + g.2) *
        ((n : ℝ) + g.1 + g.2) ^ a := by positivity
    have hT := T_ineq a ha hn hC (j₁ := g.1) (j₂ := g.2) (cnt g) (by
      obtain ⟨j₁, j₂⟩ := g
      rcases Nat.eq_zero_or_pos j₁ with h1 | h1 <;> rcases Nat.eq_zero_or_pos j₂ with h2 | h2
      · left; simp [cnt, h1, h2]
      · right; left; simp [cnt, h1, Nat.pos_iff_ne_zero.1 h2]; omega
      · right; left; simp [cnt, h2, Nat.pos_iff_ne_zero.1 h1]; omega
      · right; right; simp [cnt, Nat.pos_iff_ne_zero.1 h1, Nat.pos_iff_ne_zero.1 h2]; omega)
    have hθj : (D * Γ) ^ (g.1 + g.2) ≤ θ ^ (g.1 + g.2) := pow_le_pow_left₀ hDG hDΓ _
    calc (Ke * ((n : ℝ) + g.1 + g.2 + 1) ^ 2 * Ksh * Mg * Γ ^ (g.1 + g.2) *
          ((n : ℝ) + g.1 + g.2) ^ a) * ∑ cs ∈ L with gp p cs = g, (cs.map α).prod
        ≤ (Ke * ((n : ℝ) + g.1 + g.2 + 1) ^ 2 * Ksh * Mg * Γ ^ (g.1 + g.2) *
          ((n : ℝ) + g.1 + g.2) ^ a) * (N ^ cnt g * D ^ (g.1 + g.2)) :=
          mul_le_mul_of_nonneg_left hfib hcoef0
      _ = Ke * Ksh * Mg * (((n : ℝ) + g.1 + g.2 + 1) ^ 2 * ((n : ℝ) + g.1 + g.2) ^ a * N ^ cnt g) *
          (D * Γ) ^ (g.1 + g.2) := by rw [mul_pow]; ring
      _ ≤ Ke * Ksh * Mg * (Cph ^ 2 * (n : ℝ) ^ (a - 1) * (1 + (n : ℝ)) ^ 5 *
          (1 + (g.1 : ℝ) + g.2) ^ (4 + a)) * θ ^ (g.1 + g.2) := by
          gcongr
      _ = K' * (((1 : ℝ) + g.1 + g.2) ^ (4 + a) * θ ^ (g.1 + g.2)) := by rw [hK']; ring
  -- step 5: sum over the grade pairs
  calc ∑ t ∈ T, Ksh * Mg * ((conns t).map fun C => α C * Γ ^ p C).prod *
        ((n : ℝ) + (((conns t).map p).sum : ℕ)) ^ a = ∑ t ∈ T, F (conns t) := rfl
    _ ≤ ∑ cs ∈ L, G cs := s12
    _ = ∑ g ∈ L.image (gp p), ∑ cs ∈ L with gp p cs = g, G cs := s3
    _ ≤ ∑ g ∈ L.image (gp p), K' * (((1 : ℝ) + g.1 + g.2) ^ (4 + a) * θ ^ (g.1 + g.2)) :=
        sum_le_sum fun g _ => s4 g
    _ = K' * ∑ g ∈ L.image (gp p), ((1 : ℝ) + g.1 + g.2) ^ (4 + a) * θ ^ (g.1 + g.2) := by
        rw [mul_sum]
    _ ≤ K' * Xi (4 + a) θ := mul_le_mul_of_nonneg_left (sum_le_Xi _ hθ0 hθ1 _) hK'0
    _ = Ksh * Ke * Cph ^ 2 * Xi (4 + a) θ * (n : ℝ) ^ (a - 1) * (1 + (n : ℝ)) ^ 5 * Mg := by
        rw [hK']; ring

end PropR

end I1ECount
