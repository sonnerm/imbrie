import imbrie.QPBX
import imbrie.QPRun
import imbrie.QPT2Cover

/-! # QPBXAsm · fiber-sum and uniform erased-bound helpers for BX assembly

Provides list fiber-sum identities (`sum_fibers`, `sum_dedup_fiber`, `sum_filter_ne_zero'`),
the extreme erased list `ersMax` (`ersMax_length`, `ersMax_sum_le`), the uniform weight bound
`ubound`, and `perTerm_le_ubound`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX QPRun QPT2Cover

namespace QPBXA

/-! ## Lists: a sum is the sum of its fibers -/

section Lists
variable {α β M : Type*} [AddCommMonoid M]

/-- The fibers of `f` over a list containing `f l`. -/
theorem sum_fibers (f : α → β) (v : α → M) :
    ∀ (l : List α) (D : List β), D.Nodup → (∀ a ∈ l, f a ∈ D) →
      (D.map fun b => ((l.filter fun a => decide (f a = b)).map v).sum).sum = (l.map v).sum
  | [], D, _, _ => by simp
  | a :: l, D, hD, hl => by
    have ih := sum_fibers f v l D hD (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hsplit : ∀ b : β, ((((a :: l).filter fun x => decide (f x = b))).map v).sum =
        (if f a = b then v a else 0) + ((l.filter fun x => decide (f x = b)).map v).sum := by
      intro b
      by_cases h : f a = b
      · simp [h]
      · simp [h]
    simp only [hsplit, List.map_cons, List.sum_cons]
    rw [← ih]
    have hsum : ∀ (D : List β), (D.map fun b =>
        (if f a = b then v a else 0) + ((l.filter fun x => decide (f x = b)).map v).sum).sum =
        (D.map fun b => if f a = b then v a else 0).sum +
          (D.map fun b => ((l.filter fun x => decide (f x = b)).map v).sum).sum := by
      intro D
      induction D with
      | nil => simp
      | cons b D ihD => simp only [List.map_cons, List.sum_cons, ihD]; abel
    rw [hsum]
    congr 1
    -- `Σ_{b ∈ D} [f a = b] v a = v a` for `f a ∈ D`, `D` without duplicates
    have hmem : f a ∈ D := hl a List.mem_cons_self
    clear ih hsum hsplit hl
    induction D with
    | nil => simp at hmem
    | cons b D ihD =>
      rw [List.nodup_cons] at hD
      simp only [List.map_cons, List.sum_cons]
      by_cases hb : f a = b
      · subst hb
        have h0 : (D.map fun b => if f a = b then v a else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hy
          have : f a ≠ b' := fun h => hD.1 (h ▸ hb')
          simp [this]
        simp [h0]
      · have hm : f a ∈ D := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h hb
          · exact h
        simp [hb, ihD hD.2 hm]

/-- **A sum is the sum over the distinct values of `f` of its fibers.** -/
theorem sum_dedup_fiber (f : α → β) (v : α → M) (l : List α) :
    (((l.map f).dedup).map fun b => ((l.filter fun a => decide (f a = b)).map v).sum).sum =
      (l.map v).sum :=
  sum_fibers f v l _ (List.nodup_dedup _) fun _ ha =>
    List.mem_dedup.mpr (List.mem_map_of_mem ha)

/-- Dropping the zero summands keeps the sum. -/
theorem sum_filter_ne_zero' (g : β → M) (D : List β) :
    ((D.filter fun b => decide (g b ≠ 0)).map g).sum = (D.map g).sum := by
  induction D with
  | nil => rfl
  | cons b D ih =>
    simp only [ne_eq, decide_not] at ih ⊢
    by_cases h : g b = 0
    · simp [h, ih]
    · simp [h, ih]

end Lists

/-! ## Uniform erased list and per-term weight bound -/

variable {F : RuleFam} {γ : ℝ}

/-- **The extreme erased list** `[⌊C_E n⌋, 0, …, 0]` of length `⌊V n⌋` (empty if `⌊V n⌋ = 0`). -/
def ersMax (c : QPBX.Consts) (n : ℕ) : List ℕ :=
  if ⌊c.V * n⌋₊ = 0 then [] else ⌊c.CE * n⌋₊ :: List.replicate (⌊c.V * n⌋₊ - 1) 0

theorem ersMax_length (c : QPBX.Consts) (n : ℕ) : (ersMax c n).length = ⌊c.V * n⌋₊ := by
  unfold ersMax
  split_ifs with h
  · simp [h]
  · simp only [List.length_cons, List.length_replicate]; omega

theorem ersMax_sum_le (c : QPBX.Consts) (n : ℕ) : (ersMax c n).sum ≤ ⌊c.CE * n⌋₊ := by
  unfold ersMax
  split_ifs
  · simp
  · simp

/-- **The uniform part of the weight** with `W = ρ n` and the erased list `ersMax`: the bound of
`Spec.weight` of every merged term, without its kept factor. -/
def ubound (c : QPBX.Consts) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) : ℝ :=
  Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (c.Cbx * grade F γ ω L j i) *
    (F.P γ).ε ^ ((grade F γ ω L j i : ℝ) - c.ρ * grade F γ ω L j i) *
    ((ersMax c (grade F γ ω L j i)).map fun h : ℕ =>
      ((F.n γ).τ0)⁻¹ * (F.P γ).ε ^ (-((F.P γ).κ * (h : ℝ)))).prod

/-! ## From per-term bounds to the fiber bound -/

/-- **A per-term weight with its own `W ≤ ρ n` and erased list (`Σ ≤ C_E n`, length `≤ V n`) is at
most the uniform one** (`ε ≤ 1`, `τ₀ ≤ 1`, `κ ≥ 0`): the tool for proving `FiberB` from the paper's
per-term statements. -/
theorem perTerm_le_ubound (c : QPBX.Consts) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hκ : 0 ≤ (F.P γ).κ) (hM : 0 ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t)
    (W : ℝ) (ers : List ℕ) (hW : W ≤ c.ρ * grade F γ ω L j i)
    (hs : ((ers.sum : ℕ) : ℝ) ≤ c.CE * grade F γ ω L j i)
    (hl : (ers.length : ℝ) ≤ c.V * grade F γ ω L j i) :
    Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (c.Cbx * grade F γ ω L j i) *
        (F.P γ).ε ^ ((grade F γ ω L j i : ℝ) - W) *
        (ers.map fun h : ℕ => ((F.n γ).τ0)⁻¹ * (F.P γ).ε ^ (-((F.P γ).κ * (h : ℝ)))).prod ≤
      ubound c L ω j i t := by
  unfold ubound
  set n := grade F γ ω L j i
  rw [QPBX.prod_erased _ _ _ hε0, QPBX.prod_erased _ _ _ hε0]
  have hτinv : 1 ≤ ((F.n γ).τ0)⁻¹ := (one_le_inv₀ hτ0).mpr hτ1
  have hlen : ers.length ≤ (ersMax c n).length := by
    rw [ersMax_length]; exact Nat.le_floor hl
  have hsum : ers.sum ≤ (ersMax c n).sum := by
    by_cases h0 : ⌊c.V * n⌋₊ = 0
    · have h1 : ers.length ≤ 0 := by rw [ersMax_length, h0] at hlen; exact hlen
      have : ers.length = 0 := by omega
      rw [List.length_eq_zero_iff.mp this]; simp
    · have : (ersMax c n).sum = ⌊c.CE * n⌋₊ := by simp [ersMax, h0]
      rw [this]; exact Nat.le_floor hs
  have h1 : (F.P γ).ε ^ ((n : ℝ) - W) ≤ (F.P γ).ε ^ ((n : ℝ) - c.ρ * n) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (sub_le_sub_left hW (n : ℝ))
  have h2 : ((F.n γ).τ0)⁻¹ ^ ers.length ≤ ((F.n γ).τ0)⁻¹ ^ (ersMax c n).length :=
    pow_le_pow_right₀ hτinv hlen
  have h3 : (F.P γ).ε ^ (-((F.P γ).κ * ((ers.sum : ℕ) : ℝ))) ≤
      (F.P γ).ε ^ (-((F.P γ).κ * (((ersMax c n).sum : ℕ) : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1
      (neg_le_neg (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hκ))
  have he := (Real.exp_pos (c.Cbx * n)).le
  have hA := (Real.rpow_pos_of_pos hε0 ((n : ℝ) - W)).le
  have hB := (Real.rpow_pos_of_pos hε0 ((n : ℝ) - c.ρ * n)).le
  have hC := (Real.rpow_pos_of_pos hε0 (-((F.P γ).κ * ((ers.sum : ℕ) : ℝ)))).le
  have hD := (pow_pos (inv_pos.mpr hτ0) (ersMax c n).length).le
  have hE := (pow_pos (inv_pos.mpr hτ0) ers.length).le
  calc Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (c.Cbx * n) * (F.P γ).ε ^ ((n : ℝ) - W) *
        (((F.n γ).τ0)⁻¹ ^ ers.length * (F.P γ).ε ^ (-((F.P γ).κ * ((ers.sum : ℕ) : ℝ))))
      ≤ Weak.tM (F.Pr γ ω) (St F γ ω L j) i t * Real.exp (c.Cbx * n) *
          (F.P γ).ε ^ ((n : ℝ) - c.ρ * n) *
          (((F.n γ).τ0)⁻¹ ^ (ersMax c n).length *
            (F.P γ).ε ^ (-((F.P γ).κ * (((ersMax c n).sum : ℕ) : ℝ)))) := by
        gcongr
    _ = _ := rfl

end QPBXA
