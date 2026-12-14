import imbrie.IntervalGradedBridge

/-! # Connector shells of a scalar inverse divisor

This file is the deterministic core of the connector-graded run
(`ConnectorGradedRun.lean`). It contains no probability and no run.

**Setting.** A diagonal energy is a finite sum of *connector* energies,
`E = ∑ c, e c` (`energyOf`). In the run the connectors are the bare energy
(the connector `none`, degree zero) and every installed diagonal label of an
earlier rotation (an *atom*, with its own degree and interval). A principal
generator has mask `a`, numerator `num` and declared interval `[l₀, r₀]`. Its
physical row is `num t / gap E a t`.

**Resets.** `reset l r t` keeps the spins of `t` on the sites `l ≤ x ≤ r` and
sets all other spins to the reference value `0`. The divisor in the context
window `[l, r]` is `dw e a t l r = gap E a (reset l r t)`. A function of
`reset l r t` reads only the window `[l, r]`.

**Shells.** Writing `1/gap E a t` as the telescoping sum of the mixed
differences of `1/dw` over windows growing from `[l₀, r₀]` to the whole box
and applying the resolvent identity `1/A − 1/B = (B − A)/(AB)` once per
moved endpoint expands the row into the *shells* indexed by `ShellIdx`:

* `base`: `num/dw(l₀,r₀)`, no connector, one inverse;
* `left x Y`, `right k Y`: one endpoint moved by one site, one connector
  (the change of `Y` when that site enters the window), two inverses;
* `bridge x k Y`: both endpoints moved, one connector whose change is a
  mixed difference in both new sites, two inverses;
* `pairA x k YL YR`, `pairB x k YL YR`: both endpoints moved, one connector
  per end, three inverses.

So every shell has at most two connectors and at most three inverses, as in
the manuscript (`pointwise_exponential_lioms.tex`, lines 988–997 and
1104–1116). The identity `shell_identity` is exact whenever the divisors in
all windows `[l, r] ⊇ [l₀, r₀]` are nonzero (or the numerator vanishes).

**Deviation from the manuscript.** The manuscript expands the operator
inverse in *pure outside-label contexts* and then returns to the physical
reset. In the scalar run the spins of a configuration are the only context,
so the expansion is done directly in reset windows, one site at a time; the
"connector" of a one-site step is any atom whose contribution to the divisor
changes when that site is restored. Connectors that do not read the new site
or the mask contribute zero; that is a locality statement, proved in
`ConnectorGradedReach.lean`, and the identity here does not use it: the
connector sums range over *all* connectors. The context windows are
one-site steps rather than whole cells; the manuscript's cells are guard
cells of resonant blocks, which do not exist in this run.
-/

noncomputable section
open MBL Finset
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.ConnectorGraded
open IntervalGraded (Reads)
attribute [local instance] Classical.propDecidable

variable {L : ℕ} {C : Type} [Fintype C]

/-- The energy assembled from its connectors. -/
def energyOf (e : C → Config L → ℝ) : Config L → ℝ := fun s => ∑ c, e c s

/-- Keep the spins on the window `[l, r]`, reset all others to `0`. -/
def reset (l r : ℕ) (t : Config L) : Config L :=
  fun x => if l ≤ x.val ∧ x.val ≤ r then t x else 0

/-- The sites of the window `[l, r]` inside the box. -/
def seg (l r : ℕ) : Region L := univ.filter fun x : Fin L => l ≤ x.val ∧ x.val ≤ r

theorem reset_all {R : ℕ} (hR : L ≤ R + 1) (t : Config L) : reset 0 R t = t := by
  funext x
  have : x.val ≤ R := by omega
  simp [reset, this]

/-- Resetting to a smaller window only reads the larger one. -/
theorem reset_agree {l r l' r' : ℕ} (hl : l ≤ l') (hr : r' ≤ r) {t t' : Config L}
    (agree : ∀ j ∈ (seg l r : Region L), t j = t' j) : reset l' r' t = reset l' r' t' := by
  funext x
  by_cases h : l' ≤ x.val ∧ x.val ≤ r'
  · have mem : x ∈ (seg l r : Region L) := mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩
    simp only [reset, h, and_self, ↓reduceIte]
    exact agree x mem
  · simp only [reset, h, ↓reduceIte]

/-- Divisor in the context window `[l, r]`. -/
def dw (e : C → Config L → ℝ) (a t : Config L) (l r : ℕ) : ℝ := gap (energyOf e) a (reset l r t)

/-- Contribution of the connector `c` to the divisor in the window `[l, r]`. -/
def dc (e : C → Config L → ℝ) (a t : Config L) (c : C) (l r : ℕ) : ℝ :=
  gap (e c) a (reset l r t)

theorem dw_eq (e : C → Config L → ℝ) (a t : Config L) (l r : ℕ) :
    dw e a t l r = ∑ c, dc e a t c l r := by
  simp [dw, dc, gap, energyOf, sum_sub_distrib]

/-- Change of the connector `c` when the site `x` enters the window `[x+1, r]`. -/
def lch (e : C → Config L → ℝ) (a t : Config L) (c : C) (x r : ℕ) : ℝ :=
  dc e a t c x r - dc e a t c (x+1) r

/-- Change of the connector `c` when the site `r+1` enters the window `[l, r]`. -/
def rch (e : C → Config L → ℝ) (a t : Config L) (c : C) (l r : ℕ) : ℝ :=
  dc e a t c l (r+1) - dc e a t c l r

/-- Shell indices of a principal with `m` sites left of its interval and `n`
sites right of it: base, left, right, bridge, pairA, pairB. -/
abbrev ShellIdx (C : Type) (m n : ℕ) :=
  Unit ⊕ (Fin m × C) ⊕ (Fin n × C) ⊕ (Fin m × Fin n × C) ⊕
    (Fin m × Fin n × C × C) ⊕ (Fin m × Fin n × C × C)

/-- The connector degree of a shell: zero, one or two connectors. -/
def ShellIdx.conDeg {m n : ℕ} (d : C → ℕ) : ShellIdx C m n → ℕ
  | .inl _ => 0
  | .inr (.inl (_, Y)) => d Y
  | .inr (.inr (.inl (_, Y))) => d Y
  | .inr (.inr (.inr (.inl (_, _, Y)))) => d Y
  | .inr (.inr (.inr (.inr (.inl (_, _, Y, Y'))))) => d Y + d Y'
  | .inr (.inr (.inr (.inr (.inr (_, _, Y, Y'))))) => d Y + d Y'

/-- The window read by a shell of a principal with interval `[l₀, r₀]`. -/
def ShellIdx.window {m n : ℕ} (l₀ r₀ : ℕ) : ShellIdx C m n → ℕ × ℕ
  | .inl _ => (l₀, r₀)
  | .inr (.inl (x, _)) => (x.val, r₀)
  | .inr (.inr (.inl (k, _))) => (l₀, r₀ + k.val + 1)
  | .inr (.inr (.inr (.inl (x, k, _)))) => (x.val, r₀ + k.val + 1)
  | .inr (.inr (.inr (.inr (.inl (x, k, _, _))))) => (x.val, r₀ + k.val + 1)
  | .inr (.inr (.inr (.inr (.inr (x, k, _, _))))) => (x.val, r₀ + k.val + 1)

variable (e : C → Config L → ℝ) (a : Config L) (num : Config L → ℝ) (l₀ r₀ : ℕ)

/-- The coefficient of the numerator in one shell (the inverse part). -/
def coef {m n : ℕ} (t : Config L) : ShellIdx C m n → ℝ
  | .inl _ => (dw e a t l₀ r₀)⁻¹
  | .inr (.inl (x, Y)) =>
      -lch e a t Y x.val r₀ / (dw e a t x.val r₀ * dw e a t (x.val+1) r₀)
  | .inr (.inr (.inl (k, Y))) =>
      -rch e a t Y l₀ (r₀+k.val) / (dw e a t l₀ (r₀+k.val+1) * dw e a t l₀ (r₀+k.val))
  | .inr (.inr (.inr (.inl (x, k, Y)))) =>
      -(rch e a t Y x.val (r₀+k.val) - rch e a t Y (x.val+1) (r₀+k.val)) /
        (dw e a t x.val (r₀+k.val+1) * dw e a t x.val (r₀+k.val))
  | .inr (.inr (.inr (.inr (.inl (x, k, Y, Y'))))) =>
      lch e a t Y x.val (r₀+k.val+1) * rch e a t Y' (x.val+1) (r₀+k.val) /
        (dw e a t x.val (r₀+k.val+1) * dw e a t (x.val+1) (r₀+k.val+1) *
          dw e a t x.val (r₀+k.val))
  | .inr (.inr (.inr (.inr (.inr (x, k, Y, Y'))))) =>
      lch e a t Y x.val (r₀+k.val) * rch e a t Y' (x.val+1) (r₀+k.val) /
        (dw e a t (x.val+1) (r₀+k.val+1) * dw e a t x.val (r₀+k.val) *
          dw e a t (x.val+1) (r₀+k.val))

/-- The row of one shell. -/
def shell {m n : ℕ} (t : Config L) (σ : ShellIdx C m n) : ℝ := num t * coef e a l₀ r₀ t σ

/-! ## Algebra -/

/-- Two-dimensional telescoping of any function of two window endpoints. -/
theorem telescope2 (F : ℕ → ℕ → ℝ) (m n : ℕ) :
    F 0 n = F m 0 + (∑ k ∈ range n, (F m (k+1) - F m k)) +
      (∑ x ∈ range m, (F x 0 - F (x+1) 0)) +
      ∑ x ∈ range m, ∑ k ∈ range n,
        (F x (k+1) - F (x+1) (k+1) - F x k + F (x+1) k) := by
  have inner (x : ℕ) : ∑ k ∈ range n, (F x (k+1) - F (x+1) (k+1) - F x k + F (x+1) k) =
      (F x n - F x 0) - (F (x+1) n - F (x+1) 0) := by
    rw [← sum_range_sub (F x), ← sum_range_sub (F (x+1)), ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl fun x _ => inner x, sum_range_sub (F m)]
  have outer : ∑ x ∈ range m, ((F x n - F x 0) - (F (x+1) n - F (x+1) 0)) =
      (F 0 n - F m n) - ∑ x ∈ range m, (F x 0 - F (x+1) 0) := by
    rw [← sum_range_sub' (fun x => F x n), ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [outer]
  ring

theorem four_inv {A B C' E : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C' ≠ 0) (hE : E ≠ 0) :
    A⁻¹ - B⁻¹ - C'⁻¹ + E⁻¹ = -((A - C') - (B - E)) / (A*C') +
      (A - B) * (B - E) / (A*B*C') + (C' - E) * (B - E) / (B*C'*E) := by
  field_simp
  ring

/-- The inverse coefficients of all shells add up to the inverse divisor of
the whole box, if every divisor in a window containing `[l₀, r₀]` is nonzero. -/
theorem coef_sum (t : Config L)
    (nz : ∀ l r, l ≤ l₀ → r₀ ≤ r → dw e a t l r ≠ 0) :
    ∑ σ : ShellIdx C l₀ (L-1-r₀), coef e a l₀ r₀ t σ = (gap (energyOf e) a t)⁻¹ := by
  set n := L-1-r₀
  set m := l₀
  have whole : reset 0 (r₀+n) t = t := reset_all (by omega) t
  let F : ℕ → ℕ → ℝ := fun x k => (dw e a t x (r₀+k))⁻¹
  have top : (gap (energyOf e) a t)⁻¹ = F 0 n := by
    change _ = (gap (energyOf e) a (reset 0 (r₀+n) t))⁻¹
    rw [whole]
  rw [top, telescope2 F m n]
  have lsum (x : ℕ) (hx : x < m) :
      ∑ Y : C, -lch e a t Y x r₀ / (dw e a t x r₀ * dw e a t (x+1) r₀) =
        F x 0 - F (x+1) 0 := by
    have h1 := nz x r₀ (by omega) le_rfl
    have h2 := nz (x+1) r₀ (by omega) le_rfl
    rw [← sum_div, sum_neg_distrib]
    simp only [lch, sum_sub_distrib, ← dw_eq, F, add_zero]
    field_simp
    ring
  have rsum (k : ℕ) :
      ∑ Y : C, -rch e a t Y m (r₀+k) / (dw e a t m (r₀+k+1) * dw e a t m (r₀+k)) =
        F m (k+1) - F m k := by
    have h1 := nz m (r₀+k+1) le_rfl (by omega)
    have h2 := nz m (r₀+k) le_rfl (by omega)
    rw [← sum_div, sum_neg_distrib]
    simp only [rch, sum_sub_distrib, ← dw_eq, F, ← add_assoc]
    field_simp
    ring
  have msum (x : ℕ) (hx : x < m) (k : ℕ) :
      (∑ Y : C, -(rch e a t Y x (r₀+k) - rch e a t Y (x+1) (r₀+k)) /
          (dw e a t x (r₀+k+1) * dw e a t x (r₀+k))) +
        ((∑ Y : C, ∑ Y' : C, lch e a t Y x (r₀+k+1) * rch e a t Y' (x+1) (r₀+k) /
          (dw e a t x (r₀+k+1) * dw e a t (x+1) (r₀+k+1) * dw e a t x (r₀+k))) +
        (∑ Y : C, ∑ Y' : C, lch e a t Y x (r₀+k) * rch e a t Y' (x+1) (r₀+k) /
          (dw e a t (x+1) (r₀+k+1) * dw e a t x (r₀+k) * dw e a t (x+1) (r₀+k)))) =
        F x (k+1) - F (x+1) (k+1) - F x k + F (x+1) k := by
    have hA := nz x (r₀+k+1) (by omega) (by omega)
    have hB := nz (x+1) (r₀+k+1) (by omega) (by omega)
    have hC := nz x (r₀+k) (by omega) (by omega)
    have hE := nz (x+1) (r₀+k) (by omega) (by omega)
    simp only [← sum_div, ← sum_mul_sum, sum_neg_distrib, sum_sub_distrib, lch, rch, ← dw_eq]
    simp only [F, ← add_assoc]
    rw [four_inv hA hB hC hE]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  have g1 : ∑ p : Fin m × C, coef e a l₀ r₀ t (m := m) (n := n) (.inr (.inl p)) =
      ∑ x ∈ range m, (F x 0 - F (x+1) 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_range]
    exact sum_congr rfl fun x _ => lsum x x.isLt
  have g2 : ∑ p : Fin n × C, coef e a l₀ r₀ t (m := m) (n := n) (.inr (.inr (.inl p))) =
      ∑ k ∈ range n, (F m (k+1) - F m k) := by
    rw [Fintype.sum_prod_type, Finset.sum_range]
    exact sum_congr rfl fun k _ => rsum k
  have g3 : (∑ p : Fin m × Fin n × C,
        coef e a l₀ r₀ t (m := m) (n := n) (.inr (.inr (.inr (.inl p))))) +
      ((∑ p : Fin m × Fin n × C × C,
        coef e a l₀ r₀ t (m := m) (n := n) (.inr (.inr (.inr (.inr (.inl p)))))) +
      (∑ p : Fin m × Fin n × C × C,
        coef e a l₀ r₀ t (m := m) (n := n) (.inr (.inr (.inr (.inr (.inr p))))))) =
      ∑ x ∈ range m, ∑ k ∈ range n,
        (F x (k+1) - F (x+1) (k+1) - F x k + F (x+1) k) := by
    simp only [Fintype.sum_prod_type]
    rw [← sum_add_distrib, ← sum_add_distrib, Finset.sum_range]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, Finset.sum_range]
    exact sum_congr rfl fun k _ => msum x x.isLt k
  have g0 : coef e a l₀ r₀ t (m := m) (n := n) (.inl default) = F m 0 := by
    simp only [coef, F, add_zero]
    rfl
  rw [g0, g1, g2, g3]
  ring

/-- **Scalar shell identity.** If the numerator vanishes at `t`, or every
divisor in a window containing `[l₀, r₀]` is nonzero, the physical row is
the sum of its shells. No locality is used. -/
theorem shell_identity (t : Config L)
    (hD : num t ≠ 0 → ∀ l r, l ≤ l₀ → r₀ ≤ r → dw e a t l r ≠ 0) :
    ∑ σ : ShellIdx C l₀ (L-1-r₀), shell e a num l₀ r₀ t σ =
      num t / gap (energyOf e) a t := by
  by_cases hn : num t = 0
  · simp [shell, hn]
  simp only [shell, ← mul_sum, coef_sum e a l₀ r₀ t (hD hn), div_eq_mul_inv]

end ImbrieModel.GraphRotation.ConnectorGraded
