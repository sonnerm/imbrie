import imbrie.ConnectorGradedBounds

/-! # Amplitudes from floors in the connector-graded run: the deficit recursion

Design note: `imbrie/amplitude_failure.md`. Everything here is deterministic
(one sample `ω`) except the last corollary, which only restates an empty
event as a probability.

**Question (Q3 of the note).** Do the floors of the run imply its amplitude
tests, if the coupling `γ` is small against `ε`?

**Answer proved here.** Yes, with a loss of one factor `c/η³` *per rotation*
in the rate per unit of degree, and no other loss.

* `CFloor η F hi X`: the floor half of `CPass` with base `η`
  (`η^degree ≤ |divisor|` in every context window, at rows with nonzero
  numerator). `CPass.floor`: `CPass ε κ α` gives `CFloor (ε^κ)`.
* `rate c η γ k`: `|γ| · ∏_{j<k} c_j/η_j³`.
* `det_bound`: if the floors with bases `η_j` hold at the rotations `j < k`
  (no amplitude test is assumed), every label row and atom row of rotation
  `k` is at most `(rate k)^degree`.
* `shell_rate`: with the floor of rotation `k` as well, every shell row of
  rotation `k` is at most `(rate (k+1))^grade`.
* `amplitude_of_floors`: hence the amplitude test of rotation `k` holds as
  soon as `rate (k+1) ≤ ε^α`.

The constants `c_j ≥ 1` only have to satisfy `32 ≤ c_j^(cut j)`: the factor
`2` of the commutator and the factor `16` of the connector changes are paid
once per *shell*, and a shell of rotation `j` has grade at least `cut j`.
So `c_j = 32^(1/cut j)` is allowed (`shellConst`), and `∏_j c_j ≤ 32^(15/7)`
for every number of rotations (`rate_const_le`). The combinatorial
constants therefore do **not** accumulate with the rotation. The floors do:
each shell divides by at most three divisors of its principal, each at least
`η^(degree of the principal)`, and the degree of the principal can be the
whole grade of the shell.

**Consequences for the run** (floor base `η = ε^κ` at every rotation):

* `amplitude_of_cpassing`: on `cpassing k` and the floor of rotation `k`,
  the amplitude test of rotation `k` holds if
  `32^(15/7) · |γ| ≤ ε^α · (ε^κ)^(3(k+1))`, i.e. for `|γ| = ε^B` with
  `B ≥ α + 3κ(k+1) + (15/7)·log 32/log(1/ε)`.
* `cpassing_of_floors`, `amplitude_failure_empty`,
  `law_amplitude_failure_zero`: for the rotations `k < K`, with
  `32^(15/7) · |γ| ≤ ε^α · (ε^κ)^(3K)`, the pass event is the floor event
  and the amplitude-failure event is empty.
* `coupling_exists`: the condition on `γ` holds for a nonzero coupling.

**What this does not give.** The exponent `B` needed grows linearly with the
number of rotations, at rate `3κ`. `toy_doubling` shows that this is not an
artefact of the bookkeeping at the level of scalar products: in a doubling
tree (a key made of a seed and one base shell of labels of half the degree,
every divisor at its floor) the product is exactly
`γ^(2^k) / η^(k 2^(k-1))`, so the rate per unit of degree is
`γ / η^(k/2)`. It is a statement about numbers, not about the run; whether
the run realizes it with every divisor at its floor is discussed in the
note (it needs all nested divisors small at once, an event of positive but
small probability). For an unbounded number of rotations the amplitude
failure has to be a probabilistic statement.
-/

noncomputable section
open MBL Finset MeasureTheory
open BoundedMBL.Multiscale (Region)
namespace ImbrieModel.GraphRotation.ConnectorGraded.Amplitude
open IntervalGraded (Reads)
open GraphPhysicalClasses
open GraphRecursion (row out)
open Bounds
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-! ## One shell: three divisors, two connector changes -/

section Coef
variable {C : Type}

/-- The product of connector weights of a shell (the multiplicative version
of `ShellIdx.conDeg`). -/
def conProd {m n : ℕ} (w : C → ℝ) : ShellIdx C m n → ℝ
  | .inl _ => 1
  | .inr (.inl (_, Y)) => w Y
  | .inr (.inr (.inl (_, Y))) => w Y
  | .inr (.inr (.inr (.inl (_, _, Y)))) => w Y
  | .inr (.inr (.inr (.inr (.inl (_, _, Y, Y'))))) => w Y * w Y'
  | .inr (.inr (.inr (.inr (.inr (_, _, Y, Y'))))) => w Y * w Y'

theorem conProd_pow {m n : ℕ} (b : ℝ) (d : C → ℕ) (σ : ShellIdx C m n) :
    conProd (fun c => b ^ d c) σ = b ^ σ.conDeg d := by
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩
  · simp [conProd, ShellIdx.conDeg]
  · rfl
  · rfl
  · rfl
  · simp [conProd, ShellIdx.conDeg, pow_add]
  · simp [conProd, ShellIdx.conDeg, pow_add]

variable [Fintype C]

theorem frac1 {d φ : ℝ} (hφ : 0 < φ) (h : φ ≤ |d|) : |d⁻¹| ≤ φ⁻¹ := by
  rw [abs_inv]
  exact inv_anti₀ hφ h

theorem frac2 {a d₁ d₂ A φ : ℝ} (hφ : 0 < φ) (ha : |a| ≤ A) (h₁ : φ ≤ |d₁|) (h₂ : φ ≤ |d₂|) :
    |a / (d₁ * d₂)| ≤ A * (φ⁻¹ * φ⁻¹) := by
  have i0 : 0 ≤ φ⁻¹ := inv_nonneg.mpr hφ.le
  rw [abs_div, abs_mul, div_eq_mul_inv, mul_inv]
  exact mul_le_mul ha (mul_le_mul (inv_anti₀ hφ h₁) (inv_anti₀ hφ h₂) (by positivity) i0)
    (by positivity) ((abs_nonneg a).trans ha)

theorem frac3 {a d₁ d₂ d₃ A φ : ℝ} (hφ : 0 < φ) (ha : |a| ≤ A) (h₁ : φ ≤ |d₁|)
    (h₂ : φ ≤ |d₂|) (h₃ : φ ≤ |d₃|) :
    |a / (d₁ * d₂ * d₃)| ≤ A * (φ⁻¹ * φ⁻¹ * φ⁻¹) := by
  have i0 : 0 ≤ φ⁻¹ := inv_nonneg.mpr hφ.le
  rw [abs_div, abs_mul, abs_mul, div_eq_mul_inv, mul_inv, mul_inv]
  exact mul_le_mul ha (mul_le_mul (mul_le_mul (inv_anti₀ hφ h₁) (inv_anti₀ hφ h₂)
    (by positivity) i0) (inv_anti₀ hφ h₃) (by positivity) (by positivity))
    (by positivity) ((abs_nonneg a).trans ha)

/-- **The inverse coefficient of one shell.** If every divisor in a window
containing the principal interval is at least `φ ≤ 1` and the connector
changes are bounded by `4 w` (one-sided) and `8 w` (bridge), the coefficient
is at most `16 · (product of connector weights) / φ³`. -/
theorem coef_bound (e : C → Config L → ℝ) (a : Config L) (l₀ r₀ : ℕ) (t : Config L)
    {φ : ℝ} (hφ : 0 < φ) (hφ1 : φ ≤ 1) (w : C → ℝ) (hw : ∀ c, 0 ≤ w c)
    (hdw : ∀ l r, l ≤ l₀ → r₀ ≤ r → φ ≤ |dw e a t l r|)
    (hl : ∀ c x r, x < l₀ → r₀ ≤ r → |lch e a t c x r| ≤ 4 * w c)
    (hr : ∀ c l r, l ≤ l₀ → r₀ ≤ r → |rch e a t c l r| ≤ 4 * w c)
    (hb : ∀ c x R, x < l₀ → r₀ ≤ R → |rch e a t c x R - rch e a t c (x+1) R| ≤ 8 * w c)
    {m n : ℕ} (σ : ShellIdx C m n) (hm : m ≤ l₀) :
    |coef e a l₀ r₀ t σ| ≤ 16 * conProd w σ * (φ⁻¹) ^ 3 := by
  set u := φ⁻¹
  have u1 : 1 ≤ u := (one_le_inv₀ hφ).mpr hφ1
  have u0 : 0 ≤ u := by linarith
  have uu : u * u ≤ u ^ 3 := by nlinarith [mul_nonneg u0 u0]
  have u3 : u ≤ u ^ 3 := by nlinarith [mul_nonneg u0 u0]
  have u3' : u * u * u = u ^ 3 := by ring
  rcases σ with _ | ⟨x, Y⟩ | ⟨k, Y⟩ | ⟨x, k, Y⟩ | ⟨x, k, Y, Y'⟩ | ⟨x, k, Y, Y'⟩
  · have := frac1 hφ (hdw l₀ r₀ le_rfl le_rfl)
    simp only [coef, conProd]
    linarith
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have h := frac2 hφ ((abs_neg _).le.trans (hl Y x.val r₀ hx le_rfl))
      (hdw x.val r₀ (by omega) le_rfl) (hdw (x.val+1) r₀ (by omega) le_rfl)
    simp only [coef, conProd]
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left uu (hw Y), mul_nonneg (hw Y) (pow_nonneg u0 3)]
  · have h := frac2 hφ ((abs_neg _).le.trans (hr Y l₀ (r₀+k.val) le_rfl (by omega)))
      (hdw l₀ (r₀+k.val+1) le_rfl (by omega)) (hdw l₀ (r₀+k.val) le_rfl (by omega))
    simp only [coef, conProd]
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left uu (hw Y), mul_nonneg (hw Y) (pow_nonneg u0 3)]
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have h := frac2 hφ ((abs_neg _).le.trans (hb Y x.val (r₀+k.val) hx (by omega)))
      (hdw x.val (r₀+k.val+1) (by omega) (by omega)) (hdw x.val (r₀+k.val) (by omega) (by omega))
    simp only [coef, conProd]
    refine h.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left uu (hw Y), mul_nonneg (hw Y) (pow_nonneg u0 3)]
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have h1 := hl Y x.val (r₀+k.val+1) hx (by omega)
    have h2 := hr Y' (x.val+1) (r₀+k.val) (by omega) (by omega)
    have prod : |lch e a t Y x.val (r₀+k.val+1) * rch e a t Y' (x.val+1) (r₀+k.val)| ≤
        4 * w Y * (4 * w Y') := by
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by have := hw Y; positivity)
    have h := frac3 hφ prod (hdw x.val (r₀+k.val+1) (by omega) (by omega))
      (hdw (x.val+1) (r₀+k.val+1) (by omega) (by omega)) (hdw x.val (r₀+k.val) (by omega) (by omega))
    simp only [coef, conProd]
    refine h.trans (le_of_eq ?_)
    rw [u3']
    ring
  · have hx : x.val < l₀ := by have := x.isLt; omega
    have h1 := hl Y x.val (r₀+k.val) hx (by omega)
    have h2 := hr Y' (x.val+1) (r₀+k.val) (by omega) (by omega)
    have prod : |lch e a t Y x.val (r₀+k.val) * rch e a t Y' (x.val+1) (r₀+k.val)| ≤
        4 * w Y * (4 * w Y') := by
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by have := hw Y; positivity)
    have h := frac3 hφ prod (hdw (x.val+1) (r₀+k.val+1) (by omega) (by omega))
      (hdw x.val (r₀+k.val) (by omega) (by omega)) (hdw (x.val+1) (r₀+k.val) (by omega) (by omega))
    simp only [coef, conProd]
    refine h.trans (le_of_eq ?_)
    rw [u3']
    ring

end Coef

/-! ## Keys: the factor two once per shell -/

/-- `Bounds.row_bound` with the commutator factor `2` charged to each
colleague (`2 |g| ≤ θ^d`) instead of to each unit of degree. -/
theorem row_bound2 {ι : Type} (fl : ι → Config L) (g : ι → Config L → ℝ) (d : ι → ℕ)
    {θ M : ℝ} (hθ : 0 ≤ θ) (hg : ∀ i s, 2 * |g i s| ≤ θ ^ d i)
    (b : Config L) (B : Config L → ℝ) (hB : ∀ s, |B s| ≤ M) (l : List ι) (s : Config L) :
    |row b B (l.map fun i => (fl i, g i)) s| ≤ M * θ ^ (l.map d).sum := by
  induction l generalizing s with
  | nil => simpa [row] using hB s
  | cons i l ih =>
    simp only [List.map_cons, row, List.sum_cons]
    have h1 := ih (s + fl i)
    have h2 := ih s
    have g1 := hg i s
    have g2 := hg i (s + out b (l.map fun i => (fl i, g i)))
    have M0 : 0 ≤ M := (abs_nonneg _).trans (hB s)
    have X0 : 0 ≤ M * θ ^ (l.map d).sum := by positivity
    calc _ ≤ |g i s * row b B (l.map fun i => (fl i, g i)) (s + fl i)| +
          |row b B (l.map fun i => (fl i, g i)) s *
            g i (s + out b (l.map fun i => (fl i, g i)))| := abs_sub _ _
      _ = |g i s| * |row b B (l.map fun i => (fl i, g i)) (s + fl i)| +
          |row b B (l.map fun i => (fl i, g i)) s| *
            |g i (s + out b (l.map fun i => (fl i, g i)))| := by rw [abs_mul, abs_mul]
      _ ≤ |g i s| * (M * θ ^ (l.map d).sum) +
          (M * θ ^ (l.map d).sum) * |g i (s + out b (l.map fun i => (fl i, g i)))| := by
        gcongr
      _ = (M * θ ^ (l.map d).sum) *
          ((2 * |g i s| + 2 * |g i (s + out b (l.map fun i => (fl i, g i)))|) / 2) := by ring
      _ ≤ (M * θ ^ (l.map d).sum) * θ ^ d i := by
        apply mul_le_mul_of_nonneg_left _ X0
        linarith
      _ = M * θ ^ (d i + (l.map d).sum) := by rw [pow_add]; ring

/-- `Bounds.layer_bound` with the factor two charged per shell. -/
theorem layer_bound2 (G F : Family L) (g : Rows G) (b : Rows F) (α : F.Label → ℝ)
    (M : F.Label → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hg : ∀ q s, 2 * |g q s| ≤ θ ^ G.degree q) (hb : ∀ j s, |b j s| ≤ M j) (p : ℕ)
    (hα : ∀ j, (p.factorial : ℝ) * |α j| ≤ 1) (c : (layer G F p).Label) (s : Config L) :
    |layerRows G F g (fun j t => α j * b j t) p c s| ≤
      M c.val.1 * θ ^ (c.val.2.map G.degree).sum := by
  rw [layerRows_eq_ordered]
  set K := M c.val.1 * θ ^ (c.val.2.map G.degree).sum
  have M0 : 0 ≤ M c.val.1 := (abs_nonneg _).trans (hb c.val.1 s)
  have K0 : 0 ≤ K := by positivity
  have term : ∀ w ∈ orderings p c.val, |α c.val.1 * row (F.flip c.val.1) (b c.val.1)
      ((unpack p w).2.map fun i => (G.flip i, g i)) s| ≤ |α c.val.1| * K := by
    intro w hw
    have labels : ((unpack p w).2 : Multiset G.Label) = c.val.2 :=
      congrArg Prod.snd (mem_filter.mp hw).2
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have := row_bound2 G.flip g G.degree hθ hg (F.flip c.val.1) (b c.val.1)
      (hb c.val.1) (unpack p w).2 s
    simp only [K, ← labels, Multiset.map_coe, Multiset.sum_coe]
    exact this
  have card : ((orderings p c.val).card : ℝ) ≤ p.factorial := by
    exact_mod_cast orderings_card p c.val
  calc _ ≤ ∑ w ∈ orderings p c.val, |α c.val.1 * row (F.flip c.val.1) (b c.val.1)
        ((unpack p w).2.map fun i => (G.flip i, g i)) s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ orderings p c.val, |α c.val.1| * K := sum_le_sum term
    _ = (orderings p c.val).card * (|α c.val.1| * K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ p.factorial * (|α c.val.1| * K) := by gcongr
    _ = (p.factorial * |α c.val.1|) * K := by ring
    _ ≤ 1 * K := by gcongr; exact hα _
    _ = K := one_mul K

/-! ## Floors and shells of one state -/

/-- The floor half of `CPass`, with base `η`: `η^degree ≤ |divisor|` in every
context window, at every row with a nonzero numerator. -/
def CFloor (η : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N) : Prop :=
  ∀ (i : Principal F hi) t, X.rows i.val t ≠ 0 →
    ∀ l r, l ≤ F.left i.val → F.right i.val ≤ r →
      η ^ F.degree i.val ≤ |dw X.con (F.flip i.val) t l r|

/-- The amplitude half of `CPass`. -/
def CAmp (ε α : ℝ) (F : CFamily L) (hi : ℕ) (X : CState F N) : Prop :=
  ∀ (i : Principal F hi) t, X.rows i.val t ≠ 0 →
    ∀ σ : ShellIdx (Con F) (F.left i.val) (L-1-F.right i.val),
      |shellRows F hi X ⟨i,σ⟩ t| ≤ ε ^ (α * ((shells F hi).degree ⟨i,σ⟩ : ℝ))

theorem cpass_iff {ε κ α : ℝ} (he : 0 ≤ ε) {F : CFamily L} {hi : ℕ} {X : CState F N} :
    CPass ε κ α F hi X ↔ CFloor (ε ^ κ) F hi X ∧ CAmp ε α F hi X := by
  constructor
  · intro pass
    refine ⟨fun i t hn l r hl hr => ?_, fun i t hn => (pass i t hn).2⟩
    rw [← rpow_nat he]
    exact (pass i t hn).1 l r hl hr
  · rintro ⟨fl, amp⟩ i t hn
    refine ⟨fun l r hl hr => ?_, amp i t hn⟩
    rw [rpow_nat he]
    exact fl i t hn l r hl hr

theorem CPass.floor {ε κ α : ℝ} (he : 0 ≤ ε) {F : CFamily L} {hi : ℕ} {X : CState F N}
    (pass : CPass ε κ α F hi X) : CFloor (ε ^ κ) F hi X := ((cpass_iff he).mp pass).1

/-- **One shell from the floor.** In a good state with label rows and atom
rows bounded by `b^degree` and the floor with base `η ≤ 1`, every shell row is
at most `16 · b^grade / η^(3 · degree of the principal)`. The bare connector
contributes nothing (its change vanishes by the buffer), so only atoms
enter. -/
theorem shell_det {ω : Disorder} {o : ℤ} {F : CFamily L} {hi : ℕ} {X : CState F N}
    (hG : Good ω o F X) {η b : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hb : 0 ≤ b)
    (fl : CFloor η F hi X) (hrow : ∀ i t, |X.rows i t| ≤ b ^ F.degree i)
    (hatom : ∀ Y s, |X.atomRows Y s| ≤ b ^ F.atoms.degree Y)
    (q : (shells F hi).Label) (t : Config L) :
    |shellRows F hi X q t| ≤
      16 * b ^ (shells F hi).degree q * ((η ^ F.degree q.1.val)⁻¹) ^ 3 := by
  obtain ⟨i, σ⟩ := q
  by_cases hn : X.rows i.val t = 0
  · have : shellRows F hi X ⟨i,σ⟩ t = 0 := by simp [shellRows, shell, hn]
    rw [this, abs_zero]
    have : 0 < η ^ F.degree i.val := pow_pos hη _
    positivity
  have hw : ∀ c, 0 ≤ b ^ conDeg F c := fun c => pow_nonneg hb _
  have hM : ∀ Y s, |X.con (some Y) s| ≤ b ^ conDeg F (some Y) := fun Y s => hatom Y s
  have ok := con_ok hG hi i
  have hl : ∀ c x r, x < F.left i.val → F.right i.val ≤ r →
      |lch X.con (F.flip i.val) t c x r| ≤ 4 * b ^ conDeg F c := by
    intro c x r hx hr
    rcases c with _ | Y
    · have z : lch X.con (F.flip i.val) t none x r = 0 := by
        by_contra ne
        have sp := (lch_geo (ok none) hx hr ne).2.2.2
        change 0 + 1 ≤ 0 + 3 * 0 at sp
        omega
      rw [z, abs_zero]
      exact mul_nonneg (by norm_num) (hw none)
    · exact lch_bound X.con _ t (some Y) (hM Y) x r
  have hr : ∀ c l r, l ≤ F.left i.val → F.right i.val ≤ r →
      |rch X.con (F.flip i.val) t c l r| ≤ 4 * b ^ conDeg F c := by
    intro c l r hl' hr'
    rcases c with _ | Y
    · have z : rch X.con (F.flip i.val) t none l r = 0 := by
        by_contra ne
        have sp := (rch_geo (ok none) hl' hr' ne).2.2.2
        change 0 + 1 ≤ 0 + 3 * 0 at sp
        omega
      rw [z, abs_zero]
      exact mul_nonneg (by norm_num) (hw none)
    · exact rch_bound X.con _ t (some Y) (hM Y) l r
  have hbr : ∀ c x R, x < F.left i.val → F.right i.val ≤ R →
      |rch X.con (F.flip i.val) t c x R - rch X.con (F.flip i.val) t c (x+1) R| ≤
        8 * b ^ conDeg F c := by
    intro c x R hx hR
    rcases c with _ | Y
    · have z : rch X.con (F.flip i.val) t none x R -
          rch X.con (F.flip i.val) t none (x+1) R = 0 := by
        by_contra ne
        have sp := (bridge_geo (ok none) hx hR ne).2.2.2
        change 0 + 1 ≤ 0 + 3 * 0 at sp
        omega
      rw [z, abs_zero]
      exact mul_nonneg (by norm_num) (hw none)
    · exact bridge_bound X.con _ t (some Y) (hM Y) x R
  have key := coef_bound X.con (F.flip i.val) (F.left i.val) (F.right i.val) t
    (pow_pos hη (F.degree i.val)) (pow_le_one₀ hη.le hη1) (fun c => b ^ conDeg F c) hw
    (fl i t hn) hl hr hbr σ le_rfl
  change |X.rows i.val t * coef X.con (F.flip i.val) (F.left i.val) (F.right i.val) t σ| ≤
    16 * b ^ (F.degree i.val + σ.conDeg (conDeg F)) * ((η ^ F.degree i.val)⁻¹) ^ 3
  rw [abs_mul, pow_add, ← conProd_pow]
  calc _ ≤ b ^ F.degree i.val * (16 * conProd (fun c => b ^ conDeg F c) σ *
        ((η ^ F.degree i.val)⁻¹) ^ 3) :=
        mul_le_mul (hrow i.val t) key (abs_nonneg _) (pow_nonneg hb _)
    _ = _ := by ring

/-- The arithmetic of one shell: `2 · 16 · b^g / η^(3n) ≤ (c b/η³)^g` if
`lo ≤ n ≤ g` and `32 ≤ c^lo`. -/
theorem shell_arith {η b c : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hb : 0 ≤ b) (hc : 1 ≤ c)
    {lo n g : ℕ} (h32 : 32 ≤ c ^ lo) (hlo : lo ≤ n) (hn : n ≤ g) :
    2 * (16 * b ^ g * ((η ^ n)⁻¹) ^ 3) ≤ (c * b / η ^ 3) ^ g := by
  set v := η⁻¹
  have v1 : 1 ≤ v := (one_le_inv₀ hη).mpr hη1
  have hA : ((η ^ n)⁻¹) ^ 3 = v ^ (3 * n) := by rw [← inv_pow, ← pow_mul, mul_comm]
  have hB : (c * b / η ^ 3) ^ g = c ^ g * b ^ g * v ^ (3 * g) := by
    rw [div_eq_mul_inv, ← inv_pow, mul_pow, mul_pow, ← pow_mul]
  have c32 : 32 ≤ c ^ g := h32.trans (pow_le_pow_right₀ hc (hlo.trans hn))
  have vv : v ^ (3 * n) ≤ v ^ (3 * g) := pow_le_pow_right₀ v1 (by omega)
  rw [hA, hB]
  calc 2 * (16 * b ^ g * v ^ (3 * n)) = 32 * b ^ g * v ^ (3 * n) := by ring
    _ ≤ c ^ g * b ^ g * v ^ (3 * g) :=
        mul_le_mul (mul_le_mul_of_nonneg_right c32 (pow_nonneg hb _)) vv
          (by positivity) (by positivity)

/-! ## The run -/

/-- The rate per unit of degree after `k` rotations: `|γ| ∏_{j<k} c_j/η_j³`. -/
def rate (c η : ℕ → ℝ) (γ : ℝ) : ℕ → ℝ
  | 0 => |γ|
  | k+1 => c k * rate c η γ k / η k ^ 3

/-- Admissible constants and floor bases. -/
structure Profile (c η : ℕ → ℝ) : Prop where
  one : ∀ j, 1 ≤ c j
  shell : ∀ j, 32 ≤ c j ^ cut j
  pos : ∀ j, 0 < η j
  le : ∀ j, η j ≤ 1

theorem rate_nonneg {c η : ℕ → ℝ} (hP : Profile c η) (γ : ℝ) (k : ℕ) : 0 ≤ rate c η γ k := by
  induction k with
  | zero => exact abs_nonneg γ
  | succ k ih =>
    have := hP.pos k
    have := hP.one k
    unfold rate
    positivity

theorem rate_succ_ge {c η : ℕ → ℝ} (hP : Profile c η) (γ : ℝ) (k : ℕ) :
    rate c η γ k ≤ rate c η γ (k+1) := by
  have r0 := rate_nonneg hP γ k
  have η0 := hP.pos k
  have η3 : η k ^ 3 ≤ 1 := pow_le_one₀ η0.le (hP.le k)
  change _ ≤ c k * rate c η γ k / η k ^ 3
  rw [le_div_iff₀ (pow_pos η0 3)]
  nlinarith [hP.one k, mul_nonneg r0 (pow_pos η0 3).le]

theorem rate_mono {c η : ℕ → ℝ} (hP : Profile c η) (γ : ℝ) {j k : ℕ} (h : j ≤ k) :
    rate c η γ j ≤ rate c η γ k := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    rw [this]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with e | lt
    · rw [e]
    · exact (ih (by omega)).trans (rate_succ_ge hP γ k)

section Run
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- The floors with bases `η j` at the rotations `j < k`. -/
def cfloors (η : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ j < k, CFloor (η j) (cfamily L N j) (cut (j+1)) (csnapshot γ ω o L N j)

/-- **Shells from floors, one rotation.** -/
theorem shell_step {c η : ℕ → ℝ} (hP : Profile c η) (k : ℕ)
    (fl : CFloor (η k) (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k))
    (hrow : ∀ i t, |(csnapshot γ ω o L N k).rows i t| ≤
      rate c η γ k ^ (cfamily L N k).degree i)
    (hatom : ∀ Y t, |(csnapshot γ ω o L N k).atomRows Y t| ≤
      rate c η γ k ^ (cfamily L N k).atoms.degree Y)
    (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L) :
    2 * |shellRows (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k) q t| ≤
      rate c η γ (k+1) ^ (shells (cfamily L N k) (cut (k+1))).degree q := by
  have r0 := rate_nonneg hP γ k
  have sd := shell_det (good γ ω o L N k) (hP.pos k) (hP.le k) r0 fl hrow hatom q t
  have ar := shell_arith (hP.pos k) (hP.le k) r0 (hP.one k) (hP.shell k)
    (clower L N k q.1.val)
    (Nat.le_add_right ((cfamily L N k).degree q.1.val) (q.2.conDeg (conDeg (cfamily L N k))))
  exact (mul_le_mul_of_nonneg_left sd (by norm_num)).trans ar

/-- **The deficit recursion.** If the floors with bases `η j` hold at the
rotations `j < k`, every label row and every atom row of rotation `k` is at
most `(rate k)^degree`, `rate k = |γ| ∏_{j<k} c_j/η_j³`. No amplitude test
is assumed, and nothing depends on `L`, `N`, `o`. -/
theorem det_bound {c η : ℕ → ℝ} (hP : Profile c η) (hω : ∀ z, |transverse ω z| ≤ 1)
    (k : ℕ) (fl : cfloors γ ω o L N η k) :
    (∀ (i : (cfamily L N k).Label) t, |(csnapshot γ ω o L N k).rows i t| ≤
      rate c η γ k ^ (cfamily L N k).degree i) ∧
    (∀ (Y : (cfamily L N k).atoms.Label) t, |(csnapshot γ ω o L N k).atomRows Y t| ≤
      rate c η γ k ^ (cfamily L N k).atoms.degree Y) := by
  induction k with
  | zero =>
    refine ⟨fun i t => ?_, fun Y => Empty.elim Y⟩
    change |γ * transverse ω (o + i.val)| ≤ |γ| ^ 1
    rw [abs_mul, pow_one]
    calc |γ| * |transverse ω (o + i.val)| ≤ |γ| * 1 := by
          gcongr
          exact hω _
      _ = |γ| := mul_one _
  | succ k ih =>
    obtain ⟨hrow, hatom⟩ := ih (fun j hj => fl j (by omega))
    have r0 := rate_nonneg hP γ k
    have r1 := rate_nonneg hP γ (k+1)
    have mono := rate_succ_ge hP γ k
    set F := cfamily L N k
    set X := csnapshot γ ω o L N k
    have rows : ∀ (i : (cfamily L N (k+1)).Label) t,
        |(csnapshot γ ω o L N (k+1)).rows i t| ≤
          rate c η γ (k+1) ^ (cfamily L N (k+1)).degree i := by
      intro i t
      rcases i with i | ⟨j, cc⟩
      · exact (hrow i.val t).trans (pow_le_pow_left₀ r0 mono _)
      · change |layerRows (shells F (cut (k+1))) F.toFamily (shellRows F (cut (k+1)) X)
            (fun i s => weight (accepted F.toFamily (cut (k+1)) i) (j.val+1) * X.rows i s)
            (j.val+1) cc t| ≤ rate c η γ (k+1) ^
              (F.degree cc.val.1 + (cc.val.2.map (shells F (cut (k+1))).degree).sum)
        have := layer_bound2 (shells F (cut (k+1))) F.toFamily (shellRows F (cut (k+1)) X)
          X.rows (fun i => weight (accepted F.toFamily (cut (k+1)) i) (j.val+1))
          (fun i => rate c η γ k ^ F.degree i) r1
          (shell_step γ ω o L N hP k (fl k (by omega)) hrow hatom) hrow (j.val+1)
          (fun i => weight_le _ _) cc t
        refine this.trans ?_
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 mono _) (pow_nonneg r1 _)
    refine ⟨rows, fun Y t => ?_⟩
    rcases Y with Y | i
    · exact (hatom Y t).trans (pow_le_pow_left₀ r0 mono _)
    · exact (hrow i.val t).trans (pow_le_pow_left₀ r0 mono _)

/-- **Shells from floors.** With the floors at the rotations `j ≤ k`, every
shell row of rotation `k` is at most `(rate (k+1))^grade`. -/
theorem shell_rate {c η : ℕ → ℝ} (hP : Profile c η) (hω : ∀ z, |transverse ω z| ≤ 1)
    (k : ℕ) (fl : cfloors γ ω o L N η (k+1))
    (q : (shells (cfamily L N k) (cut (k+1))).Label) (t : Config L) :
    |shellRows (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k) q t| ≤
      rate c η γ (k+1) ^ (shells (cfamily L N k) (cut (k+1))).degree q := by
  obtain ⟨hrow, hatom⟩ := det_bound γ ω o L N hP hω k (fun j hj => fl j (by omega))
  have := shell_step γ ω o L N hP k (fl k (by omega)) hrow hatom q t
  have a0 := abs_nonneg (shellRows (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k) q t)
  linarith

/-- **Amplitudes from floors.** With the floors at the rotations `j ≤ k` and
`rate (k+1) ≤ ε^α`, the amplitude test of rotation `k` holds. -/
theorem amplitude_of_floors {c η : ℕ → ℝ} (hP : Profile c η)
    (hω : ∀ z, |transverse ω z| ≤ 1) {ε α : ℝ} (he : 0 ≤ ε) (k : ℕ)
    (fl : cfloors γ ω o L N η (k+1)) (small : rate c η γ (k+1) ≤ ε ^ α) :
    CAmp ε α (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k) := by
  intro i t _ σ
  rw [rpow_nat he]
  exact (shell_rate γ ω o L N hP hω k fl ⟨i,σ⟩ t).trans
    (pow_le_pow_left₀ (rate_nonneg hP γ (k+1)) small _)

end Run

/-! ## Constants that do not accumulate -/

/-- `A^(1/cut j)`: the per-degree share of a constant `A` paid once per shell
of rotation `j` (`A = 32` for the physical run). -/
def shellConst (A : ℝ) (j : ℕ) : ℝ := A ^ ((1 : ℝ) / cut j)

theorem shellConst_one {A : ℝ} (hA : 1 ≤ A) (j : ℕ) : 1 ≤ shellConst A j :=
  Real.one_le_rpow hA (by positivity)

theorem shellConst_pow {A : ℝ} (hA : 0 ≤ A) (j : ℕ) : shellConst A j ^ cut j = A := by
  have c0 : ((cut j : ℕ) : ℝ) ≠ 0 := by
    have := cut_pos j
    exact_mod_cast (by omega : cut j ≠ 0)
  unfold shellConst
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA, one_div, inv_mul_cancel₀ c0,
    Real.rpow_one]

theorem profile_const {A η : ℝ} (hA : 32 ≤ A) (hη : 0 < η) (hη1 : η ≤ 1) :
    Profile (shellConst A) (fun _ => η) :=
  ⟨shellConst_one (by linarith), fun j => hA.trans (shellConst_pow (by linarith) j).ge,
    fun _ => hη, fun _ => hη1⟩

theorem inv_cut_le (j : ℕ) : (1 : ℝ) / cut j ≤ (8/15 : ℝ) ^ j := by
  have h : ((15/8 : ℚ) ^ j : ℚ) ≤ (cut j : ℚ) := Nat.le_ceil _
  have hr : ((15/8 : ℝ)) ^ j ≤ (cut j : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at this
    exact this
  have p0 : (0 : ℝ) < (15/8 : ℝ) ^ j := by positivity
  calc (1 : ℝ) / cut j ≤ 1 / (15/8 : ℝ) ^ j := one_div_le_one_div_of_le p0 hr
    _ = (8/15 : ℝ) ^ j := by rw [← one_div_pow]; norm_num

theorem sum_inv_cut_le (k : ℕ) : ∑ j ∈ range k, (1 : ℝ) / cut j ≤ 15/7 := by
  have geo : ∀ k : ℕ, ∑ j ∈ range k, (8/15 : ℝ) ^ j = (15/7) * (1 - (8/15 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  calc _ ≤ ∑ j ∈ range k, (8/15 : ℝ) ^ j := sum_le_sum fun j _ => inv_cut_le j
    _ = (15/7) * (1 - (8/15 : ℝ) ^ k) := geo k
    _ ≤ 15/7 := by
      have : (0 : ℝ) ≤ (8/15 : ℝ) ^ k := by positivity
      linarith

/-- With one floor base `η` at every rotation, the rate is
`32^(∑_{j<k} 1/cut j) · |γ| / η^(3k)`. -/
theorem rate_const_eq {A η : ℝ} (hA : 0 < A) (γ : ℝ) (k : ℕ) :
    rate (shellConst A) (fun _ => η) γ k =
      A ^ (∑ j ∈ range k, (1 : ℝ) / cut j) * |γ| * (η⁻¹) ^ (3 * k) := by
  induction k with
  | zero => simp [rate]
  | succ k ih =>
    change shellConst A k * rate (shellConst A) (fun _ => η) γ k / η ^ 3 = _
    rw [ih, sum_range_succ, Real.rpow_add hA, div_eq_mul_inv, ← inv_pow,
      show 3 * (k+1) = 3 * k + 3 by ring, pow_add]
    unfold shellConst
    ring

/-- **The constants are bounded uniformly in the rotation:**
`rate k ≤ A^(15/7) · |γ| / η^(3k)`. -/
theorem rate_const_le {A η : ℝ} (hA : 1 ≤ A) (hη : 0 < η) (γ : ℝ) (k : ℕ) :
    rate (shellConst A) (fun _ => η) γ k ≤ A ^ (15/7 : ℝ) * |γ| * (η⁻¹) ^ (3 * k) := by
  rw [rate_const_eq (by linarith)]
  have i0 : 0 ≤ (η⁻¹) ^ (3 * k) := pow_nonneg (inv_nonneg.mpr hη.le) _
  have : A ^ (∑ j ∈ range k, (1 : ℝ) / cut j) ≤ A ^ (15/7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA (sum_inv_cut_le k)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (abs_nonneg γ)) i0

/-! ## Consequences for the run with floor exponent `κ` -/

section Fixed
variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- The pass event gives the floors of all its rotations. -/
theorem cfloors_of_cpassing {ε κ α : ℝ} (he : 0 ≤ ε) (k : ℕ)
    (hp : cpassing γ ω o L N ε κ α k) : cfloors γ ω o L N (fun _ => ε ^ κ) k := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with e | lt
    · rw [e]
      exact CPass.floor he hp.2
    · exact ih hp.1 j lt

/-- The condition on the coupling for `m` rotations, as a bound on the rate. -/
theorem rate_small {A ε κ α : ℝ} (hA : 1 ≤ A) (he : 0 < ε) {m : ℕ}
    (hγ : A ^ (15/7 : ℝ) * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * m)) :
    rate (shellConst A) (fun _ => ε ^ κ) γ m ≤ ε ^ α := by
  have η0 : 0 < ε ^ κ := Real.rpow_pos_of_pos he κ
  have p0 : 0 < (ε ^ κ) ^ (3 * m) := pow_pos η0 _
  refine (rate_const_le hA η0 γ m).trans ?_
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ p0]
  exact hγ

/-- **Amplitudes from the floors of the run.** On `cpassing k` and the floor
of rotation `k`, the amplitude test of rotation `k` holds if
`32^(15/7) |γ| ≤ ε^α (ε^κ)^(3(k+1))`. -/
theorem amplitude_of_cpassing {ε κ α : ℝ} (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (k : ℕ)
    (hγ : (32 : ℝ) ^ (15/7 : ℝ) * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * (k+1)))
    (hp : cpassing γ ω o L N ε κ α k)
    (fl : CFloor (ε ^ κ) (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k)) :
    CAmp ε α (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k) := by
  have η0 : 0 < ε ^ κ := Real.rpow_pos_of_pos he κ
  have η1 : ε ^ κ ≤ 1 := Real.rpow_le_one he.le hε hκ
  have fls : cfloors γ ω o L N (fun _ => ε ^ κ) (k+1) := by
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with e | lt
    · rw [e]
      exact fl
    · exact cfloors_of_cpassing γ ω o L N he.le k hp j lt
  exact amplitude_of_floors γ ω o L N (profile_const le_rfl η0 η1) hω he.le k fls
    (rate_small γ (by norm_num) he hγ)

/-- The condition for `K` rotations implies the condition for fewer. -/
theorem coupling_mono {A ε κ α : ℝ} (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ) {m K : ℕ}
    (h : m ≤ K) (hγ : A * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * K)) :
    A * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * m) := by
  have η0 : 0 < ε ^ κ := Real.rpow_pos_of_pos he κ
  have η1 : ε ^ κ ≤ 1 := Real.rpow_le_one he.le hε hκ
  refine hγ.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos he α).le)
  exact pow_le_pow_of_le_one η0.le η1 (by omega)

/-- **For the first `K` rotations the pass event is the floor event.** -/
theorem cpassing_of_floors {ε κ α : ℝ} (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (K : ℕ)
    (hγ : (32 : ℝ) ^ (15/7 : ℝ) * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * K)) (k : ℕ) (hk : k ≤ K)
    (fl : cfloors γ ω o L N (fun _ => ε ^ κ) k) : cpassing γ ω o L N ε κ α k := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have hp := ih (by omega) (fun j hj => fl j (by omega))
    refine ⟨hp, (cpass_iff he.le).mpr ⟨fl k (by omega), ?_⟩⟩
    exact amplitude_of_cpassing γ ω o L N he hε hκ hω k
      (coupling_mono γ he hε hκ hk hγ) hp (fl k (by omega))

/-- The amplitude-failure event of rotation `k` at the sample `ω`: the first
`k` rotations pass, the floor of rotation `k` holds, and some shell of some
accepted principal violates the amplitude bound at some row. -/
def AmpFail (ε κ α : ℝ) (k : ℕ) : Prop :=
  cpassing γ ω o L N ε κ α k ∧
  CFloor (ε ^ κ) (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k) ∧
  ¬CAmp ε α (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k)

/-- `AmpFail` is exactly "the first `k` rotations pass, rotation `k` passes
its floors and fails": the failure of `cpassing (k+1)` that is not a floor
failure. -/
theorem ampFail_iff {ε κ α : ℝ} (he : 0 ≤ ε) (k : ℕ) :
    AmpFail γ ω o L N ε κ α k ↔
      cpassing γ ω o L N ε κ α k ∧ ¬cpassing γ ω o L N ε κ α (k+1) ∧
      CFloor (ε ^ κ) (cfamily L N k) (cut (k+1)) (csnapshot γ ω o L N k) := by
  constructor
  · rintro ⟨hp, fl, namp⟩
    exact ⟨hp, fun h => namp ((cpass_iff he).mp h.2).2, fl⟩
  · rintro ⟨hp, nsucc, fl⟩
    exact ⟨hp, fl, fun amp => nsucc ⟨hp, (cpass_iff he).mpr ⟨fl, amp⟩⟩⟩

/-- **The amplitude failure is impossible in the first `K` rotations** if
`32^(15/7) |γ| ≤ ε^α (ε^κ)^(3K)`. -/
theorem amplitude_failure_empty {ε κ α : ℝ} (he : 0 < ε) (hε : ε ≤ 1) (hκ : 0 ≤ κ)
    (hω : ∀ z, |transverse ω z| ≤ 1) (K : ℕ)
    (hγ : (32 : ℝ) ^ (15/7 : ℝ) * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * K)) (k : ℕ) (hk : k < K) :
    ¬AmpFail γ ω o L N ε κ α k := by
  rintro ⟨hp, fl, namp⟩
  exact namp (amplitude_of_cpassing γ ω o L N he hε hκ hω k
    (coupling_mono γ he hε hκ hk hγ) hp fl)

end Fixed

/-- **The law of the amplitude failure in the first `K` rotations is zero**,
for every disorder law, box, arity cutoff and origin. (The transverse fields
are bounded by one almost surely.) -/
theorem law_amplitude_failure_zero (P : DisorderLaw) {ε κ α γ : ℝ} (he : 0 < ε) (hε : ε ≤ 1)
    (hκ : 0 ≤ κ) (K : ℕ) (hγ : (32 : ℝ) ^ (15/7 : ℝ) * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * K))
    (o : ℤ) (L N k : ℕ) (hk : k < K) :
    law P {ω | (∀ z, |transverse ω z| ≤ 1) ∧ AmpFail γ ω o L N ε κ α k} = 0 := by
  have sub : {ω : Disorder | (∀ z, |transverse ω z| ≤ 1) ∧ AmpFail γ ω o L N ε κ α k} ⊆ ∅ :=
    fun ω h => (amplitude_failure_empty γ ω o L N he hε hκ h.1 K hγ k hk h.2).elim
  exact le_antisymm ((measure_mono sub).trans measure_empty.le) zero_le

/-- **The condition on the coupling is met by a nonzero coupling.** -/
theorem coupling_exists {A ε : ℝ} (hA : 0 < A) (he : 0 < ε) (κ α : ℝ) (K : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ A ^ (15/7 : ℝ) * |γ| ≤ ε ^ α * (ε ^ κ) ^ (3 * K) := by
  have c0 : (0 : ℝ) < A ^ (15/7 : ℝ) := Real.rpow_pos_of_pos hA _
  have r0 : 0 < ε ^ α * (ε ^ κ) ^ (3 * K) :=
    mul_pos (Real.rpow_pos_of_pos he α) (pow_pos (Real.rpow_pos_of_pos he κ) _)
  refine ⟨ε ^ α * (ε ^ κ) ^ (3 * K) / A ^ (15/7 : ℝ), div_pos r0 c0, ?_⟩
  rw [abs_of_pos (div_pos r0 c0), mul_div_cancel₀ _ c0.ne']

/-! ## The bookkeeping is sharp for scalar products -/

/-- The exponent of the floor base in a doubling tree: `e 0 = 0`,
`e (k+1) = 2 e k + 2^k`, i.e. `e k = k 2^(k-1)`. -/
def toyExp : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 * toyExp k + 2 ^ k

theorem toyExp_eq (k : ℕ) : 2 * toyExp k = k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2 * (2 * toyExp k + 2 ^ k) = (k+1) * 2 ^ (k+1)
    rw [mul_add, ih, pow_succ]
    ring

/-- The row of a doubling tree whose divisors sit at their floors: a seed of
degree `2^k` times the base shell of a principal of degree `2^k`, whose
divisor is `η^(2^k)`. -/
def toyRow (γ η : ℝ) : ℕ → ℝ
  | 0 => γ
  | k+1 => toyRow γ η k * (toyRow γ η k / η ^ 2 ^ k)

/-- **Doubling tree.** With every divisor at its floor the row of degree
`2^k` is exactly `γ^(2^k) / η^(k 2^(k-1))`: the rate per unit of degree is
`γ/η^(k/2)`, and it loses `η^(-1/2)` at every doubling. The loss per
rotation in `det_bound` (three inverses, `η^(-3)`) cannot be replaced by a
loss that is summable over the rotations. -/
theorem toy_doubling {γ η : ℝ} (hη : η ≠ 0) (k : ℕ) :
    toyRow γ η k * η ^ toyExp k = γ ^ 2 ^ k := by
  induction k with
  | zero => simp [toyRow, toyExp]
  | succ k ih =>
    have p0 : η ^ 2 ^ k ≠ 0 := pow_ne_zero _ hη
    change toyRow γ η k * (toyRow γ η k / η ^ 2 ^ k) * η ^ (2 * toyExp k + 2 ^ k) = _
    rw [pow_succ, pow_mul, ← ih, pow_add]
    calc toyRow γ η k * (toyRow γ η k / η ^ 2 ^ k) * (η ^ (2 * toyExp k) * η ^ 2 ^ k) =
          toyRow γ η k * toyRow γ η k * η ^ (2 * toyExp k) * (η ^ 2 ^ k / η ^ 2 ^ k) := by ring
      _ = toyRow γ η k * toyRow γ η k * η ^ (2 * toyExp k) := by rw [div_self p0, mul_one]
      _ = (toyRow γ η k * η ^ toyExp k) ^ 2 := by ring

end ImbrieModel.GraphRotation.ConnectorGraded.Amplitude
