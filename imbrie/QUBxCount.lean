import imbrie.QUBxTree

/-! # QUBxCount · weighted antichain sum over actual trees

Round QA against upstream (2026-12-07), package **QUBx**. Log: `imbrie/QU_Bx_log.md` §5.

Defines the clock-weighted word-mass sum `wsum lam t` and partial weight sum `Lsum lam b`, and
proves the weighted antichain bound `wsum_le`: under chronology below `b`,
`wsum lam t ≤ Lsum lam b * t.mass`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open QUBxTree

namespace QUBxCount

open AT

/-! ## The words of one clock carry total mass at most `n` (the antichain, weighted) -/

/-- `Σ_{words w of t} λ(clock w) · mass w`. -/
def wsum (lam : ℕ → ℝ) : AT → ℝ
  | leaf .. => 0
  | word c _ _ _ s g => wsum lam s + wsum lam g + lam c * (s.mass + g.mass)
  | gnil => 0
  | gcons _ _ _ p cs r => wsum lam p + wsum lam cs + wsum lam r
  | cnil => 0
  | ccons y r => wsum lam y + wsum lam r
  | split _ y => wsum lam y

/-- `Λ_b = Σ_{ℓ < b} λ ℓ`. -/
def Lsum (lam : ℕ → ℝ) (b : ℕ) : ℝ := ∑ ℓ ∈ Finset.range b, lam ℓ

theorem Lsum_mono {lam : ℕ → ℝ} (hlam : ∀ ℓ, 0 ≤ lam ℓ) {a b : ℕ} (h : a ≤ b) :
    Lsum lam a ≤ Lsum lam b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun ℓ _ _ => hlam ℓ

theorem Lsum_nonneg {lam : ℕ → ℝ} (hlam : ∀ ℓ, 0 ≤ lam ℓ) (b : ℕ) : 0 ≤ Lsum lam b :=
  Finset.sum_nonneg fun ℓ _ => hlam ℓ

/-- **The weighted antichain**: under chronology below `b`, `Σ_w λ(clock w) mass w ≤ Λ_b · mass`. -/
theorem wsum_le {lam : ℕ → ℝ} (hlam : ∀ ℓ, 0 ≤ lam ℓ) :
    ∀ (t : AT) (b : ℕ), Chron b t → wsum lam t ≤ Lsum lam b * t.mass
  | leaf .., b, _ => by
    simp only [wsum]; exact mul_nonneg (Lsum_nonneg hlam b) (Nat.cast_nonneg _)
  | word c _ _ _ s g, b, ⟨hcb, hs, hg⟩ => by
    have h1 := wsum_le hlam s c hs
    have h2 := wsum_le hlam g c hg
    have h3 : Lsum lam (c + 1) ≤ Lsum lam b := Lsum_mono hlam hcb
    have h4 : Lsum lam (c + 1) = Lsum lam c + lam c := by simp [Lsum, Finset.sum_range_succ]
    have hm : (0 : ℝ) ≤ (s.mass + g.mass : ℕ) := Nat.cast_nonneg _
    simp only [wsum, AT.mass]
    push_cast at hm ⊢
    have h5 : (Lsum lam c + lam c) * ((s.mass : ℝ) + g.mass) ≤ Lsum lam b * ((s.mass : ℝ) + g.mass) :=
      mul_le_mul_of_nonneg_right (h4 ▸ h3) hm
    linarith
  | gnil, b, _ => by simp [wsum, AT.mass]
  | gcons _ _ _ p cs r, b, ⟨hp, hc, hr⟩ => by
    have := wsum_le hlam p b hp
    have := wsum_le hlam cs b hc
    have := wsum_le hlam r b hr
    simp only [wsum, AT.mass]; push_cast; linarith
  | cnil, b, _ => by simp [wsum, AT.mass]
  | ccons y r, b, ⟨hy, hr⟩ => by
    have := wsum_le hlam y b hy
    have := wsum_le hlam r b hr
    simp only [wsum, AT.mass]; push_cast; linarith
  | split _ y, b, hy => by simpa [wsum, AT.mass] using wsum_le hlam y b hy

end QUBxCount
