import imbrie.QPDRL
import imbrie.I1EModel

/-!
# DR-P10: the run constants at `F3` (`QPDRL.RunConstStmt`)

`I1EModel.C1` has `b̃ = 1/3`, so `b̃ ≤ 1/6` fails for it. The model is re-run with `Γ` shrunk: `Cb b`
is `C1` with `b̃ := b` and `Γ := 6 b Γ1` (and `P.γ := Γ/4`), for `0 < b ≤ 1/6`; its budget field at
grade `1` is `5 Γ K_k ≤ b`. Then `b := min (1/6) (ε^{β_B/2})` with `β_B = 2 (q.δ + κ_B)`, `d_* = C_box`.
-/

set_option autoImplicit false

noncomputable section

namespace QPDRP10
open ImbrieModel I1EModel

/-- `P1` with `γ := Γ/4`. -/
def Pb (b : ℝ) (hb : 0 < b) : I1P3Aux.Par :=
  { P1 with γ := 6 * b * Γ1 / 4, γ_nonneg := by have := Γ1_pos; positivity }

theorem hbudb (b : ℝ) (hb : 0 < b) (hb6 : b ≤ 1 / 6) (k q : ℕ) (hq : 1 ≤ q)
    (hk : k = 0 ∨ (1 / 2 : ℝ) * S1.a (k - 1) ≤ q) :
    (2 * Cbox1 * q + 1) * inv1 q * (q * (6 * b * Γ1) ^ q * S1.K k) ≤ b ^ q := by
  by_cases h1 : q = 1
  · subst h1
    have hk2 : k ≤ 2 := by
      rcases hk with h | h
      · omega
      · by_contra hk
        have h4 : 2 ≤ k - 1 := by omega
        have : (2 : ℝ) ^ 2 ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) h4
        have ha : S1.a (k - 1) = 2 ^ (k - 1) := rfl
        rw [ha] at h
        norm_num at h this
        linarith
    have hK := S1_K_mono hk2
    have hK1 := S1_K_one_le 2
    have hKk := S1_K_one_le k
    have hΓ : Γ1 * S1.K k ≤ 1 / (6 * 5) := by
      unfold Γ1 Cbox1
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    simp only [inv1, ↓reduceIte, Nat.cast_one, mul_one, one_mul, pow_one]
    unfold Cbox1
    nlinarith
  · simp only [inv1, h1, ↓reduceIte, mul_zero, zero_mul]
    positivity

/-- The constants of the two-site model with `b̃ = b`. -/
def Cb (b : ℝ) (hb : 0 < b) (hb6 : b ≤ 1 / 6) : I1BRun.Consts :=
  { C1 with
    P := Pb b hb
    Γ := 6 * b * Γ1
    bt := b
    hΓ := by
      show 6 * b * Γ1 = 6 * b * Γ1 / 4 / (1 / 4)
      ring
    hbt := ⟨hb.le, hb6.trans (by norm_num)⟩
    hbud := hbudb b hb hb6 }

/-- **The run constants at `F3`.** `q.δ > 0` is the only choice on `q`. -/
theorem runConst_F3 (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) (hδ0 : 0 < q.δ) :
    ∃ (C : I1BRun.Consts) (βB dstar : ℝ), QPDRL.RunConstStmt P q γ C βB dstar := by
  have hε := QXFinal.eps_X hγ
  set ε := ((QXFinal3.F3 P q).P γ).ε with hεdef
  set βB : ℝ := 2 * (q.δ + (QXFinal3.F3 P q).bp.κB) with hβ
  have hκ : 0 ≤ (QXFinal3.F3 P q).bp.κB := by
    show (0 : ℝ) ≤ QPConstEx.κBT
    unfold QPConstEx.κBT QPConstEx.κT
    norm_num
  have hb : 0 < min (1 / 6 : ℝ) (ε ^ (βB / 2)) :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos hε.1 _)
  have hb6 : min (1 / 6 : ℝ) (ε ^ (βB / 2)) ≤ 1 / 6 := min_le_left _ _
  refine ⟨Cb _ hb hb6, βB, 2, hb, hb6, min_le_right _ _, by norm_num, ?_, hδ0⟩
  show βB * min 1 (2 / 2) / 2 - (QXFinal3.F3 P q).bp.κB = q.δ
  rw [hβ]; norm_num

end QPDRP10
