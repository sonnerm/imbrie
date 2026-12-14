import imbrie.I1BModel
import imbrie.I1ES3Inst
import imbrie.I1ECountRun

/-!
# I1EModel: constants (`C1`) of the two-site model of `I1BRun.Run`

Round of 2026-12-07, worker B2 (stage B2-4).

The constants (`C1`) are formed in the order of `i1z_constants_full.md` §4: `K_sh`, `K_e`, `C_ph`,
`c_D`, `θ_0`, `Ξ_5`, `Ξ_6`, then `C_res`, `c_R` (`consts_of_paper`), `C_χ` ((N1) for the Gaussian kernel),
`C_ser = c_R·max(1, 22C_χ/K_sh)`, then `Θ_k`, the recurrence `S1`, and last `Γ` (the budget).
-/

set_option autoImplicit false

noncomputable section

namespace I1EModel

open MeasureTheory I1BModel

/-! ## The constants (in the order of `i1z_constants_full.md` §4) -/

/-- `K_sh` (`> c_1/2` of the Gaussian kernel, so that the cap is inactive at `x₀`). -/
def Ksh1 : ℝ := I1ES3Inst.gauss.c 1 + 1
def Ke1 : ℝ := 1
def Cph1 : ℝ := 2
def cD1 : ℝ := 1
def θ1 : ℝ := 1 / 2
def X5 : ℝ := I1ECount.Xi 5 θ1
def X6 : ℝ := I1ECount.Xi 6 θ1
def Ra1 : ℝ := Ksh1 * Ke1 * Cph1 ^ 2 * X5 / 2
def Rb1 : ℝ := Ksh1 * Ke1 * Cph1 ^ 2 * X6 / 2
def Cd1 : ℝ := cD1 * Cph1
/-- (res) with equality. -/
def Cres1 : ℝ := 2 + 2 * Ksh1 * Ke1 * Cph1 ^ 3 * X5 * cD1
/-- `c_R = max(1, (3 + Y_6 + 4Y_5)/C_res)` (`i1z_shells_nr.md` 2.6). -/
def cR1 : ℝ := max 1 ((3 + 2 * cD1 * Ksh1 * Ke1 * Cph1 ^ 3 * X6 +
  4 * (Ksh1 * Ke1 * Cph1 ^ 2 * X5)) / Cres1)
def Cχ1 : ℝ := I1ES3Inst.Cχg
def Cser1 : ℝ := cR1 * max 1 (22 * Cχ1 / Ksh1)

theorem c1_nonneg : 0 ≤ I1ES3Inst.gauss.c 1 := I1ES3Inst.gauss.c_nonneg 1

theorem Ksh1_pos : 0 < Ksh1 := by unfold Ksh1; linarith [c1_nonneg]

theorem X5_nonneg : 0 ≤ X5 := I1ECount.Xi_nonneg 5 (by norm_num [θ1])
theorem X6_nonneg : 0 ≤ X6 := I1ECount.Xi_nonneg 6 (by norm_num [θ1])

theorem consts1 : 1 ≤ cR1 ∧ 1 + 2 * Cd1 * Rb1 + 4 * Ra1 ≤ cR1 * Cres1 ∧ 1 + 2 * Cd1 * Ra1 ≤ Cres1 :=
  I1ECountRun.consts_of_paper (Ksh := Ksh1) (Ke := Ke1) (Cph := Cph1) (cD := cD1) (Cres := Cres1)
    Ksh1_pos.le (by norm_num [Ke1]) (by norm_num [Cph1]) (by norm_num [cD1]) X5_nonneg X6_nonneg
    le_rfl

theorem one_le_Cser1 : 1 ≤ Cser1 :=
  one_le_mul_of_one_le_of_one_le consts1.1 (le_max_left _ _)

theorem Ra1_nonneg : 0 ≤ Ra1 := by
  unfold Ra1; have := Ksh1_pos; have := X5_nonneg; norm_num [Ke1, Cph1]; positivity

theorem Rb1_nonneg : 0 ≤ Rb1 := by
  unfold Rb1; have := Ksh1_pos; have := X6_nonneg; norm_num [Ke1, Cph1]; positivity

/-- `μ_0 = δ_1`: `Ψ_B(V) = e^{iK_B/g_B}Ve^{−iK_B/g_B}`, `c_ψ = 2`. -/
abbrev μ1 : Measure ℝ := Measure.dirac 1

theorem m1_one : ∫ t, |t| ∂μ1 = 1 := by rw [TC.W1_moment]; simp

def θm1 (_ : ℕ) : ℝ :=
  2 * Cϑ0 * ((1 : ℕ) : ℝ) * (3 + 0) / 1 + 2 * (∫ t, |t| ∂μ1) * (3 / 2 / 1 + 0 * 1 / 1 ^ 2)

def θs1 (_ : ℕ) : ℝ := 2 * Cϑ0 * ((1 : ℕ) : ℝ) * (3 + 0) / 1 + 3 / 1

def Θ1 (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, (θm1 j + θs1 j)

theorem θm1_nonneg (j : ℕ) : 0 ≤ θm1 j := by
  unfold θm1
  rw [m1_one]
  have := Cϑ0_nonneg
  positivity

theorem θs1_nonneg (j : ℕ) : 0 ≤ θs1 j := by
  unfold θs1
  have := Cϑ0_nonneg
  positivity

/-- The serial recurrence of the model. -/
def S1 : I1Ser.SerPar where
  Kpre := max Kp0 1
  Cser := Cser1
  τ0 := 1
  ε := 1 / 4
  κ := 0
  Θ := Θ1
  a := fun j => 2 ^ j
  Kpre_nonneg := le_max_of_le_right zero_le_one
  Cser_nonneg := zero_le_one.trans one_le_Cser1
  τ0_pos := one_pos
  τ0_le := le_rfl
  ε_pos := by norm_num
  ε_le := by norm_num
  κ_nonneg := le_rfl
  Θ_nonneg k := Finset.sum_nonneg fun j _ => add_nonneg (θm1_nonneg j) (θs1_nonneg j)
  a_nonneg j := by positivity

theorem S1_K_mono : Monotone S1.K :=
  monotone_nat_of_le_succ (S1.K_mono one_le_Cser1)

theorem S1_K_one_le (k : ℕ) : 1 ≤ S1.K k :=
  (le_max_right Kp0 1).trans (S1_K_mono (Nat.zero_le k))

def Cbox1 : ℝ := 2

/-- `Γ`, fixed last (the budget of grade `1`). -/
def Γ1 : ℝ := 1 / (6 * (2 * Cbox1 + 1) * S1.K 2)

theorem Γ1_pos : 0 < Γ1 := by
  have := S1_K_one_le 2
  unfold Γ1 Cbox1
  positivity

def P1 : I1P3Aux.Par where
  cut := cut0
  γ := Γ1 / 4
  ε := 1 / 4
  κ := 1 / 2
  τ0 := 1
  γ_nonneg := by have := Γ1_pos; positivity
  ε_pos := by norm_num
  ε_le := by norm_num
  κ_nonneg := by norm_num
  κ_le := by norm_num
  τ0_pos := one_pos
  τ0_le := le_rfl

theorem P1_Kpre : P1.Kpre = Kp0 := rfl

/-- The inventory: one positive atom of grade `1` per anchor. -/
def inv1 (q : ℕ) : ℝ := if q = 1 then 1 else 0

/-- The budget of the model (only grade `1` carries pointed names). -/
theorem hbud1 (k q : ℕ) (hq : 1 ≤ q) (hk : k = 0 ∨ (1 / 2 : ℝ) * S1.a (k - 1) ≤ q) :
    (2 * Cbox1 * q + 1) * inv1 q * (q * Γ1 ^ q * S1.K k) ≤ (1 / 3 : ℝ) ^ q := by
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
      linarith
    simp only [inv1, ↓reduceIte, Nat.cast_one, mul_one, one_mul, pow_one]
    unfold Cbox1
    linarith
  · simp only [inv1, h1, ↓reduceIte, mul_zero, zero_mul]
    positivity

/-- **The constants of the two-site model.** -/
def C1 : I1BRun.Consts where
  S := S1
  P := P1
  Γ := Γ1
  Ksh := Ksh1
  Cχ := Cχ1
  cR := cR1
  Cres := Cres1
  Cd := Cd1
  Ra := Ra1
  Rb := Rb1
  ϑ := ϑ0
  Cϑ := Cϑ0
  μ := μ1
  μ_prob := inferInstance
  μ_int := TC.W1_integrable 1
  cq := 0
  glo _ := 1
  gsl _ := 0
  Kref _ := 1
  pmax _ := 1
  θm := θm1
  θs := θs1
  Cbox := Cbox1
  inv := inv1
  bt := 1 / 3
  β' := 1 / 2
  hPε := rfl
  hPτ := rfl
  hΓ := by
    show Γ1 = Γ1 / 4 / (1 / 4)
    ring
  hKpre := by rw [P1_Kpre]; exact le_max_left _ _
  hKpre1 := le_max_right _ _
  hKsh := Ksh1_pos
  hCχ := by
    have h : I1ES3Inst.gauss.c 0 ≤ Cχ1 := (le_max_left _ _).trans (le_max_left _ _)
    exact (I1ES3Inst.gauss.c_nonneg 0).trans h
  hcR := consts1.1
  hCser := rfl
  hCd := by norm_num [Cd1, cD1, Cph1]
  hRa := Ra1_nonneg
  hRb := Rb1_nonneg
  hcRdef := consts1.2.1
  hres := consts1.2.2
  hϑd := I1GateDer.cutoff_contDiff.differentiable one_ne_zero
  hϑb := Cϑ0_spec
  hϑz := ϑ0_deriv_zero
  hϑr := ϑ0_range
  hcq := le_rfl
  hglo _ := one_pos
  hgsl _ := le_rfl
  hKref _ := zero_le_one
  hθm _ := le_rfl
  hθs _ := le_rfl
  hΘm k := Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (θs1_nonneg j)
  hΘs k := Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (θm1_nonneg j)
  hCbox := by norm_num [Cbox1]
  hinv q := by unfold inv1; split_ifs <;> norm_num
  hbt := ⟨by norm_num, le_rfl⟩
  hbud := hbud1

end I1EModel
