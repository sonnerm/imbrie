import imbrie.PPDefs
import imbrie.CDTail
import imbrie.ReserveFunction

/-! # QPConstExGeom · package CONST, rung 1: the geometry of the set T\* (RS 1.1 steps 2–4)

Round QA, package CONST (`QP_workorder.md`), log `QP_CONST_log.md`. The set T\* of
`i1z_constants_full.md` §3.2 (values in `numerics/i1z_cfull_eval.txt`, "CONSTANTS of T\*"), exact
rationals:

* register `parT`: `p = 13/10` (`< √2`), `q_- = 17/10`, `q_+ = 19/10`, `K_0 = 8`, `D_0 = 27`,
  `C_0 = D_0 + 2sq_+ + 6 = 222/5`, `G = 216` (`≥ 2C_0/(1 − 1/q_-) = 215.66`), `A = 10^{16}`;
* schedule `aT`: `a_pre = aT 0 = 22`, `a_0 = aT 1 = 40`, `aT (n+2) = ⌊9 aT (n+1) / 5⌋` (`q = 9/5`;
  ratios in `[q_-, q_+]` because `a_k ≥ 40`);
* machine `MT`: `p`, `q_±`, `a` as the register, `A = 10^{16}`, `A_g = A_geom(parT)`, `G = 216`,
  `K = 411 ≥ Gq_+`, `d = C_seed + 1 = 144979` (design §1.4: `d ≥ max(C_org, C_cmp + 1, C_seed + 1,
  (2a_0+5)/a_pre)`; T\*'s file has `d = C_seed`), `H = 207425` (`d + G + 2 < H(q_- − 1)`),
  machine `κ = d + 2H + 2 = 559831`, `A_rec = K A_g + G(K − 1)`, `C_s` the least value allowed;
* `alpha MT.p < 1/2` (`1.3² < 2`).

Every field is proved from the numbers by `norm_num` and two real estimates
(`2^{−3/10} ≤ 5/6`, `1.9^{1.3} ≤ 1.9²`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPConstEx

open ImbrieModel ReserveFunction

/-! ## The schedule -/

/-- `22, 40, 72, 129, 232, …`: `a_pre = 22`, `a_0 = 40`, `a_{k+1} = ⌊9a_k/5⌋`. -/
def aT : ℕ → ℕ
  | 0 => 22
  | 1 => 40
  | n + 2 => 9 * aT (n + 1) / 5

theorem aT_zero : aT 0 = 22 := rfl

theorem aT_one : aT 1 = 40 := rfl

theorem aT_succ_succ (n : ℕ) : aT (n + 2) = 9 * aT (n + 1) / 5 := rfl

theorem aT_ge (n : ℕ) : 40 ≤ aT (n + 1) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [aT_succ_succ]; omega

theorem aT_ratio_nat (n : ℕ) : 17 * aT n ≤ 10 * aT (n + 1) ∧ 10 * aT (n + 1) ≤ 19 * aT n := by
  rcases n with _ | n
  · simp [aT]
  · have h := aT_ge n
    rw [aT_succ_succ]
    omega

theorem aT_ratio (n : ℕ) :
    (17 / 10 : ℝ) * aT n ≤ aT (n + 1) ∧ (aT (n + 1) : ℝ) ≤ 19 / 10 * aT n := by
  obtain ⟨h1, h2⟩ := aT_ratio_nat n
  have h1' : ((17 * aT n : ℕ) : ℝ) ≤ ((10 * aT (n + 1) : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((10 * aT (n + 1) : ℕ) : ℝ) ≤ ((19 * aT n : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  constructor <;> linarith

theorem aT_pos (n : ℕ) : 0 < aT n := by
  rcases n with _ | n
  · simp [aT]
  · have := aT_ge n; omega

theorem aT_lt_succ (n : ℕ) : aT n < aT (n + 1) := by
  have h := (aT_ratio_nat n).1
  have := aT_pos n
  omega

theorem aT_strictMono : StrictMono aT := strictMono_nat_of_lt_succ aT_lt_succ

/-- `a_k ≥ 22 (17/10)^k` (geometric growth). -/
theorem aT_ge_pow (k : ℕ) : (22 : ℝ) * (17 / 10 : ℝ) ^ k ≤ aT k := by
  induction k with
  | zero => simp [aT]
  | succ k ih =>
    have h := (aT_ratio k).1
    rw [pow_succ]
    linarith

/-! ## Two real estimates -/

/-- `C_p(13/10) ≤ 16`: `x = 2^{−3/10}` has `x^{10} = 1/8 < (5/6)^{10}`, so `x ≤ 5/6`. -/
theorem Cp_le : PP.Cp (13 / 10) ≤ 16 := by
  unfold PP.Cp
  have hpos : 0 < (2 : ℝ) ^ (1 - (13 : ℝ) / 10) := Real.rpow_pos_of_pos (by norm_num) _
  have h10 : ((2 : ℝ) ^ (1 - (13 : ℝ) / 10)) ^ 10 = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  set x := (2 : ℝ) ^ (1 - (13 : ℝ) / 10)
  have hle : x ≤ 5 / 6 := by
    by_contra h
    have h' : (5 / 6 : ℝ) < x := lt_of_not_ge h
    have := pow_lt_pow_left₀ h' (by norm_num) (by norm_num : (10 : ℕ) ≠ 0)
    rw [h10] at this
    norm_num at this
  have : 2 / (1 - x) ≤ 12 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- `(19/10)^{13/10} ≤ (19/10)^2 ≤ 4`. -/
theorem qp_rpow_le : (19 / 10 : ℝ) ^ ((13 : ℝ) / 10) ≤ 4 := by
  have h : (19 / 10 : ℝ) ^ ((13 : ℝ) / 10) ≤ (19 / 10 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (19 / 10 : ℝ) ^ (2 : ℝ) = 361 / 100 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  linarith

theorem qp_rpow_pos : 0 < (19 / 10 : ℝ) ^ ((13 : ℝ) / 10) := by positivity

/-- `(17/10)^{−13/10} < 1`. -/
theorem qm_rpow_lt : (17 / 10 : ℝ) ^ (-(13 : ℝ) / 10) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-! ## The register -/

/-- **The register of T\***: `p = 13/10`, `q_- = 17/10`, `q_+ = 19/10`, `K_0 = 8`, `D_0 = 27`,
`C_0 = 222/5`, `G = 216`, `A = 10^{16}`, schedule `aT`. -/
def parT : PP.RegParams where
  p := 13 / 10
  qm := 17 / 10
  qp := 19 / 10
  K0 := 8
  D0 := 27
  C0 := 222 / 5
  G := 216
  A := 10 ^ 16
  a := aT
  p_gt := by norm_num
  p_lt := by norm_num
  qm_gt := by norm_num
  a_pos := aT_pos
  lo_ratio := fun n => (aT_ratio n).1
  hi_ratio := fun n => (aT_ratio n).2
  K0_ge := by norm_num [PP.sCells]
  D0_gt := by norm_num
  C0_eq := by norm_num [PP.sCells]
  G_ge := by norm_num
  A_cond := by
    have := Cp_le
    rw [div_le_iff₀ (by norm_num)]
    linarith
  A_gt := by norm_num

theorem parT_p : parT.p = 13 / 10 := rfl
theorem parT_qm : parT.qm = 17 / 10 := rfl
theorem parT_G : parT.G = 216 := rfl
theorem parT_A : parT.A = 10 ^ 16 := rfl
theorem parT_a : parT.a = aT := rfl

theorem Hexc_nonneg : 0 ≤ parT.Hexc := by
  unfold PP.RegParams.Hexc
  have h := qm_rpow_lt
  have e : parT.qm ^ (-parT.p) = (17 / 10 : ℝ) ^ (-(13 : ℝ) / 10) := by
    rw [parT_qm, parT_p, neg_div]
  rw [e]
  apply div_nonneg _ (by linarith)
  norm_num [parT]

/-- `A q_+^p ≤ A_geom` (the third entry of `A_geom`). -/
theorem A_qp_le_Ageom : (10 ^ 16 : ℝ) * (19 / 10 : ℝ) ^ ((13 : ℝ) / 10) ≤ parT.Ageom := by
  unfold PP.RegParams.Ageom
  refine le_trans ?_ (le_max_right _ _)
  have hH := Hexc_nonneg
  have hq := qp_rpow_pos
  show (10 ^ 16 : ℝ) * (19 / 10 : ℝ) ^ ((13 : ℝ) / 10) ≤
    (19 / 10 : ℝ) ^ ((13 : ℝ) / 10) * (10 ^ 16 + 2 * 216 + parT.Hexc + 10)
  rw [mul_comm (10 ^ 16 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) hq.le

theorem Ageom_ge : (10 ^ 16 : ℝ) ≤ parT.Ageom := by
  unfold PP.RegParams.Ageom
  exact le_trans (le_max_left _ _) (le_max_left _ _)

theorem Ageom_pos : 0 < parT.Ageom := lt_of_lt_of_le (by norm_num) Ageom_ge

/-! ## The machine -/

/-- `alpha (13/10) < 1/2`: `(13/10)^2 < 2`. -/
theorem alpha_lt : alpha (13 / 10) < 1 / 2 := by
  unfold alpha
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]
  norm_num

theorem alpha_pos' : 0 < alpha (13 / 10) := alpha_pos (by norm_num)

/-- `A_rec = K A_geom + G(K − 1)`. -/
def ArecT : ℝ := 411 * parT.Ageom + 216 * (411 - 1)

/-- `C_s`: the least value allowed by `hconv` and `hlin`. -/
def CsT : ℝ := max ((1 - alpha (13 / 10)) / alpha (13 / 10))
  (cs ArecT (13 / 10) + Real.log (411 * 559831) + 1 / (alpha (13 / 10) * Real.exp 1))

/-- **The machine of T\*** (MR 2.4): reads only the geometry. -/
def MT : CD.Params where
  p := 13 / 10
  Ag := parT.Ageom
  G := 216
  K := 411
  κ := 559831
  Arec := ArecT
  Cs := CsT
  hp := by norm_num
  hp₂ := by norm_num
  hAg := Ageom_pos.le
  hG := by norm_num
  hK := by norm_num
  hκ := by norm_num
  hrec := le_rfl
  hconv := by
    have ha := alpha_pos'
    have := le_max_left ((1 - alpha (13 / 10)) / alpha (13 / 10))
      (cs ArecT (13 / 10) + Real.log (411 * 559831) + 1 / (alpha (13 / 10) * Real.exp 1))
    rw [div_le_iff₀ ha] at this
    exact this
  hlin := le_max_right _ _
  a := aT
  mono := aT_strictMono
  a0 := by simp [aT]
  A := 10 ^ 16
  H := 207425
  d := 144979
  qm := 17 / 10
  qp := 19 / 10
  hd := by norm_num
  hHd := by norm_num
  hqm := by norm_num
  lo_ratio := fun n => (aT_ratio n).1
  hi_ratio := fun n => (aT_ratio n).2
  hHq := by norm_num
  hAq := by
    have h1 := qp_rpow_le
    have h2 := qp_rpow_pos
    rw [lt_div_iff₀ h2]
    linarith
  hAgA := A_qp_le_Ageom
  hKq := by norm_num
  hκq := by norm_num
  hκH := by norm_num

/-- **`hα`** of `QPAssembly.qa_of_family`. -/
theorem hα : alpha MT.p < 1 / 2 := alpha_lt

theorem Ecount_nonneg : 0 ≤ MT.Ecount := MT.Ecount_nonneg hα

/-! ## The geometric fields of `Consts` (stated on `parT`, `MT`; the rule family reads `parT`) -/

theorem sched_M (n : ℕ) : MT.a n = parT.a n := rfl
theorem G_ge : (1 : ℝ) ≤ parT.G := by norm_num [parT]
theorem qp_le : MT.qp ≤ MT.a 1 := by show (19 / 10 : ℝ) ≤ ((40 : ℕ) : ℝ); norm_num
theorem p_eq : MT.p = parT.p := rfl
theorem A_le : MT.A ≤ parT.A := le_rfl
theorem Ag_ge : parT.Ageom ≤ MT.Ag := le_rfl
theorem G_le : parT.G ≤ MT.G := le_rfl

/-- `C_org = (4/3)(10s + G/q_-)q_+ ≈ 397.9 ≤ d`. -/
theorem d_org : parT.Corg ≤ MT.d := by
  unfold PP.RegParams.Corg
  norm_num [parT, MT, PP.sCells]

/-- The event constant `C_cmp = G + 2K_cmp = 24506` of T\*. -/
def CcmpT : ℕ := 24506

theorem d_cmp : (CcmpT : ℝ) + 1 ≤ MT.d := by norm_num [CcmpT, MT]

theorem d_pre : 2 * (parT.a 1 : ℝ) + 5 ≤ MT.d * parT.a 0 := by
  show 2 * ((40 : ℕ) : ℝ) + 5 ≤ 144979 * ((22 : ℕ) : ℝ)
  norm_num

end QPConstEx
