import imbrie.QPBXYFiber
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QXFinal3

/-! # QPBXYPre · PREFIX-S: the strong prefix bound for the start's records (package Y4)

Work order `BX_workorder4_y.md` §3, §4 row Y4. Target: `QPBXY.PrefixStrongStmt (F3 P q) γ C_pre`.

**Step 0 (BT §3.3 weights).** The weight of a record of `startY` is the syntactic weight of its
roster name (`I1ZDefs.recR`: `weight = wt`, BT §3.3 with `c_0 = c_1 = 1`): leaves `1`, brackets
`2 α_a α_x`, word coefficients `κ ∈ {m/(m+1)!, 1/m!}`, the split scalars `0/1`. These weights carry
exactly the scalars by which `Prefix` multiplies rows, so the **per-record weighted form is right**,
and it does not go through the through-site inventory `run_inventory` at all: P2 (c)
(`I1YP2.ordTermY_bound`, the pair predicates of `I1YSkel` along the prefix's constructors, at
every sample, no hardness, no mask) gives for every ordinary name, with `t = ε^{κ_pre}`,
`C ≥ sup |χ|`,
`‖F_x‖ ≤ amp F_x ≤ α_x (t/C)(C γ/t)^p |Γ_z| = α_x γ^p C^{p−1} t^{−(p−1)} |Γ_z|`.
On the unit box `|Γ_z| ≤ 1`; `γ = Γ ε` (`P.γ = ε^B`, `Γ = ε^{B−1}`); `t ≥ δ_* = τ_0 t` as
`τ_0 ≤ 1`. So `PrefixStrongStmt F γ C_pre` holds with `C_pre = log C` (`prefixStrong_of`).

The inventory route of §3 would lose `growth^{kp}` (`C_pre ≈ 549`) and, worse, cannot be compared
with the weights per record (the syntactic weights go down to `2^m/m!`, the inventory bounds sums).

**At `F3`** the cutoff is `Cutoff.witness` (`0 ≤ χ ≤ 1`), so `C = 1` and **`C_pre = 0`**; any
`C_pre ≥ 0` works (`prefixStrong_F3`). The only hypothesis is the range `InRange γ` (for `ε > 0`).
The `τ_0`-row of §3 is not used: the bound holds with `t^{−(p−1)}`, the extra `τ_0^{−(p−1)}` of
`δ_*^{−(p−1)}` is slack. -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover

namespace QPBXYPre

/-- The state of the canonical run at step `0` is the start `startY`. -/
theorem st_zero (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    St F γ ω L 0 = (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)).st := by
  show (runStW (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) 0).1.st = _
  unfold runStW
  rfl

/-- The arithmetic of P2 (c) against the strong form. -/
theorem p2_le_strong {w t C g a τ Cpre : ℝ} {p : ℕ} (hw : 0 ≤ w) (ht : 0 < t) (hC : 1 ≤ C)
    (hg : 0 ≤ g) (ha1 : a ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hCpre : Real.log C ≤ Cpre) (hCpre0 : 0 ≤ Cpre) (hp : 1 ≤ p) :
    w * (t / C * (C * g / t) ^ p * a) ≤
      w * g ^ p * Real.exp (Cpre * p) * ((τ * t)⁻¹) ^ (p - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hC0 : 0 < C := by linarith
  have e0 : t * C⁻¹ * (C * g * t⁻¹) = g := by field_simp
  have e1 : t / C * (C * g / t) ^ (m + 1) = g ^ (m + 1) * (C ^ m * (t⁻¹) ^ m) := by
    calc t / C * (C * g / t) ^ (m + 1)
        = (t * C⁻¹ * (C * g * t⁻¹)) * (C * g * t⁻¹) ^ m := by
          rw [pow_succ']; simp only [div_eq_mul_inv]; ring
      _ = g * (C * g * t⁻¹) ^ m := by rw [e0]
      _ = _ := by rw [mul_pow, mul_pow, pow_succ']; ring
  have hCm : C ^ m ≤ Real.exp (Cpre * (m + 1 : ℕ)) := by
    have h1 : C ≤ Real.exp Cpre := by
      calc C = Real.exp (Real.log C) := (Real.exp_log hC0).symm
        _ ≤ Real.exp Cpre := Real.exp_le_exp.mpr hCpre
    calc C ^ m ≤ Real.exp Cpre ^ m := pow_le_pow_left₀ hC0.le h1 m
      _ = Real.exp (m * Cpre) := (Real.exp_nat_mul Cpre m).symm
      _ ≤ Real.exp (Cpre * (m + 1 : ℕ)) := by
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith
  have htm : (t⁻¹) ^ m ≤ ((τ * t)⁻¹) ^ m := by
    apply pow_le_pow_left₀ (inv_nonneg.mpr ht.le)
    apply inv_anti₀ (mul_pos hτ0 ht)
    calc τ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hτ1 ht.le
      _ = t := one_mul t
  have hsub : m + 1 - 1 = m := by omega
  rw [e1, hsub]
  have hgp : 0 ≤ g ^ (m + 1) := pow_nonneg hg _
  have hti : 0 ≤ (t⁻¹) ^ m := pow_nonneg (inv_nonneg.mpr ht.le) _
  have hCp : 0 ≤ C ^ m := pow_nonneg hC0.le _
  calc w * (g ^ (m + 1) * (C ^ m * (t⁻¹) ^ m) * a)
      ≤ w * (g ^ (m + 1) * (C ^ m * (t⁻¹) ^ m) * 1) := by
        apply mul_le_mul_of_nonneg_left _ hw
        exact mul_le_mul_of_nonneg_left ha1 (by positivity)
    _ ≤ w * (g ^ (m + 1) * (Real.exp (Cpre * (m + 1 : ℕ)) * ((τ * t)⁻¹) ^ m) * 1) := by
        apply mul_le_mul_of_nonneg_left _ hw
        apply mul_le_mul_of_nonneg_right _ zero_le_one
        apply mul_le_mul_of_nonneg_left _ hgp
        exact mul_le_mul hCm htm hti (Real.exp_pos _).le
    _ = w * g ^ (m + 1) * Real.exp (Cpre * (m + 1 : ℕ)) * ((τ * t)⁻¹) ^ m := by ring

/-- **PREFIX-S for any rule family** whose cutoff profile is bounded by `C ≥ 1`, with
`C_pre ≥ log C`, `0 < ε`, `0 < τ_0 ≤ 1`, and the prefix's `ε` that of the rule. -/
theorem prefixStrong_of {F : RuleFam} {γ C Cpre : ℝ} (hε : 0 < (F.P γ).ε)
    (hnε : (F.n γ).ε = (F.P γ).ε) (hτ0 : 0 < (F.n γ).τ0) (hτ1 : (F.n γ).τ0 ≤ 1)
    (hC : 1 ≤ C) (hprof : ∀ u, |(F.P γ).χ.χ u| ≤ C)
    (hCpre : Real.log C ≤ Cpre) (hCpre0 : 0 ≤ Cpre) : QPBXY.PrefixStrongStmt F γ Cpre := by
  intro L ω hU
  rw [st_zero]
  intro x
  have hPε : (F.Pr γ ω).ε = (F.P γ).ε := rfl
  have ht : 0 < (F.n γ).ε ^ (F.n γ).κpre := by rw [hnε]; exact Real.rpow_pos_of_pos hε _
  have hg : 0 < (F.Pr γ ω).γ := by
    show 0 < (F.Pr γ ω).ε ^ (F.Pr γ ω).B
    rw [hPε]; exact Real.rpow_pos_of_pos hε _
  have hcon : I1YP2.Consts (F.Pr γ ω).χ (F.n γ) (F.Pr γ ω).γ
      ((F.n γ).ε ^ (F.n γ).κpre) C (1 + C) :=
    { g_pos := hg
      t_eq := rfl
      t_pos := ht
      C_pos := by linarith
      prof := hprof
      res := fun u => by
        have h := hprof u
        change |(F.Pr γ ω).χ.χ u| ≤ C at h
        calc |1 - (F.Pr γ ω).χ.χ u| ≤ |(1 : ℝ)| + |(F.Pr γ ω).χ.χ u| := abs_sub _ _
          _ ≤ 1 + C := by rw [abs_one]; linarith }
  obtain ⟨hw, z, -, hb⟩ := I1YP2.ordTermY_bound (F.Pr γ ω) (F.n γ) ω 0 L hcon x.1
  have hdeg : (I1YDefs.ordTermY (F.Pr γ ω) (F.n γ) ω 0 L x.1).degree = (I1ZDefs.ordRT _ x.1).deg :=
    congrArg I1ZRoster.Sk.deg (I1YDefs.ordTermY_sk (F.Pr γ ω) (F.n γ) ω 0 L x.1)
  have hpos : 1 ≤ (I1ZDefs.ordRT _ x.1).deg := by
    rw [← hdeg]; exact (I1YDefs.ordTermY (F.Pr γ ω) (F.n γ) ω 0 L x.1).positive
  rw [hdeg] at hb
  have hγe : (F.Pr γ ω).γ = (F.P γ).Γ * (F.P γ).ε := I1YP2.gamma_eq (F.Pr γ ω) (by rw [hPε]; exact hε)
  have hwr : (0 : ℝ) ≤ ((I1ZDefs.ordRT _ x.1).wt : ℝ) := by exact_mod_cast hw
  have key := p2_le_strong (τ := (F.n γ).τ0) (a := |transverse ω (0 + z)|) (Cpre := Cpre) hwr ht hC hg.le (hU.1 _)
    hτ0 hτ1 hCpre hCpre0 hpos
  rw [hγe] at key hb
  show ‖(I1YDefs.ordTermY (F.Pr γ ω) (F.n γ) ω 0 L x.1).value‖ ≤ ((I1ZDefs.ordRT _ x.1).wt : ℝ) *
      ((F.P γ).Γ * (F.P γ).ε) ^ (I1ZDefs.ordRT _ x.1).deg *
      Real.exp (Cpre * (I1ZDefs.ordRT _ x.1).deg) *
      (((F.n γ).τ0 * (F.n γ).ε ^ (F.n γ).κpre)⁻¹) ^ ((I1ZDefs.ordRT _ x.1).deg - 1)
  exact (I1YP2.norm_le_amp _).trans (hb.trans key)

/-! ## At `F3` -/

section F3
variable {P : DisorderLaw} {q : QXFinal3.Par}

/-- The cutoff of `F3` is `Cutoff.witness`: `|χ| ≤ 1`. -/
theorem prof_F3 (γ : ℝ) (u : ℝ) : |((QXFinal3.F3 P q).P γ).χ.χ u| ≤ 1 := by
  show |Real.smoothTransition (u ^ 2 - 1)| ≤ 1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- **PREFIX-S at `F3`** (package Y4): the strong prefix bound with `C_pre = 0` (hence with every
`C_pre ≥ 0`, in particular `C_pre ≤ 10^4`), on the range. -/
theorem prefixStrong_F3 {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) {Cpre : ℝ} (hC : 0 ≤ Cpre) :
    QPBXY.PrefixStrongStmt (QXFinal3.F3 P q) γ Cpre := by
  have hε := QXFinal.eps_X hγ
  refine prefixStrong_of (C := 1) hε.1 rfl ?_ ?_ le_rfl (prof_F3 γ) (by simpa using hC) hC
  · exact QPConstEx.τT_pos _
  · exact (QPConstEx.τT_le _).trans (by norm_num)

/-- The headline at the constant `C_pre = 0`. -/
theorem prefixStrong_F3_zero {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ) :
    QPBXY.PrefixStrongStmt (QXFinal3.F3 P q) γ 0 :=
  prefixStrong_F3 hγ le_rfl

end F3

end QPBXYPre
