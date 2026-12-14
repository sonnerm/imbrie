import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPDRARow
import imbrie.QPDRAFin
import imbrie.QPDRAeFin
import imbrie.QPRLKey
import imbrie.QPRLKRow
import imbrie.QPDRA2Ext
import imbrie.QXFinal3
import imbrie.QUO2aStmt
import imbrie.QCBudArith

/-! # QCBud · the constant budget R3 of the later-clock bound, at `F3` (task QCBud)

Arithmetic: `QCBudArith` (Mathlib only). Here the same facts on the project's definitions.

**What the typed statements read.** `QUFin.LateCoreBoxStmt F par' γ C d* C_Q` and
`QUO2a.FrozenCoreStmt F par' γ Rt C d* C_Q N` read the run constants only through the numbers
`C.bt ^ (min 1 (d*/C.Cbox) · m)` (`lateCoreBox_mono`, `frozenCore_mono`: both are monotone in these numbers and
in nothing else of `C`). `QPDRL.RunConstStmt` pins them from above by `ε^{(δ + κ_B) m}` (`QUFin.rate_le_s`).

* `runConst_tau`: at EVERY `q` with `δ > 0` and EVERY `τ ∈ (0, 1]`, `RunConstStmt P q γ C (2(δ + κ_B)/τ) (2τ)`
  holds with `C = QPDRP10.Cb (min (1/6) ε^{(δ + κ_B)/τ})` (`C.Cbox = 2`). `Cb b` is the two-site model of
  `I1EModel` with its own coupling `6 b Γ1`, for every `0 < b ≤ 1/6`: its clause `hbud` says nothing about the
  run of `F3`. So "`RunConstStmt` and `hbud` at the new constants" is not a constraint.
* `rate_tau_eq`, `lateCoreBox_tau_iff`, `frozenCore_tau_iff`: at `qStar` these constants give, for every `τ`, the
  SAME two statements as `(QUFin.Cs hγ, 2)`. Choosing `τ < 1` at `δ = 1` changes nothing that is typed.
* `late_core_of_frozen_at`: the field `late_core` of `QUFin.RemainingNow` from the frozen statements of one
  route at ANY run constants with `RunConstStmt` (`QUO2a.late_core_F3` is the case `(Cs hγ, 2)`).

**The R3 inequality is between two exponents**: the weight exponent `u` (what P5 can use: the records of grade
`p` conjugated by a frozen rotation have mass `≤ ε^{u p}`) and the rate exponent `δ + κ_B`.
* `two_rpow_le_F3`: on the range of `F3 P q`, `2^{108 m} ≤ ε^{-(108/10⁶) m}` (from the cut `e26` alone:
  `ε ≤ 2^{-10⁶}`), i.e. `θ_N ≤ 1.08·10⁻⁴`.
* `r3_closes_F3`: if `δ + 2κ_B + 108/10⁶ ≤ u` and `A ε^u ≤ 1`, then
  `A ε^{u(m+1)} 2^{108 m} ε^{-κ_B m} ≤ ε^{(δ + κ_B) m}` at every tag; `r3_qStar_half`: at `qStar`, `u = 2(1 + κ_B)`.
* `r3_fails_one_base`: with weights and rate on ONE base (`u = δ + κ_B`, the case of `Cs`) the inequality fails
  at all large tags for every prefactor `A > 0`, even without the dimension factor and `1/τ₀`.

**Another `δ`** (only if the weights are to stay on the base of `Cs`): `qD d` is `qStar` with `δ := d`.
* `condQ_qD`: every field of `QUConst.CondQ` holds at `qD d`, `d > 0` (only `δ_pos` reads `δ`).
* `εX3_qD_le`, `inRange_qD`: for `0 < d ≤ 1` the cut and the range shrink (only the component `eDR d C_Q` moves).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QCBud
open QPT1Price QPDRA QPDRAe QPRLK QPDRA2 ImbrieModel.SLPolar QUO2a QXFinal3

/-! ## 1. The run constants at any `τ ∈ (0, 1]` -/

/-- **`RunConstStmt` at every `δ > 0` and every `τ ∈ (0, 1]`**: `β_B = 2(δ + κ_B)/τ`, `d_* = 2τ`
(`C_box = 2`), `b̃ = min (1/6) ε^{β_B/2}`, with QPDRP10's model constants `Cb`. -/
theorem runConst_tau (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) (hδ0 : 0 < q.δ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ C : I1BRun.Consts, C.Cbox = 2 ∧
      C.bt = min (1 / 6) (((F3 P q).P γ).ε ^ ((q.δ + (F3 P q).bp.κB) / τ)) ∧
      QPDRL.RunConstStmt P q γ C (2 * (q.δ + (F3 P q).bp.κB) / τ) (2 * τ) := by
  have hε := QXFinal.eps_X hγ
  have hb : 0 < min (1 / 6 : ℝ) (((F3 P q).P γ).ε ^ ((q.δ + (F3 P q).bp.κB) / τ)) :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos hε.1 _)
  have hb6 : min (1 / 6 : ℝ) (((F3 P q).P γ).ε ^ ((q.δ + (F3 P q).bp.κB) / τ)) ≤ 1 / 6 :=
    min_le_left _ _
  refine ⟨QPDRP10.Cb _ hb hb6, rfl, rfl, hb, hb6, ?_, by linarith, ?_, hδ0⟩
  · show min (1 / 6 : ℝ) (((F3 P q).P γ).ε ^ ((q.δ + (F3 P q).bp.κB) / τ)) ≤
      ((F3 P q).P γ).ε ^ (2 * (q.δ + (F3 P q).bp.κB) / τ / 2)
    rw [show 2 * (q.δ + (F3 P q).bp.κB) / τ / 2 = (q.δ + (F3 P q).bp.κB) / τ by ring]
    exact min_le_right _ _
  · show 2 * (q.δ + (F3 P q).bp.κB) / τ * min 1 (2 * τ / 2) / 2 - (F3 P q).bp.κB = q.δ
    rw [show 2 * τ / 2 = τ by ring, min_eq_right hτ1, div_mul_cancel₀ _ hτ0.ne']
    ring

/-! ## 2. The statements read the constants through the rate only -/

section Mono
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **`LateCoreBoxStmt` is monotone in the numbers `b̃^{τ m}`** and reads nothing else of the constants. -/
theorem lateCoreBox_mono {C C' : I1BRun.Consts} {d d' CQ : ℝ}
    (hr : ∀ m : ℕ, C.bt ^ (min 1 (d / C.Cbox) * (m : ℝ)) ≤ C'.bt ^ (min 1 (d' / C'.Cbox) * (m : ℝ)))
    (h : QUFin.LateCoreBoxStmt F par' γ C d CQ) : QUFin.LateCoreBoxStmt F par' γ C' d' CQ := by
  intro L e n r hrow h0 hno
  obtain ⟨M, hc, hp⟩ := h L e n r hrow h0 hno
  exact ⟨M, hc, QUFin.pairLip_mono hp fun _ _ => by have := hr M.m; linarith⟩

/-- **`FrozenCoreStmt` is monotone in the numbers `b̃^{τ m}`** (frozen rate and core closure) and reads nothing
else of the constants. -/
theorem frozenCore_mono {Rt : Route F} {C C' : I1BRun.Consts} {d d' CQ : ℝ} {Nf : SumFam}
    (hr : ∀ m : ℕ, C.bt ^ (min 1 (d / C.Cbox) * (m : ℝ)) ≤ C'.bt ^ (min 1 (d' / C'.Cbox) * (m : ℝ)))
    (h : FrozenCoreStmt F par' γ Rt C d CQ Nf) : FrozenCoreStmt F par' γ Rt C' d' CQ Nf := by
  intro L e n r hrow h0 hno
  obtain ⟨M, hc, hfro, hcl⟩ := h L e n r hrow h0 hno
  refine ⟨M, hc, fun x hx y hy hrel => (hfro x hx y hy hrel).trans ?_,
    fun c hc' => (hcl c hc').trans (hr M.m)⟩
  unfold rho
  exact Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_right (by have := hr M.m; linarith) (abs_nonneg _)

end Mono

/-! ## 3. At `qStar`: every `τ` gives the statements of `(Cs, 2)` -/

section Star
variable {P : DisorderLaw} {γ : ℝ}

/-- **At `qStar` the constants of `runConst_tau` have the rate of `Cs`**, for every `τ ∈ (0, 1]`:
`(ε^{(1 + κ_B)/τ})^{τ m} = (ε^{1 + κ_B})^m`. -/
theorem rate_tau_eq (hγ : (F3 P QUConst.qStar).InRange γ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {C : I1BRun.Consts} (hCb : C.Cbox = 2)
    (hbt : C.bt = min (1 / 6) (((F3 P QUConst.qStar).P γ).ε ^
      ((QUConst.qStar.δ + (F3 P QUConst.qStar).bp.κB) / τ))) (m : ℕ) :
    C.bt ^ (min 1 (2 * τ / C.Cbox) * (m : ℝ)) =
      (QUFin.Cs hγ).bt ^ (min 1 (2 / (QUFin.Cs hγ).Cbox) * (m : ℝ)) := by
  have hε := QXFinal.eps_X hγ
  have hκ := QPDRAe.κB_F3_nonneg P QUConst.qStar
  have hδ : QUConst.qStar.δ = 1 := rfl
  have hbs := QUFin.bs_eq hγ
  have hbs6 : ((F3 P QUConst.qStar).P γ).ε ^ (1 + (F3 P QUConst.qStar).bp.κB) ≤ 1 / 6 := by
    rw [← hbs]
    exact QUFin.bs_le P γ
  have hle : ((F3 P QUConst.qStar).P γ).ε ^ ((1 + (F3 P QUConst.qStar).bp.κB) / τ) ≤
      ((F3 P QUConst.qStar).P γ).ε ^ (1 + (F3 P QUConst.qStar).bp.κB) := by
    refine Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 ?_
    rw [le_div_iff₀ hτ0]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + (F3 P QUConst.qStar).bp.κB)
      (sub_nonneg.2 hτ1)]
  have hbt' : C.bt = ((F3 P QUConst.qStar).P γ).ε ^ ((1 + (F3 P QUConst.qStar).bp.κB) / τ) := by
    rw [hbt, hδ]
    exact min_eq_right (hle.trans hbs6)
  rw [hbt', hCb, QUFin.Cs_bt, QUFin.Cs_Cbox, hbs, show 2 * τ / 2 = τ by ring, min_eq_right hτ1,
    show (2 : ℝ) / 2 = 1 by norm_num, min_self, one_mul, QCBudArith.rate_eq hε.1 _ hτ0.ne',
    ← Real.rpow_mul hε.1.le]

/-- At `qStar`, `LateCoreBoxStmt` at the constants of `runConst_tau` IS the field's statement at `(Cs, 2)`. -/
theorem lateCoreBox_tau_iff (hγ : (F3 P QUConst.qStar).InRange γ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {C : I1BRun.Consts} (hCb : C.Cbox = 2)
    (hbt : C.bt = min (1 / 6) (((F3 P QUConst.qStar).P γ).ε ^
      ((QUConst.qStar.δ + (F3 P QUConst.qStar).bp.κB) / τ))) :
    QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ C (2 * τ) QUConst.qStar.CQ ↔
      QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Cs hγ) 2
        QUConst.qStar.CQ :=
  ⟨lateCoreBox_mono fun m => (rate_tau_eq hγ hτ0 hτ1 hCb hbt m).le,
    lateCoreBox_mono fun m => (rate_tau_eq hγ hτ0 hτ1 hCb hbt m).ge⟩

/-- At `qStar`, `FrozenCoreStmt` at the constants of `runConst_tau` IS `FrozenCoreStmt` at `(Cs, 2)`:
the choice of `τ` (hence of `b̃`, `β_B`, `d_*`) at fixed `δ` does not change the frozen statement. -/
theorem frozenCore_tau_iff (hγ : (F3 P QUConst.qStar).InRange γ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {C : I1BRun.Consts} (hCb : C.Cbox = 2)
    (hbt : C.bt = min (1 / 6) (((F3 P QUConst.qStar).P γ).ε ^
      ((QUConst.qStar.δ + (F3 P QUConst.qStar).bp.κB) / τ)))
    {Rt : Route (F3 P QUConst.qStar)} {Nf : SumFam} :
    FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt C (2 * τ) QUConst.qStar.CQ Nf ↔
      FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt (QUFin.Cs hγ) 2
        QUConst.qStar.CQ Nf :=
  ⟨frozenCore_mono fun m => (rate_tau_eq hγ hτ0 hτ1 hCb hbt m).le,
    frozenCore_mono fun m => (rate_tau_eq hγ hτ0 hτ1 hCb hbt m).ge⟩

/-- **The field `late_core` from the frozen statements of one route at ANY admissible run constants**
(`QUO2a.late_core_F3` is the case `C = Cs hγ`, `d_* = 2`). -/
theorem late_core_of_frozen_at (hγ : (F3 P QUConst.qStar).InRange γ) {C : I1BRun.Consts}
    {βB dstar : ℝ} (hK : QPDRL.RunConstStmt P QUConst.qStar γ C βB dstar)
    {Rt : Route (F3 P QUConst.qStar)} {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hg : GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt)
    (hf : FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt C dstar QUConst.qStar.CQ Nf)
    (hs : SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf)
    (he : EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Mf)
    (hp : ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf Mf Nf) :
    QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Cs hγ) 2
      QUConst.qStar.CQ :=
  QUFin.lateCoreBox_Cs_of hγ hK (lateCoreBox_of_frozen hg hf hs he hp)

end Star

/-! ## 4. The dimension factor and the R3 inequality at `F3` -/

theorem y26_le (ρ0 : ℝ≥0) : QPConstEx.y26 ρ0 ≤ (2 : ℝ) ^ (-(5 : ℝ)) := by
  have hE : QPConstEx.E26 ≤ 1 := by
    unfold QPConstEx.E26
    rw [Real.exp_le_one_iff]
    have h1 := QPConstEx.lamT_pos
    have h2 : (0 : ℝ) ≤ (QPConstEx.aT 1 : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hN : (0 : ℝ) ≤ (QPPre.Npre 40 : ℝ) := Nat.cast_nonneg _
  have hρ : (0 : ℝ) ≤ (ρ0 : ℝ) := ρ0.2
  have h2 : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by
    rw [Real.rpow_neg (by norm_num), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h2]
  unfold QPConstEx.y26
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hN hρ]

/-- The prefix cut alone gives `ε ≤ 2^{-10⁶}`: `e26 = y26^{1/κ}`, `κ = 5·10⁻⁶`, `y26 ≤ 1/44`. -/
theorem e26_le (ρ0 : ℝ≥0) : QPConstEx.e26 ρ0 ≤ (2 : ℝ) ^ (-(10 ^ 6 : ℝ)) := by
  unfold QPConstEx.e26
  have h1 : QPConstEx.y26 ρ0 ^ QPConstEx.κT⁻¹ ≤ ((2 : ℝ) ^ (-(5 : ℝ))) ^ QPConstEx.κT⁻¹ :=
    Real.rpow_le_rpow (QPConstEx.y26_pos ρ0).le (y26_le ρ0)
      (inv_nonneg.2 QPConstEx.κT_pos.le)
  have h2 : ((2 : ℝ) ^ (-(5 : ℝ))) ^ QPConstEx.κT⁻¹ = (2 : ℝ) ^ (-(10 ^ 6 : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    unfold QPConstEx.κT
    norm_num
  rw [h2] at h1
  exact h1

theorem eps_le_F3 (P : DisorderLaw) (q : Par) (hS : 0 < q.S) {γ : ℝ} (hγ : (F3 P q).InRange γ) :
    ((F3 P q).P γ).ε ≤ (2 : ℝ) ^ (-(10 ^ 6 : ℝ)) := by
  have hεe : QPConstEx.epsOf γ ≤ QPConstEx.e26 P.densityBound :=
    ((QPConstEx.eps_lt_x (QXFinal.FX_pos (εX3_pos P q hS)) hγ).trans_le (min_le_left _ _)).le
  exact hεe.trans (e26_le _)

/-- **The dimension factor at `F3`**: `2^{108 m} ≤ ε^{-(108/10⁶) m}` on the range of every `F3 P q`
(`|clip B| ≤ 216 m`, operator-norm factor `2^{|clip B|/2}`): `θ_N ≤ 1.08·10⁻⁴`. -/
theorem two_rpow_le_F3 (P : DisorderLaw) (q : Par) (hS : 0 < q.S) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {m : ℝ} (hm : 0 ≤ m) :
    (2 : ℝ) ^ (108 * m) ≤ ((F3 P q).P γ).ε ^ (-(108 / 10 ^ 6 * m)) :=
  QCBudArith.two_rpow_le (QXFinal.eps_X hγ).1 (by positivity) (eps_le_F3 P q hS hγ) hm

/-- **R3 closes at `F3 P q` as soon as the weight exponent is `u ≥ δ + 2κ_B + 108/10⁶`** (and `A ε^u ≤ 1`):
`A ε^{u(m+1)} · 2^{108 m} · ε^{-κ_B m} ≤ ε^{(δ + κ_B) m}` at every tag `m ≥ 0`. The left side is the frame
term of a frozen birth of tag `m` (mass of its readers `≤ ε^{u(m+1)}`, dimension factor, gap `ε^{κ_B m}`); the
right side is the core budget that `RunConstStmt` allows at `q.δ`. -/
theorem r3_closes_F3 (P : DisorderLaw) (q : Par) (hS : 0 < q.S) {γ : ℝ} (hγ : (F3 P q).InRange γ)
    {u A m : ℝ} (hu : q.δ + (F3 P q).bp.κB + ((F3 P q).bp.κB + 108 / 10 ^ 6) ≤ u) (hA0 : 0 ≤ A)
    (hA : A * ((F3 P q).P γ).ε ^ u ≤ 1) (hm : 0 ≤ m) :
    A * ((F3 P q).P γ).ε ^ (u * (m + 1)) * (2 : ℝ) ^ (108 * m) *
        ((F3 P q).P γ).ε ^ (-((F3 P q).bp.κB * m)) ≤
      ((F3 P q).P γ).ε ^ ((q.δ + (F3 P q).bp.κB) * m) := by
  have hε := QXFinal.eps_X hγ
  have h2 := two_rpow_le_F3 P q hS hγ hm
  have hc := QCBudArith.core_term_le (ε := ((F3 P q).P γ).ε) (u := u)
    (r := q.δ + (F3 P q).bp.κB) (lam := (F3 P q).bp.κB + 108 / 10 ^ 6) (A := A) (m := m)
    hε.1 hε.2 hu hA hm
  have e : ((F3 P q).P γ).ε ^ (-(((F3 P q).bp.κB + 108 / 10 ^ 6) * m)) =
      ((F3 P q).P γ).ε ^ (-(108 / 10 ^ 6 * m)) * ((F3 P q).P γ).ε ^ (-((F3 P q).bp.κB * m)) := by
    rw [← Real.rpow_add hε.1]
    congr 1
    ring
  rw [e] at hc
  refine le_trans ?_ hc
  have hX : 0 ≤ A * ((F3 P q).P γ).ε ^ (u * (m + 1)) :=
    mul_nonneg hA0 (Real.rpow_nonneg hε.1.le _)
  have hY : 0 ≤ ((F3 P q).P γ).ε ^ (-((F3 P q).bp.κB * m)) := Real.rpow_nonneg hε.1.le _
  calc A * ((F3 P q).P γ).ε ^ (u * (m + 1)) * (2 : ℝ) ^ (108 * m) *
        ((F3 P q).P γ).ε ^ (-((F3 P q).bp.κB * m))
      ≤ A * ((F3 P q).P γ).ε ^ (u * (m + 1)) * ((F3 P q).P γ).ε ^ (-(108 / 10 ^ 6 * m)) *
        ((F3 P q).P γ).ε ^ (-((F3 P q).bp.κB * m)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hX) hY
    _ = A * ((F3 P q).P γ).ε ^ (u * (m + 1)) *
        (((F3 P q).P γ).ε ^ (-(108 / 10 ^ 6 * m)) * ((F3 P q).P γ).ε ^ (-((F3 P q).bp.κB * m))) :=
        mul_assoc _ _ _

/-- **At `qStar` (`δ = 1`) the weight exponent `u = 2(1 + κ_B)` closes R3** (the exponent of `b̃` at `τ = 1/2`,
`β_B = 4(1 + κ_B)`, `d_* = 1`), with slack `1 − 108/10⁶` per unit tag. -/
theorem r3_qStar_half (P : DisorderLaw) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) {A m : ℝ}
    (hA0 : 0 ≤ A)
    (hA : A * ((F3 P QUConst.qStar).P γ).ε ^ (2 * (1 + (F3 P QUConst.qStar).bp.κB)) ≤ 1)
    (hm : 0 ≤ m) :
    A * ((F3 P QUConst.qStar).P γ).ε ^ (2 * (1 + (F3 P QUConst.qStar).bp.κB) * (m + 1)) *
        (2 : ℝ) ^ (108 * m) * ((F3 P QUConst.qStar).P γ).ε ^ (-((F3 P QUConst.qStar).bp.κB * m)) ≤
      ((F3 P QUConst.qStar).P γ).ε ^ ((QUConst.qStar.δ + (F3 P QUConst.qStar).bp.κB) * m) := by
  refine r3_closes_F3 P QUConst.qStar (QUConst.condQ_qStar P).S_pos hγ ?_ hA0 hA hm
  have hδ : QUConst.qStar.δ = 1 := rfl
  have hκ := QPDRAe.κB_F3_nonneg P QUConst.qStar
  rw [hδ]
  norm_num
  linarith

/-- **With weights and rate on ONE base the R3 inequality fails at all large tags**, for every prefactor
`A > 0`, without the dimension factor and without `1/τ₀`: at `u = δ + κ_B` (the case `C = Cs`, `τ = 1`, where the
only bound on the weights is `b̃^p` with the `b̃` of the rate), `ε^{(δ + κ_B) m} < A ε^{(δ + κ_B)(m+1)} ε^{-κ_B m}`
for all `m` beyond some `M0`. -/
theorem r3_fails_one_base (P : DisorderLaw) (q : Par) (hS : 0 < q.S) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) {A : ℝ} (hA : 0 < A) :
    ∃ M0 : ℝ, ∀ m : ℝ, M0 < m →
      ((F3 P q).P γ).ε ^ ((q.δ + (F3 P q).bp.κB) * m) <
        A * ((F3 P q).P γ).ε ^ ((q.δ + (F3 P q).bp.κB) * (m + 1)) *
          ((F3 P q).P γ).ε ^ (-((F3 P q).bp.κB * m)) := by
  have hε := QXFinal.eps_X hγ
  have hε1 : ((F3 P q).P γ).ε < 1 :=
    (eps_le_F3 P q hS hγ).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hκ : (0 : ℝ) < (F3 P q).bp.κB := QPConstEx.κBT_pos
  exact QCBudArith.core_term_gt hε.1 hε1 hA (by linarith)

/-! ## 5. The record with another `δ` -/

/-- `qStar` with `δ := d`. -/
def qD (d : ℝ) : Par := ⟨QPConstEx.fpT, 1, 20, 20000, 50000, 70000, d, 254873⟩

theorem qD_one : qD 1 = QUConst.qStar := rfl

/-- **Every condition of `QUConst.CondQ` holds at `qD d` for `d > 0`.** Only `δ_pos` reads `δ`; `CQ_ge` reads
`cQneed (F3 P q)`, which is `1784109/7` at every `q` (`QUConst.cQneed_F3`). -/
theorem condQ_qD (P : DisorderLaw) {d : ℝ} (hd : 0 < d) : QUConst.CondQ P (qD d) where
  S_pos := by show (0 : ℝ) < 1; norm_num
  δ_pos := hd
  CQ_ge := by
    rw [QUConst.cQneed_F3]
    show (1784109 / 7 : ℝ) ≤ ((254873 : ℝ≥0) : ℝ)
    push_cast
    norm_num
  flow_nonneg := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [qD]
  asm_row := QPBXFlow.row_new
  flow_eq := ⟨rfl, rfl, rfl⟩
  ϑ_meas := QUGaugeMeas.fpT_borel.2.2
  cut_meas := ⟨QUGaugeMeas.fpT_borel.1, QUGaugeMeas.fpT_borel.2.1⟩

/-- `QPDRA.eDR` decreases with `δ`. -/
theorem eDR_mono {δ δ' CQ : ℝ} (hδ' : 0 < δ') (h : δ' ≤ δ) (hC : 0 ≤ CQ) :
    QPDRA.eDR δ' CQ ≤ QPDRA.eDR δ CQ :=
  QCBudArith.eDR_mono hδ' h hC

/-- **The cut at `qD d`, `0 < d ≤ 1`, is at most the cut at `qStar`**: only the component `eDR d C_Q` of
`εX3` moves (`EencOf`, `εAll`, `eI3` do not read `δ`). -/
theorem εX3_qD_le (P : DisorderLaw) {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    εX3 P (qD d) ≤ εX3 P QUConst.qStar := by
  show min (min (QPConstEx.eIIof P.densityBound (EencOf QUConst.qStar))
        (QPConstExRate.εAll P.densityBound 1 QPCI.Reg.CremX))
      (min (eI3 P) (QPDRA.eDR d ((254873 : ℝ≥0) : ℝ))) ≤
    min (min (QPConstEx.eIIof P.densityBound (EencOf QUConst.qStar))
        (QPConstExRate.εAll P.densityBound 1 QPCI.Reg.CremX))
      (min (eI3 P) (QPDRA.eDR 1 ((254873 : ℝ≥0) : ℝ)))
  exact min_le_min le_rfl (min_le_min le_rfl (eDR_mono hd0 hd1 (NNReal.coe_nonneg _)))

/-- **The range at `qD d`, `0 < d ≤ 1`, lies in the range at `qStar`.** -/
theorem inRange_qD (P : DisorderLaw) {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {γ : ℝ}
    (h : (F3 P (qD d)).InRange γ) : (F3 P QUConst.qStar).InRange γ := by
  have hpos : 0 < εX3 P (qD d) := εX3_pos P (qD d) (by show (0 : ℝ) < 1; norm_num)
  refine ⟨h.1, lt_of_lt_of_le h.2 ?_⟩
  show min (QPConstEx.γbT P.densityBound)
      (min (QPConstEx.e26 P.densityBound) (εX3 P (qD d)) ^ (162 : ℝ)) ≤
    min (QPConstEx.γbT P.densityBound)
      (min (QPConstEx.e26 P.densityBound) (εX3 P QUConst.qStar) ^ (162 : ℝ))
  exact min_le_min_left _
    (Real.rpow_le_rpow (QXFinal.FX_pos hpos).le (min_le_min_left _ (εX3_qD_le P hd0 hd1))
      (by norm_num))

/-! ## 6. What the frozen statements assert together about the frames -/

section FrameVar
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The joint content of P4's closure, P5, P6, P7 at a core row.** At every witnessed later-clock row with
no changed free site, for the `CoreM4` data `M` of `FrozenCoreStmt`: between the gauge frames `π x y` and the
base frames `π x x`, the row value at `y` moves by at most `b̃^{τ M.m}` per unit of each coordinate of `M.S`,
for ALL the frozen births together (the births nested in the row's core included):
`|Φ y (π x y) − Φ y (π x x)| ≤ Σ_{c ∈ M.S} b̃^{τ M.m} |x_c − y_c|`. -/
theorem frameVar_of_frozen {Rt : Route F} {C : I1BRun.Consts} {dstar CQ : ℝ} {Jf : WtFam}
    {Mf : EndFam} {Nf : SumFam} (hf : FrozenCoreStmt F par' γ Rt C dstar CQ Nf)
    (hs : SensStmt F par' γ Rt Jf) (he : EndStmt F par' γ Rt Mf)
    (hp : ProdStmt F par' γ Rt Jf Mf Nf) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    (hr : (rowBase'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e ≠ 0)
    (hno : ∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d) :
    ∃ M : QUDRBirth.CoreM4 F γ e n (Dr'' F par' γ L e n r),
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        Rel (Ar (F.n γ).τ0 e r.1) M.S x y →
        |PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r x y) -
            PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r x x)| ≤
          rho M.S (fun _ => C.bt ^ (min 1 (dstar / C.Cbox) * M.m)) x y := by
  obtain ⟨M, -, -, hcl⟩ := hf L e n r hr h0 hno
  refine ⟨M, fun x hx y hy hrel => ?_⟩
  obtain ⟨hJ0, hsens⟩ := hs L e n r hr h0
  refine (hsens M.S x hx y hy hrel).trans ?_
  show (∑ b ∈ Ix F Rt L e r, Jf L e n r b y *
      dist (piRt F par' γ Rt L e n r x y b) (piRt F par' γ Rt L e n r x x b)) ≤
    ∑ c ∈ M.S, C.bt ^ (min 1 (dstar / C.Cbox) * M.m) * |x c - y c|
  calc (∑ b ∈ Ix F Rt L e r, Jf L e n r b y *
        dist (piRt F par' γ Rt L e n r x y b) (piRt F par' γ Rt L e n r x x b))
      ≤ ∑ b ∈ Ix F Rt L e r, Jf L e n r b y * rho M.S (Mf L e n r b y) x y :=
        Finset.sum_le_sum fun b hb =>
          mul_le_mul_of_nonneg_left (he L e n r hr h0 M.S x hx y hy hrel b hb) (hJ0 b hb y hy)
    _ = ∑ c ∈ M.S, (∑ b ∈ Ix F Rt L e r, Jf L e n r b y * Mf L e n r b y c) * |x c - y c| := by
        unfold rho
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    _ ≤ ∑ c ∈ M.S, C.bt ^ (min 1 (dstar / C.Cbox) * M.m) * |x c - y c| :=
        Finset.sum_le_sum fun c hc =>
          mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum fun b hb => hp L e n r hr h0 b hb y hy c).trans (hcl c hc))
            (abs_nonneg _)

/-- **Conditional refutation of the frozen statements of a route.** If at ONE witnessed later-clock core row,
for every `CoreM4` datum `M`, some pair of `Dr''` line-connected along `M.S` has a frame variation of the row
value above `Σ_{c ∈ M.S} b̃^{τ M.m} |x_c − y_c|`, then `FrozenCoreStmt`, `SensStmt`, `EndStmt`, `ProdStmt` do not
hold together, for ANY weights `J`, moduli `M`, products `N`. -/
theorem not_frozen_of_frameVar {Rt : Route F} {C : I1BRun.Consts} {dstar CQ : ℝ} {L : ℕ}
    {e : CD.Key} {n : ℕ} {r : RowKey''} (hr : (rowBase'' F par' γ L e n r).Nonempty)
    (h0 : jOf F.par e ≠ 0) (hno : ∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d)
    (hbad : ∀ M : QUDRBirth.CoreM4 F γ e n (Dr'' F par' γ L e n r),
      ∃ x ∈ Dr'' F par' γ L e n r, ∃ y ∈ Dr'' F par' γ L e n r,
        Rel (Ar (F.n γ).τ0 e r.1) M.S x y ∧
        rho M.S (fun _ => C.bt ^ (min 1 (dstar / C.Cbox) * M.m)) x y <
          |PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r x y) -
            PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r x x)|)
    (Jf : WtFam) (Mf : EndFam) (Nf : SumFam) :
    ¬ (FrozenCoreStmt F par' γ Rt C dstar CQ Nf ∧ SensStmt F par' γ Rt Jf ∧
      EndStmt F par' γ Rt Mf ∧ ProdStmt F par' γ Rt Jf Mf Nf) := by
  rintro ⟨hf, hs, he, hp⟩
  obtain ⟨M, hM⟩ := frameVar_of_frozen hf hs he hp hr h0 hno
  obtain ⟨x, hx, y, hy, hrel, hlt⟩ := hbad M
  exact absurd (hM x hx y hy hrel) (not_le.2 hlt)

end FrameVar

/-! ## 7. The run's own base at `F3` -/

/-- **`Γ = ε^{161}` at every `F3 P q`** (`PX.Params.Γ = ε^{B − 1}`, `B = 162` in `QPConstEx.PT`): the base of
the run's norm invariant `PX.J6` (`‖op‖ ≤ weight · Γ^grade`). -/
theorem Gamma_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) :
    ((F3 P q).P γ).Γ = ((F3 P q).P γ).ε ^ (161 : ℝ) := by
  show (QPConstEx.PT (QPConstEx.epsOf γ)).ε ^ ((162 : ℝ) - 1) =
    (QPConstEx.PT (QPConstEx.epsOf γ)).ε ^ (161 : ℝ)
  norm_num

/-! ## 8. The cut of DR is implied by the prefix cut: `δ` is free in `[1/40000, ∞)` at the SAME family -/

/-- The prefix cut is below DR's cut for every `δ ≥ 1/40000`: `2^{-10⁶} ≤ eDR δ 254873`
(`exp(-1/δ) ≥ e^{-40000}`, `(15·254873 + 1)^{-1/δ} ≥ 2^{-22·40000}`). -/
theorem two_le_eDR {δ : ℝ} (hδ : 1 / 40000 ≤ δ) :
    (2 : ℝ) ^ (-(10 ^ 6 : ℝ)) ≤ QPDRA.eDR δ ((254873 : ℝ≥0) : ℝ) := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) hδ
  have hinv : 1 / δ ≤ 40000 := by
    rw [div_le_iff₀ hδ0]
    linarith
  unfold QPDRA.eDR
  refine le_min ?_ ?_
  · rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have h2 := Real.log_two_gt_d9
    nlinarith
  · have hb : (2 : ℝ) ^ (-(22 : ℝ)) ≤ (15 * ((254873 : ℝ≥0) : ℝ) + 1)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      push_cast
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      norm_num
    have h1 : ((2 : ℝ) ^ (-(22 : ℝ))) ^ (1 / δ) ≤
        (15 * ((254873 : ℝ≥0) : ℝ) + 1)⁻¹ ^ (1 / δ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hb (one_div_nonneg.mpr hδ0.le)
    have h2 : ((2 : ℝ) ^ (-(22 : ℝ))) ^ (1 / δ) = (2 : ℝ) ^ (-(22 : ℝ) * (1 / δ)) := by
      rw [← Real.rpow_mul (by norm_num)]
    have h3 : (2 : ℝ) ^ (-(10 ^ 6 : ℝ)) ≤ (2 : ℝ) ^ (-(22 : ℝ) * (1 / δ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    rw [h2] at h1
    exact h3.trans h1

/-- On the range of every `F3 P q`, `ε ≤ eDR δ 254873` for EVERY `δ ≥ 1/40000`, whatever `q.δ` is. -/
theorem eps_le_eDR (P : DisorderLaw) (q : Par) (hS : 0 < q.S) {γ : ℝ} (hγ : (F3 P q).InRange γ)
    {δ : ℝ} (hδ : 1 / 40000 ≤ δ) :
    ((F3 P q).P γ).ε ≤ QPDRA.eDR δ ((254873 : ℝ≥0) : ℝ) :=
  (eps_le_F3 P q hS hγ).trans (two_le_eDR hδ)

/-- **The field `dr` at `qStar` from the late core rows at ANY run constants with
`δ' = β_B τ/2 − κ_B ≥ 1/40000`** (no equation `δ' = qStar.δ`, no change of the parameter record or of the
family): `QUFin.dr_now` with `RunConstStmt` replaced by the conditions of `QPDRA.drConsts_of_cut`, whose cut
`ε ≤ eDR δ' C_Q` follows from the prefix cut `e26`. The rate asked of the core rows drops from
`3 ε^{(1 + κ_B) m}` to `3 ε^{(δ' + κ_B) m}`. -/
theorem dr_now_delta {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    {C : I1BRun.Consts} {βB dstar : ℝ} (hbt0 : 0 < C.bt) (hbt6 : C.bt ≤ 1 / 6)
    (hbtε : C.bt ≤ ((F3 P QUConst.qStar).P γ).ε ^ (βB / 2)) (hd : 0 ≤ dstar)
    (hδ : 1 / 40000 ≤ βB * min 1 (dstar / C.Cbox) / 2 - (F3 P QUConst.qStar).bp.κB)
    (hext : QPDRL.ExtLateStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (hfree : QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (hcore : QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ C dstar
      QUConst.qStar.CQ) :
    QPRLK.DRT1Hyp'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 := by
  have hε := QXFinal.eps_X hγ
  have hcut : ((F3 P QUConst.qStar).P γ).ε ≤
      QPDRA.eDR (βB * min 1 (dstar / C.Cbox) / 2 - (F3 P QUConst.qStar).bp.κB)
        (QUConst.qStar.CQ : ℝ) :=
    eps_le_eDR P QUConst.qStar (QUConst.condQ_qStar P).S_pos hγ hδ
  have hC : DRConsts C ((F3 P QUConst.qStar).P γ).ε βB dstar (QUConst.qStar.CQ : ℝ)
      (F3 P QUConst.qStar).bp.κB :=
    QPDRA.drConsts_of_cut hbt0 hbt6 hbtε hε.1 hd (NNReal.coe_nonneg _)
      (lt_of_lt_of_le (by norm_num) hδ) hcut
  exact QUJetLab.dr_F3_of_late hγ
    (QUAudDR.late_rows_ex hC hext hfree
      (QUFin.lateCore_of_box (QUConst.condQ_qStar P).CQ_ge hcore))

theorem min_absorb {E Y c D : ℝ} (h : E ≤ D) : min E (min Y (min c D)) = min E (min Y c) := by
  apply le_antisymm
  · exact le_min (min_le_left _ _)
      (le_min ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  · exact le_min (min_le_left _ _)
      (le_min ((min_le_right _ _).trans (min_le_left _ _))
        (le_min ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans h)))

/-- **The family does not depend on `δ ≥ 1/40000`**: `F3 P (qD d) = F3 P qStar` as rule families. The cut of
`FX` is `min (e26) (εX3)`, and the component `eDR d C_Q` of `εX3` is above `e26`. So every theorem stated at
`F3 P qStar` holds verbatim at `F3 P (qD d)` (rewrite with this equality; `par1`, `C_Q`, `T3`, `cBX` do not
read `δ`). -/
theorem F3_qD_eq (P : DisorderLaw) {d : ℝ} (hd : 1 / 40000 ≤ d) :
    F3 P (qD d) = F3 P QUConst.qStar := by
  have key : ∀ δ : ℝ, 1 / 40000 ≤ δ →
      min (QPConstEx.e26 P.densityBound)
        (min (min (QPConstEx.eIIof P.densityBound (EencOf QUConst.qStar))
            (QPConstExRate.εAll P.densityBound 1 QPCI.Reg.CremX))
          (min (eI3 P) (QPDRA.eDR δ ((254873 : ℝ≥0) : ℝ)))) =
      min (QPConstEx.e26 P.densityBound)
        (min (min (QPConstEx.eIIof P.densityBound (EencOf QUConst.qStar))
            (QPConstExRate.εAll P.densityBound 1 QPCI.Reg.CremX)) (eI3 P)) :=
    fun δ hδ => min_absorb ((e26_le _).trans (two_le_eDR hδ))
  have e1 : min (QPConstEx.e26 P.densityBound) (εX3 P (qD d)) =
      min (QPConstEx.e26 P.densityBound) (εX3 P QUConst.qStar) :=
    (key d hd).trans (key 1 (by norm_num)).symm
  show QPConstEx.FTc P.densityBound (min (QPConstEx.e26 P.densityBound) (εX3 P (qD d))) =
    QPConstEx.FTc P.densityBound (min (QPConstEx.e26 P.densityBound) (εX3 P QUConst.qStar))
  rw [e1]

end QCBud

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QCBud
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPT1Price QPDRA QPDRAe QPRLK QPDRA2 ImbrieModel.SLPolar QUO2a QXFinal3

theorem eps_le_F3g (P : DisorderLaw) (q : Par) (hS : 0 < q.S) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) :
    ((F3g Crec P q).P γ).ε ≤ (2 : ℝ) ^ (-(10 ^ 6 : ℝ)) := by
  have hεe : QPConstEx.epsOf γ ≤ QPConstEx.e26 P.densityBound :=
    ((QPConstEx.eps_lt_x (QXFinal.FX_pos (εX3g_pos (C := Crec) P q hS)) hγ).trans_le (min_le_left _ _)).le
  exact hεe.trans (e26_le _)

theorem eps_le_eDRg (P : DisorderLaw) (q : Par) (hS : 0 < q.S) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    {δ : ℝ} (hδ : 1 / 40000 ≤ δ) :
    ((F3g Crec P q).P γ).ε ≤ QPDRA.eDR δ ((254873 : ℝ≥0) : ℝ) :=
  (eps_le_F3g P q hS hγ).trans (two_le_eDR hδ)

end QCBud
