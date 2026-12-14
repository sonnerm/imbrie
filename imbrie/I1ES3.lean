import imbrie.I1EShell
import imbrie.I1BRun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# I1ES3: (S3) of IB 2.4 as a theorem, and the clause `gen_S3` of `I1BRun.Run` derived

Round of 2026-12-07, worker B2 (stage B2-1). Source at the tip: `imbrie/i1_bounds.md` (IB) §1 l.62–67
(the constants of the cut-off), §2.2 l.251–271 (the six kinds of pure shells, Definition S), (2.2)
l.273–290, §2.4 (S3) l.381–396 with (N1) l.386; the interface `imbrie/I1BRun.lean` (worker B1),
field `gen_S3` (l.383–388), which `imbrie/I1B_log.md` §3 F3 records as TAKEN.

* `splx0`, `splx1`, `splx2`: the Hermite–Genocchi simplices `Δ_0`, `Δ_1`, `Δ_2` with Lebesgue measure,
  volumes `1`, `1`, `1/2` (`splx2` up to its boundary, a null set).
* `Kind` (the six kinds `base`, `oneL`, `oneR`, `mixD`, `mixBC`, `mixBE` of IB l.253–258): the order `q`
  of the divided difference, the simplex, the number of lifts in each increment (`2`, or `4` for
  `m_j`). `Ksh K = max(c_0, 8c_1, 8c_2)`, **`N1 K Cχ`**: `Cχ ≥ max(Ksh, 16c_2, 16c_3, k_1, 8k_2, 8k_3)`.
* `bnd_le`: the bound of `I1EShell.slopeLE_shellF` collected into IB's form.
* **`S3`** (IB's (S3), any kind): for the shell `A = antisym Q̂[𝔎_t(Ŵ)]` of a kind with connectors
  `C_1, C_2` (an absent one counts `‖C‖ = 1`, `∂C = 0`), at a point where `A` is differentiable:
  `‖∂A‖ ≤ C_χδ^{−r}{‖∂W‖∏‖C_i‖ + ‖W‖Σ_i‖∂C_i‖∏_{j≠i}‖C_j‖ + ‖W‖∏‖C_i‖(δ^{−1}max‖∂E_*‖ + δ^{−1}|∂δ| + ‖∂ϱ̂‖₁)}`,
  `r = q + 1`, under (N1). **(S3) holds as IB states it** (the counts of IB l.388–396 are confirmed
  term by term, see `Kind.coef_le`); the slope form `S3_slope` holds at every point, without
  differentiability of `A`.
* `GenRep D K m w c₁ c₂`: the generator `m` of a run (`I1BRun.Data`) is given by (2.2): its uncapped
  shell `shA m` is `shellF` of one kind with the window `δ(x)` (`shδ`, `shδ'`), the lifted references
  `E_j(x)` (`‖∂E_j‖ ≤ shdE`), the increments of the connectors `c₁`, `c₂` (lifts of `val c`), the state
  `ϱ̂(x)` of the copies (`‖∂ϱ̂‖₁ ≤ shdρ`) and the principal `val w`.
* **`gen_S3_of_rep`**: such a generator satisfies the clause `gen_S3` of `I1BRun.Run` verbatim; so a run
  whose generators are given by (2.2) need not assume (S3) (`gen_S3_field`).
-/

set_option autoImplicit false

noncomputable section

namespace I1ES3

open Filter Matrix MeasureTheory Set I1EShell
open scoped Matrix.Norms.L2Operator

/-! ## 1. The Hermite–Genocchi simplices -/

/-- `Δ_0`: one point. -/
def splx0 : I1EDD.Splx where
  P := Unit
  ν := Measure.dirac ()
  lam := fun j _ => if j = 0 then 1 else 0
  meas := fun _ => measurable_const
  nonneg := Eventually.of_forall fun _ j => by split_ifs <;> norm_num
  sum_one := Eventually.of_forall fun _ => by simp

theorem splx0_vol : splx0.vol = 1 := by
  show (Measure.dirac ()).real Set.univ = 1
  rw [measureReal_def, measure_univ, ENNReal.toReal_one]

/-- The barycentric weights of `Δ_1 = [0, 1]`: `(1 − s, s, 0)`. -/
def lam1 (j : Fin 3) (s : ℝ) : ℝ := if j = 0 then 1 - s else if j = 1 then s else 0

theorem lam1_meas (j : Fin 3) : Measurable (lam1 j) := by
  unfold lam1
  split_ifs <;> fun_prop

/-- `Δ_1 = [0, 1]` with Lebesgue measure. -/
def splx1 : I1EDD.Splx where
  P := ℝ
  ν := volume.restrict (Icc 0 1)
  fin := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  lam := lam1
  meas := lam1_meas
  nonneg := (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs j => by
    fin_cases j <;> simp [lam1] <;> linarith [hs.1, hs.2])
  sum_one := Eventually.of_forall fun s => by simp [lam1, Fin.sum_univ_three]

theorem splx1_vol : splx1.vol = 1 := by
  show (volume.restrict (Icc (0 : ℝ) 1)).real Set.univ = 1
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-- The triangle `{(s, t) : 0 ≤ s ≤ 1, 0 < t < 1 − s}` (`Δ_2` up to its boundary). -/
def T2 : Set (ℝ × ℝ) := regionBetween (fun _ => 0) (fun s => 1 - s) (Icc 0 1)

theorem T2_meas : MeasurableSet T2 :=
  measurableSet_regionBetween measurable_const (by fun_prop) measurableSet_Icc

theorem volume_T2 : volume T2 = ENNReal.ofReal (1 / 2) := by
  have h := volume_regionBetween_eq_integral (μ := (volume : Measure ℝ))
    (f := fun _ => (0 : ℝ)) (g := fun s => 1 - s) (s := Icc 0 1)
    (continuous_const.integrableOn_Icc)
    ((by fun_prop : Continuous fun s : ℝ => 1 - s).integrableOn_Icc)
    measurableSet_Icc (fun x hx => by linarith [hx.2])
  have hv : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := rfl
  rw [T2, hv, h]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [Pi.sub_apply, sub_zero]
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]
  norm_num

/-- The barycentric weights of `Δ_2`: `(1 − s − t, s, t)`. -/
def lam2 (j : Fin 3) (p : ℝ × ℝ) : ℝ := if j = 0 then 1 - p.1 - p.2 else if j = 1 then p.1 else p.2

theorem lam2_meas (j : Fin 3) : Measurable (lam2 j) := by
  unfold lam2
  split_ifs <;> fun_prop

/-- `Δ_2` with Lebesgue measure. -/
def splx2 : I1EDD.Splx where
  P := ℝ × ℝ
  ν := volume.restrict T2
  fin := isFiniteMeasure_restrict.2 (by rw [volume_T2]; exact ENNReal.ofReal_ne_top)
  lam := lam2
  meas := lam2_meas
  nonneg := (ae_restrict_iff' T2_meas).2 (Eventually.of_forall fun p hp j => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    fin_cases j <;> simp [lam2] <;> linarith)
  sum_one := Eventually.of_forall fun p => by simp [lam2, Fin.sum_univ_three]; ring

theorem splx2_vol : splx2.vol = 1 / 2 := by
  show (volume.restrict T2).real Set.univ = 1 / 2
  rw [measureReal_def, Measure.restrict_apply_univ, volume_T2, ENNReal.toReal_ofReal (by norm_num)]

/-! ## 2. The six kinds and (N1) -/

/-- The six kinds of shells (IB l.253–258). -/
inductive Kind
  | base | oneL | oneR | mixD | mixBC | mixBE
  deriving DecidableEq

namespace Kind

/-- The order of the divided difference (`r_t = q + 1`). -/
def q : Kind → ℕ
  | base => 0
  | oneL => 1
  | oneR => 1
  | mixD => 1
  | mixBC => 2
  | mixBE => 2

def splx : Kind → I1EDD.Splx
  | base => splx0
  | oneL => splx1
  | oneR => splx1
  | mixD => splx1
  | mixBC => splx2
  | mixBE => splx2

/-- Whether the first and the second connector slot are used. -/
def has1 : Kind → Bool
  | base => false
  | _ => true

def has2 : Kind → Bool
  | mixBC => true
  | mixBE => true
  | _ => false

/-- The number of lifts in the first and the second increment (`e_j, b_j, c_j`: 2; `m_j`: 4). -/
def L1 : Kind → ℕ
  | base => 0
  | mixD => 4
  | _ => 2

def L2 : Kind → ℕ
  | mixBC => 2
  | mixBE => 2
  | _ => 0

/-- `Π_{slots used} 2L_i` (`ad` of an increment of `L` lifts has norm `≤ 2L‖C‖`). -/
def Λ : Kind → ℝ
  | base => 1
  | oneL => 4
  | oneR => 4
  | mixD => 8
  | mixBC => 16
  | mixBE => 16

theorem q_le (κ : Kind) : κ.q ≤ 2 := by cases κ <;> simp [q]

end Kind

/-- `Ksh(χ) = max(c_0, 8c_1, 8c_2)` (IB l.67). -/
def Ksh (K : I1EKer.Kern) : ℝ := max (K.c 0) (max (8 * K.c 1) (8 * K.c 2))

/-- **(N1)** (IB l.386): `C_χ ≥ max(Ksh(χ), 16c_2, 16c_3, k_1, 8k_2, 8k_3)`. -/
def N1 (K : I1EKer.Kern) (Cχ : ℝ) : Prop :=
  max (Ksh K) (max (16 * K.c 2) (max (16 * K.c 3) (max (K.kd 1) (max (8 * K.kd 2) (8 * K.kd 3)))))
    ≤ Cχ

/-- The counts of IB l.388–396, kind by kind: the constants of (a), (d) (`c_q`), of (b) (`2c_{q+1}`)
and of (c) (`k_{q+1}`), times `vol(Δ_q)·Π2L_i`, are dominated by (N1). -/
theorem Kind.coef_le (K : I1EKer.Kern) {Cχ : ℝ} (hN : N1 K Cχ) (κ : Kind) :
    κ.splx.vol * κ.Λ * K.c κ.q ≤ Cχ ∧ κ.splx.vol * κ.Λ * (2 * K.c (κ.q + 1)) ≤ Cχ ∧
      κ.splx.vol * κ.Λ * K.kd (κ.q + 1) ≤ Cχ := by
  unfold N1 Ksh at hN
  have c1 := K.c_nonneg 1
  have c2 := K.c_nonneg 2
  have k2 := K.kd_nonneg 2
  have k3 := K.kd_nonneg 3
  simp only [max_le_iff] at hN
  obtain ⟨⟨h0, h1, h2⟩, h3, h4, h5, h6, h7⟩ := hN
  cases κ <;>
    simp only [Kind.splx, Kind.Λ, Kind.q, splx0_vol, splx1_vol, splx2_vol] <;>
    refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> linarith

/-! ## 3. The bound collected into IB's form -/

theorem bnd_le (K : I1EKer.Kern) (S : I1EDD.Splx) (q : ℕ) {δ₀ P D sW nW dρ dE dδ Λ cn cd Cχ : ℝ}
    (hδ : 0 < δ₀) (hP : P ≤ Λ * cn) (hD : D ≤ Λ * cd) (hcn : 0 ≤ cn) (hcd : 0 ≤ cd)
    (hsW : 0 ≤ sW) (hnW : 0 ≤ nW) (hdρ : 0 ≤ dρ) (hdE : 0 ≤ dE) (hdδ : 0 ≤ dδ)
    (h1 : S.vol * Λ * K.c q ≤ Cχ) (h2 : S.vol * Λ * (2 * K.c (q + 1)) ≤ Cχ)
    (h3 : S.vol * Λ * K.kd (q + 1) ≤ Cχ) :
    bnd K S q δ₀ P D sW nW dρ dE dδ ≤
      Cχ * δ₀⁻¹ ^ (q + 1) * (sW * cn + nW * cd + nW * cn * (δ₀⁻¹ * dE + δ₀⁻¹ * dδ + dρ)) := by
  have hvol := S.vol_nonneg
  have hcq := K.c_nonneg q
  have hcq1 := K.c_nonneg (q + 1)
  have hkd := K.kd_nonneg (q + 1)
  have hi : 0 ≤ δ₀⁻¹ := inv_nonneg.2 hδ.le
  set i := δ₀⁻¹ ^ (q + 1) with hidef
  have hi0 : 0 ≤ i := pow_nonneg hi _
  have e1 : (δ₀ ^ (q + 1))⁻¹ = i := by rw [hidef, inv_pow]
  have e2 : (δ₀ ^ (q + 2))⁻¹ = i * δ₀⁻¹ := by rw [hidef, ← inv_pow, pow_succ]
  unfold bnd
  rw [e1, e2]
  have hA : P * sW + D * nW + P * nW * dρ ≤ Λ * (cn * sW + cd * nW + cn * nW * dρ) := by
    have h1a := mul_le_mul_of_nonneg_right hP hsW
    have h2a := mul_le_mul_of_nonneg_right hD hnW
    have h3a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hnW) hdρ
    have hexp : Λ * (cn * sW + cd * nW + cn * nW * dρ) =
        Λ * cn * sW + Λ * cd * nW + Λ * cn * nW * dρ := by ring
    linarith only [h1a, h2a, h3a, hexp]
  have hB : P * nW ≤ Λ * cn * nW := mul_le_mul_of_nonneg_right hP hnW
  have hX0 : 0 ≤ cn * sW + cd * nW + cn * nW * dρ := by positivity
  have hY0 : 0 ≤ i * δ₀⁻¹ * (2 * K.c (q + 1) * dE + K.kd (q + 1) * dδ) := by positivity
  calc S.vol * (i * K.c q * (P * sW + D * nW + P * nW * dρ) +
        P * nW * (i * δ₀⁻¹ * (2 * K.c (q + 1) * dE + K.kd (q + 1) * dδ)))
      ≤ S.vol * (i * K.c q * (Λ * (cn * sW + cd * nW + cn * nW * dρ)) +
        Λ * cn * nW * (i * δ₀⁻¹ * (2 * K.c (q + 1) * dE + K.kd (q + 1) * dδ))) := by
        gcongr
    _ = i * ((S.vol * Λ * K.c q) * (cn * sW + cd * nW + cn * nW * dρ) +
        cn * nW * ((S.vol * Λ * (2 * K.c (q + 1))) * (δ₀⁻¹ * dE) +
          (S.vol * Λ * K.kd (q + 1)) * (δ₀⁻¹ * dδ))) := by ring
    _ ≤ i * (Cχ * (cn * sW + cd * nW + cn * nW * dρ) +
        cn * nW * (Cχ * (δ₀⁻¹ * dE) + Cχ * (δ₀⁻¹ * dδ))) := by
        have := mul_nonneg hi hdE
        have := mul_nonneg hi hdδ
        gcongr
    _ = Cχ * i * (sW * cn + nW * cd + nW * cn * (δ₀⁻¹ * dE + δ₀⁻¹ * dδ + dρ)) := by ring

/-! ## 4. (S3) for every kind -/

section Kinds

variable {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

/-- An increment slot: `L` lifts `ι_{U_a}` with coefficients `|s_a| ≤ 1`. -/
structure Slot (n c : Type) [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c] (L : ℕ) where
  s : Fin L → ℂ
  U : Fin L → Matrix (n × c) (n × c) ℂ
  hs : ∀ a, ‖s a‖ ≤ 1
  hU : ∀ a, U a ∈ unitaryGroup (n × c) ℂ

/-- The increment of a present connector `C`, with its slope bound `L‖∂C‖`. -/
def slotP {L : ℕ} (sl : Slot n c L) (C : Option (ℝ → Matrix n n ℂ)) (dC : ℝ) :
    List ((ℝ → Matrix (n × c) (n × c) ℂ) × ℝ) :=
  (C.map fun C => ((fun x => incr sl.s sl.U (C x)), (L : ℝ) * dC)).toList

/-- `‖C‖` of an optional connector at `x₀` (absent: `1`). -/
def cnO (x₀ : ℝ) (C : Option (ℝ → Matrix n n ℂ)) : ℝ := C.elim 1 fun C => ‖C x₀‖

/-- `‖∂C‖` of an optional connector (absent: `0`). -/
def cdO (C : Option (ℝ → Matrix n n ℂ)) (dC : ℝ) : ℝ := C.elim 0 fun _ => dC

theorem slot_facts {L : ℕ} (sl : Slot n c L) {f : ℝ → Matrix n n ℂ} {f' : Matrix n n ℂ} {x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) :
    I1BCalc.SlopeLE (fun x => incr sl.s sl.U (f x)) x₀ ((L : ℝ) * ‖f'‖) ∧ 0 ≤ (L : ℝ) * ‖f'‖ ∧
      ‖incr sl.s sl.U (f x₀)‖ ≤ L * ‖f x₀‖ :=
  ⟨slopeLE_incr sl.hs sl.hU (I1BCalc.slopeLE_of_hasDerivAt hf), by positivity,
    norm_incr_le sl.hs sl.hU _⟩

theorem key1 {L : ℕ} (sl : Slot n c L) {f : ℝ → Matrix n n ℂ} {f' : Matrix n n ℂ} {x₀ : ℝ}
    (hf : HasDerivAt f f' x₀) :
    Pc x₀ [((fun x => incr sl.s sl.U (f x)), (L : ℝ) * ‖f'‖)] ≤ (2 * L) * ‖f x₀‖ ∧
      Dc x₀ [((fun x => incr sl.s sl.U (f x)), (L : ℝ) * ‖f'‖)] ≤ (2 * L) * ‖f'‖ := by
  have h := (slot_facts sl hf).2.2
  simp only [Pc, Dc, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_zero,
    add_zero]
  constructor
  · have hexp : (2 : ℝ) * (L * ‖f x₀‖) = 2 * L * ‖f x₀‖ := by ring
    linarith only [h, hexp]
  · exact le_of_eq (by ring)

theorem key2 {L₁ L₂ : ℕ} (sl₁ : Slot n c L₁) (sl₂ : Slot n c L₂) {f₁ f₂ : ℝ → Matrix n n ℂ}
    {f₁' f₂' : Matrix n n ℂ} {x₀ : ℝ} (hf₁ : HasDerivAt f₁ f₁' x₀) (hf₂ : HasDerivAt f₂ f₂' x₀) :
    Pc x₀ [((fun x => incr sl₁.s sl₁.U (f₁ x)), (L₁ : ℝ) * ‖f₁'‖),
        ((fun x => incr sl₂.s sl₂.U (f₂ x)), (L₂ : ℝ) * ‖f₂'‖)] ≤
        (2 * L₁) * (2 * L₂) * (‖f₁ x₀‖ * ‖f₂ x₀‖) ∧
      Dc x₀ [((fun x => incr sl₁.s sl₁.U (f₁ x)), (L₁ : ℝ) * ‖f₁'‖),
        ((fun x => incr sl₂.s sl₂.U (f₂ x)), (L₂ : ℝ) * ‖f₂'‖)] ≤
        (2 * L₁) * (2 * L₂) * (‖f₁'‖ * ‖f₂ x₀‖ + ‖f₁ x₀‖ * ‖f₂'‖) := by
  have h1 := (slot_facts sl₁ hf₁).2.2
  have h2 := (slot_facts sl₂ hf₂).2.2
  have n1 := norm_nonneg (incr sl₁.s sl₁.U (f₁ x₀))
  have n2 := norm_nonneg (incr sl₂.s sl₂.U (f₂ x₀))
  have hL₁ : (0 : ℝ) ≤ L₁ := Nat.cast_nonneg _
  have hL₂ : (0 : ℝ) ≤ L₂ := Nat.cast_nonneg _
  have p1 := mul_le_mul h1 h2 n2 (by positivity)
  have p2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hL₁ (norm_nonneg f₁'))
  have p3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hL₂ (norm_nonneg f₂'))
  simp only [Pc, Dc, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_zero,
    add_zero]
  constructor
  · have hexp : 2 * ‖incr sl₁.s sl₁.U (f₁ x₀)‖ * (2 * ‖incr sl₂.s sl₂.U (f₂ x₀)‖) =
        4 * (‖incr sl₁.s sl₁.U (f₁ x₀)‖ * ‖incr sl₂.s sl₂.U (f₂ x₀)‖) := by ring
    have hexp2 : 2 * (L₁ : ℝ) * (2 * L₂) * (‖f₁ x₀‖ * ‖f₂ x₀‖) =
        4 * (L₁ * ‖f₁ x₀‖ * (L₂ * ‖f₂ x₀‖)) := by ring
    linarith only [p1, hexp, hexp2]
  · have hexp : 2 * (L₁ * ‖f₁'‖) * (2 * ‖incr sl₂.s sl₂.U (f₂ x₀)‖) +
        2 * ‖incr sl₁.s sl₁.U (f₁ x₀)‖ * (2 * (L₂ * ‖f₂'‖)) =
        4 * (L₁ * ‖f₁'‖ * ‖incr sl₂.s sl₂.U (f₂ x₀)‖ +
          ‖incr sl₁.s sl₁.U (f₁ x₀)‖ * (L₂ * ‖f₂'‖)) := by ring
    have hexp2 : 2 * (L₁ : ℝ) * (2 * L₂) * (‖f₁'‖ * ‖f₂ x₀‖ + ‖f₁ x₀‖ * ‖f₂'‖) =
        4 * (L₁ * ‖f₁'‖ * (L₂ * ‖f₂ x₀‖) + L₁ * ‖f₁ x₀‖ * (L₂ * ‖f₂'‖)) := by ring
    linarith only [p2, p3, hexp, hexp2]

/-- **(S3) of IB 2.4**, for a shell of any kind given by (2.2), at a point of differentiability. -/
theorem S3 (K : I1EKer.Kern) {Cχ : ℝ} (hN : N1 K Cχ) (κ : Kind) {x₀ : ℝ}
    {δ : ℝ → ℝ} {δ' : ℝ} (hδ : HasDerivAt δ δ' x₀) (hδ0 : 0 < δ x₀)
    {E : Fin 3 → ℝ → Matrix (n × c) (n × c) ℂ} {E' : Fin 3 → Matrix (n × c) (n × c) ℂ}
    (hEh : ∀ j x, (E j x).IsHermitian) (hE : ∀ j, HasDerivAt (E j) (E' j) x₀) {dE : ℝ}
    (hdE : ∀ j, ‖E' j‖ ≤ dE) (sl₁ : Slot n c κ.L1) (sl₂ : Slot n c κ.L2)
    (C₁ C₂ : Option (ℝ → Matrix n n ℂ)) (h₁ : C₁.isSome = κ.has1) (h₂ : C₂.isSome = κ.has2)
    {C₁' C₂' : Matrix n n ℂ} (hC₁ : ∀ f, C₁ = some f → HasDerivAt f C₁' x₀)
    (hC₂ : ∀ f, C₂ = some f → HasDerivAt f C₂' x₀)
    {ρ : ℝ → Matrix c c ℂ} {ρ' : Matrix c c ℂ} (hρd : ∀ x, I1NRAux.IsDensity (ρ x))
    (hρ : HasDerivAt ρ ρ' x₀) {W : ℝ → Matrix n n ℂ} {W' : Matrix n n ℂ} (hW : HasDerivAt W W' x₀)
    {A' : Matrix n n ℂ}
    (hA : HasDerivAt (fun x => shellF K κ.splx κ.q (δ x) (fun j => E j x)
      ((slotP sl₁ C₁ ‖C₁'‖ ++ slotP sl₂ C₂ ‖C₂'‖).map fun p => p.1 x) (ρ x) (W x)) A' x₀) :
    ‖A'‖ ≤ Cχ * (δ x₀)⁻¹ ^ (κ.q + 1) *
      (‖W'‖ * (cnO x₀ C₁ * cnO x₀ C₂) +
        ‖W x₀‖ * (cdO C₁ ‖C₁'‖ * cnO x₀ C₂ + cnO x₀ C₁ * cdO C₂ ‖C₂'‖) +
        ‖W x₀‖ * (cnO x₀ C₁ * cnO x₀ C₂) * ((δ x₀)⁻¹ * dE + (δ x₀)⁻¹ * |δ'| + I1ETr.trNm ρ')) := by
  set Xs := slotP sl₁ C₁ ‖C₁'‖ ++ slotP sl₂ C₂ ‖C₂'‖ with hXs
  have hdE0 : 0 ≤ dE := (norm_nonneg _).trans (hdE 0)
  obtain ⟨hc1, hc2, hc3⟩ := κ.coef_le K hN
  have hXsl : ∀ p ∈ Xs, I1BCalc.SlopeLE p.1 x₀ p.2 ∧ 0 ≤ p.2 := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases C₁ with _ | f
      · simp [slotP] at hp
      · simp only [slotP, Option.map_some, Option.toList_some, List.mem_singleton] at hp
        subst hp
        exact ⟨(slot_facts sl₁ (hC₁ f rfl)).1, (slot_facts sl₁ (hC₁ f rfl)).2.1⟩
    · rcases C₂ with _ | f
      · simp [slotP] at hp
      · simp only [slotP, Option.map_some, Option.toList_some, List.mem_singleton] at hp
        subst hp
        exact ⟨(slot_facts sl₂ (hC₂ f rfl)).1, (slot_facts sl₂ (hC₂ f rfl)).2.1⟩
  have hmain := norm_deriv_shellF_le K κ.splx (κ.q_le) hδ hδ0 hEh hE hdE Xs hXsl hρd hρ
    (I1BCalc.slopeLE_of_hasDerivAt hW) (norm_nonneg _) hA
  refine hmain.trans ?_
  -- the bookkeeping of the increments, kind by kind
  have key : Pc x₀ Xs ≤ κ.Λ * (cnO x₀ C₁ * cnO x₀ C₂) ∧
      Dc x₀ Xs ≤ κ.Λ * (cdO C₁ ‖C₁'‖ * cnO x₀ C₂ + cnO x₀ C₁ * cdO C₂ ‖C₂'‖) := by
    cases κ <;> rcases C₁ with _ | f₁ <;> rcases C₂ with _ | f₂ <;>
      simp only [Kind.has1, Kind.has2, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, Bool.true_eq_false] at h₁ h₂
    · simp [hXs, slotP, Pc, Dc, cnO, cdO, Kind.Λ]
    all_goals first
      | (obtain ⟨k1, k2⟩ := key1 sl₁ (hC₁ f₁ rfl)
         simp only [hXs, slotP, Option.map_some, Option.map_none, Option.toList_some,
           Option.toList_none, List.append_nil] at k1 k2 ⊢
         simp only [cnO, cdO, Option.elim, Kind.Λ, Kind.L1] at k1 k2 ⊢
         push_cast at k1 k2 ⊢
         constructor <;> linarith)
      | (obtain ⟨k1, k2⟩ := key2 sl₁ sl₂ (hC₁ f₁ rfl) (hC₂ f₂ rfl)
         simp only [hXs, slotP, Option.map_some, Option.toList_some, List.singleton_append]
           at k1 k2 ⊢
         simp only [cnO, cdO, Option.elim, Kind.Λ, Kind.L1, Kind.L2] at k1 k2 ⊢
         push_cast at k1 k2 ⊢
         constructor <;> linarith)
  have hcn : 0 ≤ cnO x₀ C₁ * cnO x₀ C₂ := by
    rcases C₁ with _ | f₁ <;> rcases C₂ with _ | f₂ <;> simp only [cnO, Option.elim] <;> positivity
  have hcd : 0 ≤ cdO C₁ ‖C₁'‖ * cnO x₀ C₂ + cnO x₀ C₁ * cdO C₂ ‖C₂'‖ := by
    rcases C₁ with _ | f₁ <;> rcases C₂ with _ | f₂ <;> simp only [cnO, cdO, Option.elim] <;>
      positivity
  have h := bnd_le K κ.splx κ.q (sW := ‖W'‖) (nW := ‖W x₀‖) (dρ := I1ETr.trNm ρ') (dE := dE)
    (dδ := |δ'|) hδ0 key.1 key.2 hcn hcd (norm_nonneg _) (norm_nonneg _) (I1ETr.trNm_nonneg _) hdE0
    (abs_nonneg _) hc1 hc2 hc3
  refine h.trans (le_of_eq ?_)
  ring

end Kinds

/-! ## 5. A run whose generators are given by (2.2) satisfies `gen_S3` -/

section Run

variable {n : Type} [Fintype n] [DecidableEq n] {C : I1BRun.Consts} {N Bi Cl : Type}

/-- The increments of the connectors `c₁`, `c₂` of a generator: lifts of their values. -/
def gIncr {c : Type} [Fintype c] [DecidableEq c] (D : I1BRun.Data n C N Bi Cl) {L₁ L₂ : ℕ}
    (sl₁ : Slot n c L₁) (sl₂ : Slot n c L₂) (c₁ c₂ : Option N) (x : ℝ) :
    List (Matrix (n × c) (n × c) ℂ) :=
  (slotP sl₁ (c₁.map D.val) 0 ++ slotP sl₂ (c₂.map D.val) 0).map fun p => p.1 x

/-- **A generator given by (2.2)** (Definition S): the uncapped shell `shA m` of the generator `m` with
principal `w` and connectors `c₁`, `c₂` is `antisym Q̂[𝔎_t(val w ⊗ 1)]` for one of the six kinds, with
the window `δ` (value `shδ m`, derivative `shδ' m`), lifted references `E_j` (Hermitian,
`‖∂E_j‖ ≤ shdE m`), the increments of `c₁`, `c₂` (lifts of `val c`) and the state `ϱ̂` of the copies
(`‖∂ϱ̂‖₁ ≤ shdρ m`); `r_t = q + 1`. -/
structure GenRep (D : I1BRun.Data n C N Bi Cl) (K : I1EKer.Kern) (m w : N) (c₁ c₂ : Option N) where
  c : Type
  [fc : Fintype c]
  [dc : DecidableEq c]
  kind : Kind
  pat₁ : c₁.isSome = kind.has1
  pat₂ : c₂.isSome = kind.has2
  sl₁ : Slot n c kind.L1
  sl₂ : Slot n c kind.L2
  δ : ℝ → ℝ
  δ_eq : δ D.x₀ = D.shδ m
  hδ : HasDerivAt δ (D.shδ' m) D.x₀
  E : Fin 3 → ℝ → Matrix (n × c) (n × c) ℂ
  E' : Fin 3 → Matrix (n × c) (n × c) ℂ
  hEh : ∀ j x, (E j x).IsHermitian
  hE : ∀ j, HasDerivAt (E j) (E' j) D.x₀
  hdE : ∀ j, ‖E' j‖ ≤ D.shdE m
  ρ : ℝ → Matrix c c ℂ
  ρ' : Matrix c c ℂ
  hρd : ∀ x, I1NRAux.IsDensity (ρ x)
  hρ : HasDerivAt ρ ρ' D.x₀
  hdρ : I1ETr.trNm ρ' ≤ D.shdρ m
  hr : D.shr m = kind.q + 1
  hval : ∀ x, D.shA m x =
    shellF K kind.splx kind.q (δ x) (fun j => E j x) (gIncr D sl₁ sl₂ c₁ c₂ x) (ρ x) (D.val w x)

attribute [instance] GenRep.fc GenRep.dc

theorem slotP_map {c : Type} [Fintype c] [DecidableEq c] {L : ℕ} (sl : Slot n c L)
    (o : Option (ℝ → Matrix n n ℂ)) (d d' : ℝ) (x : ℝ) :
    (slotP sl o d).map (fun p => p.1 x) = (slotP sl o d').map (fun p => p.1 x) := by
  cases o <;> rfl

/-- **The clause `gen_S3` of `I1BRun.Run`, derived**: a generator given by (2.2) satisfies (S3) in the
interface's form, under (N1), at a point where its shell is differentiable. -/
theorem gen_S3_of_rep {K : I1EKer.Kern} (hN : N1 K C.Cχ) {D : I1BRun.Data n C N Bi Cl}
    {m w : N} {c₁ c₂ : Option N} (G : GenRep D K m w c₁ c₂) (hpos : 0 < D.shδ m)
    (hA : HasDerivAt (D.shA m) (D.shA' m) D.x₀) (hw : HasDerivAt (D.val w) (D.der w) D.x₀)
    (hc : ∀ c, (c₁ = some c ∨ c₂ = some c) → HasDerivAt (D.val c) (D.der c) D.x₀) :
    ‖D.shA' m‖ ≤ C.Cχ * (D.shδ m)⁻¹ ^ D.shr m *
      (‖D.der w‖ * (D.cn c₁ * D.cn c₂) +
        ‖D.val w D.x₀‖ * (D.cd c₁ * D.cn c₂ + D.cn c₁ * D.cd c₂) +
        ‖D.val w D.x₀‖ * (D.cn c₁ * D.cn c₂) *
          ((D.shδ m)⁻¹ * D.shdE m + (D.shδ m)⁻¹ * |D.shδ' m| + D.shdρ m)) := by
  set C₁' : Matrix n n ℂ := c₁.elim 0 D.der
  set C₂' : Matrix n n ℂ := c₂.elim 0 D.der
  have hfun : D.shA m = fun x => shellF K G.kind.splx G.kind.q (G.δ x) (fun j => G.E j x)
      ((slotP G.sl₁ (c₁.map D.val) ‖C₁'‖ ++ slotP G.sl₂ (c₂.map D.val) ‖C₂'‖).map fun p => p.1 x)
      (G.ρ x) (D.val w x) := by
    funext x
    rw [G.hval x, gIncr, List.map_append, List.map_append, slotP_map G.sl₁ _ 0 ‖C₁'‖,
      slotP_map G.sl₂ _ 0 ‖C₂'‖]
  rw [hfun] at hA
  have h₁ : (c₁.map D.val).isSome = G.kind.has1 := by rw [Option.isSome_map]; exact G.pat₁
  have h₂ : (c₂.map D.val).isSome = G.kind.has2 := by rw [Option.isSome_map]; exact G.pat₂
  have hC₁ : ∀ f, c₁.map D.val = some f → HasDerivAt f C₁' D.x₀ := by
    intro f hf
    rcases c₁ with _ | c
    · simp at hf
    · simp only [Option.map_some, Option.some.injEq] at hf
      subst hf
      exact hc c (Or.inl rfl)
  have hC₂ : ∀ f, c₂.map D.val = some f → HasDerivAt f C₂' D.x₀ := by
    intro f hf
    rcases c₂ with _ | c
    · simp at hf
    · simp only [Option.map_some, Option.some.injEq] at hf
      subst hf
      exact hc c (Or.inr rfl)
  have h := S3 K hN G.kind G.hδ (G.δ_eq ▸ hpos) G.hEh G.hE G.hdE G.sl₁ G.sl₂ _ _ h₁ h₂ hC₁ hC₂
    G.hρd G.hρ hw hA
  have ecn₁ : cnO D.x₀ (c₁.map D.val) = D.cn c₁ := by cases c₁ <;> rfl
  have ecn₂ : cnO D.x₀ (c₂.map D.val) = D.cn c₂ := by cases c₂ <;> rfl
  have ecd₁ : cdO (c₁.map D.val) ‖C₁'‖ = D.cd c₁ := by cases c₁ <;> rfl
  have ecd₂ : cdO (c₂.map D.val) ‖C₂'‖ = D.cd c₂ := by cases c₂ <;> rfl
  rw [ecn₁, ecn₂, ecd₁, ecd₂, G.δ_eq, ← G.hr] at h
  refine h.trans ?_
  have hCχ : 0 ≤ C.Cχ := by
    unfold N1 Ksh at hN
    exact (K.c_nonneg 0).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hcn : 0 ≤ D.cn c₁ * D.cn c₂ := by
    rcases c₁ with _ | c <;> rcases c₂ with _ | c' <;>
      simp only [I1BRun.Data.cn, Option.elim] <;> positivity
  have hi : 0 ≤ (D.shδ m)⁻¹ := inv_nonneg.2 hpos.le
  gcongr
  exact G.hdρ

/-- **`gen_S3` as a field**: the exact proposition of the field `gen_S3` of `I1BRun.Run` holds for every
data whose generators are given by (2.2), with the regularity the run supplies (`hder`, `gen_hA`) and
a positive window (`gen_meta`: `shδ ≥ τ_0ε^{κn} > 0`). -/
theorem gen_S3_field {K : I1EKer.Kern} (hN : N1 K C.Cχ) (D : I1BRun.Data n C N Bi Cl)
    (rep : ∀ m w c₁ c₂ k, D.con m = .gen w c₁ c₂ k → GenRep D K m w c₁ c₂)
    (hpos : ∀ m w c₁ c₂ k, D.con m = .gen w c₁ c₂ k → 0 < D.shδ m)
    (hA : ∀ m w c₁ c₂ k, D.con m = .gen w c₁ c₂ k → HasDerivAt (D.shA m) (D.shA' m) D.x₀)
    (hder : ∀ m, HasDerivAt (D.val m) (D.der m) D.x₀) :
    ∀ m w c₁ c₂ k, D.con m = .gen w c₁ c₂ k →
      ‖D.shA' m‖ ≤ C.Cχ * (D.shδ m)⁻¹ ^ D.shr m *
        (‖D.der w‖ * (D.cn c₁ * D.cn c₂) +
          ‖D.val w D.x₀‖ * (D.cd c₁ * D.cn c₂ + D.cn c₁ * D.cd c₂) +
          ‖D.val w D.x₀‖ * (D.cn c₁ * D.cn c₂) *
            ((D.shδ m)⁻¹ * D.shdE m + (D.shδ m)⁻¹ * |D.shδ' m| + D.shdρ m)) :=
  fun m w c₁ c₂ k hm => gen_S3_of_rep hN (rep m w c₁ c₂ k hm) (hpos m w c₁ c₂ k hm)
    (hA m w c₁ c₂ k hm) (hder w) fun c _ => hder c

end Run

end I1ES3
