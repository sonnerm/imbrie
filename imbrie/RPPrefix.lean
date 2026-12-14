import imbrie.PXRunParams
import imbrie.RPZero
import imbrie.PYCrowdInstance
import imbrie.PPInstance

/-! # RP · the run of the rule after the prefix (revision after F1)

* **F1** (`Valid.one_le_a0`, implemented): `Sched` with `Valid` admits rule-legal registers
  (`sched_legal_witness`, proved). PX clock `0` is the prefix stage (`a 0 = a_pre`); the run of
  the rule starts at **PX clock `1`** from the output of the prefix.
* **`StartInv`** (the interface to the prefix): clock `1`, `GInv`, `RInv` (whose register clause
  at clock `1` is `WFReg par 0`).
* **`ruleRunS_inv`** (assembled from `RPZero.runW_inv`): from a start with `StartInv`, at every
  step `j` (PX clock `j + 1`, the register's `Strong_j`) `GInv`, `RInv`, `WFReg par j` hold and the
  rule's step is gated and taken. No `P.a 0 = 1`: it applies at rule-legal parameters.
* **NV, parameters** (`PL χ`): `RunInst.P0 χ` with the schedule `aP` of `parP1`
  (`a_pre = 3`, `q_+ = 3/2`) and `ε` recalibrated so that `q_* = θ_0`; `Valid`, `Sched`, `Compat`,
  `Small` proved.
* The map from `ImbrieModel.Prefix*` to a start with `StartInv` is **not** part of this file (its
  own design round; what it must deliver: `RP_log.md` §8). -/

noncomputable section
open scoped Classical

namespace PX.RP

open ImbrieModel PX.PW PX.RS

/-! ## The start of the run (the output of the prefix) -/

/-- **The start invariant** (the interface to the prefix): the state is at PX clock `1` (the
register's `Strong_0`; PX clock `0` is the prefix stage, `P.a 0 = a_pre`), it satisfies the
invariants `GInv` carried along gated runs (`WellFormed`, `GHist`, `PendWF`, graded finiteness,
`J10G`), and with the register `R0` the register invariant `RInv` (`RegInv par 1 = WFReg par 0`,
cells, tables, origins, waiting intervals). -/
structure StartInv (P : Params) (ω : Disorder) (o : ℤ) (par : PP.RegParams) {L : ℕ}
    (Y0 : GState L) (R0 : PP.Reg) : Prop where
  clock : Y0.st.k = 1
  inv : GInv P ω o Y0
  rinv : RInv par Y0 R0

/-! ## The run of the rule after the prefix -/

section Run
variable {L : ℕ} {P : Params} {par : PP.RegParams} {ω : Disorder} {o : ℤ} (D : Diag L)
  (gate : GateRule L) {Y0 : GState L} {R0 : PP.Reg}

/-- **Along the rule's run after the prefix** (assembled from `runW_inv`): after `j` steps the
clock is `j + 1`, `GInv`, `RInv` and `WFReg par j` hold, the rule's step (`ruleDataG` over
`gpassZ`, built without reference to the start) is gated, and it is the step taken. -/
theorem ruleRunS_inv (θ0 : ℝ) (K : Count.Consts) (hP : P.Valid) (hSm : P.Small θ0)
    (hK : P.Compat K) (hω : AJGood.UnitBox ω) (hS : Sched P par)
    (h0 : StartInv P ω o par Y0 R0) (j : ℕ) :
    (runStW P par D gate Y0 R0 j).1.st.k = j + 1 ∧
    GInv P ω o (runStW P par D gate Y0 R0 j).1 ∧
    RInv par (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2 ∧
    PP.WFReg par j (runStW P par D gate Y0 R0 j).2 ∧
    IsGated P (ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
      (runStW P par D gate Y0 R0 j).2) ∧
    safeDataZ P par D gate (runStW P par D gate Y0 R0 j).1 (runStW P par D gate Y0 R0 j).2 =
      ruleDataG P par D gate (gpassZ P) (runStW P par D gate Y0 R0 j).1
        (runStW P par D gate Y0 R0 j).2 := by
  obtain ⟨hG, hR, hg, he⟩ := runW_inv D gate θ0 K hP hSm hK hω hS h0.inv h0.rinv j
  have hk : (runStW P par D gate Y0 R0 j).1.st.k = j + 1 := by
    rw [runStW_clock, h0.clock]; omega
  have hreg := hR.reg
  rw [hk] at hreg
  exact ⟨hk, hG, hR, hreg, hg, he⟩

end Run

/-! ## NV: a register with `q_+ < 2`, and parameters linked to it -/

namespace NVP
open PX.CrowdInst

/-- `a_pre = 3`, then `a_j = a1 (j + 1)`: `3, 4, 6, 8, 12, 16, …` (ratios `4/3`, `3/2`). -/
def aP (n : ℕ) : ℕ := if n = 0 then 3 else a1 (n + 1)

theorem aP_succ (j : ℕ) : aP (j + 1) = a1 (j + 2) := by simp [aP]

/-- The ratio bounds of `aP`: `(4/3) a_n ≤ a_{n+1} ≤ (3/2) a_n`. -/
theorem aP_ratio (n : ℕ) :
    (4 / 3 : ℝ) * aP n ≤ aP (n + 1) ∧ (aP (n + 1) : ℝ) ≤ 3 / 2 * aP n := by
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rcases j with _ | i
    · simp only [aP, a1_even]; norm_num [a1]
    · have e1 : aP (2 * (i + 1)) = 6 * 2 ^ i := by
        rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, aP_succ,
          show 2 * i + 1 + 2 = 2 * i + 3 by ring, a1_odd]
      have e2 : aP (2 * (i + 1) + 1) = 4 * 2 ^ (i + 1) := by
        rw [aP_succ, show 2 * (i + 1) + 2 = 2 * (i + 1) + 2 by ring, a1_even]
      rw [e1, e2]
      have : (0 : ℝ) < 2 ^ i := by positivity
      push_cast; rw [pow_succ]; constructor <;> nlinarith
  · have e1 : aP (2 * j + 1) = 4 * 2 ^ j := by rw [aP_succ, a1_even]
    have e2 : aP (2 * j + 1 + 1) = 6 * 2 ^ j := by
      rw [aP_succ, show 2 * j + 1 + 2 = 2 * j + 3 by ring, a1_odd]
    rw [e1, e2]
    have : (0 : ℝ) < 2 ^ j := by positivity
    push_cast; constructor <;> nlinarith

/-- **A register with `q_+ = 3/2 < 2`** and `a_pre = 3` (constants of `rule_spec.md` 1.1 step 3
for `q_- = 4/3`, `q_+ = 3/2`, `p = 3/2`: `K_0 = 7`, `D_0 = 25`, `C_0 = 40`, `G = 320`,
`A = 60000`). -/
def parP1 : PP.RegParams where
  p := 3 / 2
  qm := 4 / 3
  qp := 3 / 2
  K0 := 7
  D0 := 25
  C0 := 40
  G := 320
  A := 60000
  a := aP
  p_gt := by norm_num
  p_lt := by norm_num
  qm_gt := by norm_num
  a_pos := fun n => by
    unfold aP; split_ifs
    · norm_num
    · rcases Nat.even_or_odd' (n + 1) with ⟨j, hj | hj⟩
      · rcases j with _ | i
        · omega
        · rw [hj, show 2 * (i + 1) = 2 * i + 2 by ring, a1_even]; positivity
      · rcases j with _ | i
        · omega
        · rw [hj, show 2 * (i + 1) + 1 = 2 * i + 3 by ring, a1_odd]; positivity
  lo_ratio := fun n => (aP_ratio n).1
  hi_ratio := fun n => (aP_ratio n).2
  K0_ge := by norm_num [PP.sCells]
  D0_gt := by norm_num
  C0_eq := by norm_num [PP.sCells]
  G_ge := by norm_num
  A_cond := by
    have := PP.Inst.Cp_le
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  A_gt := by norm_num

theorem parP1_qp : parP1.qp < 2 := by norm_num [parP1]

theorem aP_strictMono : StrictMono aP := strictMono_nat_of_lt_succ fun n => by
  have h1 := (aP_ratio n).1
  have h2 : (0 : ℝ) < aP n := by exact_mod_cast parP1.a_pos n
  have : (aP n : ℝ) < aP (n + 1) := by linarith
  exact_mod_cast this

theorem rpnv_aP_ge (n : ℕ) : (4 / 3 : ℝ) ^ n ≤ aP n := by
  induction n with
  | zero => have := parP1.a_pos 0; simp; exact_mod_cast this
  | succ n ih =>
    have h := (aP_ratio n).1
    rw [pow_succ]; nlinarith [pow_pos (show (0:ℝ) < 4/3 by norm_num) n]

/-- **NV-Λ** `Λ < ∞` for the schedule `aP` (`aP (2j+1) = 4·2^j`, `aP (2j+2) = 6·2^j`: compare
with `Count.dyadic_summable` on the even and odd subsequences). -/
theorem aP_summable :
    Summable fun k : ℕ => Real.log (Real.exp 1 * (aP k : ℝ)) / (aP k : ℝ) := by
  set q : ℝ := Real.sqrt (3 / 4) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]; norm_num
  have hgeo : Summable fun n : ℕ => 4 * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left 4
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeo
  · have h1 : (1 : ℝ) ≤ aP k := by exact_mod_cast parP1.a_pos k
    have h2 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
  · have h1 : (1 : ℝ) ≤ aP k := by exact_mod_cast parP1.a_pos k
    set x : ℝ := (aP k : ℝ) with hx
    have hx0 : 0 < x := by linarith
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; linarith
    have hlog : Real.log (Real.exp 1 * x) ≤ 4 * Real.sqrt x := by
      have := Real.log_le_rpow_div (x := Real.exp 1 * x) (ε := 1/2) (by positivity) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at this
      have hs : Real.sqrt (Real.exp 1 * x) ≤ 2 * Real.sqrt x := by
        rw [show (2:ℝ) = Real.sqrt 4 by
          rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have hqn : q ^ k * Real.sqrt x ≥ 1 := by
      have : Real.sqrt ((3/4:ℝ)^k * x) ≥ 1 := by
        rw [ge_iff_le, Real.one_le_sqrt]
        have := rpnv_aP_ge k
        have h34 : ((3/4:ℝ))^k * (4/3)^k = 1 := by rw [← mul_pow]; norm_num
        calc (1:ℝ) = (3/4)^k * (4/3)^k := h34.symm
          _ ≤ (3/4)^k * x := by gcongr
      rw [Real.sqrt_mul (by positivity)] at this
      have e : Real.sqrt ((3/4:ℝ)^k) = q ^ k := by
        rw [hq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt (by norm_num)]
      rw [e] at this
      exact this
    rw [div_le_iff₀ hx0]
    have hxs : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
    calc Real.log (Real.exp 1 * x) ≤ 4 * Real.sqrt x := hlog
      _ ≤ 4 * Real.sqrt x * (q ^ k * Real.sqrt x) := by nlinarith
      _ = 4 * q ^ k * x := by
        have := Real.sq_sqrt hx0.le
        calc 4 * Real.sqrt x * (q ^ k * Real.sqrt x) = 4 * q ^ k * (Real.sqrt x ^ 2) := by ring
          _ = _ := by rw [this]

/-- `Λ(aP) ≥ 0` (every term is `≥ 0`). -/
theorem Lam_aP_nonneg : 0 ≤ Count.Lam aP := by
  unfold Count.Lam
  refine tsum_nonneg fun k => div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have h1 : (1 : ℝ) ≤ aP k := by exact_mod_cast parP1.a_pos k
  have h2 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  nlinarith

/-- `ε` recalibrated for `aP` so that `q_* = θ_0` (as `RunInst.ε0` for `2^k`). -/
def εL : ℝ := RunInst.θ0 * Real.exp (-(Count.Cinvt RunInst.K0 * Count.Lam aP))

theorem εL_pos : 0 < εL := by unfold εL; have := RunInst.θ0_pos; positivity

theorem εL_lt : εL < 1 := by
  unfold εL
  have h1 : Real.exp (-(Count.Cinvt RunInst.K0 * Count.Lam aP)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := RunInst.Cinvt_ge; have := Lam_aP_nonneg
    have : 0 ≤ Count.Cinvt RunInst.K0 * Count.Lam aP := by positivity
    linarith
  have := RunInst.θ0_pos; have := RunInst.θ0_lt
  calc RunInst.θ0 * _ ≤ RunInst.θ0 * 1 := by gcongr
    _ < 1 := by linarith

/-- **Rule-legal PX parameters**: `RunInst.P0 χ` (`s = 3`, `C_ph = 3`, `k_c = ⊤`, the constants
`K0`) with the register's schedule `aP` (`a 0 = a_pre = 3`) and `ε = εL`. -/
def PL (χ : Birth.Stage.Cutoff) : Params := { RunInst.P0 χ with a := aP, ε := εL }

theorem PL_valid (χ : Birth.Stage.Cutoff) : (PL χ).Valid := by
  have h := RunInst.valid χ
  refine ⟨h.three_le_s, ?_, aP_strictMono, ?_, h.β_pos, h.β_lt_one, h.δaux_pos,
    h.δaux_le_one, h.Cph, h.Ksh, h.Cres, h.Cref, h.κ_pos, h.one_lt_B, εL_pos, εL_lt⟩
  · show 1 ≤ aP 0; simp [aP]
  · intro k
    rw [Params.ashell_of_top _ rfl]
    show aP (k + 1) ≤ aP k + aP k
    have h2 := (aP_ratio k).2
    have h3 : ((aP (k + 1) : ℕ) : ℝ) ≤ aP k + aP k := by
      have : (0 : ℝ) ≤ aP k := Nat.cast_nonneg _
      linarith
    exact_mod_cast h3

theorem PL_sched (χ : Birth.Stage.Cutoff) : Sched (PL χ) parP1 := ⟨rfl, fun _ => rfl⟩

theorem PL_compat (χ : Birth.Stage.Cutoff) : (PL χ).Compat RunInst.K0 := by
  rw [Params.compat_of_top _ rfl]
  refine ⟨rfl, by show ((3 : ℕ) : ℝ) = 3; norm_num, rfl, rfl, ?_, le_rfl⟩
  show ((27 : ℕ) : ℝ) = 3 * ((3 : ℕ) : ℝ) ^ 2
  norm_num

theorem PL_qstar (χ : Birth.Stage.Cutoff) : (PL χ).qstar = RunInst.θ0 := by
  have hΓ : (PL χ).Γ = εL := by
    show εL ^ ((2 : ℝ) - 1) = εL
    norm_num
  have hΛ : (PL χ).Λ = Count.Lam aP := by
    rw [Params.Λ_of_top _ rfl]; rfl
  unfold Params.qstar
  rw [hΓ, hΛ]
  show Real.exp (Count.Cinvt RunInst.K0 * Count.Lam aP) * εL = RunInst.θ0
  unfold εL
  rw [mul_left_comm, ← Real.exp_add]; simp

/-- **`Small` at the rule-legal parameters** (assembled from NV-Λ). -/
theorem PL_small (χ : Birth.Stage.Cutoff) : (PL χ).Small RunInst.θ0 := by
  have hc := PL_compat χ
  have hcl := Count.closing_of_le_theta0 RunInst.K0 RunInst.K0_ok (θ := RunInst.θ0)
    RunInst.θ0_pos.le (by unfold Count.theta0 RunInst.K0 RunInst.θ0; norm_num)
  rw [Params.small_of_top _ rfl]
  refine ⟨RunInst.θ0_pos, by unfold RunInst.θ0; norm_num, ?_, ?_, aP_summable,
    by rw [PL_qstar]⟩
  · rw [Params.Y_eq _ RunInst.K0 hc, Params.cplus_eq _ RunInst.K0 hc]; exact hcl.1
  · rw [Params.cplus_eq _ RunInst.K0 hc, Params.σ5_eq_sig5]; exact hcl.2

end NVP

/-- **The finding lifted (F1)**: with `Valid.one_le_a0`, RS's schedule link `Sched` admits a
rule-legal register: `parP1` (`q_+ = 3/2 < 2`, `a_pre = 3`) with the parameters of
`RunInst.P0` (`k_c = ⊤`) whose schedule is `parP1.a`. -/
theorem sched_legal_witness :
    ∃ (P : Params) (par : PP.RegParams), P.Valid ∧ Sched P par ∧ par.qp < 2 ∧ 3 ≤ par.a 0 :=
  ⟨NVP.PL Birth.Stage.Cutoff.witness, NVP.parP1, NVP.PL_valid _, NVP.PL_sched _, NVP.parP1_qp,
    by show 3 ≤ NVP.aP 0; simp [NVP.aP]⟩

end PX.RP
