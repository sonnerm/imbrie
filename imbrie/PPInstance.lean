import imbrie.PPLemmas

/-!
# PPInstance: non-vacuity of `RegParams`, `Oracle.Admissible`, `WFReg`, and of the step (A9)

Explicit numbers (`s = 3`, `p = 3/2`, `q_- = 3/2`, `q_+ = 2`, `K_0 = 8`, `D_0 = 28`, `C_0 = 46`,
`G = 276`, `A = 36432`, `a_n = 2^n`), so that every hypothesis of `RegParams` is `norm_num`
(`C_p(3/2) ≤ 11` is the one real computation).  A register with five waiting objects, one core,
an origin; seeds, guard and gate oracles; `WFReg inst 1 R0`, `Admissible`, and the run of
`strongReg` at clock `k = 1` (`a = 4`, `b = 8`) has a span stop (b), a stop (c2), a raise and a
birth, computed by `decide +kernel` (no `native_decide`).
-/

namespace PP
namespace Inst

/-- `C_p(3/2) ≤ 11`: `x = 2^{-1/2}` has `x² = 1/2`, so `x ≤ 5/7`. -/
theorem Cp_le : Cp (3 / 2) ≤ 11 := by
  unfold Cp
  have hpos : 0 < (2:ℝ) ^ (1 - (3:ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : ((2:ℝ) ^ (1 - (3:ℝ) / 2)) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  set x := (2:ℝ) ^ (1 - (3:ℝ) / 2)
  have hle : x ≤ 5 / 7 := by nlinarith
  have : 2 / (1 - x) ≤ 7 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- The parameters. -/
noncomputable def par : RegParams where
  p := 3 / 2
  qm := 3 / 2
  qp := 2
  K0 := 8
  D0 := 28
  C0 := 46
  G := 276
  A := 36432
  a := fun n => 2 ^ n
  p_gt := by norm_num
  p_lt := by norm_num
  qm_gt := by norm_num
  a_pos := fun n => by positivity
  lo_ratio := fun n => by
    have : (0:ℝ) < 2 ^ n := by positivity
    push_cast; rw [pow_succ]; nlinarith
  hi_ratio := fun n => by
    push_cast; rw [pow_succ]; linarith
  K0_ge := by norm_num [sCells]
  D0_gt := by norm_num
  C0_eq := by norm_num [sCells]
  G_ge := by norm_num
  A_cond := by
    have := Cp_le
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    nlinarith
  A_gt := by norm_num

/-- `⌊A t^{3/2}⌋ = ⌊√(A² t³)⌋ = Nat.sqrt (A² t³)`. -/
theorem sep_eq (t : ℕ) : ⌊(36432:ℝ) * (t : ℝ) ^ ((3:ℝ) / 2)⌋₊ = Nat.sqrt (36432 ^ 2 * t ^ 3) := by
  have h1 : (t:ℝ) ^ ((3:ℝ) / 2) = Real.sqrt ((t:ℝ) ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg t)]
    norm_num
  have h2 : (36432:ℝ) * (t:ℝ) ^ ((3:ℝ) / 2) = Real.sqrt (((36432 ^ 2 * t ^ 3 : ℕ)) : ℝ) := by
    rw [h1]; push_cast
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    rw [show (1327290624:ℝ) = 36432 * 36432 by norm_num, Real.sqrt_mul_self (by norm_num)]
  rw [h2, Real.nat_floor_real_sqrt_eq_nat_sqrt]

/-- The integer configuration of `Strong_1` for `par`: `a = 4`, `b = 8`, `sep t = ⌊A t^{3/2}⌋`,
collar `⌈8·4⌉ = 32`, span `⌊28·4⌋ = 112`. -/
def cfg1 : StepCfg where
  a := 4
  b := 8
  sep := fun t => Nat.sqrt (36432 ^ 2 * t ^ 3)
  collar := 32
  span := 112

theorem cfg_eq : par.cfg 1 = cfg1 := by
  have hc : ⌈(8:ℝ) * ((4:ℕ):ℝ)⌉₊ = 32 := by norm_num
  have hs : ⌊(28:ℝ) * ((4:ℕ):ℝ)⌋₊ = 112 := by norm_num
  have hsep : (fun t : ℕ => ⌊(36432:ℝ) * (t : ℝ) ^ ((3:ℝ) / 2)⌋₊) =
      fun t => Nat.sqrt (36432 ^ 2 * t ^ 3) := funext sep_eq
  show StepCfg.mk (2 ^ (1 + 1)) (2 ^ (1 + 2)) (fun t : ℕ => ⌊(36432:ℝ) * (t : ℝ) ^ ((3:ℝ) / 2)⌋₊)
    ⌈(8:ℝ) * ((2 ^ (1 + 1) : ℕ) : ℝ)⌉₊ ⌊(28:ℝ) * ((2 ^ (1 + 1) : ℕ) : ℝ)⌋₊ = _
  rw [hsep]
  have e : (2 ^ (1 + 1) : ℕ) = 4 := by norm_num
  rw [e]
  simp only [hc, hs]
  rfl

/-! ### The register and the oracles -/

def iv (a b : ℤ) (h : a ≤ b := by norm_num) : Iv := ⟨a, b, h⟩

/-- A core of tag `2 = a_0` (`K = S = [5·10⁶, 5·10⁶+1]`). -/
def P0 : Core := ⟨iv 5000000 5000001, 2, iv 5000000 5000001⟩
/-- Eligible, at gap `sep 2 + 8` to the left of `P0`: the span stop (b). -/
def WS : Wait := ⟨iv 4896943 4896946, 4⟩
/-- `W1`, `W2`: eligible, candidates conflict, `W1`, `W2` themselves are stable: stop (c2). -/
def W1 : Wait := ⟨iv 20000000 20000003, 4⟩
def W2 : Wait := ⟨iv 20291504 20291507, 4⟩
/-- `W3`: its gate fails: a raise. -/
def W3 : Wait := ⟨iv 30000000 30000003, 4⟩
/-- `W4`: passes: a birth (and its origin is retired). -/
def W4 : Wait := ⟨iv 40000000 40000003, 4⟩

def R0 : Reg where
  waiting := [WS, W1, W2, W3, W4]
  cores := [P0]
  cells := [P0.guard]
  origins := [⟨W4.iv, 7, true, true⟩]

def o0 : Oracle where
  seeds := [⟨iv 60000000 60000001, 5, true⟩, ⟨iv 70000000 70000000, 5, false⟩]
  guard := fun B => preimage R0.cells B 25
  gate := fun C _ => decide (C ≠ W3.iv)

theorem R0_disj : R0.cells.Pairwise (fun c c' => ¬ c.Meets c') := by decide

/-- `WFReg` of the register before `Strong_1`. -/
theorem R0_WF : WFReg par 1 R0 where
  k1 := by
    show R0.cores.Pairwise _
    simp [R0]
  k2 := by unfold Reg.K2; decide
  k3 := by
    intro Q hQ
    simp only [R0, List.mem_singleton] at hQ
    subst hQ
    refine ⟨by decide, ?_⟩
    have : P0.guard.len = 2 := by decide
    rw [this]
    norm_num [P0, par]
  k4 := by unfold Reg.K4; decide
  k5 := by unfold Reg.K5; decide
  tag_sched := by
    intro Q hQ
    simp only [R0, List.mem_singleton] at hQ
    subst hQ
    exact ⟨1, le_rfl, le_rfl, rfl⟩
  w := by unfold Reg.WFloor; decide
  wait_disjoint := by decide
  cells_disjoint := R0_disj
  o := by unfold Reg.OriginOK; decide

theorem o0_adm : o0.Admissible (par.cfg 1) R0 where
  seed_cells := by decide
  guard_cells := fun B => (unionOfCells_preimage R0.cells R0_disj B 25).1
  guard_contains := fun B => (unionOfCells_preimage R0.cells R0_disj B 25).2
  guard_reach := by
    intro B
    have h : sCells * (par.cfg 1).b + 1 = 25 := by decide
    show (preimage R0.cells B 25).Sub (preimage R0.cells B (sCells * (par.cfg 1).b + 1))
    rw [h]
    exact ⟨le_rfl, le_rfl⟩

/-! ### The run -/

def Event.isStopB : Event → Bool
  | .stopB .. => true
  | _ => false
def Event.isStopC2 : Event → Bool
  | .stopC2 .. => true
  | _ => false

/-- The run's four events. -/
def check : Bool :=
  match strongRegResult cfg1 o0 R0 with
  | .done _ log => log.any Event.isStopB && log.any Event.isStopC2 && log.any Event.isRaise &&
      log.any Event.isBirth
  | _ => false

theorem check_true : check = true := by decide +kernel

/-- **A9 (proved)**: the step has a span stop, a stop (c2), a raise and a birth on a register with
`WFReg`, for admissible oracles and parameters satisfying `RegParams`. -/
theorem A9_nonvacuity :
    ∃ (par : RegParams) (k : ℕ) (R : Reg) (o : Oracle),
      WFReg par k R ∧ o.Admissible (par.cfg k) R ∧
      ∃ R' log, strongRegResult (par.cfg k) o R = .done R' log ∧
        (∃ x y, Event.stopB x y ∈ log) ∧ (∃ x y, Event.stopC2 x y ∈ log) ∧
        (∃ C, Event.raise C ∈ log) ∧ (∃ C B S, Event.birth C B S ∈ log) := by
  refine ⟨par, 1, R0, o0, R0_WF, o0_adm, ?_⟩
  have h := check_true
  rw [check] at h
  generalize hres : strongRegResult cfg1 o0 R0 = res at h
  cases res with
  | done R' log =>
    refine ⟨R', log, cfg_eq.symm ▸ hres, ?_⟩
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨e1, he1, h1⟩, ⟨e2, he2, h2⟩⟩, ⟨e3, he3, h3⟩⟩, ⟨e4, he4, h4⟩⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases e1 <;> simp only [Event.isStopB, Bool.false_eq_true] at h1
      exact ⟨_, _, he1⟩
    · cases e2 <;> simp only [Event.isStopC2, Bool.false_eq_true] at h2
      exact ⟨_, _, he2⟩
    · cases e3 <;> simp only [Event.isRaise, Bool.false_eq_true] at h3
      exact ⟨_, he3⟩
    · cases e4 <;> simp only [Event.isBirth, Bool.false_eq_true] at h4
      exact ⟨_, _, _, he4⟩
  | _ => simp at h

end Inst
end PP
