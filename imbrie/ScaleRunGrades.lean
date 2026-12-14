import imbrie.ScaleRun

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.ScaleRun
open Prefix RegularRun
open Birth.Geometry (Schedule)

def Data.schedule (d : Data) : Schedule := ⟨d.a₀,d.q,d.β⟩

def Floor {L N} (s : Archive L N) (a : ℕ) :=
  (∀ x ∈ s.state.regular, a ≤ x.degree) ∧ ∀ x, s.state.tail.Occurs x → a ≤ x.degree

theorem first_floor (d : Data) (a b : ℕ) (hab : a ≤ b) : Floor (first d a b).bank a := by
  constructor
  · intro x hx
    have := run_floor d.χ d.n (b-1) (Birth.Stage.hardMask d.n.τ0 d.ω) d.γ d.ω d.o 1 (a-1) x hx
    omega
  · intro x hx
    have := tail_floor hx
    omega

theorem next_floor (d : Data) (a b M : ℕ) (s : Live (b-1)) (room : b ≤ a+max 1 ⌊d.β*a⌋₊)
    (h : Floor s.bank a) (hm : b ≤ M+1) :
    Floor (raise M (rotate d.χ d.n d.ω d.o d.β a b s.bank)) b := by
  constructor
  · exact raise_floor _ _ _ (by omega) (weak_grade _ _ _ _ _ _ _ room _ h.1)
  · intro x hx
    have := tail_floor hx
    omega

def Status.Floor {N} (v : Status N) (a : ℕ) : Prop :=
  match v with
  | .live s => ScaleRun.Floor s.bank a
  | .born c | .failedGap c => ScaleRun.Floor c.bank (c.horizon+1)

theorem step_floor (d : Data) (k a b M : ℕ) (s : Live (b-1)) (hb : 0 < b)
    (room : b ≤ a+max 1 ⌊d.β*a⌋₊) (h : Floor s.bank a) (hm : b ≤ M+1) :
    (decideStage d k a b M s).Floor b := by
  have hp : Floor (rotate d.χ d.n d.ω d.o d.β a b s.bank) ((b-1)+1) := by
    rw [show b-1+1 = b by omega]
    refine ⟨weak_grade _ _ _ _ _ _ _ room _ h.1,?_⟩
    intro x hx
    have := tail_floor hx
    omega
  have hr := next_floor d a b M s room h hm
  unfold decideStage
  split <;> first | exact hp | exact hr

theorem run_floor (d : Data) (ha : 0 < d.a₀) (hq : 1 ≤ d.q)
    (room : ∀ k, d.scale (k+1) ≤ d.scale k+max 1 ⌊d.β*d.scale k⌋₊) (k : ℕ) :
    (run d k).Floor (d.scale k) := by
  have inc (j : ℕ) : d.scale j ≤ d.scale (j+1) := by
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (Nat.le_succ j)) (Nat.cast_nonneg _)
  have pos (j : ℕ) : 0 < d.scale j := by
    apply Nat.ceil_pos.mpr
    exact mul_pos (by exact_mod_cast ha) (pow_pos (by linarith) j)
  induction k with
  | zero => exact first_floor _ _ _ (inc 0)
  | succ k ih =>
    rw [run]
    split
    next s hh =>
      rw [hh] at ih
      have := inc (k+1)
      exact step_floor _ _ _ _ _ _ (pos _) (room k) ih (by omega)
    next c hh => rw [hh] at ih; exact ih
    next c hh => rw [hh] at ih; exact ih

theorem admissible_floor (d : Data) {lo hi β : ℝ} (h : d.schedule.Admissible lo hi β) (k : ℕ) :
    (run d k).Floor (d.scale k) := by
  apply run_floor d h.a0_pos (le_trans h.compact.1.le h.compact.2.1.le) _ k
  intro j
  exact (h.floor j).trans (Nat.add_le_add_left (le_max_right ..) _)

theorem schedule_witness :
    ∃ d : Data, d.schedule.Admissible (7/5) (8/5) (7/10) := by
  let w := BlockStage.Sample.window
  exact ⟨{ofWindow w (3/2) with a₀ := 100}, by exact Schedule.witness_admissible⟩

theorem sample_run :
    let w := BlockStage.Sample.window
    let d := ofWindow w (4/3)
    ∃ c, run d 1 = .born c ∧ c.index = 0 ∧ c.base = Birth.Geometry.Ival.point 0 ∧
      c.block = w.block ∧ c.threshold = 13/128 := by
  intro w d
  have s0 : d.scale 0 = 3 := by norm_num [d,w,ofWindow,BlockStage.Sample.window,Data.scale]
  have s1 : d.scale 1 = 4 := by norm_num [d,w,ofWindow,BlockStage.Sample.window,Data.scale]
  have s2 : d.scale 2 = 6 := by norm_num [d,w,ofWindow,BlockStage.Sample.window,Data.scale]
  change ∃ c, decideStage d 0 (d.scale 0) (d.scale 1) (d.scale 2-1)
    (first d (d.scale 0) (d.scale 1)) = .born c ∧ _
  rw [s0,s1,s2]
  have hb : decision d 3 4 (first d 3 4) = .born := (first_decision ..).trans Spin.Sample.decision_born
  simp only [decideStage,hb,Status.born.injEq,exists_eq_left',observe_first]
  exact ⟨True.intro,rfl,rfl,Spin.Sample.sample_threshold⟩

end ImbrieModel.ScaleRun
