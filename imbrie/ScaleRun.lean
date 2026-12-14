import imbrie.ScaleRunArchive

/-! Iterate the ordinary one-spin stage to the first eligible candidate. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.ScaleRun
open Prefix RegularRun
open Birth.Stage (Cutoff Numerics)
open Birth.Geometry (Ival)

structure Data where
  χ : Cutoff
  n : Numerics
  ω : Disorder
  o : ℤ
  γ : ℝ
  β : ℝ
  Cdim : ℝ
  a₀ : ℕ
  q : ℝ

def Data.scale (d : Data) (k : ℕ) := ⌈(d.a₀ : ℝ)*d.q^k⌉₊

structure Live (N : ℕ) where
  bank : Archive 1 N
  requirement : Option ℕ

def first (d : Data) (a b : ℕ) : Live (b-1) :=
  let s := start d.χ d.n d.γ d.ω d.o 1 (b-1) (a-1)
  let seeded := s.packets.any fun p => decide (p.born = 0 ∨ p.raw.value ≠ 0)
  ⟨s,if seeded then some a else none⟩

def observe {N} (d : Data) (a b : ℕ) (s : Live N) : Trial N :=
  let next := rotate d.χ d.n d.ω d.o d.β a b s.bank
  let O := principals s.bank.state a b
  let t := d.n.ε ^ (d.n.κB*a)
  ⟨next.state,next.packets,s.requirement.isSome,
    O.any fun x => decide ((newRaw d.χ d.n d.ω d.o s.bank.state x).value ≠ 0),
    decide (gap₂ (boxHam d.γ d.ω d.o 1) < (Real.sqrt (d.Cdim*a)+1)*t),
    Birth.Records.radius (Ival.point d.o) d.ω * t⟩

theorem observe_first (d : Data) (a b : ℕ) :
    observe d a b (first d a b) = trial d.χ d.n d.ω d.o d.γ d.β d.Cdim a b := by
  unfold observe first trial
  dsimp only
  congr 1
  split <;> simp_all [start,old]

def decision {N} (d : Data) (a b : ℕ) (s : Live N) :=
  if a < s.requirement.getD a then Decision.deferred
  else (observe d a b s).decision d.ω d.o b

theorem first_decision (d : Data) (a b : ℕ) :
    decision d a b (first d a b) =
      (trial d.χ d.n d.ω d.o d.γ d.β d.Cdim a b).decision d.ω d.o b := by
  rw [decision,observe_first]
  have h : ((first d a b).requirement.getD a) = a := by
    unfold first
    dsimp only
    split <;> rfl
  simp [h]

theorem first_finish (d : Data) (a b : ℕ) :
    finish d.ω d.o b (observe d a b (first d a b)) =
      RegularRun.run d.χ d.n d.ω d.o d.γ d.β d.Cdim a b := by rw [observe_first]; rfl

def ofWindow (w : BlockStage.Window) (q : ℝ) : Data :=
  ⟨w.χ,w.n,w.ω,w.o,w.γ,w.β,w.Cdim,w.a,q⟩

theorem window_first (w : BlockStage.Window) (q : ℝ) :
    finish w.ω w.o w.b (observe (ofWindow w q) w.a w.b (first (ofWindow w q) w.a w.b)) =
      w.first := first_finish ..

structure Candidate where
  horizon : ℕ
  bank : Archive 1 horizon
  index : ℕ
  scale : ℕ
  requirement : ℕ
  base : Ival
  quantum : Ival
  block : Op 1
  threshold : ℝ

inductive Status (N : ℕ) where
  | live (s : Live N)
  | born (c : Candidate)
  | failedGap (c : Candidate)

def decideStage (d : Data) (k a b M : ℕ) (s : Live (b-1)) : Status M :=
  let t := observe d a b s
  let post := rotate d.χ d.n d.ω d.o d.β a b s.bank
  let req := s.requirement.getD a
  let point := Ival.point d.o
  let c : Candidate := ⟨b-1,post,k,a,req,point,point,t.block d.ω d.o b,t.birthThreshold⟩
  match decision d a b s with
  | .born => .born c
  | .failedGap => .failedGap c
  | .idle => .live ⟨raise M post,none⟩
  | .deferred =>
    let due := if t.freshSeed || t.originalEvent then max b req else req
    .live ⟨raise M post,some due⟩

def run (d : Data) : (k : ℕ) → Status (d.scale (k+1)-1)
  | 0 => .live (first d (d.scale 0) (d.scale 1))
  | k+1 => match run d k with
    | .live s => decideStage d k (d.scale k) (d.scale (k+1)) (d.scale (k+2)-1) s
    | .born c => .born c
    | .failedGap c => .failedGap c

def Status.Exact {N} (v : Status N) (d : Data) : Prop :=
  match v with
  | .live s => s.bank.state.Exact d.γ d.ω d.o
  | .born c | .failedGap c => c.bank.state.Exact d.γ d.ω d.o

theorem step_exact (d : Data) (k a b M : ℕ) (s : Live (b-1))
    (h : s.bank.state.Exact d.γ d.ω d.o) : (decideStage d k a b M s).Exact d := by
  have hw := weak_exact d.χ d.n d.ω d.o d.β a b s.bank.state d.γ h
  have hr := raise_exact M (rotate d.χ d.n d.ω d.o d.β a b s.bank) d.γ d.ω d.o hw
  unfold decideStage
  split <;> first | exact hw | exact hr

theorem run_exact (d : Data) (k : ℕ) : (run d k).Exact d := by
  induction k with
  | zero => exact Prefix.run_exact ..
  | succ k ih =>
    rw [run]
    split
    next s h => rw [h] at ih; exact step_exact _ _ _ _ _ _ ih
    next c h => rw [h] at ih; exact ih
    next c h => rw [h] at ih; exact ih

theorem sample_stop (q : ℝ) :
    let w := BlockStage.Sample.window
    let d := ofWindow w q
    ∃ c, decideStage d 0 w.a w.b (w.c-1) (first d w.a w.b) = .born c ∧
      c.base = Ival.point w.o ∧ c.block = w.block ∧ c.threshold = 13/128 := by
  intro w d
  unfold decideStage
  rw [first_decision]
  have hb : (trial d.χ d.n d.ω d.o d.γ d.β d.Cdim w.a w.b).decision d.ω d.o w.b = .born :=
    RegularRun.Spin.Sample.decision_born
  rw [hb]
  refine ⟨_,rfl,rfl,?_,?_⟩
  · change (observe d w.a w.b (first d w.a w.b)).block _ _ _ = _
    rw [observe_first]; rfl
  · change (observe d w.a w.b (first d w.a w.b)).birthThreshold = _
    rw [observe_first]; exact RegularRun.Spin.Sample.sample_threshold

end ImbrieModel.ScaleRun
