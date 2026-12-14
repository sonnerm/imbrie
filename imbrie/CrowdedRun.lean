import imbrie.CrowdedStageExact
import imbrie.ScaleRunVolume

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun.Volume
open Birth.Geometry (Waiting Ival)
open RecordStage.Words

/-- The bound C is fixed with the cutoff, before the prefix. -/
def setup (d : ScaleRun.Volume.Params) (C : ℝ) : Setup := ⟨d.χ,d.n,d.γ,d.o,C⟩

inductive Reason (L : ℕ) where
  | noncrowded (source : Birth.Records.Record L)
  | size (waiting : Waiting)
  | candidates (roster : List (Waiting × Ival))

structure Live (d : Setup) (L : ℕ) where
  state : State d L
  waiting : Finset Waiting

inductive Status (d : Setup) (L : ℕ) where
  | live (s : Live d L)
  | stopped (k : ℕ) (s : Live d L) (why : Reason L)

def first (d : ScaleRun.Volume.Params) (C : ℝ) (L a b : ℕ) : Live (setup d C) L :=
  ⟨initial (setup d C) (Birth.Stage.hardMask d.n.τ0 d.ω) d.ω L (b-1) (a-1),
   (ScaleRun.Volume.first d L a b).waiting⟩

def step (d : ScaleRun.Volume.Params) (C : ℝ) (k a b M : ℕ) (s : Live (setup d C) L) :
    Status (setup d C) L :=
  let p := Stage.principal s.state d.β k a
  match (Stage.chosen s.state a b).find? (fun x => !(p x).crowded) with
  | some x => .stopped k s (.noncrowded x.data)
  | none =>
    let v := Stage.weak s.state d.β k a b d.ω (b-1)
    let scan := ScaleRun.Scan.phase d.toData d.geo d.Ccmp L a b s.waiting (Stage.seeds s.state d.β k a b d.ω)
    match scan with
    | .oversized W w => .stopped k ⟨v,W⟩ (.size w)
    | .ready W [] => .live ⟨v.raise d.ω M,W⟩
    | .ready W (x::xs) => .stopped k ⟨v,W⟩ (.candidates (x::xs))

def run (d : ScaleRun.Volume.Params) (C : ℝ) (L : ℕ) : ℕ → Status (setup d C) L
  | 0 => .live (first d C L (d.scale 0) (d.scale 1))
  | k+1 => match run d C L k with
    | .stopped n s reason => .stopped n s reason
    | .live s => step d C k (d.scale k) (d.scale (k+1)) (d.scale (k+2)-1) s

def state {d : Setup} {L} : Status d L → State d L
  | .live s | .stopped _ s _ => s.state

theorem post_converges {d : Setup} {L} (s : State d L) (β : ℝ) (k a b N : ℕ) (u w : Disorder)
    (h : s.tail.Converges w) : (Stage.weak s β k a b u N).tail.Converges w :=
  ⟨h,(Series.converges w _ _ _ _ (0:Op L)).summable⟩

theorem step_spec (d : ScaleRun.Volume.Params) (C : ℝ) (k a b M : ℕ) (s : Live (setup d C) L)
    (w : Disorder) (h : s.state.Exact d.ω w ∧ s.state.tail.Converges w) :
    let t := state (step d C k a b M s)
    t.Exact d.ω w ∧ t.tail.Converges w := by
  unfold step
  dsimp only
  split
  · exact h
  next hn =>
    have crowd : Stage.allCrowded s.state d.β k a b := by
      intro x hx
      have := List.find?_eq_none.mp hn x hx
      simpa using this
    have he := Stage.weak_exact s.state d.β k a b (b-1) d.ω w crowd h.1
    have hc := post_converges s.state d.β k a b (b-1) d.ω w h.2
    split
    · exact ⟨he,hc⟩
    · exact ⟨raise_exact _ _ _ _ he hc,Tail.expose_converges _ _ _ _ hc⟩
    · exact ⟨he,hc⟩

theorem run_exact (d : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ) (w : Disorder) :
    let s := state (run d C L k)
    s.Exact d.ω w ∧ s.tail.Converges w := by
  induction k with
  | zero => exact ⟨initial_exact ..,(Producer.deferred_spec ..).1⟩
  | succ k ih =>
    rw [run]
    split
    next n s reason h => simpa only [h] using ih
    next s h => exact step_spec _ _ _ _ _ _ _ _ (by simpa only [h,state] using ih)

end ImbrieModel.CrowdedRun.Volume
