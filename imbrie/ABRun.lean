import imbrie.ABStage
import imbrie.CrowdedRun

noncomputable section
open MBL
open scoped Classical
namespace ImbrieModel.RegularStage.Controller
open CrowdedRun
open CrowdedRun.Volume (setup Live Status first state)
open RecordStage.Words

def step (d : ScaleRun.Volume.Params) (C : ℝ) (k a b M : ℕ) (s : Live (setup d C) L) :
    Status (setup d C) L :=
  let v := weak s.state d.β k a b d.ω (b-1)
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


theorem step_eq_crowded (d : ScaleRun.Volume.Params) (C : ℝ) (k a b M : ℕ) (s : Live (setup d C) L)
    (h : Stage.allCrowded s.state d.β k a b) : step d C k a b M s = Volume.step d C k a b M s := by
  have none : (Stage.chosen s.state a b).find? (fun x => !(Stage.principal s.state d.β k a x).crowded) = none := by
    apply List.find?_eq_none.mpr
    intro x hx; simp [h x hx]
  simp only [Volume.step,none,step,weak_crowded _ _ _ _ _ _ _ h]
  generalize ScaleRun.Scan.phase d.toData d.geo d.Ccmp L a b s.waiting (Stage.seeds s.state d.β k a b d.ω) = res
  cases res with
  | oversized => rfl
  | ready W xs => cases xs <;> rfl

theorem run_eq_crowded (d : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ)
    (h : ∀ j < k, Stage.allCrowded (state (Volume.run d C L j)) d.β j (d.scale j) (d.scale (j+1))) :
    run d C L k = Volume.run d C L k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,ih (fun j hj => h j (by omega)),Volume.run]
    cases eq : Volume.run d C L k with
    | stopped => rfl
    | live s =>
      have hc := h k (by omega); rw [eq] at hc
      exact step_eq_crowded _ _ _ _ _ _ _ hc

theorem no_noncrowded (d : ScaleRun.Volume.Params) (C : ℝ) (L k j : ℕ) (s : Live (setup d C) L)
    (x : Birth.Records.Record L) : run d C L k ≠ .stopped j s (.noncrowded x) := by
  induction k with
  | zero => intro h; cases h
  | succ k ih =>
    rw [run]; split
    next _ _ _ eq => simpa only [eq] using ih
    next v _ => unfold step; dsimp only; split <;> simp

theorem step_spec (d : ScaleRun.Volume.Params) (C : ℝ) (k a b M : ℕ) (s : Live (setup d C) L)
    (w : Disorder) (h : s.state.Exact d.ω w ∧ s.state.tail.Converges w) :
    let t := state (step d C k a b M s)
    t.Exact d.ω w ∧ t.tail.Converges w := by
  have he := weak_exact s.state d.β k a b (b-1) d.ω w h.1
  have hc : (weak s.state d.β k a b d.ω (b-1)).tail.Converges w :=
    ⟨h.2,(Series.converges w _ _ _ _ (0:Op L)).summable⟩
  unfold step; dsimp only; split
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


end ImbrieModel.RegularStage.Controller
