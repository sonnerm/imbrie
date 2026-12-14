import imbrie.QAGaugeCarrySeat
import imbrie.QAGaugeCarry
import imbrie.QAGaugePinchRun

/-! # A single space-time register for both assigned sectors -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QAGauge.Track

variable {L : ℕ} {N : ℕ} {T : QUNv.TwoRun L} {B : Chosen T} {V : ℕ → Finset (Fin L)}
  {G : Finset (Fin L)} {p : ℕ} {x : ℤ} {D : ℝ}

def costNames (T : QUNv.TwoRun L) (B : Chosen T) (G : Finset (Fin L)) (j : ℕ) : Finset (Name (T.zA j)) :=
  seats T.W.P (T.zA j) (T.reg j) (T.bs j) (T.tA j) G (B j)

abbrev Timed (T : QUNv.TwoRun L) := Σ j : ℕ, Name (T.zA j)

def costs (T : QUNv.TwoRun L) (B : Chosen T) (G : Finset (Fin L)) (N : ℕ) : Finset (Timed T) :=
  (Finset.range N).sigma (costNames T B G)

def data (T : QUNv.TwoRun L) (i : Timed T) : Entry L := info (T.zA i.1) i.2

def Entry.label (a : Entry L) := (a.site,a.grade)

def Entry.mass (a : Entry L) := |a.weight|

def costFiber (T : QUNv.TwoRun L) (B : Chosen T) (G : Finset (Fin L)) (x : ℤ) (p : ℕ) (j : ℕ) :=
  (costNames T B G j).filter fun i => (info (T.zA j) i).label = (x,p)

theorem eligible_fiber (hx : Extra T N B G V) {j : ℕ} (hj : j < N)
    {i : Name (T.zA j)} (hi : i ∈ costFiber T B G x p j) : atGrade (V j) (T.zA j) x p i := by
  obtain ⟨hi,he⟩ := Finset.mem_filter.1 hi
  exact ⟨seats_eligible (hx.left j hj).asg (fun _ h => (hx.chosen j hj _ h).2) hi,he⟩

def Later (T : QUNv.TwoRun L) (N : ℕ) : Prop :=
  ∀ j, j+1 < N → j < min (T.W.P.a (T.rA (j+1)).Y.st.k) (T.W.P.ashell (T.rA (j+1)).Y.st.k)

theorem costs_sum (hx : Extra T N B G V) (hv : ∀ j, j+1 < N → V (j+1) ⊆ V j)
    (hL : Later T N) (hD : 0 ≤ D)
    (h : ∀ j < N, ∀ s : Finset (Name (T.zA j)), (∀ i ∈ s, atGrade (V j) (T.zA j) x p i) →
      ∑ i ∈ s, (info (T.zA j) i).mass ≤ D) :
    ∑ i ∈ (costs T B G N).filter (fun i => (data T i).label = (x,p)), (data T i).mass ≤
      ((p : ℝ)+1) * D := by
  have hsplit : (costs T B G N).filter (fun i => (data T i).label = (x,p)) =
      (Finset.range N).sigma (costFiber T B G x p) := by
    ext ⟨j,i⟩
    rw [Finset.mem_filter,costs,Finset.mem_sigma,Finset.mem_sigma,costFiber,Finset.mem_filter,and_assoc]
    rfl
  rw [hsplit, Finset.sum_sigma]
  refine withdrawals (w := fun j i => (info (T.zA j) i).mass) (p := p)
    hD (fun j hj _ hi => eligible_fiber hx hj hi) h ?_
  intro j hp hj s hs
  let g := stepA T j
  let π := T.πA (j+1)
  let lng := I1JPass.IsLongF T.W.P (T.rA (j+1)).Y.st
  exact merge (oldName g) (newName T.W.P g (T.cnj j) π lng) (old_injective g)
    (old_of_low T.W.P g (T.cnj j) π lng (hp.trans_lt (hL j hj)))
    (back T.W.P g (T.cnj j) π lng (hv j hj) (fun _ => rfl))
    (fun i => congrArg Entry.mass (same_info T.W.P g (T.cnj j) π lng i))
    _ (fun _ hi => eligible_fiber hx (Nat.lt_of_succ_lt hj) hi)
    (fun k hi => seats_skip G (B j) k (Finset.mem_filter.1 hi).1) s hs

end QAGauge.Track
