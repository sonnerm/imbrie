import imbrie.ScaleRunFullGrades
import imbrie.PrefixInventoryGeometry

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.ScaleRun
open Prefix Birth.Geometry

/-- Before the first birth, a primitive interval has a clipped one-site buffer. -/
def SpanBound {L b} (x : Term L b) := min L (x.visit.len+2) ≤ 3*x.degree

theorem prefix_span {L b} (x : Term L b) (h : Prefix.Inventory.Short x) : SpanBound x := by
  have := x.positive
  change x.visit.len ≤ x.degree at h
  unfold SpanBound; omega

theorem clipped_span {L b} (o : ℤ) (hL : 0 < L) (x : Term L b) (h : SpanBound x) :
    (FullBox.footprint o L x.visit).len ≤ 3*x.degree := by
  unfold SpanBound at h
  simp only [FullBox.footprint,Ival.pad,Ival.clip,Ival.ofEnds,Ival.len,Ival.hi] at *
  omega

theorem generator_span {L N} (d : Data) (a : ℕ) (s : State L N) (x : Regular L) :
    SpanBound (FullBox.generator d.χ d.n d.ω d.o d.β a s x) :=
  (min_le_left ..).trans (FullBox.generator_span d a s x)

theorem bracket_span {L} (g : Generator L) (x : Regular L) (j : Joins g.visit x.visit)
    (hg : SpanBound g) (hx : SpanBound x) : SpanBound (bracket g x) := by
  have := Prefix.Inventory.hull_len g.visit x.visit j
  change min L ((g.visit.hull x.visit).len+2) ≤ 3*(g.degree+x.degree)
  unfold SpanBound at hg hx; omega

namespace Volume
variable {L N : ℕ}

def Status.Floor (v : Status L N) (a : ℕ) : Prop :=
  match v with
  | .live s => ScaleRun.Floor s.bank a
  | .stopped s => ScaleRun.Floor s.bank (match s.reason with
      | .shell _ => s.scale
      | _ => s.horizon+1)

theorem step_floor (d : Params) (k a b M : ℕ) (s : Live L (b-1))
    (h : ScaleRun.Floor s.bank a) (hb : 0 < b) (hm : b ≤ M+1)
    (room : b ≤ a+max 1 (FullBox.paid L d.β a)) :
    (step d k a b M s).Floor b := by
  let t := FullBox.rotate d.χ d.n d.ω d.o d.β a b s.bank
  have listed : ∀ x ∈ t.state.regular, b ≤ x.degree :=
    FullBox.weak_grade _ _ _ _ _ _ _ room _ h.1
  have post : ScaleRun.Floor t ((b-1)+1) := by
    rw [show b-1+1=b by omega]
    exact ⟨listed,fun x hx => by have := tail_floor hx; omega⟩
  have lifted : ScaleRun.Floor (raise M t) b :=
    ⟨raise_floor _ _ _ (by omega) listed,fun x hx => by have := tail_floor hx; omega⟩
  unfold step
  dsimp only
  split
  · exact h
  · split
    · exact post
    · exact lifted
    · split
      · split <;> exact post
      · exact post

theorem run_floor (d : Params) (L k : ℕ) {lo hi β : ℝ} (ad : d.schedule.Admissible lo hi β) :
    (run d L k).Floor (d.scale k) := by
  have hq : 1 ≤ d.q := le_trans ad.compact.1.le ad.compact.2.1.le
  have inc (j : ℕ) : d.scale j ≤ d.scale (j+1) := by
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (Nat.le_succ j)) (Nat.cast_nonneg _)
  have pos (j : ℕ) : 0 < d.scale j := by
    apply Nat.ceil_pos.mpr
    exact mul_pos (Nat.cast_pos.mpr ad.a0_pos) (pow_pos (by linarith) j)
  induction k with
  | zero =>
    constructor
    · intro x hx
      have hh := Prefix.run_floor d.χ d.n (d.scale 1-1) (Birth.Stage.hardMask d.n.τ0 d.ω)
        d.γ d.ω d.o L (d.scale 0-1) x hx
      omega
    · intro x hx
      have hh := tail_floor hx
      have hi := inc 0
      omega
  | succ k ih =>
    rw [run]
    split
    next s hh =>
      rw [hh] at ih
      apply step_floor _ _ _ _ _ _ ih (pos _)
      · have := inc (k+1); omega
      · exact (ad.floor k).trans (Nat.add_le_add_left ((le_max_right ..).trans (le_max_right ..)) _)
    next s hh => rw [hh] at ih; exact ih

end Volume
end ImbrieModel.ScaleRun
