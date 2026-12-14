import imbrie.ext.bounded_mbl.CanonicalSecondRotation

/-! # Elimination before conjugating the remainder by the island frame

The background can contain a whole resonant island of arbitrary size. Only
the commutator of its matrix with the chosen generator enters this estimate.
All spatial weights in the new Lie remainder belong to the original sites. -/

open MBL Matrix NormedSpace MBL.Imbrie
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.SweptPulledLie
open Interaction
variable {L : ℕ} {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]

def kept (R : Interaction L χ) (V : Interaction L κ) := R.append (scaled (-1) V)

theorem kept_total (R : Interaction L χ) (V : Interaction L κ) : (kept R V).total=R.total-V.total := by
  simp [kept,append_total,scaled_total,sub_eq_add_neg]

private theorem kept_bounded {R : Interaction L χ} {V : Interaction L κ} {μ b v : ℝ}
    (hr : R.Bounded μ b) (hv : V.Bounded μ v) : (kept R V).Bounded μ (b+v) := by
  apply bounded_append hr
  intro i
  simpa [scaled,weight] using hv i

/-- Exact new terms arising from the accepted entries and the feedback of
the same rotation on every retained perturbation. -/
def correction (A : Interaction L ι) (R : Interaction L χ) (V : Interaction L κ) :=
  (lieTail A V elimCoeff).append (lieTail A (kept R V) transportCoeff)

theorem eliminate (A : Interaction L ι) (R : Interaction L χ) (V : Interaction L κ)
    (D : Op L) (cancel : A.total*D-D*A.total= -V.total)
    (ia : A.Intervals) (ir : R.Intervals) (iv : V.Intervals)
    {a b v ν μ : ℝ} (hn : 0≤ν) (hm : ν<μ) (ha : 0≤a) (hb : 0≤b) (hv : 0≤v)
    (ga : A.Bounded μ a) (rb : R.Bounded μ b) (vb : V.Bounded μ v) :
    let q := 4*Real.exp 1*a/(μ-ν)
    q<1 → let T := correction A R V
    exp A.total*(D+R.total)*exp (-A.total)=D+(R.total-V.total)+T.total ∧
      T.Intervals ∧ T.Bounded ν ((b+2*v)*q/(1-q)) := by
  intro q small T
  let Z := kept R V
  have zi : Z.Intervals := intervals_append ir (intervals_scaled iv _)
  have zb : Z.Bounded μ (b+v) := kept_bounded rb vb
  obtain ⟨vi,bv,sv,_⟩ := lieTail_cert_any A V elimCoeff (by norm_num [elimCoeff]) elimCoeff_bounds ia iv
    hn hm ha hv ga vb small
  obtain ⟨vz,bz,sz,_⟩ := lieTail_cert_any A Z transportCoeff (by simp [transportCoeff]) transportCoeff_bounds ia zi
    hn hm ha (add_nonneg hb hv) ga zb small
  have h1 := rotated_pass A V D cancel sv
  have h2 := rotated_kept A Z sz
  refine ⟨?_,intervals_append vi vz,?_⟩
  · have split : D+R.total=D+V.total+Z.total := by rw [show Z.total=R.total-V.total from kept_total R V]; abel
    rw [split,mul_add,add_mul,h1,h2,show Z.total=R.total-V.total from kept_total R V]
    simp only [T,correction,append_total,Z]; abel
  · have bound := bounded_append bv bz
    rw [show (b+2*v)*q/(1-q)=v*q/(1-q)+(b+v)*q/(1-q) by ring]
    exact bound

end BoundedMBL.SweptPulledLie
