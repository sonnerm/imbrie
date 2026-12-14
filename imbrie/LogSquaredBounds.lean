import imbrie.FiniteOrderBounds

/-! # A spatially weighted budget for a linear number of bare-gap rotations -/
noncomputable section
open BoundedMBL Filter
namespace ImbrieModel.Multiscale.LogSquaredSweep
open FiniteOrder

def μ (k : ℕ) (t : ℝ) := t/32-16*(k:ℝ)
def slack (t : ℝ) := Real.exp (t/16)
def gen (k : ℕ) (t : ℝ) := Real.exp (-(order k-1/3)*t)

structure Prices (n k : ℕ) (t : ℝ) : Prop where
  pos : 0 ≤ t
  lower : t/64 ≤ μ (k+1) t
  room : 2 ≤ μ (k+1) t
  generator : 12*Real.exp (μ k t*2)*(slack t*mass k t)/Real.exp (-t/8) ≤ gen k t
  input : slack t*reserve k t + slack t*reserve k t + slack t*mass k t ≤ bulkMass t
  accepted : 2*(slack t*mass k t) ≤ bulkMass t
  motion : 2*gen k t ≤ 1/((n:ℝ)+1)
  correction : 6*(bulkMass t*gen k t) ≤ mass (k+1) t

theorem prices : ∀ᶠ t : ℝ in atTop, ∀ n k : ℕ, (n:ℝ) ≤ t/2048 → k < n → Prices n k t := by
  filter_upwards [eventually_ge_atTop (128:ℝ),
    QuadraticSweep.absorb 12 (a:=1/3) (b:=1/4) (by norm_num),
    QuadraticSweep.absorb 260 (a:=7/8) (b:=3/4) (by norm_num),
    QuadraticSweep.absorb 130 (a:=1/2) (b:=0) (by norm_num),
    QuadraticSweep.absorb 6 (a:=5/12) (b:=1/4) (by norm_num)] with t large invC bulkC motC corrC
  intro n k hn hk
  have t0 : 0 ≤ t := by linarith
  have kr : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
  have k0 := Nat.cast_nonneg (α:=ℝ) k
  have n0 := Nat.cast_nonneg (α:=ℝ) n
  have one : 1 ≤ Real.exp (t/64) := Real.one_le_exp (by positivity)
  have poly := Real.add_one_le_exp (t/64)
  have pr : 4*(k:ℝ)+2 ≤ 260*Real.exp (t/64) := by linarith
  have pn : 2*((n:ℝ)+1) ≤ 130*Real.exp (t/64) := by linarith
  have krμ : μ k t ≤ t/32 := by unfold μ; linarith
  have nextμ : t/64 ≤ μ (k+1) t := by unfold μ; push_cast; linarith
  have ep : ∀ {a b : ℝ}, a ≤ b → Real.exp (a*t) ≤ Real.exp (b*t) :=
    fun h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h t0)
  have bulk : (4*(k:ℝ)+2)*(slack t*Real.exp (-t)) ≤ bulkMass t := by
    calc
      _ ≤ (260*Real.exp (t/64))*(slack t*Real.exp (-t)) := mul_le_mul_of_nonneg_right pr (by unfold slack; positivity)
      _ = 260*Real.exp ((-59/64)*t) := by unfold slack; rw [mul_assoc,← Real.exp_add,← Real.exp_add]; congr 2; ring
      _ ≤ 260*Real.exp (-(7/8)*t) := by gcongr; norm_num
      _ ≤ _ := bulkC
  have slack0 : 0 ≤ slack t := (Real.exp_pos _).le
  have raw0 : 0 ≤ mass k t := (Real.exp_pos _).le
  have mass0 := mass_le t0 k
  have costInv : 12*Real.exp (t/4) ≤ Real.exp (1/3*t) := by
    have h := mul_le_mul_of_nonneg_right invC (Real.exp_pos ((1/3+1/4)*t)).le
    rw [mul_assoc,← Real.exp_add,← Real.exp_add] at h
    convert h using 2 <;> congr 1 <;> ring
  refine ⟨t0,nextμ,by linarith,?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ 12*Real.exp ((t/32)*2)*(slack t*mass k t)/Real.exp (-t/8) := by gcongr
      _ = (12*Real.exp (t/4))*mass k t := by
        unfold slack
        have h : Real.exp (t/4) = Real.exp (t/32*2)*Real.exp (t/16)/Real.exp (-t/8) := by
          rw [← Real.exp_add,← Real.exp_sub]; congr 1; ring
        rw [h]; ring
      _ ≤ Real.exp (1/3*t)*mass k t := mul_le_mul_of_nonneg_right costInv (Real.exp_pos _).le
      _ = _ := by unfold mass gen; rw [← Real.exp_add]; congr 1; ring
  · apply le_trans _ bulk
    unfold reserve
    nlinarith only [mul_le_mul_of_nonneg_left mass0 slack0, mul_nonneg slack0 (Real.exp_pos (-t)).le]
  · apply le_trans _ bulk
    have h := mul_le_mul_of_nonneg_left mass0 (show 0 ≤ slack t from (Real.exp_pos _).le)
    nlinarith only [h,mul_nonneg k0 (mul_nonneg (show 0 ≤ slack t from (Real.exp_pos _).le) (Real.exp_pos (-t)).le)]
  · apply (le_div_iff₀ (by positivity)).mpr
    have gd : gen k t ≤ Real.exp (-(2/3)*t) := by
      apply ep
      unfold order
      linarith
    calc
      _ = (2*((n:ℝ)+1))*gen k t := by ring
      _ ≤ (130*Real.exp (t/64))*Real.exp (-(2/3)*t) := mul_le_mul pn gd (Real.exp_pos _).le (by positivity)
      _ = 130*Real.exp ((1/64-2/3)*t) := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
      _ ≤ 130*Real.exp (-(1/2)*t) := by gcongr; norm_num
      _ ≤ 1 := by simpa using motC
  · unfold bulkMass gen mass
    rw [← Real.exp_add,show -(3/4:ℝ)*t+ -(order k-1/3)*t = -(5/12)*t+ -(order k)*t by ring,
      Real.exp_add,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right corrC (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]
    congr 1
    unfold order
    push_cast
    ring

end ImbrieModel.Multiscale.LogSquaredSweep
