import imbrie.QAGaugeCarryQuote
import imbrie.QAGaugeReach
import imbrie.QAGaugeCarryLocal
import imbrie.QFEtHp

/-! # Geometric summation of assigned entries by grade and distance -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QAGauge.Track

variable {L : ℕ} {N : ℕ} {T : QUNv.TwoRun L} {B : Chosen T} {V : ℕ → Finset (Fin L)}
  {G : Finset (Fin L)} {C D W ε us r f : ℝ} {M : ℕ} {z : ℤ} {φ : Fin L → ℝ}

def Entry.radius (φ : Fin L → ℝ) (a : Entry L) := max (a.grade : ℝ) (QRS4C.sFloor φ a.sites)

def Entry.shell (φ : Fin L → ℝ) (a : Entry L) := ⌊a.radius φ⌋₊

def Entry.reach (M : ℕ) (z : ℤ) (φ : Fin L → ℝ) (f : ℝ) (a : Entry L) :=
  1 ≤ a.grade ∧ |a.site - z| ≤ (↑M : ℤ) * (↑(a.shell φ) + 1) ∧
    exitGrade M f ≤ a.shell φ ∧ 2 * f ≤ M * a.radius φ

theorem costs_grade (hx : Extra T N B G V) (hv : ∀ j, j+1 < N → V (j+1) ⊆ V j)
    (hL : Later T N) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (h : ∀ j < N, LocalMass (V j) (T.zA j) C D)
    (hg : ∀ i ∈ costs T B G N, 1 ≤ (data T i).grade) (x : ℤ) (p : ℕ) :
    ∑ i ∈ (costs T B G N).filter (fun i => (data T i).label = (x,p)), (data T i).mass ≤
      (4 * C * D) ^ p := by
  by_cases hp : 1 ≤ p
  · refine (costs_sum hx hv hL (by positivity : 0 ≤ (C+C) * D ^ p) (fun j hj => (h j hj).bound x p)).trans ?_
    rw [← mul_assoc, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (p : ℝ)+1 ≤ 2 ^ p := by exact_mod_cast I1G1Aux.succ_le_two_pow p
    have h2 : C+C ≤ (2*C)^p := by
      have := pow_le_pow_right₀ (by linarith : 1 ≤ 2*C) hp
      rw [pow_one] at this
      linarith
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_pow,show (2 : ℝ) * (2*C) = 4*C by ring]
  · rw [Finset.sum_eq_zero]
    · positivity
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.1 hi
    exact (hp ((hg i hi).trans_eq (Prod.mk.inj he).2)).elim

def tail (D W ε us : ℝ) (M : ℕ) (f : ℝ) :=
  2 * W * (2 * (M : ℝ) + 1) * (4 * D * ε ^ us) ^ (exitGrade M f) / (1 - 4 * D * ε ^ us)

theorem costs_tail (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 ≤ r) (hD : 1 ≤ D)
    (hus : 0 ≤ us - r * M / 2) (hq : 4 * D * ε ^ (us - r * M / 2) < 1)
    (hreg : ∀ x p, ∑ i ∈ (costs T B G N).filter (fun i => (data T i).label = (x,p)),
      (data T i).mass ≤ D ^ p)
    (h : ∀ i ∈ costs T B G N, (data T i).reach M z φ f) :
    charges T B G N W ε us φ ≤ ε ^ (r * f) * tail D W ε (us - r * M / 2) M f := by
  let s := fun i => (data T i).shell φ
  let v := us - r * M / 2
  have hg : ∀ i, (data T i).grade ≤ s i := fun i => Nat.le_floor (le_max_left ..)
  have ht := QFEtHp.fiber_bound (costs T B G N) s (fun i => (data T i).mass)
    (exitGrade M f) hW (by positivity : 0 ≤ 2 * (M : ℝ) + 1) (by positivity) (Real.rpow_nonneg hε.le _) hq
    (fun _ hi => (h _ hi).2.2.1)
    (shell_mass (z := z) (M := M) (grade := fun i => (data T i).grade)
      (site := fun i => (data T i).site) hD (fun _ _ => abs_nonneg _) hreg (fun i _ => hg i)
      (fun _ hi => (h _ hi).2.1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hε.le _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  let a := data T i
  have hai : 0 ≤ a.radius φ := (Nat.cast_nonneg a.grade).trans (le_max_left ..)
  have hle : (s i : ℝ) ≤ a.radius φ := Nat.floor_le hai
  have hu : 2*f ≤ M * a.radius φ := (h i hi).2.2.2
  have he : us * a.radius φ ≥ r * f + v * (s i : ℝ) := by
    unfold v
    linarith only [mul_le_mul_of_nonneg_left hu hr,mul_le_mul_of_nonneg_left hle hus]
  have hh := Real.rpow_le_rpow_of_exponent_ge hε hε1 he
  rw [Real.rpow_add hε,Real.rpow_mul hε.le v (s i : ℝ),Real.rpow_natCast] at hh
  unfold Entry.price QPS2.env
  simp only [Nat.cast_zero,max_eq_left (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (mul_nonneg hW (abs_nonneg a.weight))) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  change 2 * (W * |a.weight| * (ε ^ (r * f) * (ε ^ v) ^ s i)) =
    ε ^ (r * f) * (2 * W * |a.weight| * (ε ^ v) ^ s i)
  ring

end QAGauge.Track
