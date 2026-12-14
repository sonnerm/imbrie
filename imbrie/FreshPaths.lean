import imbrie.GradedRankTests

/-! # Fresh monotone single-spin paths in the actual installed diagonal -/

open MBL MeasureTheory BoundedMBL.BareJointGaps
open ImbrieModel.ParallelRepair
open scoped ENNReal

noncomputable section
namespace ImbrieModel.Multiscale

variable {L : ℕ}

/-- Starts of length-`n` increasing adjacent runs passing through `anchor`. -/
def freshStarts (anchor : Fin L) (n : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun a => a.val ≤ anchor.val ∧ anchor.val < a.val+n ∧ a.val+n ≤ L

abbrev FreshStart (anchor : Fin L) (n : ℕ) := {a // a ∈ freshStarts anchor n}

namespace FreshStart
variable {anchor : Fin L} {n : ℕ}

theorem bounds (a : FreshStart anchor n) :
    a.val.val ≤ anchor.val ∧ anchor.val < a.val.val+n ∧ a.val.val+n ≤ L :=
  (Finset.mem_filter.mp a.property).2

def site (a : FreshStart anchor n) (k : Fin n) : Fin L :=
  ⟨a.val.val+k.val, by have hb := a.bounds.2.2; omega⟩

def window (a : FreshStart anchor n) : Finset (Fin L) :=
  Finset.univ.filter fun i => a.val.val ≤ i.val+1 ∧ i.val ≤ a.val.val+n

theorem ball_subset_window (a : FreshStart anchor n) (k : Fin n) :
    ball (a.site k) 1 ⊆ a.window := by
  intro j hj
  have h := (Finset.mem_filter.mp hj).2
  change a.val.val+k.val ≤ j.val+1 ∧ j.val ≤ a.val.val+k.val+1 at h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hk := k.isLt
  omega

/-- Configuration after the first `k` flips of the adjacent run. -/
def state (a : FreshStart anchor n) (s : Config L) (k : ℕ) : Config L :=
  fun i => if a.val.val ≤ i.val ∧ i.val < a.val.val+k then 1-s i else s i

@[simp] theorem state_zero (a : FreshStart anchor n) (s : Config L) : a.state s 0 = s := by
  funext i
  simp [state]

theorem state_succ (a : FreshStart anchor n) (s : Config L) (k : Fin n) :
    a.state s (k.val+1) = flip (a.state s k.val) (a.site k) := by
  funext i
  by_cases hi : i = a.site k
  · subst i
    simp only [state, flip_same, site, Nat.le_add_right, true_and]
    simp only [show ¬ (a.val.val+k.val < a.val.val+k.val) by omega, ite_false,
      show a.val.val+k.val < a.val.val+(k.val+1) by omega, ite_true]
  · rw [flip_other _ hi]
    have val : i.val ≠ a.val.val+k.val := fun h => hi (Fin.ext h)
    have same : i.val < a.val.val+(k.val+1) ↔ i.val < a.val.val+k.val := by omega
    simp [state, same]

def pivots (a : FreshStart anchor n) (o : ℤ) : Finset ℤ :=
  Finset.univ.image fun k : Fin n => o + ((a.site k).val : ℤ)

private theorem injective_site (a : FreshStart anchor n) : Function.Injective a.site := by
  intro j k h
  apply Fin.ext
  have eq := congrArg Fin.val h
  change a.val.val+j.val = a.val.val+k.val at eq
  omega

theorem card_pivots (a : FreshStart anchor n) (o : ℤ) : (a.pivots o).card = n := by
  have inj : Function.Injective (fun k => o + ((a.site k).val : ℤ)) := by
    intro j k eq
    apply a.injective_site
    exact Fin.ext (by exact_mod_cast (add_left_cancel eq))
  simp [pivots, Finset.card_image_of_injective _ inj]

def path (a : FreshStart anchor n) (o : ℤ) (s : Config L) : InstalledRankPath L where
  degree := n
  length := n
  pivots := a.pivots o
  left k := a.state s k.val
  right k := a.state s (k.val+1)
  center _ := 0

private theorem flip_row {i : Fin L} (o : ℤ) (s : Config L) (x : ℤ) :
    gapRow o s (flip s i) x =
      if o + (i.val : ℤ) = x then BoundedMBL.bareGapCoefficient s (flip s i) i else 0 := by
  unfold gapRow
  apply Finset.sum_eq_single i
  · intro j _ ne
    simp [BoundedMBL.bareGapCoefficient, flip_other s ne]
  · simp

private theorem spinCoefficient_ne_zero (s : Config L) (i : Fin L) :
    (BoundedMBL.bareGapCoefficient s (flip s i) i : ℝ) ≠ 0 := by
  simp only [BoundedMBL.bareGapCoefficient, flip_same]
  generalize s i = b
  fin_cases b <;> norm_num

/-- Freshness makes the complete coefficient matrix a signed permutation.
Consequently every subset of its rows has full rank. -/
theorem path_rank (a : FreshStart anchor n) (o : ℤ) (s : Config L) :
    RankFraction (fun k j => (JointWindow.rows o (a.path o s).left (a.path o s).right
      (a.path o s).pivots k j : ℝ)) 1 := by
  classical
  let p := a.path o s
  let pivot (j : Fin n) : a.pivots o := ⟨_, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  have pinj : Function.Injective pivot := by
    intro j k eq
    have eq' := congrArg Subtype.val eq
    apply a.injective_site
    change o + ((a.site j).val : ℤ) = o + ((a.site k).val : ℤ) at eq'
    exact Fin.ext (by exact_mod_cast (add_left_cancel eq'))
  let coef (k : Fin n) := (BoundedMBL.bareGapCoefficient (a.state s k.val)
    (flip (a.state s k.val) (a.site k)) (a.site k) : ℝ)
  have entry (k : Fin n) (j : a.pivots o) :
      (JointWindow.rows o p.left p.right p.pivots k j : ℝ) =
        if j = pivot k then coef k else 0 := by
    change (gapRow o (a.state s k.val) (a.state s (k.val+1)) j.val : ℝ) = _
    rw [a.state_succ s k, flip_row]
    have eq : o + ((a.site k).val : ℤ) = j.val ↔ j = pivot k := by
      constructor
      · exact fun h => Subtype.ext h.symm
      · rintro rfl; rfl
    simp [eq, coef]
  intro B
  refine ⟨B, Finset.Subset.refl _, ?_, by simp⟩
  intro v
  let x (j : a.pivots o) := ∑ k : B, if j = pivot k.val then v k / coef k.val else 0
  refine ⟨x, funext fun k => ?_⟩
  change (∑ j : a.pivots o, (JointWindow.rows o p.left p.right p.pivots k.val j : ℝ)*x j) = v k
  have sum : (∑ j : a.pivots o, (JointWindow.rows o p.left p.right p.pivots k.val j : ℝ)*x j) =
      ∑ j : a.pivots o, (if j = pivot k.val then coef k.val else 0)*x j :=
    Finset.sum_congr rfl fun j _ => congrArg (fun c : ℝ => c*x j) (entry k.val j)
  rw [sum, Finset.sum_eq_single (pivot k.val)]
  · simp only [ite_true]
    have value : x (pivot k.val) = v k/coef k.val := by
      dsimp only [x]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ neq
        have hne : pivot k.val ≠ pivot j.val := fun eq => neq (Subtype.ext (pinj eq).symm)
        simp [hne]
      · simp
    rw [value]
    field_simp [show coef k.val ≠ 0 from spinCoefficient_ne_zero _ _]
  · intro j _ hj
    simp [hj]
  · simp

end FreshStart

/-- A clear spin lies outside every repaired collar, so the installed
single-flip gap is exactly its bare gap. -/
theorem firstInstalled_clear_flip_gap (γ ε : ℝ) (o : ℤ) (ω : Disorder) (s : Config L)
    (i : Fin L) (clear : Clear (firstCollarComponents ε o L ω) i) :
    firstInstalledEnergy γ ε o ω s - firstInstalledEnergy γ ε o ω (flip s i) =
      bareEnergy ω o s - bareEnergy ω o (flip s i) := by
  classical
  let C := isolated (firstBad ε o L ω)
  have updates : CollarUpdates ω o C (bareInstalled γ o ω C) :=
    ⟨bareShift γ o ω, fun j _ => ⟨(bareGate_spec γ o ω j).2.1, (bareGate_spec γ o ω j).2.2.1⟩,
      rfl⟩
  have agree (j : Fin L) (hj : j ∈ C) (k : Fin L) (hk : k ∈ ball j 1) :
      s k = flip s i k := by
    apply Eq.symm
    apply flip_other
    intro eq
    subst k
    have bad : j ∈ firstBad ε o L ω := (Finset.mem_filter.mp hj).1
    have mask : i ∈ firstCollarMask ε o L ω :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, mem_firstBad.mp bad, hk⟩
    obtain ⟨I,hI,hi⟩ := contiguousComponents_cover mask
    exact clear I hI hi
  exact_mod_cast congrArg Complex.re (updates.clear_gap s (flip s i) agree)

namespace FreshStart
variable {anchor : Fin L} {n : ℕ}

/-- Agreement on the cropped run and its two neighbor slots determines
the whole denominator product on the clear event. -/
theorem smallProduct_congr (a : FreshStart anchor n) (γ ε width : ℝ) (o : ℤ)
    (s u : Config L) (same : ∀ i ∈ a.window, s i = u i) :
    (a.path o s).smallProduct γ ε o width = (a.path o u).smallProduct γ ε o width := by
  ext ω
  have each (clear : ω ∈ clearPivots ε o L (a.pivots o)) (k : Fin n) :
      installedGap γ ε o (a.path o s).left (a.path o s).right (a.path o s).center ω k =
      installedGap γ ε o (a.path o u).left (a.path o u).right (a.path o u).center ω k := by
    have ci := clear (a.site k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    simp only [installedGap, path, sub_zero, a.state_succ s k, a.state_succ u k,
      firstInstalled_clear_flip_gap γ ε o ω _ _ ci]
    have eq : splice (ball (a.site k) 1) (a.state s k.val) 0 =
        splice (ball (a.site k) 1) (a.state u k.val) 0 := by
      funext j
      by_cases hj : j ∈ ball (a.site k) 1
      · simp [splice, hj, state, same j (a.ball_subset_window k hj)]
      · simp [splice, hj]
    rw [← bareEnergy_flip_sub_splice ω o (a.state s k.val) 0,
      ← bareEnergy_flip_sub_splice ω o (a.state u k.val) 0, eq]
  let Q (v : Config L) := ∏ k, |installedGap γ ε o (a.path o v).left
    (a.path o v).right (a.path o v).center ω k|
  have sameQ (clear : ω ∈ clearPivots ε o L (a.pivots o)) : Q s = Q u :=
    Finset.prod_congr rfl fun k _ => congrArg abs (each clear k)
  change (ω ∈ clearPivots ε o L (a.pivots o) ∧ Q s ≤ Real.exp (-width*n)) ↔
    (ω ∈ clearPivots ε o L (a.pivots o) ∧ Q u ≤ Real.exp (-width*n))
  constructor <;> rintro ⟨clear, price⟩
  · exact ⟨clear, sameQ clear ▸ price⟩
  · exact ⟨clear, (sameQ clear).symm ▸ price⟩

/-- The choice of the global representative outside the window is immaterial. -/
def extend (a : FreshStart anchor n) (pattern : a.window → Fin 2) : Config L :=
  fun i => if h : i ∈ a.window then pattern ⟨i,h⟩ else 0

theorem card_window (a : FreshStart anchor n) : a.window.card ≤ n+2 := by
  have bounds' (i : a.window) : a.val.val ≤ i.val.val+1 ∧ i.val.val ≤ a.val.val+n :=
    (Finset.mem_filter.mp i.property).2
  let code (i : a.window) : Fin (n+2) :=
    ⟨i.val.val+1-a.val.val, by have := bounds' i; omega⟩
  have inj : Function.Injective code := by
    intro i j eq
    have Hi := bounds' i
    have Hj := bounds' j
    have v := congrArg Fin.val eq
    change i.val.val+1-a.val.val = j.val.val+1-a.val.val at v
    exact Subtype.ext (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective code inj

end FreshStart

private theorem freshStart_card_le (anchor : Fin L) (n : ℕ) :
    Fintype.card (FreshStart anchor n) ≤ n := by
  let code (a : FreshStart anchor n) : Fin n :=
    ⟨anchor.val-a.val.val, by have := a.bounds; omega⟩
  have inj : Function.Injective code := by
    intro a b eq
    have aa := a.bounds
    have bb := b.bounds
    have v := congrArg Fin.val eq
    change anchor.val-a.val.val = anchor.val-b.val.val at v
    exact Subtype.ext (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective code inj

/-- Only the run's initial pattern on its cropped collar is encoded. -/
abbrev FreshLabel (anchor : Fin L) (n : ℕ) :=
  (a : FreshStart anchor n) × (a.window → Fin 2)

theorem freshLabel_card_le (anchor : Fin L) (n : ℕ) :
    Fintype.card (FreshLabel anchor n) ≤ 4*4^n := by
  have hexp : n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hp : 0 < (2:ℕ)^n := by positivity
      rw [pow_succ]
      omega
  calc
    _ = ∑ a : FreshStart anchor n, 2^a.window.card := by simp [FreshLabel, Fintype.card_sigma]
    _ ≤ ∑ _a : FreshStart anchor n, 2^(n+2) :=
      Finset.sum_le_sum fun a _ => Nat.pow_le_pow_right (by decide) a.card_window
    _ = Fintype.card (FreshStart anchor n) * 2^(n+2) := by simp
    _ ≤ 2^n * 2^(n+2) := Nat.mul_le_mul_right _ ((freshStart_card_le anchor n).trans hexp)
    _ = _ := by rw [pow_add, ← mul_assoc, ← mul_pow]; ring

/-- All increasing length-`n` fresh adjacent paths through a fixed anchor,
with arbitrarily chosen initial spins. Every tested pivot must be clear. -/
def freshPathEvent (γ ε width : ℝ) (o : ℤ) (anchor : Fin L) (n : ℕ) : Set Disorder :=
  {ω | ∃ (a : FreshStart anchor n) (s : Config L), ω ∈ (a.path o s).smallProduct γ ε o width}

/-- The degree price at the fractional exponent one half. It depends on the
density and the product-window rate, independently of the box length. -/
def freshPathRate (P : DisorderLaw) (width : ℝ) : ℝ≥0∞ :=
  4 * (2 * (P.densityBound : ℝ≥0∞)) *
    (2 * max 1 (ENNReal.ofReal (((1/2 : ℝ)^(1/2 : ℝ))/(1-(1/2 : ℝ))))) *
    ENNReal.ofReal (Real.exp (-width/2))

/-- A volume-uniform price for all initial labels and increasing fresh runs
through the anchor, using full proved rank and an explicit local label count. -/
theorem law_freshPathEvent_le (P : DisorderLaw) (γ ε width : ℝ) (o : ℤ)
    (anchor : Fin L) (n : ℕ) :
    law P (freshPathEvent γ ε width o anchor n) ≤ 4 * (freshPathRate P width)^n := by
  classical
  let T := FreshLabel anchor n
  let p (l : T) := l.1.path o (l.1.extend l.2)
  have sub : freshPathEvent γ ε width o anchor n ⊆ ⋃ l : T, (p l).smallProduct γ ε o width := by
    rintro ω ⟨a, s, hit⟩
    let l : T := ⟨a, fun j => s j⟩
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    change ω ∈ (a.path o (a.extend (fun j => s j))).smallProduct γ ε o width
    rw [← a.smallProduct_congr γ ε width o s _ (fun j hj => by simp [FreshStart.extend, hj])]
    exact hit
  let C := 2 * (P.densityBound : ℝ≥0∞) *
    (2 * max 1 (ENNReal.ofReal (((1/2 : ℝ)^(1/2 : ℝ))/(1-(1/2 : ℝ))))) *
    ENNReal.ofReal (Real.exp (-width/2))
  have price (l : T) : law P ((p l).smallProduct γ ε o width) ≤ C^n := by
    have h := law_firstInstalled_product_window_all P γ ε o (p l).pivots (p l).left
      (p l).right (p l).center (l.1.path_rank o (l.1.extend l.2)) (by norm_num)
      (show (0:ℝ) < 1/2 by norm_num) (by norm_num) (Real.exp_pos (-width*n))
    change law P ((p l).smallProduct γ ε o width) ≤ _
    change law P ((p l).smallProduct γ ε o width) ≤
      rankMomentCost P (l.1.pivots o) (Fintype.card (Fin n)) (1/2)
        * ENNReal.ofReal (Real.exp (-width*n)^((1:ℝ)*(1/2))) at h
    rw [rankMomentCost, l.1.card_pivots o, Fintype.card_fin, one_mul,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h
    have e : Real.exp (-width*n*(1/2:ℝ)) = Real.exp (-width/2)^n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e, ENNReal.ofReal_pow (Real.exp_pos _).le] at h
    simpa only [C, mul_pow] using h
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc
    _ ≤ ∑ _l : T, C^n := Finset.sum_le_sum fun l _ => price l
    _ = (Fintype.card T : ℝ≥0∞) * C^n := by simp [nsmul_eq_mul]
    _ ≤ (4*4^n) * C^n := by
      apply mul_le_mul_left
      exact_mod_cast freshLabel_card_le anchor n
    _ = _ := by
      rw [mul_assoc, ← mul_pow]
      congr 2
      simp only [freshPathRate, C]
      ring

/-- In the graded regime a prescribed rate bound gives exponential decay
in the number of fresh flips. -/
theorem law_freshPathEvent_graded (P : DisorderLaw) (γ ε width : ℝ) (o : ℤ)
    (anchor : Fin L) (n : ℕ) {q : ℝ≥0∞} (small : freshPathRate P width ≤ q) :
    law P (freshPathEvent γ ε width o anchor n) ≤ 4*q^n :=
  (law_freshPathEvent_le P γ ε width o anchor n).trans
    (mul_le_mul_right (pow_le_pow_left' small n) 4)

/-- An explicit density threshold gives a positive leftover exponent.
For a ratio width proportional to log inverse coupling, this condition holds
once the coupling is sufficiently small. -/
theorem law_freshPathEvent_exp_le (P : DisorderLaw) (γ ε width : ℝ) (o : ℤ)
    (anchor : Fin L) (n : ℕ)
    (density : 32 * (P.densityBound : ℝ) ≤ Real.exp (width/4)) :
    law P (freshPathEvent γ ε width o anchor n) ≤
      4 * ENNReal.ofReal (Real.exp (-(width/4)*n)) := by
  have rpow : (1/2 : ℝ)^(1/2 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num)
    (by norm_num) (by norm_num)
  have frac : ((1/2 : ℝ)^(1/2 : ℝ))/(1-(1/2 : ℝ)) ≤ 2 := by
    exact (div_le_div_of_nonneg_right rpow (by norm_num)).trans_eq (by norm_num)
  have halfCost : 2 * max 1 (ENNReal.ofReal (((1/2 : ℝ)^(1/2 : ℝ))/(1-(1/2 : ℝ)))) ≤ 4 := by
    have b : ENNReal.ofReal (((1/2 : ℝ)^(1/2 : ℝ))/(1-(1/2 : ℝ))) ≤ 2 :=
      (ENNReal.ofReal_le_ofReal frac).trans_eq (by norm_num)
    exact (mul_le_mul_right (max_le (by norm_num : (1:ℝ≥0∞) ≤ 2) b) 2).trans_eq (by norm_num)
  have rate : freshPathRate P width ≤ ENNReal.ofReal (Real.exp (-(width/4))) := by
    calc
      _ ≤ (4 * (2 * (P.densityBound : ℝ≥0∞)) * 4) * ENNReal.ofReal (Real.exp (-width/2)) := by
        exact mul_le_mul_left (mul_le_mul_right halfCost _) _
      _ = ENNReal.ofReal (32 * (P.densityBound : ℝ) * Real.exp (-width/2)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
        ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right density (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add]
        congr 1
        ring
  refine (law_freshPathEvent_graded P γ ε width o anchor n rate).trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (n:ℝ)]

end ImbrieModel.Multiscale
