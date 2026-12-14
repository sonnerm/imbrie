import imbrie.GraphBoxRecursion

/-! # Passing runs from the bare box through the Imbrie order bands -/

noncomputable section
open MBL Matrix
namespace ImbrieModel.GraphRotation

/-- Least integer degree in the band starting at (15/8)^k. -/
def cut (k : ℕ) := ⌈(15/8 : ℚ)^k⌉₊

theorem cut_pos (k : ℕ) : 1 ≤ cut k := Nat.one_le_ceil_iff.mpr (by positivity)

theorem cut_double (k : ℕ) : cut (k+1) ≤ 2*cut k := by
  apply Nat.ceil_le.mpr
  push_cast
  have h := Nat.le_ceil ((15/8 : ℚ)^k)
  rw [pow_succ]
  change _ ≤ 2 * (⌈(15/8 : ℚ)^k⌉₊ : ℚ)
  nlinarith [pow_pos (by norm_num : 0 < (15/8 : ℚ)) k]

theorem cut_mono (k : ℕ) : cut k ≤ cut (k+1) :=
  Nat.ceil_mono (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))

theorem first_cuts : cut 0 = 1 ∧ cut 1 = 2 ∧ cut 2 = 4 ∧ cut 3 = 7 := by
  norm_num [cut]

def families (L N : ℕ) : ℕ → Family L
  | 0 => bareFamily L
  | k+1 => outgoing (families L N k) (cut (k+1)) N

theorem families_lower (L N k : ℕ) : Lower (families L N k) (cut k) := by
  induction k with
  | zero => intro i; exact first_cuts.1.le
  | succ k ih => exact outgoing_lower _ _ _ _ ih (cut_double k)

variable (γ : ℝ) (ω : Disorder) (o : ℤ) (L N : ℕ)

/-- A single object for the bare box and each of its later snapshots. -/
def snapshot (div : Division) : (k : ℕ) → State (families L N k) N
  | 0 => initial γ ω o L N
  | k+1 => advance _ (cut k) (cut (k+1)) (cut_pos k) (families_lower L N k)
      div (snapshot div k)

def passing (ε : ℝ) : ℕ → Prop
  | 0 => True
  | k+1 => passing ε k ∧
      let X := snapshot γ ω o L N physical k
      Pass ε (families L N k) (cut (k+1)) X.energy X.rows

/-- Passing with the floor and amplitude checked at each nonzero physical row. -/
def passingNonzero (ε : ℝ) : ℕ → Prop
  | 0 => True
  | k+1 => passingNonzero ε k ∧
      let X := snapshot γ ω o L N physical k
      PassNonzero ε (families L N k) (cut (k+1)) X.energy X.rows

theorem passing_nonzero_of_passing (ε : ℝ) (k : ℕ) :
    passing γ ω o L N ε k → passingNonzero γ ω o L N ε k := by
  induction k with
  | zero => exact id
  | succ k ih => exact fun h => ⟨ih h.1,h.2.nonzero⟩

theorem passingNonzero_before (ε : ℝ) {k K : ℕ} (le : k ≤ K) :
    passingNonzero γ ω o L N ε K → passingNonzero γ ω o L N ε k := by
  induction K with
  | zero => simp [Nat.eq_zero_of_le_zero le]
  | succ K ih =>
    rcases le.eq_or_lt with rfl|lt
    · exact id
    · exact fun h => ih (by omega) h.1

/-- Successive exponential conjugations of boxHam, using the uncapped
ratio of each accepted key to the gap in the current installed energy. -/
def rotatedBox : ℕ → Op L
  | 0 => boxHam γ ω o L
  | k+1 => rotation _ (cut (k+1)) (snapshot γ ω o L N physical k) (rotatedBox k)

theorem snapshot_agrees_nonzero {ε : ℝ} (he : 0 < ε) (k : ℕ) (pass : passingNonzero γ ω o L N ε k) :
    snapshot γ ω o L N (extended ε) k = snapshot γ ω o L N physical k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [snapshot,snapshot,ih pass.1]
    unfold advance
    rw [gen_agrees_nonzero he _ _ _ _ pass.2]

theorem snapshot_value_nonzero {ε : ℝ} (he : 0 < ε) (k : ℕ) (pass : passingNonzero γ ω o L N ε k) :
    (snapshot γ ω o L N physical k).value = rotatedBox γ ω o L N k := by
  induction k with
  | zero => exact initial_value ..
  | succ k ih =>
    exact (advance_exact_nonzero he _ _ _ (cut_pos k) (families_lower L N k) _ pass.2).trans
      (congrArg (rotation _ _ _) (ih pass.1))

/-- Extended and physical snapshots agree on passing samples. The event `passing` is null in large boxes (`law_passing_two_zero`); use the `_nonzero` version. -/
theorem snapshot_agrees {ε : ℝ} (he : 0 < ε) (k : ℕ) (pass : passing γ ω o L N ε k) :
    snapshot γ ω o L N (extended ε) k = snapshot γ ω o L N physical k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [snapshot, snapshot, ih pass.1]
    exact advance_agrees he _ _ _ _ _ _ pass.2

/-- The physical snapshot carries the rotated box on passing samples. The event `passing` is null in large boxes (`law_passing_two_zero`); use the `_nonzero` version. -/
theorem snapshot_value {ε : ℝ} (he : 0 < ε) (k : ℕ) (pass : passing γ ω o L N ε k) :
    (snapshot γ ω o L N physical k).value = rotatedBox γ ω o L N k := by
  induction k with
  | zero => exact initial_value ..
  | succ k ih =>
    have e := advance_exact he (families L N k) (cut k) (cut (k+1)) (cut_pos k)
      (families_lower L N k) (snapshot γ ω o L N physical k) pass.2
    rw [ih pass.1] at e
    exact e

/-- G1 for an arbitrary finite run within its chosen working order. All
active keys start at the output cutoff. Every omitted series in the tail
starts above N and later transports attach positive-degree generators. The event `passing` is null in large boxes (`law_passing_two_zero`); use the `_nonzero` version. -/
theorem passing_g1 {ε : ℝ} (he : 0 < ε) (k : ℕ) (room : cut k ≤ N+1)
    (pass : passing γ ω o L N ε k) :
    let F := families L N k
    let X := snapshot γ ω o L N (extended ε) k
    X = snapshot γ ω o L N physical k ∧
    rotatedBox γ ω o L N k = diag X.energy + F.total X.rows + X.tail.value ∧
    Lower F (cut k) ∧ (∀ d : ℕ, N < d → cut k ≤ d) := by
  intro F X
  have agree := snapshot_agrees γ ω o L N he k pass
  refine ⟨agree, ?_, families_lower L N k, fun d hd => by omega⟩
  change _ = (snapshot γ ω o L N (extended ε) k).value
  rw [agree, snapshot_value γ ω o L N he k pass]

/-- G1 on the event that tests only nonzero physical rows. The all-label
event of `passing_g1` is null in large boxes (`law_passing_two_zero`). -/
theorem passing_g1_nonzero {ε : ℝ} (he : 0 < ε) (k : ℕ) (room : cut k ≤ N+1)
    (pass : passingNonzero γ ω o L N ε k) :
    let F := families L N k
    let X := snapshot γ ω o L N (extended ε) k
    X = snapshot γ ω o L N physical k ∧
    rotatedBox γ ω o L N k = diag X.energy + F.total X.rows + X.tail.value ∧
    Lower F (cut k) ∧ (∀ d : ℕ, N < d → cut k ≤ d) := by
  intro F X
  have agree := snapshot_agrees_nonzero γ ω o L N he k pass
  refine ⟨agree, ?_, families_lower L N k, fun d hd => by omega⟩
  change _ = (snapshot γ ω o L N (extended ε) k).value
  rw [agree, snapshot_value_nonzero γ ω o L N he k pass]

/-- In the third rotation precisely the carried diagonal keys in degrees
4 through 6 are eligible for installation. New brackets start at eight. -/
theorem third_install (div : Division) (s : Config L) :
    (snapshot γ ω o L N div 3).energy s =
      (snapshot γ ω o L N div 2).energy s +
      ∑ i : (families L N 2).Label,
        if (families L N 2).degree i < 7 ∧ (families L N 2).flip i = 0
        then (snapshot γ ω o L N div 2).rows i s else 0 := by
  classical
  change _ + _ = _ + _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [installed, first_cuts.2.2.2]

theorem third_new_degree (p : ℕ)
    (c : (layer (generators (families L N 2) 7) (families L N 2) (p+1)).Label) :
    8 ≤ (layer (generators (families L N 2) 7) (families L N 2) (p+1)).degree c := by
  have h := families_lower L N 2
  rw [first_cuts.2.2.1] at h
  have b := layer_lower (generators (families L N 2) 7) _ (fun i => h i.val) h (p+1) c
  omega

end ImbrieModel.GraphRotation
