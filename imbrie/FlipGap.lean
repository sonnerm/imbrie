import imbrie.Model

/-! # The bare single-spin energy gap

Imbrie's equation (2.3) with both exterior spins frozen to (+1).
-/

open MBL

noncomputable section
namespace ImbrieModel

variable {L : ℕ}

/-- Reverse the spin at a single site in the computational basis. -/
def flip (s : Config L) (i : Fin L) : Config L :=
  Function.update s i (1 - s i)

@[simp] theorem flip_same (s : Config L) (i : Fin L) : flip s i i = 1 - s i := by
  simp [flip]

theorem flip_other (s : Config L) {i j : Fin L} (h : j ≠ i) :
    flip s i j = s j := Function.update_of_ne h _ _

@[simp] theorem flip_flip (s : Config L) (i : Fin L) : flip (flip s i) i = s := by
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [flip_other, h]

theorem flip_ne (s : Config L) (i : Fin L) : flip s i ≠ s := by
  intro h
  have hi := congrFun h i
  rw [flip_same] at hi
  revert hi
  generalize s i = b
  fin_cases b <;> decide

private theorem spinSign_flip (s : Config L) (i : Fin L) :
    spinSign (flip s i i) = -spinSign (s i) := by
  rw [flip_same]
  generalize s i = b
  fin_cases b <;> norm_num [spinSign]

private theorem leftSpin_flip_other (s : Config L) (i : Fin L) (k : Fin (L + 1))
    (h : k ≠ i.succ) : leftSpin (flip s i) k = leftSpin s k := by
  refine Fin.cases ?_ (fun j => ?_) k h
  · intro _
    simp [leftSpin]
  · intro hj
    have hji : j ≠ i := fun e => hj (e ▸ rfl)
    simp [leftSpin, flip_other s hji]

private theorem rightSpin_flip_other (s : Config L) (i : Fin L) (k : Fin (L + 1))
    (h : k ≠ i.castSucc) : rightSpin (flip s i) k = rightSpin s k := by
  refine Fin.lastCases ?_ (fun j => ?_) k h
  · intro _
    simp [rightSpin]
  · intro hj
    have hji : j ≠ i := fun e => hj (e ▸ rfl)
    simp [rightSpin, flip_other s hji]

/-- Only the longitudinal field and the two incident bonds contribute to a bare
single-spin gap. The values supplied by `leftSpin` and `rightSpin` include the
frozen exterior spins, also for a one-site box. -/
theorem bareEnergy_flip_sub (ω : Disorder) (o : ℤ) (s : Config L) (i : Fin L) :
    bareEnergy ω o s - bareEnergy ω o (flip s i) =
      2 * spinSign (s i) *
        (field ω (o + (i.val : ℤ)) +
          bond ω (o + (i.val : ℤ) - 1) * leftSpin s i.castSucc +
          bond ω (o + (i.val : ℤ)) * rightSpin s i.succ) := by
  classical
  let fieldTerm (t : Config L) (j : Fin L) :=
    field ω (o + (j.val : ℤ)) * spinSign (t j)
  let bondTerm (t : Config L) (k : Fin (L + 1)) :=
    bond ω (o + (k.val : ℤ) - 1) * leftSpin t k * rightSpin t k
  let bondDiff (k : Fin (L + 1)) := bondTerm s k - bondTerm (flip s i) k
  have distinct : i.castSucc ≠ i.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have sumFields : (∑ j, (fieldTerm s j - fieldTerm (flip s i) j)) =
      fieldTerm s i - fieldTerm (flip s i) i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [fieldTerm, flip_other s hj]
    · simp
  have sumBonds : (∑ k, bondDiff k) = bondDiff i.castSucc + bondDiff i.succ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i.succ)]
    congr 1
    apply Finset.sum_eq_single i.castSucc
    · intro k hk hLeft
      have hRight := (Finset.mem_erase.mp hk).1
      simp [bondDiff, bondTerm, leftSpin_flip_other s i k hRight,
        rightSpin_flip_other s i k hLeft]
    · simp [distinct]
  change ((∑ j, fieldTerm s j) + ∑ k, bondTerm s k) -
    ((∑ j, fieldTerm (flip s i) j) + ∑ k, bondTerm (flip s i) k) = _
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, sumFields]
  change fieldTerm s i - fieldTerm (flip s i) i + ∑ k, bondDiff k = _
  rw [sumBonds]
  simp only [fieldTerm, bondDiff, bondTerm]
  rw [leftSpin_flip_other s i i.castSucc distinct,
    rightSpin_flip_other s i i.succ (Ne.symm distinct)]
  simp only [rightSpin, leftSpin, Fin.lastCases_castSucc, Fin.cases_succ, spinSign_flip,
    Fin.val_castSucc, Fin.val_succ]
  push_cast
  rw [show o + ((i.val : ℤ) + 1) - 1 = o + (i.val : ℤ) by ring]
  ring

theorem abs_bareEnergy_flip_sub (ω : Disorder) (o : ℤ) (s : Config L) (i : Fin L) :
    |bareEnergy ω o s - bareEnergy ω o (flip s i)| =
      |2 * (field ω (o + (i.val : ℤ)) +
        bond ω (o + (i.val : ℤ) - 1) * leftSpin s i.castSucc +
        bond ω (o + (i.val : ℤ)) * rightSpin s i.succ)| := by
  have hsign : |spinSign (s i)| = 1 := by
    unfold spinSign
    split <;> norm_num
  rw [bareEnergy_flip_sub, mul_assoc, mul_left_comm, abs_mul, hsign, one_mul]

theorem bareEnergy_flip_sub_splice (ω : Disorder) (o : ℤ) (s w : Config L) (i : Fin L) :
    bareEnergy ω o (splice (ball i 1) s w) -
      bareEnergy ω o (flip (splice (ball i 1) s w) i) =
    bareEnergy ω o s - bareEnergy ω o (flip s i) := by
  rw [bareEnergy_flip_sub, bareEnergy_flip_sub]
  have center : i ∈ ball i 1 := by simp [ball]
  have left (k : Fin (L + 1)) (hk : i.castSucc = k) :
      leftSpin (splice (ball i 1) s w) k = leftSpin s k := by
    refine Fin.cases ?_ (fun j => ?_) k hk
    · intro _
      simp [leftSpin]
    · intro h
      have hv := congrArg Fin.val h
      have hj : j ∈ ball i 1 := by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      simp [leftSpin, splice, hj]
  have right (k : Fin (L + 1)) (hk : i.succ = k) :
      rightSpin (splice (ball i 1) s w) k = rightSpin s k := by
    refine Fin.lastCases ?_ (fun j => ?_) k hk
    · intro _
      simp [rightSpin]
    · intro h
      have hv := congrArg Fin.val h
      have hj : j ∈ ball i 1 := by
        simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      simp [rightSpin, splice, hj]
  rw [left _ rfl, right _ rfl]
  simp [splice, center]

end ImbrieModel
