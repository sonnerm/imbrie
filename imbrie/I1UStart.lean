import imbrie.I1FRun
import imbrie.I1FModel
import imbrie.I1OpStart

/-!
# I1UStart: bare terms and start frame for `I1OpStart.fstartD`

* `bareTerm_bond`, `bareCS`, `bareTerm_eq`, `bareList`: every bare term of the Lean state is a
  bare atom `bareVal c n` of the interface (bonds: `c = J`, `n` the clipped bond sites; `prod_bond`).
* `S_fstartD`, `phys_fstartD`: the frame of `fstartD` is `1`, so `phys (fstartD …) X = X`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1UStart

open Matrix MBL ImbrieModel PX PX.SB I1FRun I1OpStart I1FModel

variable {L : ℕ}

/-! ## Bare terms are bare atoms -/

theorem prod_left (s : Config L) (k : Fin (L + 1)) :
    ∏ i : Fin L, (if i.val + 1 = k.val then spinSign (s i) else 1) = leftSpin s k := by
  induction k using Fin.cases with
  | zero => simp [leftSpin]
  | succ j =>
    have h : ∀ i : Fin L, (i.val + 1 = (Fin.succ j).val) ↔ i = j := by
      intro i
      simp [Fin.ext_iff]
    simp only [h, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, leftSpin, Fin.cases_succ]

theorem prod_right (s : Config L) (k : Fin (L + 1)) :
    ∏ i : Fin L, (if i.val = k.val then spinSign (s i) else 1) = rightSpin s k := by
  induction k using Fin.lastCases with
  | last =>
    have h : ∀ i : Fin L, ¬ (i.val = (Fin.last L).val) := fun i => by
      simp [Fin.val_last]
      omega
    simp only [h, ↓reduceIte, Finset.prod_const_one, rightSpin, Fin.lastCases_last]
  | cast j =>
    have h : ∀ i : Fin L, (i.val = (Fin.castSucc j).val) ↔ i = j := by
      intro i
      simp [Fin.ext_iff]
    simp only [h, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, rightSpin,
      Fin.lastCases_castSucc]

/-- The spins on the clipped sites of a bond multiply to `leftSpin · rightSpin` (the frozen `+1`
outside the box). -/
theorem prod_bond (s : Config L) (k : Fin (L + 1)) :
    ∏ i ∈ bareSites (L := L) (.inr k), spinSign (s i) = leftSpin s k * rightSpin s k := by
  rw [← prod_left, ← prod_right, ← Finset.prod_mul_distrib]
  unfold bareSites
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : i.val + 1 = k.val
  · have h2 : ¬ i.val = k.val := by omega
    simp [h1, h2]
  · by_cases h2 : i.val = k.val <;> simp [h1, h2]

/-- **A bond of the Lean state is the bare atom `bareVal J_k (bond sites)` of the interface.** -/
theorem bareTerm_bond (ω : Disorder) (o : ℤ) (k : Fin (L + 1)) :
    bareTerm ω o (.inr k) =
      bareVal (bond ω (o + (k.val : ℤ) - 1)) (bareSites (L := L) (.inr k)) := by
  ext s t
  simp only [bareTerm, bareVal, I1FEmbZ.zprod, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte]
    rw [mul_assoc, ← prod_bond]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold spinSign
    split_ifs <;> simp
  · simp [hst]

/-- The coefficient and the sites of a bare term. -/
def bareCS (ω : Disorder) (o : ℤ) : Fin L ⊕ Fin (L + 1) → ℝ × Finset (Fin L)
  | .inl i => (field ω (o + (i.val : ℤ)), bareSites (.inl i))
  | .inr k => (bond ω (o + (k.val : ℤ) - 1), bareSites (.inr k))

theorem bareTerm_eq (ω : Disorder) (o : ℤ) (b : Fin L ⊕ Fin (L + 1)) :
    bareVal (bareCS ω o b).1 (bareCS ω o b).2 = bareTerm ω o b := by
  cases b with
  | inl i => exact (I1FModel.bareTerm_field ω o i).symm
  | inr k => exact (bareTerm_bond ω o k).symm

/-- The list of the bare terms (fields, then bonds). -/
def bareList (ω : Disorder) (o : ℤ) (L : ℕ) : List (ℝ × Finset (Fin L)) :=
  (List.finRange (L + (L + 1))).map fun m => bareCS ω o (finSumFinEquiv.symm m)

theorem S_fstartD (P : PX.Params) {N : ℕ} (d : SData L N) (plus : Config L) :
    ((fstartD P d plus).st.S : Op L) = 1 := by
  show ((BHComponents.gates ((Partition.single L).parts fun _ => (1 : unitaryGroup (Config L) ℂ)) :
    unitaryGroup (Config L) ℂ) : Op L) = 1
  rw [gates_one]
  rfl

theorem phys_fstartD (P : PX.Params) {N : ℕ} (d : SData L N) (plus : Config L) (X : Op L) :
    phys (fstartD P d plus) X = X := by
  show star ((fstartD P d plus).st.S : Op L) * X * ((fstartD P d plus).st.S : Op L) = X
  rw [S_fstartD, star_one, one_mul, mul_one]

end I1UStart
