import imbrie.I1YRoster
import imbrie.I1ZRoster

/-! # LR2AuxB · the paper's prefix roster restricted to a hull-closed window (item LR2)

Round LR, item LR2 (log `LR_LR2_log.md`). A Boolean test `v` on roster terms is **hull-closed** (`HullOK`)
when a bracket passes iff both factors pass, and scalars do not change it. Such a test commutes with every
list operation of `I1YRoster.yAdvance` (`filter_layer`, `filter_correction`, …), so the `v`-part of the
roster `yRun` (lists filtered, tails restricted, `rRes`) is computed from the `v`-part of the leaves alone
(`rRes_yRun`). The families (tails, pending families) are compared through `FEq`: the ordinary family
(`feq_ordFamR`) and the family of a pending origin (`famAt`, `feq_famAt`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.LR.LR2

open I1ZRoster I1YRoster

variable {L : ℕ}

/-- **A hull-closed test**: a bracket passes iff both factors pass; scalars do not matter. -/
structure HullOK (v : RT L → Bool) : Prop where
  br : ∀ g x, v (rBracket g x) = (v g && v x)
  sc : ∀ c x, v (rScale c x) = v x

section Filter
variable {v : RT L → Bool} (hv : HullOK v)
include hv

theorem filter_scale (c : ℚ) (xs : List (RT L)) :
    (xs.map (rScale c)).filter v = (xs.filter v).map (rScale c) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  exact hv.sc c x

theorem filter_yOff (xs : List (RT L)) : (xs.map yOff).filter v = (xs.filter v).map yOff := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  exact hv.sc _ x

theorem filter_yDiag (xs : List (RT L)) : (xs.map yDiag).filter v = (xs.filter v).map yDiag := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  exact hv.sc _ x

theorem filter_children (g : RT L) (xs : List (RT L)) :
    (rChildren g xs).filter v = if v g then rChildren g (xs.filter v) else [] := by
  induction xs with
  | nil => simp [rChildren]
  | cons x xs ih =>
    simp only [rChildren, List.flatMap_cons, List.filter_append] at ih ⊢
    rw [ih]
    by_cases hj : rJoins g.visit x.visit
    · cases hg : v g <;> cases hx : v x <;> simp [hj, hg, hx, hv.br]
    · cases hx : v x <;> simp [hj, hx]

theorem filter_flatMap_children (gs : List (RT L)) (xs : List (RT L)) :
    (gs.flatMap fun g => rChildren g xs).filter v =
      (gs.filter v).flatMap fun g => rChildren g (xs.filter v) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.filter_append, ih, filter_children hv, List.filter_cons]
    cases v g <;> simp

theorem filter_layer (gs xs : List (RT L)) (p : ℕ) :
    (rLayer gs xs p).filter v = rLayer (gs.filter v) (xs.filter v) p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    show (gs.flatMap fun g => rChildren g (rLayer gs xs p)).filter v =
      (gs.filter v).flatMap fun g => rChildren g (rLayer (gs.filter v) (xs.filter v) p)
    rw [filter_flatMap_children hv, ih]

theorem filter_correction (gs off ord : List (RT L)) (k : ℕ) :
    (rCorrection gs off ord k).filter v =
      rCorrection (gs.filter v) (off.filter v) (ord.filter v) k := by
  simp only [rCorrection, List.filter_append, filter_scale hv, filter_layer hv]

omit hv in
theorem filter_finiteWords (N : ℕ) (f : ℕ → List (RT L)) :
    (rFiniteWords N f).filter v = rFiniteWords N fun k => (f k).filter v := by
  unfold rFiniteWords
  induction (List.range N) with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.filter_append, ih, List.flatMap_cons]

end Filter

theorem filter_comm (p q : RT L → Bool) (l : List (RT L)) :
    (l.filter p).filter q = (l.filter q).filter p := by
  simp only [List.filter_filter, Bool.and_comm]

theorem filter_idem (p : RT L → Bool) (l : List (RT L)) : (l.filter p).filter p = l.filter p := by
  simp only [List.filter_filter, Bool.and_self]

theorem layer_nil (gs : List (RT L)) (p : ℕ) : rLayer gs [] p = [] := by
  induction p with
  | zero => rfl
  | succ p ih =>
    show (gs.flatMap fun g => rChildren g (rLayer gs [] p)) = []
    rw [ih]
    simp [rChildren]

/-! ## The restricted roster -/

/-- A tail restricted to `v`. -/
def tRes (v : RT L → Bool) : RTail L → RTail L
  | .zero => .zero
  | .series w => .series fun k => (w k).filter v
  | .rotate gs t => .rotate (gs.filter v) (tRes v t)
  | .add t u => .add (tRes v t) (tRes v u)

/-- **A roster state restricted to `v`.** -/
def rRes (v : RT L → Bool) (s : RState L) : RState L :=
  ⟨s.diagonal.filter v, s.regular.filter v, tRes v s.tail⟩

theorem yGens_rRes {v : RT L → Bool} (hv : HullOK v) (j : ℕ) (s : RState L) :
    yGens j (rRes v s) = (yGens j s).filter v := by
  unfold yGens rRes
  rw [filter_yOff hv, filter_comm]

theorem rRes_yAdvance {v : RT L → Bool} (hv : HullOK v) (N j : ℕ) (s : RState L) :
    rRes v (yAdvance N j s) = yAdvance N j (rRes v s) := by
  simp only [yAdvance, rRes, tRes, rWordTail, List.filter_append, filter_yDiag hv,
    filter_finiteWords, filter_correction hv, filter_yOff hv, filter_comm _ v]
  have h := yGens_rRes hv j s
  simp only [rRes] at h
  rw [h]

/-- **The `v`-part of the roster reads the leaves in `v` only.** -/
theorem rRes_yRun {v : RT L → Bool} (hv : HullOK v) (N : ℕ) {μ μ' : ℤ → Bool} {o : ℤ}
    (hm : ∀ x ∈ rLeaves L, v x = true → μ (o + x.visit.lo) = μ' (o + x.visit.lo)) (k : ℕ) :
    rRes v (yRun N μ o L k) = rRes v (yRun N μ' o L k) := by
  induction k with
  | zero =>
    simp only [yRun, rInitial, rRes, tRes, List.filter_nil, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x hx
    cases h : v x
    · simp
    · simp [hm x hx h]
  | succ k ih => simp only [yRun, rRes_yAdvance hv, ih]

end PX.LR.LR2
