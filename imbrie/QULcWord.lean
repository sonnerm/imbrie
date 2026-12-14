import imbrie.PrefixDisorderLocality
import imbrie.LR2AuxB
import imbrie.I1ZRoster
import imbrie.I1YRoster

/-! # QULcWord · prefix words: one syntactic tree behind a roster term and a prefix sector

Round of 2026-12-07 19:00, worker QULc (Item 3, the start values `h0`). Log: `QU_LC_log.md`.

`LR.LR2.locIso` matches the start's names of two masks fiberwise over ROSTER TERMS `RT`
(degree, visit, flip, syntactic weight), by `Classical.choice`. A fiber can hold distinct words with
different operators (`[g₁,[g₂,x]]` and `[g₂,[g₁,x]]` in `layer gs [x] 2` have the same `RT`), so that
correspondence cannot carry values. This file introduces the words themselves:

* `Wd L`: a letter, a rational multiple, the bracket of the inverse of a word with a word, the
  residual of a word; `Wd.rt` (its roster term) and `val χ n γ ω o` (its prefix sector at a sample);
  degree, visit and flip of `val` are those of `rt` (`val_degree`, `val_visit`, `val_flip`);
* **`val_eq_of_agree`**: the sector of a word at two samples agreeing on the box of its visit
  (`Prefix.Inventory.box`) is the same (from `Prefix.Inventory.local_*`);
* the word run `wRun` (`wAdvance`, `wLayer`, `wCorrection`, tails `WTail`): **`rt_wRun`** (its image
  under `rt` IS the paper's roster `yRun`), **`val_wRun`** (its image under `val` is `Prefix.run`,
  lists equal and tails related by `TailV`);
* the `v`-part of the word run for a hull-closed test (`HullW`, `wRes`): **`wRes_wRun`**, it reads the
  mask only on the leaves passing `v`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULcWord

open ImbrieModel I1ZRoster I1YRoster
open Birth.Records (AgreeOn)
open Birth.Stage (Numerics Cutoff)

variable {L : ℕ}

/-! ## 1. Words and their two readings -/

/-- **A word of the prefix**: a letter (the flip term of a site), a rational multiple, the bracket of
the inverse of a word with a word, the residual of a word. -/
inductive Wd (L : ℕ) : Type
  | leaf (i : Fin L)
  | sc (c : ℚ) (w : Wd L)
  | br (g w : Wd L)
  | res (w : Wd L)

namespace Wd

/-- The roster term of a word. -/
def rt : Wd L → RT L
  | leaf i => rLeaf i
  | sc c w => rScale c (rt w)
  | br g w => rBracket (rt g) (rt w)
  | res w => rt w

end Wd

section Val
variable (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ)

/-- **The prefix sector of a word** at the sample `ω`. -/
def val : Wd L → Prefix.Regular L
  | .leaf i => Prefix.leaf γ ω o i
  | .sc c w => Prefix.scale (c : ℝ) (val w)
  | .br g w => Prefix.bracket (Prefix.invert χ n ω o (val g)) (val w)
  | .res w => Prefix.residual χ n ω o (val w)

/-- The generator of a word: the inverse of its sector. -/
def gv (w : Wd L) : Prefix.Generator L := Prefix.invert χ n ω o (val χ n γ ω o w)

theorem val_degree (w : Wd L) : (val χ n γ ω o w).degree = w.rt.deg := by
  induction w with
  | leaf i => rfl
  | sc c w ih => exact ih
  | br g w ihg ihw =>
    show (val χ n γ ω o g).degree + (val χ n γ ω o w).degree = g.rt.deg + w.rt.deg
    rw [ihg, ihw]
  | res w ih => exact ih

theorem val_visit (w : Wd L) : (val χ n γ ω o w).visit = w.rt.visit := by
  induction w with
  | leaf i => rfl
  | sc c w ih => exact ih
  | br g w ihg ihw =>
    show (val χ n γ ω o g).visit.hull (val χ n γ ω o w).visit = g.rt.visit.hull w.rt.visit
    rw [ihg, ihw]
  | res w ih => exact ih

theorem val_flip (w : Wd L) : (val χ n γ ω o w).flip = w.rt.flip := by
  induction w with
  | leaf i => rfl
  | sc c w ih => exact ih
  | br g w ihg ihw =>
    show (val χ n γ ω o g).flip + (val χ n γ ω o w).flip = g.rt.flip + w.rt.flip
    rw [ihg, ihw]
  | res w ih => exact ih

/-- **The sector of a word at two samples**, related as `Prefix.Inventory.Local`. -/
theorem local_val (ω' : Disorder) (w : Wd L) :
    Prefix.Inventory.Local o ω ω' (val χ n γ ω o w) (val χ n γ ω' o w) := by
  induction w with
  | leaf i => exact Prefix.Inventory.local_leaf γ i
  | sc c w ih =>
    exact Prefix.Inventory.local_map ih (Prefix.scale (c : ℝ)) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
  | br g w ihg ihw => exact Prefix.Inventory.local_bracket (Prefix.Inventory.local_invert ihg χ n) ihw
  | res w ih => exact Prefix.Inventory.local_residual ih χ n

/-- **Value locality of a word**: two samples agreeing on the box of the word's visit (fields and
transverse fields on the visit, bonds `J_{o+lo−1} … J_{o+hi}`) give the same sector. -/
theorem val_eq_of_agree {ω' : Disorder} {w : Wd L}
    (h : AgreeOn (Prefix.Inventory.box o w.rt.visit) ω ω') : val χ n γ ω o w = val χ n γ ω' o w :=
  (local_val χ n γ ω o ω' w).eq_of_agree (by rw [val_visit]; exact h)

end Val

/-- Every word's visit lies in `Λ = [0, L − 1]`. -/
theorem rt_lo_nonneg (w : Wd L) : 0 ≤ w.rt.visit.lo := by
  induction w with
  | leaf i => exact Int.natCast_nonneg _
  | sc c w ih => exact ih
  | br g w ihg ihw =>
    show 0 ≤ min g.rt.visit.lo w.rt.visit.lo
    exact le_min ihg ihw
  | res w ih => exact ih

theorem rt_hi_le (w : Wd L) : w.rt.visit.hi ≤ (L : ℤ) - 1 := by
  induction w with
  | leaf i =>
    show (i.val : ℤ) + ((0 : ℕ) : ℤ) ≤ (L : ℤ) - 1
    have := i.isLt
    omega
  | sc c w ih => exact ih
  | br g w ihg ihw =>
    show (g.rt.visit.hull w.rt.visit).hi ≤ (L : ℤ) - 1
    have hhi : (g.rt.visit.hull w.rt.visit).hi = max g.rt.visit.hi w.rt.visit.hi := by
      have hle : min g.rt.visit.lo w.rt.visit.lo ≤ max g.rt.visit.hi w.rt.visit.hi :=
        le_trans (min_le_left _ _)
          (le_trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) (le_max_left _ _))
      show min g.rt.visit.lo w.rt.visit.lo +
          ((max g.rt.visit.hi w.rt.visit.hi - min g.rt.visit.lo w.rt.visit.lo).toNat : ℤ) =
        max g.rt.visit.hi w.rt.visit.hi
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hle), add_sub_cancel]
    rw [hhi]
    exact max_le ihg ihw
  | res w ih => exact ih

/-! ## 2. The split and the scalars -/

/-- The diagonal part of a word (`Prefix.diagonalPart`, `I1YRoster.yDiag`). -/
def wDiag (w : Wd L) : Wd L := .sc (dFlag w.rt) w

/-- The off-diagonal part of a word (`Prefix.offPart`, `I1YRoster.yOff`). -/
def wOff (w : Wd L) : Wd L := .sc (oFlag w.rt) w

section Val
variable (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ)

theorem val_wDiag (w : Wd L) : val χ n γ ω o (wDiag w) = Prefix.diagonalPart (val χ n γ ω o w) := by
  show Prefix.scale ((dFlag w.rt : ℚ) : ℝ) (val χ n γ ω o w) =
    Prefix.scale (if (val χ n γ ω o w).flip = 0 then 1 else 0) (val χ n γ ω o w)
  rw [val_flip]
  unfold dFlag
  split_ifs <;> simp

theorem val_wOff (w : Wd L) : val χ n γ ω o (wOff w) = Prefix.offPart (val χ n γ ω o w) := by
  show Prefix.scale ((oFlag w.rt : ℚ) : ℝ) (val χ n γ ω o w) =
    Prefix.scale (if (val χ n γ ω o w).flip = 0 then 0 else 1) (val χ n γ ω o w)
  rw [val_flip]
  unfold oFlag
  split_ifs <;> simp

end Val

/-! ## 3. Word lists -/

/-- `Prefix.children` on words (the test `Joins` read on the roster term). -/
def wChildren (g : Wd L) (xs : List (Wd L)) : List (Wd L) :=
  xs.flatMap fun x => if rJoins g.rt.visit x.rt.visit then [.br g x] else []

/-- `Prefix.layer` on words. -/
def wLayer (gs xs : List (Wd L)) : ℕ → List (Wd L)
  | 0 => xs
  | p + 1 => gs.flatMap fun g => wChildren g (wLayer gs xs p)

/-- `Prefix.correction` on words. -/
def wCorrection (gs off ord : List (Wd L)) (k : ℕ) : List (Wd L) :=
  (wLayer gs off (k + 1)).map (Wd.sc ((k + 1 : ℚ) / ((k + 2).factorial : ℚ))) ++
    (wLayer gs ord (k + 1)).map (Wd.sc ((k + 1).factorial : ℚ)⁻¹)

/-- `Prefix.finiteWords` on words. -/
def wFiniteWords (N : ℕ) (f : ℕ → List (Wd L)) : List (Wd L) := (List.range N).flatMap f

theorem rt_children (g : Wd L) (xs : List (Wd L)) :
    (wChildren g xs).map Wd.rt = rChildren g.rt (xs.map Wd.rt) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [wChildren, rChildren, List.flatMap_cons, List.map_append, List.map_cons] at ih ⊢
    rw [ih]
    by_cases h : rJoins g.rt.visit x.rt.visit = true
    · simp only [h, ite_true, List.map_cons, List.map_nil]
      rfl
    · simp only [h, Bool.false_eq_true, ite_false, List.map_nil]

theorem rt_flatMap_children (gs ys : List (Wd L)) :
    (gs.flatMap fun g => wChildren g ys).map Wd.rt =
      (gs.map Wd.rt).flatMap fun g => rChildren g (ys.map Wd.rt) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [List.flatMap_cons, List.map_append, rt_children, ih, List.map_cons,
      List.flatMap_cons]

theorem rt_layer (gs xs : List (Wd L)) (p : ℕ) :
    (wLayer gs xs p).map Wd.rt = rLayer (gs.map Wd.rt) (xs.map Wd.rt) p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    show (gs.flatMap fun g => wChildren g (wLayer gs xs p)).map Wd.rt =
      (gs.map Wd.rt).flatMap fun g => rChildren g (rLayer (gs.map Wd.rt) (xs.map Wd.rt) p)
    rw [rt_flatMap_children, ih]

theorem rt_correction (gs off ord : List (Wd L)) (k : ℕ) :
    (wCorrection gs off ord k).map Wd.rt =
      rCorrection (gs.map Wd.rt) (off.map Wd.rt) (ord.map Wd.rt) k := by
  unfold wCorrection rCorrection
  rw [List.map_append, List.map_map, List.map_map, ← rt_layer, ← rt_layer, List.map_map,
    List.map_map]
  rfl

theorem rt_finiteWords (N : ℕ) (f : ℕ → List (Wd L)) :
    (wFiniteWords N f).map Wd.rt = rFiniteWords N fun k => (f k).map Wd.rt := by
  unfold wFiniteWords rFiniteWords
  rw [List.map_flatMap]

section Val
variable (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ)

theorem val_children (g : Wd L) (xs : List (Wd L)) :
    (wChildren g xs).map (val χ n γ ω o) =
      Prefix.children (gv χ n γ ω o g) (xs.map (val χ n γ ω o)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [wChildren, Prefix.children, List.flatMap_cons, List.map_append, List.map_cons] at ih ⊢
    rw [ih]
    have hj : Prefix.Joins (gv χ n γ ω o g).visit (val χ n γ ω o x).visit ↔
        rJoins g.rt.visit x.rt.visit = true := by
      show Prefix.Joins (val χ n γ ω o g).visit (val χ n γ ω o x).visit ↔ _
      rw [val_visit, val_visit]
      simp [rJoins, Prefix.Joins]
    by_cases h : rJoins g.rt.visit x.rt.visit = true
    · have h' := hj.mpr h
      simp only [h, h', ite_true, List.map_cons, List.map_nil]
      rfl
    · have h' : ¬ Prefix.Joins (gv χ n γ ω o g).visit (val χ n γ ω o x).visit := fun h' => h (hj.mp h')
      simp only [h, h', Bool.false_eq_true, ite_false, List.map_nil]

theorem val_flatMap_children (gs ys : List (Wd L)) :
    (gs.flatMap fun g => wChildren g ys).map (val χ n γ ω o) =
      (gs.map (gv χ n γ ω o)).flatMap fun g => Prefix.children g (ys.map (val χ n γ ω o)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [List.flatMap_cons, List.map_append, val_children, ih, List.map_cons,
      List.flatMap_cons]

theorem val_layer (gs xs : List (Wd L)) (p : ℕ) :
    (wLayer gs xs p).map (val χ n γ ω o) =
      Prefix.layer (gs.map (gv χ n γ ω o)) (xs.map (val χ n γ ω o)) p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    show (gs.flatMap fun g => wChildren g (wLayer gs xs p)).map (val χ n γ ω o) =
      (gs.map (gv χ n γ ω o)).flatMap fun g =>
        Prefix.children g (Prefix.layer (gs.map (gv χ n γ ω o)) (xs.map (val χ n γ ω o)) p)
    rw [val_flatMap_children, ih]

theorem val_correction (gs off ord : List (Wd L)) (k : ℕ) :
    (wCorrection gs off ord k).map (val χ n γ ω o) =
      Prefix.correction (gs.map (gv χ n γ ω o)) (off.map (val χ n γ ω o)) (ord.map (val χ n γ ω o))
        k := by
  unfold wCorrection Prefix.correction
  have h1 : (((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ)) =
      ((((k + 1 : ℚ) / ((k + 2).factorial : ℚ)) : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one]
  have h2 : (((k + 1).factorial : ℝ)⁻¹) = ((((k + 1).factorial : ℚ))⁻¹ : ℚ) := by
    rw [Rat.cast_inv, Rat.cast_natCast]
  rw [List.map_append, List.map_map, List.map_map, ← val_layer, ← val_layer, List.map_map,
    List.map_map, h1, h2]
  rfl

theorem val_finiteWords (N : ℕ) (f : ℕ → List (Wd L)) :
    (wFiniteWords N f).map (val χ n γ ω o) = Prefix.finiteWords N fun k => (f k).map (val χ n γ ω o) := by
  unfold wFiniteWords Prefix.finiteWords
  rw [List.map_flatMap]

end Val

/-! ## 4. The word run -/

/-- `Prefix.Tail` / `RTail` on words. -/
inductive WTail (L : ℕ) : Type
  | zero
  | series (words : ℕ → List (Wd L))
  | rotate (gs : List (Wd L)) (old : WTail L)
  | add (left right : WTail L)

/-- The roster tail of a word tail. -/
def WTail.rt : WTail L → RTail L
  | .zero => .zero
  | .series w => .series fun k => (w k).map Wd.rt
  | .rotate gs t => .rotate (gs.map Wd.rt) t.rt
  | .add a b => .add a.rt b.rt

/-- A state of the word run (no frame, no pending origin). -/
structure WSt (L : ℕ) where
  diagonal : List (Wd L)
  regular : List (Wd L)
  tail : WTail L

/-- The roster state of a word state. -/
def WSt.rt (s : WSt L) : RState L := ⟨s.diagonal.map Wd.rt, s.regular.map Wd.rt, s.tail.rt⟩

/-- `Prefix.select` on words. -/
def wSel (j : ℕ) (w : Wd L) : Bool := rSelect j w.rt

/-- The generators of stage `j`: the off parts of the selected words. -/
def wGens (j : ℕ) (s : WSt L) : List (Wd L) := (s.regular.filter (wSel j)).map wOff

/-- `Prefix.advance` on words. -/
def wAdvance (N j : ℕ) (s : WSt L) : WSt L :=
  ⟨s.diagonal ++ (s.regular.filter (wSel j)).map wDiag,
    s.regular.filter (fun x => !wSel j x) ++
      wFiniteWords N (wCorrection (wGens j s) ((s.regular.filter (wSel j)).map wOff)
        ((s.diagonal ++ (s.regular.filter (wSel j)).map wDiag) ++
          s.regular.filter (fun x => !wSel j x))),
    .add (.rotate (wGens j s) s.tail)
      (.series fun k => wCorrection (wGens j s) ((s.regular.filter (wSel j)).map wOff)
        ((s.diagonal ++ (s.regular.filter (wSel j)).map wDiag) ++
          s.regular.filter (fun x => !wSel j x)) (k + N))⟩

/-- The letters of `Λ`, in site order. -/
def wLeaves (L : ℕ) : List (Wd L) := List.ofFn (Wd.leaf (L := L))

/-- `Prefix.initial` on words: the hard letters are regular. -/
def wInitial (μ : ℤ → Bool) (o : ℤ) (L : ℕ) : WSt L :=
  ⟨[], (wLeaves L).filter (fun w => μ (o + w.rt.visit.lo)), .zero⟩

/-- **The word run**, beside `Prefix.run` and `I1YRoster.yRun`. -/
def wRun (N : ℕ) (μ : ℤ → Bool) (o : ℤ) (L : ℕ) : ℕ → WSt L
  | 0 => wInitial μ o L
  | k + 1 => wAdvance N (k + 1) (wRun N μ o L k)

theorem filter_rt (p : RT L → Bool) (l : List (Wd L)) :
    (l.filter fun w => p w.rt).map Wd.rt = (l.map Wd.rt).filter p := by
  rw [List.filter_map]
  rfl

theorem rt_wLeaves (L : ℕ) : (wLeaves L).map Wd.rt = rLeaves L := by
  rw [wLeaves, rLeaves, List.map_ofFn]
  rfl

theorem rt_wGens (j : ℕ) (s : WSt L) : (wGens j s).map Wd.rt = yGens j s.rt := by
  show ((s.regular.filter (wSel j)).map wOff).map Wd.rt =
    ((s.regular.map Wd.rt).filter (rSelect j)).map yOff
  rw [← filter_rt (rSelect j), List.map_map, List.map_map]
  rfl

theorem rt_wAdvance (N j : ℕ) (s : WSt L) : (wAdvance N j s).rt = yAdvance N j s.rt := by
  have hc : (s.regular.filter (wSel j)).map Wd.rt = s.rt.regular.filter (rSelect j) :=
    filter_rt _ _
  have hn : (s.regular.filter (fun x => !wSel j x)).map Wd.rt =
      s.rt.regular.filter (fun x => !rSelect j x) := filter_rt (fun x => !rSelect j x) _
  have hd : ((s.regular.filter (wSel j)).map wDiag).map Wd.rt =
      (s.rt.regular.filter (rSelect j)).map yDiag := by
    rw [← hc, List.map_map, List.map_map]
    rfl
  have ho : ((s.regular.filter (wSel j)).map wOff).map Wd.rt =
      (s.rt.regular.filter (rSelect j)).map yOff := by
    rw [← hc, List.map_map, List.map_map]
    rfl
  have hg := rt_wGens j s
  have hds : (s.diagonal ++ (s.regular.filter (wSel j)).map wDiag).map Wd.rt =
      s.rt.diagonal ++ (s.rt.regular.filter (rSelect j)).map yDiag := by
    rw [List.map_append, hd]
    rfl
  have hord : ((s.diagonal ++ (s.regular.filter (wSel j)).map wDiag) ++
      s.regular.filter (fun x => !wSel j x)).map Wd.rt =
      (s.rt.diagonal ++ (s.rt.regular.filter (rSelect j)).map yDiag) ++
        s.rt.regular.filter (fun x => !rSelect j x) := by
    rw [List.map_append, hds, hn]
  have hcor : ∀ k, (wCorrection (wGens j s) ((s.regular.filter (wSel j)).map wOff)
      ((s.diagonal ++ (s.regular.filter (wSel j)).map wDiag) ++
        s.regular.filter (fun x => !wSel j x)) k).map Wd.rt =
      rCorrection (yGens j s.rt) ((s.rt.regular.filter (rSelect j)).map yOff)
        ((s.rt.diagonal ++ (s.rt.regular.filter (rSelect j)).map yDiag) ++
          s.rt.regular.filter (fun x => !rSelect j x)) k := by
    intro k
    rw [rt_correction, hg, ho, hord]
  have hreg : (s.regular.filter (fun x => !wSel j x) ++
      wFiniteWords N (wCorrection (wGens j s) ((s.regular.filter (wSel j)).map wOff)
        ((s.diagonal ++ (s.regular.filter (wSel j)).map wDiag) ++
          s.regular.filter (fun x => !wSel j x)))).map Wd.rt =
      s.rt.regular.filter (fun x => !rSelect j x) ++
        rFiniteWords N (rCorrection (yGens j s.rt) ((s.rt.regular.filter (rSelect j)).map yOff)
          ((s.rt.diagonal ++ (s.rt.regular.filter (rSelect j)).map yDiag) ++
            s.rt.regular.filter (fun x => !rSelect j x))) := by
    rw [List.map_append, hn, rt_finiteWords]
    congr 2
    funext k
    exact hcor k
  have htail : (WTail.add (.rotate (wGens j s) s.tail)
      (.series fun k => wCorrection (wGens j s) ((s.regular.filter (wSel j)).map wOff)
        ((s.diagonal ++ (s.regular.filter (wSel j)).map wDiag) ++
          s.regular.filter (fun x => !wSel j x)) (k + N))).rt =
      RTail.add (.rotate (yGens j s.rt) s.rt.tail)
        (rWordTail N (yGens j s.rt) ((s.rt.regular.filter (rSelect j)).map yOff)
          ((s.rt.diagonal ++ (s.rt.regular.filter (rSelect j)).map yDiag) ++
            s.rt.regular.filter (fun x => !rSelect j x))) := by
    show RTail.add (.rotate ((wGens j s).map Wd.rt) s.tail.rt) (.series fun k => _) = _
    rw [hg]
    unfold rWordTail
    congr 2
    funext k
    exact hcor (k + N)
  show RState.mk _ _ _ = RState.mk _ _ _
  exact congr (congr (congrArg RState.mk hds) hreg) htail

/-- **The roster of the prefix is the image of the word run.** -/
theorem rt_wRun (N : ℕ) (μ : ℤ → Bool) (o : ℤ) (k : ℕ) : (wRun N μ o L k).rt = yRun N μ o L k := by
  induction k with
  | zero =>
    show RState.mk [] (((wLeaves L).filter fun w => μ (o + w.rt.visit.lo)).map Wd.rt) .zero =
      RState.mk [] ((rLeaves L).filter fun x => μ (o + x.visit.lo)) .zero
    rw [filter_rt (fun x => μ (o + x.visit.lo)), rt_wLeaves]
  | succ k ih =>
    show (wAdvance N (k + 1) (wRun N μ o L k)).rt = yAdvance N (k + 1) (yRun N μ o L k)
    rw [rt_wAdvance, ih]

section Val
variable (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ)

/-- **A prefix tail as the image of a word tail** (`TailV`; the generators of a rotation are the
inverses of their words). -/
def TailV {N : ℕ} : Prefix.Tail L N → WTail L → Prop
  | .zero, .zero => True
  | .series w _ _, .series w' => ∀ k, w k = (w' k).map (val χ n γ ω o)
  | .rotate gs t, .rotate gs' t' => gs = gs'.map (gv χ n γ ω o) ∧ TailV t t'
  | .add a b, .add a' b' => TailV a a' ∧ TailV b b'
  | _, _ => False

/-- **A prefix state as the image of a word state.** -/
structure RunV {N : ℕ} (s : Prefix.State L N) (w : WSt L) : Prop where
  diag : s.diagonal = w.diagonal.map (val χ n γ ω o)
  reg : s.regular = w.regular.map (val χ n γ ω o)
  tail : TailV χ n γ ω o s.tail w.tail

theorem val_filter_sel (j : ℕ) (l : List (Wd L)) :
    (l.map (val χ n γ ω o)).filter (Prefix.select j) = (l.filter (wSel j)).map (val χ n γ ω o) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp [Prefix.select, wSel, rSelect, val_degree]

theorem val_filter_nsel (j : ℕ) (l : List (Wd L)) :
    (l.map (val χ n γ ω o)).filter (fun x => !Prefix.select j x) =
      (l.filter (fun x => !wSel j x)).map (val χ n γ ω o) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp [Prefix.select, wSel, rSelect, val_degree]

theorem val_gens {N : ℕ} (j : ℕ) {s : Prefix.State L N} {w : WSt L}
    (h : s.regular = w.regular.map (val χ n γ ω o)) :
    Prefix.generators χ n ω o j s = (wGens j w).map (gv χ n γ ω o) := by
  unfold Prefix.generators wGens
  rw [h, val_filter_sel, List.map_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro x _
  show Prefix.invert χ n ω o (Prefix.offPart (val χ n γ ω o x)) =
    Prefix.invert χ n ω o (val χ n γ ω o (wOff x))
  rw [val_wOff]

theorem val_wLeaves (L : ℕ) : (wLeaves L).map (val χ n γ ω o) = Prefix.leaves γ ω o L := by
  rw [wLeaves, Prefix.leaves, List.map_ofFn]
  rfl

theorem val_wAdvance {N : ℕ} (j : ℕ) {s : Prefix.State L N} {w : WSt L}
    (h : RunV χ n γ ω o s w) : RunV χ n γ ω o (Prefix.advance χ n ω o j s) (wAdvance N j w) := by
  obtain ⟨hd, hr, ht⟩ := h
  have hc : s.regular.filter (Prefix.select j) = (w.regular.filter (wSel j)).map (val χ n γ ω o) := by
    rw [hr, val_filter_sel]
  have hn : s.regular.filter (fun x => !Prefix.select j x) =
      (w.regular.filter (fun x => !wSel j x)).map (val χ n γ ω o) := by
    rw [hr, val_filter_nsel]
  have hdm : (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart =
      ((w.regular.filter (wSel j)).map wDiag).map (val χ n γ ω o) := by
    rw [hc, List.map_map, List.map_map]
    apply List.map_congr_left
    intro x _
    exact (val_wDiag χ n γ ω o x).symm
  have hom : (s.regular.filter (Prefix.select j)).map Prefix.offPart =
      ((w.regular.filter (wSel j)).map wOff).map (val χ n γ ω o) := by
    rw [hc, List.map_map, List.map_map]
    apply List.map_congr_left
    intro x _
    exact (val_wOff χ n γ ω o x).symm
  have hg := val_gens χ n γ ω o j hr
  have hds : s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart =
      (w.diagonal ++ (w.regular.filter (wSel j)).map wDiag).map (val χ n γ ω o) := by
    rw [List.map_append, hd, hdm]
  have hord : (s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart) ++
      s.regular.filter (fun x => !Prefix.select j x) =
      ((w.diagonal ++ (w.regular.filter (wSel j)).map wDiag) ++
        w.regular.filter (fun x => !wSel j x)).map (val χ n γ ω o) := by
    rw [List.map_append, hds, hn]
  have hcor : ∀ k, Prefix.correction (Prefix.generators χ n ω o j s)
      ((s.regular.filter (Prefix.select j)).map Prefix.offPart)
      ((s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart) ++
        s.regular.filter (fun x => !Prefix.select j x)) k =
      (wCorrection (wGens j w) ((w.regular.filter (wSel j)).map wOff)
        ((w.diagonal ++ (w.regular.filter (wSel j)).map wDiag) ++
          w.regular.filter (fun x => !wSel j x)) k).map (val χ n γ ω o) := by
    intro k
    rw [val_correction, hg, hom, hord]
  refine ⟨hds, ?_, ⟨⟨hg, ht⟩, fun k => hcor (k + N)⟩⟩
  show s.regular.filter (fun x => !Prefix.select j x) ++
      Prefix.finiteWords N (Prefix.correction (Prefix.generators χ n ω o j s)
        ((s.regular.filter (Prefix.select j)).map Prefix.offPart)
        ((s.diagonal ++ (s.regular.filter (Prefix.select j)).map Prefix.diagonalPart) ++
          s.regular.filter (fun x => !Prefix.select j x))) =
    (w.regular.filter (fun x => !wSel j x) ++
      wFiniteWords N (wCorrection (wGens j w) ((w.regular.filter (wSel j)).map wOff)
        ((w.diagonal ++ (w.regular.filter (wSel j)).map wDiag) ++
          w.regular.filter (fun x => !wSel j x)))).map (val χ n γ ω o)
  rw [List.map_append, val_finiteWords]
  exact congrArg₂ (· ++ ·) hn (congrArg (Prefix.finiteWords N) (funext hcor))

/-- **The prefix run is the image of the word run**, at every sample. -/
theorem val_wRun (N : ℕ) (μ : ℤ → Bool) (k : ℕ) :
    RunV χ n γ ω o (Prefix.run χ n N μ γ ω o L k) (wRun N μ o L k) := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, trivial⟩
    show (Prefix.leaves γ ω o L).filter (fun x => μ (o + x.visit.lo)) =
      ((wLeaves L).filter (fun w => μ (o + w.rt.visit.lo))).map (val χ n γ ω o)
    rw [← val_wLeaves, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [val_visit]
  | succ k ih => exact val_wAdvance χ n γ ω o (k + 1) ih

end Val

/-! ## 5. The `v`-part of the word run -/

/-- **A hull-closed test on words**: a bracket passes iff both factors pass; scalars and residuals do
not change it. -/
structure HullW (v : Wd L → Bool) : Prop where
  br : ∀ g x, v (.br g x) = (v g && v x)
  sc : ∀ c x, v (.sc c x) = v x
  res : ∀ x, v (.res x) = v x

/-- A hull-closed test on roster terms, read on the words. -/
theorem hullW_rt {v : RT L → Bool} (hv : PX.LR.LR2.HullOK v) : HullW (fun w : Wd L => v w.rt) :=
  ⟨fun g x => hv.br g.rt x.rt, fun c x => hv.sc c x.rt, fun _ => rfl⟩

section Filter
variable {v : Wd L → Bool} (hv : HullW v)
include hv

theorem wfilter_sc (c : ℚ) (xs : List (Wd L)) :
    (xs.map (Wd.sc c)).filter v = (xs.filter v).map (Wd.sc c) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  exact hv.sc c x

theorem wfilter_diag (xs : List (Wd L)) : (xs.map wDiag).filter v = (xs.filter v).map wDiag := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  exact hv.sc _ x

theorem wfilter_off (xs : List (Wd L)) : (xs.map wOff).filter v = (xs.filter v).map wOff := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  exact hv.sc _ x

theorem wfilter_children (g : Wd L) (xs : List (Wd L)) :
    (wChildren g xs).filter v = if v g then wChildren g (xs.filter v) else [] := by
  induction xs with
  | nil => simp [wChildren]
  | cons x xs ih =>
    simp only [wChildren, List.flatMap_cons, List.filter_append] at ih ⊢
    rw [ih]
    cases hg : v g <;> cases hx : v x <;> by_cases hj : rJoins g.rt.visit x.rt.visit <;>
      simp only [hj, hg, hx, hv.br, List.filter_cons, List.filter_nil, List.flatMap_cons,
        List.append_nil, List.nil_append, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]

theorem wfilter_flatMap_children (gs xs : List (Wd L)) :
    (gs.flatMap fun g => wChildren g xs).filter v =
      (gs.filter v).flatMap fun g => wChildren g (xs.filter v) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.filter_append, ih, wfilter_children hv, List.filter_cons]
    cases v g <;> simp

theorem wfilter_layer (gs xs : List (Wd L)) (p : ℕ) :
    (wLayer gs xs p).filter v = wLayer (gs.filter v) (xs.filter v) p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    show (gs.flatMap fun g => wChildren g (wLayer gs xs p)).filter v =
      (gs.filter v).flatMap fun g => wChildren g (wLayer (gs.filter v) (xs.filter v) p)
    rw [wfilter_flatMap_children hv, ih]

theorem wfilter_correction (gs off ord : List (Wd L)) (k : ℕ) :
    (wCorrection gs off ord k).filter v =
      wCorrection (gs.filter v) (off.filter v) (ord.filter v) k := by
  simp only [wCorrection, List.filter_append, wfilter_sc hv, wfilter_layer hv]

omit hv in
theorem wfilter_finiteWords (N : ℕ) (f : ℕ → List (Wd L)) :
    (wFiniteWords N f).filter v = wFiniteWords N fun k => (f k).filter v := by
  unfold wFiniteWords
  induction (List.range N) with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.filter_append, ih, List.flatMap_cons]

end Filter

theorem wfilter_comm (p q : Wd L → Bool) (l : List (Wd L)) :
    (l.filter p).filter q = (l.filter q).filter p := by
  simp only [List.filter_filter, Bool.and_comm]

theorem wfilter_idem (p : Wd L → Bool) (l : List (Wd L)) : (l.filter p).filter p = l.filter p := by
  simp only [List.filter_filter, Bool.and_self]

/-- A word tail restricted to `v`. -/
def wtRes (v : Wd L → Bool) : WTail L → WTail L
  | .zero => .zero
  | .series w => .series fun k => (w k).filter v
  | .rotate gs t => .rotate (gs.filter v) (wtRes v t)
  | .add t u => .add (wtRes v t) (wtRes v u)

/-- **A word state restricted to `v`.** -/
def wRes (v : Wd L → Bool) (s : WSt L) : WSt L :=
  ⟨s.diagonal.filter v, s.regular.filter v, wtRes v s.tail⟩

theorem wGens_wRes {v : Wd L → Bool} (hv : HullW v) (j : ℕ) (s : WSt L) :
    wGens j (wRes v s) = (wGens j s).filter v := by
  unfold wGens wRes
  rw [wfilter_off hv, wfilter_comm]

theorem wRes_wAdvance {v : Wd L → Bool} (hv : HullW v) (N j : ℕ) (s : WSt L) :
    wRes v (wAdvance N j s) = wAdvance N j (wRes v s) := by
  simp only [wAdvance, wRes, wtRes, List.filter_append, wfilter_diag hv, wfilter_finiteWords,
    wfilter_correction hv, wfilter_off hv, wfilter_comm _ v]
  have h := wGens_wRes hv j s
  simp only [wRes] at h
  rw [h]

/-- **The `v`-part of the word run reads the leaves in `v` only.** -/
theorem wRes_wRun {v : Wd L → Bool} (hv : HullW v) (N : ℕ) {μ μ' : ℤ → Bool} {o : ℤ}
    (hm : ∀ x ∈ wLeaves L, v x = true → μ (o + x.rt.visit.lo) = μ' (o + x.rt.visit.lo)) (k : ℕ) :
    wRes v (wRun N μ o L k) = wRes v (wRun N μ' o L k) := by
  induction k with
  | zero =>
    simp only [wRun, wInitial, wRes, wtRes, List.filter_nil, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x hx
    cases h : v x
    · simp
    · simp [hm x hx h]
  | succ k ih => simp only [wRun, wRes_wAdvance hv, ih]

end QULcWord
