import imbrie.I1YCntFam
import imbrie.I1ZRoster
import imbrie.I1YRoster

/-! # I1YCntStage · one prefix stage of the paper's roster, as a count (stage Y-3, part 3)

Round `i1c`, worker Z2. Log `I1Y_log.md` §3.

`TM s os p z` is the total mass at grade `p` through `z` of a roster state (diagonal and regular
lists, tail words) and its pending families. At stage `j`, with the selected records `ch`, their off
parts `off = yOff ch` (the generators and the new residual origins), the ordinary seeds
`ord = diag ++ yDiag ch ++ carry`, the old tail `T` and the old pending families, **every name after
the stage is a depth-`m` word on one seed of `S = off ∪ ord ∪ T ∪ pend` with coefficient `1/m!`**:
the principal coefficient `m/(m+1)!` and the integral one `1/(m+1)!` on the same seed `yOff c` add up
to `1/m!` (`coef_add`), ordinary words and rotations have `1/m!`. So (`stage_le`)

  `TM' ≤ Σ_m (1/m!) · mass(depth-m words on S)`,

and the mass of `S` is the old total (`fm_seed`: `yOff c` and `yDiag c` share the weight of `c`, exactly
one of them is live). This is where the paper's roster is used: on `I1ZRoster`'s roster both sides of a
split carry the weight. -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal

namespace I1YCnt

open I1ZRoster I1YRoster

variable {L : ℕ}

/-- **The total mass** of a roster state and a list of origins. -/
def TM (s : RState L) (os : List (ROrig L)) (p : ℕ) (z : ℤ) : ℝ≥0∞ :=
  lm s.diagonal p z + lm s.regular p z + fm (rTailFam s.tail) p z + fm (pendFam os) p z

/-- The coefficient `1/m!`. -/
def cf (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((m.factorial : ℚ)⁻¹ : ℚ) : ℝ)

/-- The coefficient `1/(m+1)!`. -/
def ci (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((((m + 1).factorial : ℕ) : ℚ)⁻¹ : ℚ) : ℝ)

/-- The principal coefficient `(k+1)/(k+2)!` of depth `k + 1`. -/
def cpr (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((((k + 1 : ℚ) / ((k + 2).factorial : ℚ)) : ℚ) : ℝ)

theorem cf_zero : cf 0 = 1 := by simp [cf]

theorem ci_zero : ci 0 = 1 := by simp [ci]

/-- **`(k+1)/(k+2)! + 1/(k+2)! = 1/(k+1)!`.** -/
theorem coef_add (k : ℕ) : cpr k + ci (k + 1) = cf (k + 1) := by
  unfold cpr ci cf
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  push_cast
  rw [Nat.factorial_succ (k + 1)]
  push_cast
  field_simp

/-! ## Finite sums against infinite ones -/

theorem list_tsum_comm {α : Type*} (as : List α) (f : α → ℕ → ℝ≥0∞) :
    (as.map fun a => ∑' m, f a m).sum = ∑' m, (as.map fun a => f a m).sum := by
  induction as with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, ENNReal.tsum_add]

theorem lm_finiteWords (N : ℕ) (f : ℕ → List (RT L)) (p : ℕ) (z : ℤ) :
    lm (rFiniteWords N f) p z = ∑ k ∈ Finset.range N, lm (f k) p z := by
  unfold rFiniteWords
  rw [lm_flatMap]
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem lm_correction (gs off ord : List (RT L)) (k p : ℕ) (z : ℤ) :
    lm (rCorrection gs off ord k) p z =
      cpr k * lm (rLayer gs off (k + 1)) p z + cf (k + 1) * lm (rLayer gs ord (k + 1)) p z := by
  unfold rCorrection
  rw [lm_append, lm_scale (by positivity), lm_scale (by positivity)]
  rfl

/-! ## The seeds of a stage -/

section Seeds
variable (j : ℕ) (s : RState L) (os : List (ROrig L))

/-- The selected records of stage `j` and the others. -/
abbrev chs : List (RT L) := s.regular.filter (rSelect j)
abbrev cas : List (RT L) := s.regular.filter (fun x => !rSelect j x)

/-- The ordinary seeds of stage `j`. -/
abbrev ords : List (RT L) := (s.diagonal ++ (chs j s).map yDiag) ++ cas j s

/-- **All seeds of stage `j`**: the off parts, the ordinary seeds, the tail words, the pending stock. -/
def seedFam : RFam L :=
  (RFam.ofList ((chs j s).map yOff)).add ((RFam.ofList (ords j s)).add
    ((rTailFam s.tail).add (pendFam os)))

theorem wz_split (x : RT L) (p : ℕ) (z : ℤ) : wz p z (yOff x) + wz p z (yDiag x) = wz p z x := by
  unfold yOff yDiag
  rw [wz_scale (oFlag_nonneg x), wz_scale (dFlag_nonneg x), ← add_mul]
  unfold oFlag dFlag
  split_ifs <;> simp

theorem lm_split (xs : List (RT L)) (p : ℕ) (z : ℤ) :
    lm (xs.map yOff) p z + lm (xs.map yDiag) p z = lm xs p z := by
  induction xs with
  | nil => simp [lm]
  | cons x xs ih =>
    simp only [List.map_cons, lm_cons]
    rw [← wz_split x p z, ← ih]
    ring

/-- **The seeds of stage `j` weigh what the state weighed.** -/
theorem fm_seed (p : ℕ) (z : ℤ) : fm (seedFam j s os) p z = TM s os p z := by
  unfold seedFam TM
  rw [fm_add, fm_add, fm_add, fm_ofList, fm_ofList, lm_append, lm_append]
  rw [← lm_partition s.regular (rSelect j) p z, ← lm_split (chs j s) p z]
  ring

end Seeds

/-! ## One stage -/

section Stage
variable (N j : ℕ) (s : RState L) (os : List (ROrig L))

theorem TM_stage (p : ℕ) (z : ℤ) :
    TM (yAdvance N j s) (yPstep j s os) p z =
      ∑' m, cf m * fm (lay (yGens j s) (seedFam j s os) m) p z := by
  set gs := yGens j s with hgs
  set off := (chs j s).map yOff with hoff
  set ord := ords j s with hord
  -- the four seed classes
  have hS : ∀ m, fm (lay gs (seedFam j s os) m) p z =
      fm (lay gs (RFam.ofList off) m) p z + (fm (lay gs (RFam.ofList ord) m) p z +
        (fm (lay gs (rTailFam s.tail) m) p z + fm (lay gs (pendFam os) m) p z)) := by
    intro m
    unfold seedFam
    rw [fm_lay_add, fm_lay_add, fm_lay_add]
  simp_rw [hS, mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add]
  -- the pieces of the new state
  have hdiag : lm (yAdvance N j s).diagonal p z = lm s.diagonal p z + lm ((chs j s).map yDiag) p z :=
    lm_append _ _ p z
  have hreg : lm (yAdvance N j s).regular p z = lm (cas j s) p z +
      ∑ k ∈ Finset.range N, lm (rCorrection gs off ord k) p z := by
    show lm (cas j s ++ rFiniteWords N (rCorrection gs off ord)) p z = _
    rw [lm_append, lm_finiteWords]
  have htail : fm (rTailFam (yAdvance N j s).tail) p z =
      ∑' m, cf m * fm (lay gs (rTailFam s.tail) m) p z +
        ∑' k, lm (rCorrection gs off ord (k + N)) p z := by
    show fm (((rTailFam s.tail).rotate gs).add (RFam.series fun k => rCorrection gs off ord (k + N)))
      p z = _
    rw [fm_add, fm_rotate, fm_series]
    rfl
  have hpend : fm (pendFam (yPstep j s os)) p z =
      ∑' m, cf m * fm (lay gs (pendFam os) m) p z +
        ∑' m, ci m * fm (lay gs (RFam.ofList off) m) p z := by
    rw [fm_pendFam]
    show ((os.map (fun (q : ROrig L) => ({ q with fam := q.fam.rotate gs } : ROrig L)) ++
      off.map (fun x => (⟨j, x, RFam.integral gs x⟩ : ROrig L))).map
        fun (o : ROrig L) => fm o.fam p z).sum = _
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    congr 1
    · simp only [Function.comp_def, fm_rotate]
      rw [list_tsum_comm]
      congr 1
      funext m
      rw [fm_lay_pendFam, ← list_sum_mul_left]
      rfl
    · simp only [Function.comp_def, fm_integral]
      rw [list_tsum_comm]
      congr 1
      funext m
      rw [← lm_layer_lin, list_sum_mul_left]
      congr 1
      unfold lm
      rw [sum_layer gs m off (wz p z)]
  -- the corrections, list and tail together
  have hcorr : ∑ k ∈ Finset.range N, lm (rCorrection gs off ord k) p z +
      ∑' k, lm (rCorrection gs off ord (k + N)) p z =
      ∑' k, (cpr k * fm (lay gs (RFam.ofList off) (k + 1)) p z +
        cf (k + 1) * fm (lay gs (RFam.ofList ord) (k + 1)) p z) := by
    rw [Summable.sum_add_tsum_nat_add' ENNReal.summable]
    congr 1
    funext k
    rw [lm_correction, lm_layer_lin, lm_layer_lin]
  -- split the `m = 0` terms
  have hoff0 : ∑' m, cf m * fm (lay gs (RFam.ofList off) m) p z =
      lm off p z + ∑' k, cf (k + 1) * fm (lay gs (RFam.ofList off) (k + 1)) p z := by
    rw [tsum_eq_zero_add' ENNReal.summable, cf_zero, one_mul, fm_lay_zero, fm_ofList]
  have hord0 : ∑' m, cf m * fm (lay gs (RFam.ofList ord) m) p z =
      lm ord p z + ∑' k, cf (k + 1) * fm (lay gs (RFam.ofList ord) (k + 1)) p z := by
    rw [tsum_eq_zero_add' ENNReal.summable, cf_zero, one_mul, fm_lay_zero, fm_ofList]
  have hint0 : ∑' m, ci m * fm (lay gs (RFam.ofList off) m) p z =
      lm off p z + ∑' k, ci (k + 1) * fm (lay gs (RFam.ofList off) (k + 1)) p z := by
    rw [tsum_eq_zero_add' ENNReal.summable, ci_zero, one_mul, fm_lay_zero, fm_ofList]
  have hcoef : ∑' k, cf (k + 1) * fm (lay gs (RFam.ofList off) (k + 1)) p z =
      ∑' k, cpr k * fm (lay gs (RFam.ofList off) (k + 1)) p z +
        ∑' k, ci (k + 1) * fm (lay gs (RFam.ofList off) (k + 1)) p z := by
    rw [← ENNReal.tsum_add]
    congr 1
    funext k
    rw [← add_mul, coef_add]
  have hsplit : ∑' k, (cpr k * fm (lay gs (RFam.ofList off) (k + 1)) p z +
      cf (k + 1) * fm (lay gs (RFam.ofList ord) (k + 1)) p z) =
      ∑' k, cpr k * fm (lay gs (RFam.ofList off) (k + 1)) p z +
        ∑' k, cf (k + 1) * fm (lay gs (RFam.ofList ord) (k + 1)) p z := ENNReal.tsum_add
  have hord : lm ord p z = lm s.diagonal p z + lm ((chs j s).map yDiag) p z + lm (cas j s) p z := by
    rw [hord, lm_append, lm_append]
  unfold TM
  rw [hdiag, hreg, htail, hpend, hoff0, hord0, hcoef, hord]
  rw [show lm s.diagonal p z + lm ((chs j s).map yDiag) p z +
      (lm (cas j s) p z + ∑ k ∈ Finset.range N, lm (rCorrection gs off ord k) p z) +
      (∑' m, cf m * fm (lay gs (rTailFam s.tail) m) p z +
        ∑' k, lm (rCorrection gs off ord (k + N)) p z) +
      (∑' m, cf m * fm (lay gs (pendFam os) m) p z +
        ∑' m, ci m * fm (lay gs (RFam.ofList off) m) p z) =
      lm s.diagonal p z + lm ((chs j s).map yDiag) p z + lm (cas j s) p z +
      (∑ k ∈ Finset.range N, lm (rCorrection gs off ord k) p z +
        ∑' k, lm (rCorrection gs off ord (k + N)) p z) +
      ∑' m, cf m * fm (lay gs (rTailFam s.tail) m) p z +
      ∑' m, cf m * fm (lay gs (pendFam os) m) p z +
      ∑' m, ci m * fm (lay gs (RFam.ofList off) m) p z by ring]
  rw [hcorr, hsplit, hint0]
  ring

end Stage

end I1YCnt
