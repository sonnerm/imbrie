import imbrie.CrowdedPrefix
import imbrie.PrefixInventoryAttach

/-! A concrete separation between the prefix amplitude inventory and the
symbolic occurrence inventory. -/
noncomputable section
open MBL
open scoped Classical
namespace ImbrieModel.AFCount
open CrowdedRun Prefix Prefix.Inventory

/-- A leaf retains symbolic weight one even if its evaluated amplitude vanishes. -/
theorem zero_coupling_leaf (d : Setup) (i : Fin L) (u : Disorder) (h : d.γ = 0) :
    (Occ.leaf d i).α = 1 ∧ amp ((Occ.leaf d i).term u) = 0 := by
  constructor
  · rfl
  · apply le_antisymm
    · apply amp_le
      intro s
      simp [Occ.leaf, Prefix.leaf, h]
    · exact amp_nonneg _

/-- Symbolic occurrence mass, counting multiplicity at a relative site. -/
def symbolicMass {d : Setup} {L : ℕ} {b : Bool}
    (xs : List (Occ d L b)) (u : Disorder) (w : ℕ) (z : ℤ) : ℝ :=
  tally xs (fun x => if (x.term u).degree = w ∧ (x.term u).visit.Mem z then |x.α| else 0)

/-- At a fixed relative site, at most one symbolic leaf contributes. -/
theorem leaf_inventory (d : Setup) (L : ℕ) (u : Disorder) (w : ℕ) (z : ℤ) :
    symbolicMass (List.ofFn (Occ.leaf d : Fin L → Occ d L false)) u w z ≤ 1 := by
  unfold symbolicMass
  simp only [tally, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  by_cases hz : ∃ i : Fin L, (i.val : ℤ) = z
  · obtain ⟨i, rfl⟩ := hz
    rw [Finset.sum_eq_single i]
    · simp [Occ.leaf, Prefix.leaf, Birth.Geometry.Ival.Mem, Birth.Geometry.Ival.point,
        Birth.Geometry.Ival.hi]
      split <;> norm_num
    · intro j _ hj
      have out : ¬ (Birth.Geometry.Ival.point j.val).Mem i.val := by
        intro ⟨a,b⟩
        apply hj
        apply Fin.ext
        simp only [Birth.Geometry.Ival.point, Birth.Geometry.Ival.hi, Nat.cast_zero, add_zero] at a b
        omega
      simp [Occ.leaf, Prefix.leaf, out]
    · simp
  · have out (i : Fin L) : ¬ (Birth.Geometry.Ival.point i.val).Mem z := by
      have ne : (i.val : ℤ) ≠ z := fun e => hz ⟨i,e⟩
      simp [Birth.Geometry.Ival.point, Birth.Geometry.Ival.Mem, Birth.Geometry.Ival.hi]
      omega
    simp [Occ.leaf, Prefix.leaf, out]

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Splitting a list cannot increase its symbolic mass by more than two. -/
theorem split_inventory {d : Setup} {L : ℕ} (xs : List (Occ d L false))
    (u : Disorder) (w : ℕ) (z : ℤ) (off : Bool) (j : ℕ) :
    symbolicMass (xs.map (fun x => x.split off j)) u w z ≤
      2 * symbolicMass xs u w z := by
  unfold symbolicMass tally
  rw [List.map_map, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro x hx
  cases off <;> simp [Occ.split, Prefix.diagonalPart, Prefix.offPart, Prefix.scale, abs_mul] <;> (split <;> nlinarith [abs_nonneg x.α])

/-- Inversion changes neither degree nor visited interval; its symbolic mass is
multiplied exactly by the stored inverse budget. -/
theorem inverse_inventory {d : Setup} {L : ℕ} (xs : List (Occ d L false))
    (u : Disorder) (w : ℕ) (z : ℤ) (j : ℕ) :
    symbolicMass (xs.map (fun x => x.inv j)) u w z =
      |d.C / d.n.τ0| * symbolicMass xs u w z := by
  unfold symbolicMass tally
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp [Occ.inv, prefixInverseWeight, Prefix.invert, abs_mul]

/-- Filtering retains occurrences without increasing symbolic mass. -/
theorem filter_inventory {d : Setup} {L : ℕ} {b : Bool} (xs : List (Occ d L b))
    (p : Occ d L b → Bool) (u : Disorder) (w : ℕ) (z : ℤ) :
    symbolicMass (xs.filter p) u w z ≤ symbolicMass xs u w z := by
  induction xs with
  | nil => simp [symbolicMass, tally]
  | cons x xs ih =>
    have nn : 0 ≤ (if (x.term u).degree = w ∧ (x.term u).visit.Mem z then |x.α| else 0) := by
      split <;> positivity
    by_cases hx : p x <;> simp [symbolicMass, tally, hx] at ih ⊢ <;> linarith

/-- Actual prefix inputs have bounded generator mass before the correction. -/
theorem input_generators {d : Setup} {L : ℕ} (s : Producer.Bank d L)
    (u v : Disorder) (j w : ℕ) (z : ℤ) :
    symbolicMass (Producer.inputs u j s).gs v w z ≤
      (2 * |d.C / d.n.τ0|) * symbolicMass s.regular v w z := by
  let c := s.regular.filter fun x => Prefix.select j (x.term u)
  change symbolicMass ((c.map (fun x => x.split true j)).map (fun x => x.inv j)) v w z ≤ _
  rw [inverse_inventory]
  have h := split_inventory c v w z true j
  have hf := filter_inventory s.regular (fun x => Prefix.select j (x.term u)) v w z
  have hp : 0 ≤ |d.C / d.n.τ0| := abs_nonneg _
  have t := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hf (by norm_num))) hp
  nlinarith

/-- Exact transfer for the scalar coefficients on factorial-series words. -/
theorem weighted_inventory {d : Setup} {L : ℕ} (xs : List (Occ d L false))
    (u : Disorder) (w : ℕ) (z : ℤ) (c : ℝ) :
    symbolicMass (xs.map (fun x => x.weighted c)) u w z =
      |c| * symbolicMass xs u w z := by
  unfold symbolicMass tally
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp [Occ.weighted, Prefix.scale, abs_mul]

/-- List append adds symbolic masses, retaining repeated occurrences. -/
theorem append_inventory {d : Setup} {L : ℕ} {b : Bool}
    (xs ys : List (Occ d L b)) (u : Disorder) (w : ℕ) (z : ℤ) :
    symbolicMass (xs ++ ys) u w z = symbolicMass xs u w z + symbolicMass ys u w z := by
  simp [symbolicMass, tally]

/-- The actual correction has exactly its two factorial-weighted layer masses. -/
theorem correction_inventory {d : Setup} {L : ℕ} (u v : Disorder) (j : ℕ)
    (gs : List (Producer.G d L)) (P T : List (Producer.R d L)) (m w : ℕ) (z : ℤ) :
    symbolicMass (Producer.correction u j gs P T m) v w z =
      |((m+1 : ℕ) : ℝ) / ((m+2).factorial : ℝ)| *
        symbolicMass (Producer.layer u j gs P (m+1)) v w z +
      |(((m+1).factorial : ℝ)⁻¹)| *
        symbolicMass (Producer.layer u j gs T (m+1)) v w z := by
  simp only [Producer.correction, append_inventory, weighted_inventory]

/-- Total symbolic mass; this is finite-list and is not volume uniform. -/
def totalMass {d : Setup} {L : ℕ} {b : Bool} (xs : List (Occ d L b)) : ℝ :=
  tally xs (fun x => |x.α|)

theorem totalMass_nonneg {d : Setup} {L : ℕ} {b : Bool} (xs : List (Occ d L b)) :
    0 ≤ totalMass xs := by
  unfold totalMass tally
  exact List.sum_nonneg (by intro a ha; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha; exact abs_nonneg _)

/-- The actual unweighted BCH layer is bounded with all occurrence multiplicities. -/
theorem layer_total {d : Setup} {L : ℕ} (u : Disorder) (j : ℕ)
    (gs : List (Producer.G d L)) (xs : List (Producer.R d L)) (m : ℕ) :
    totalMass (Producer.layer u j gs xs m) ≤ (2 * totalMass gs)^m * totalMass xs := by
  induction m with
  | zero => simp [Producer.layer]
  | succ m ih =>
    change totalMass (gs.flatMap fun g => (Producer.layer u j gs xs m).flatMap fun x =>
      if Prefix.Joins (g.term u).visit (x.term u).visit then [g.comm x j] else []) ≤ _
    unfold totalMass at *
    rw [tally_flat]
    have each (g : Producer.G d L) :
        tally ((Producer.layer u j gs xs m).flatMap fun x =>
          if Prefix.Joins (g.term u).visit (x.term u).visit then [g.comm x j] else [])
          (fun y => |y.α|) ≤ 2 * |g.α| * tally (Producer.layer u j gs xs m) (fun y => |y.α|) := by
      rw [tally_flat, ← tally_mul]
      apply tally_le
      intro x hx
      split
      · simp [tally, Occ.comm, abs_mul]
      · simp [tally]
        positivity
    calc
      _ ≤ tally gs (fun g => 2 * |g.α| * tally (Producer.layer u j gs xs m) (fun y => |y.α|)) :=
        tally_le _ (fun g _ => each g)
      _ = (2 * tally gs (fun y => |y.α|)) * tally (Producer.layer u j gs xs m) (fun y => |y.α|) := by
        rw [tally_mul_right, tally_mul]
      _ ≤ (2 * tally gs (fun y => |y.α|)) * ((2 * tally gs (fun y => |y.α|))^m * tally xs (fun y => |y.α|)) := by
        apply mul_le_mul_of_nonneg_left ih
        exact mul_nonneg (by norm_num) (totalMass_nonneg gs)
      _ = _ := by rw [pow_succ]; ring

theorem weighted_total {d : Setup} {L : ℕ} (xs : List (Occ d L false)) (c : ℝ) :
    totalMass (xs.map (fun x => x.weighted c)) = |c| * totalMass xs := by
  unfold totalMass tally
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp [Occ.weighted, abs_mul]

theorem correction_total {d : Setup} {L : ℕ} (u : Disorder) (j : ℕ)
    (gs : List (Producer.G d L)) (P T : List (Producer.R d L)) (m : ℕ) :
    totalMass (Producer.correction u j gs P T m) ≤
      |((m+1 : ℕ) : ℝ) / ((m+2).factorial : ℝ)| *
        ((2 * totalMass gs)^(m+1) * totalMass P) +
      |(((m+1).factorial : ℝ)⁻¹)| *
        ((2 * totalMass gs)^(m+1) * totalMass T) := by
  simp only [Producer.correction, totalMass, tally, List.map_append, List.sum_append]
  change totalMass ((Producer.layer u j gs P (m+1)).map _) +
    totalMass ((Producer.layer u j gs T (m+1)).map _) ≤ _
  rw [weighted_total, weighted_total]
  exact add_le_add (mul_le_mul_of_nonneg_left (layer_total u j gs P (m+1)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (layer_total u j gs T (m+1)) (abs_nonneg _))

end ImbrieModel.AFCount
