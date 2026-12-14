import imbrie.GraphClassResponse
import imbrie.GraphGapSlope

/-! # Gap slopes from a column count of class words

The slope induction of `recursive_gap_slope` without a linear footprint. A
class enters the field derivative of a gap only if it reads the resampled
field and changes at a flipped site. The hypothesis counts such pairs of a
flipped site and a class at each degree. No decay in the distance between
the site and the field is used, and the read window may grow with the degree.
-/

noncomputable section
namespace ImbrieModel.GraphFloorResponse

/-- A class word stays one when more gaps are allowed as divisors. Words over
the gaps before one snapshot are words over the gaps of all snapshots. -/
theorem ClassWord.mono {ε : ℝ} {e e' : (ℝ → ℝ) → Prop} (h : ∀ D, e D → e' D) {n p f}
    (word : ClassWord ε e n p f) : ClassWord ε e' n p f := by
  induction word with
  | seed bound => exact .seed bound
  | attach hb hd ratio old _ _ ib ig => exact .attach hb hd ratio (h _ old) ib ig
  | collect m c f budget _ ih => exact .collect m c f budget ih

/-- The field derivative of one completed class. -/
theorem ClassWord.field_le {ε L : ℝ} {earlier n f} (word : ClassWord ε earlier n 0 f)
    (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L)
    (gaps : ∀ D, earlier D → ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ L) (x : ℝ) :
    |deriv f x| ≤ L*(22*ε^17)^n := by
  have h := (word.response he small hL gaps).field x
  simp only [pow_zero, div_one] at h
  calc
    _ ≤ L*22^(n-1)*ε^(17*n) := h
    _ ≤ L*22^n*ε^(17*n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)) hL) (by positivity)
    _ = _ := by rw [mul_pow, pow_mul]; ring

/-- Classes of one degree attached to the flipped sites. Only the pairs of a
site and a class reading the field are counted. -/
theorem degree_column {ι : Type*} [DecidableEq ι] (sites : Finset ℤ)
    (terms reads : ℤ → Finset ι) (d : ℤ → ι → ℝ) {b C : ℝ} (hb : 0 ≤ b)
    (each : ∀ y ∈ sites, ∀ a ∈ terms y, |d y a| ≤ b)
    (outside : ∀ y ∈ sites, ∀ a ∈ terms y, a ∉ reads y → d y a = 0)
    (count : ∑ y ∈ sites, ((terms y ∩ reads y).card : ℝ) ≤ C) :
    ∑ y ∈ sites, ∑ a ∈ terms y, |d y a| ≤ C*b := by
  have site (y : ℤ) (hy : y ∈ sites) :
      ∑ a ∈ terms y, |d y a| ≤ ((terms y ∩ reads y).card : ℝ)*b := by
    have eq : ∑ a ∈ terms y ∩ reads y, |d y a| = ∑ a ∈ terms y, |d y a| :=
      Finset.sum_subset Finset.inter_subset_left fun a ha miss => by
        rw [outside y hy a ha (fun hr => miss (Finset.mem_inter.mpr ⟨ha, hr⟩)), abs_zero]
    rw [← eq]
    calc
      _ ≤ ∑ _a ∈ terms y ∩ reads y, b :=
        Finset.sum_le_sum fun a ha => each y hy a (Finset.mem_inter.mp ha).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ y ∈ sites, ((terms y ∩ reads y).card : ℝ)*b := Finset.sum_le_sum site
    _ = (∑ y ∈ sites, ((terms y ∩ reads y).card : ℝ))*b := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right count hb

namespace GapExpansion

variable {ι : Type*} [DecidableEq ι] (E : GapExpansion ι)

private theorem column_shift {ε L C : ℝ} {earlier : (ℝ → ℝ) → Prop} (s : Bool)
    (reads : ℤ → ℕ → Finset ι) (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (gaps : ∀ D, earlier D → ContDiff ℝ 1 D ∧ ∀ x, |deriv D x| ≤ L)
    (words : ∀ y ∈ E.sites, ∀ n a, a ∈ E.terms y n →
      ClassWord ε earlier n 0 (E.energy s y n a))
    (outside : ∀ y ∈ E.sites, ∀ n a, a ∈ E.terms y n → a ∉ reads y n →
      ∀ x, deriv (E.energy s y n a) x = 0)
    (count : ∀ n, ∑ y ∈ E.sites, ((E.terms y n ∩ reads y n).card : ℝ) ≤ C^n)
    (room : 22*C*ε^17 < 1) :
    ContDiff ℝ 1 (E.shift s) ∧ ∀ x,
      |deriv (E.shift s) x| ≤ L*(22*C*ε^17)/(1-22*C*ε^17) := by
  have resp (y : ℤ) (hy : y ∈ E.sites) (n : ℕ) (a : ι) (ha : a ∈ E.terms y n) :=
    (words y hy n a ha).response he small hL gaps
  refine ⟨ContDiff.sum fun y hy => ContDiff.sum fun k _ => ContDiff.sum fun a ha =>
    (resp y hy _ a ha).smooth, ?_⟩
  intro x
  let r := 22*C*ε^17
  have hr : 0 ≤ r := by dsimp [r]; positivity
  let d (y : ℤ) (n : ℕ) (a : ι) := deriv (E.energy s y n a) x
  have hd : HasDerivAt (E.shift s)
      (∑ y ∈ E.sites, ∑ k ∈ Finset.range E.cutoff, ∑ a ∈ E.terms y (k+1), d y (k+1) a) x :=
    HasDerivAt.fun_sum fun y hy => HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun a ha =>
      ((resp y hy _ a ha).smooth.differentiable (by norm_num) x).hasDerivAt
  have perDegree (n : ℕ) : ∑ y ∈ E.sites, ∑ a ∈ E.terms y n, |d y n a| ≤ L*r^n := by
    have h := degree_column E.sites (fun y => E.terms y n) (fun y => reads y n)
      (fun y a => d y n a) (b := L*(22*ε^17)^n) (by positivity)
      (fun y hy a ha => (words y hy n a ha).field_le he small hL gaps x)
      (fun y hy a ha miss => outside y hy n a ha miss x) (count n)
    exact h.trans_eq (by dsimp [r]; rw [mul_pow (22*C), mul_pow 22 C, mul_pow 22 (ε^17)]; ring)
  have geom := summable_geometric_of_lt_one hr room
  have hs := (geom.mul_right (L*r)).sum_le_tsum (Finset.range E.cutoff)
    (fun _ _ => by positivity)
  rw [hd.deriv]
  calc
    _ ≤ ∑ y ∈ E.sites, |∑ k ∈ Finset.range E.cutoff, ∑ a ∈ E.terms y (k+1), d y (k+1) a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ E.sites, ∑ k ∈ Finset.range E.cutoff, ∑ a ∈ E.terms y (k+1), |d y (k+1) a| :=
      Finset.sum_le_sum fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ k ∈ Finset.range E.cutoff, ∑ y ∈ E.sites, ∑ a ∈ E.terms y (k+1), |d y (k+1) a| :=
      Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range E.cutoff, L*r^(k+1) := Finset.sum_le_sum fun k _ => perDegree _
    _ = ∑ k ∈ Finset.range E.cutoff, r^k*(L*r) := by
      apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
    _ ≤ _ := hs
    _ = _ := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hr room]
      change (1-r)⁻¹*(L*r) = L*r/(1-r)
      ring

end GapExpansion

/-- Uniform induction on the snapshot from a column count. At each degree
`n`, at most `C^n` pairs of a flipped site and a class changing there read
the resampled field. With `22 C ε^17 ≤ 1/7` every gap has slope at most three
on the whole fiber and stays within one of its bare slope. The classes are
completed class words whose divisors are gaps of strictly earlier snapshots. -/
theorem column_gap_slope {ε C : ℝ} (he : 0 < ε) (small : ε ≤ 1) (hC : 0 ≤ C)
    (room : 22*C*ε^17 ≤ 1/7)
    {ι P : Type*} [DecidableEq ι] (E : ℕ → P → GapExpansion ι)
    (reads : ℕ → P → ℤ → ℕ → Finset ι)
    (bare : ∀ k p, ContDiff ℝ 1 (E k p).bare ∧ ∀ x, |deriv (E k p).bare x| ≤ 2)
    (words : ∀ k p s y, y ∈ (E k p).sites → ∀ n a, a ∈ (E k p).terms y n →
      ClassWord ε (fun D => ∃ j < k, ∃ q, D = (E j q).gap) n 0 ((E k p).energy s y n a))
    (outside : ∀ k p s y, y ∈ (E k p).sites → ∀ n a, a ∈ (E k p).terms y n →
      a ∉ reads k p y n → ∀ x, deriv ((E k p).energy s y n a) x = 0)
    (count : ∀ k p n,
      ∑ y ∈ (E k p).sites, (((E k p).terms y n ∩ reads k p y n).card : ℝ) ≤ C^n) :
    ∀ k p, ContDiff ℝ 1 (E k p).gap ∧
      (∀ x, |deriv (E k p).gap x| ≤ 3) ∧
      ∀ x, |deriv (E k p).gap x - deriv (E k p).bare x| ≤
        6 * (22*C*ε^17) / (1-22*C*ε^17) := by
  let r := 22*C*ε^17
  have hr : r < 1 := lt_of_le_of_lt room (by norm_num)
  have close : 6*r/(1-r) ≤ 1 :=
    (div_le_iff₀ (sub_pos.mpr hr)).2 (by change r ≤ 1/7 at room; linarith)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p
    let F := E k p
    have hs (s : Bool) := F.column_shift s (reads k p) he small (L := 3) (by norm_num) hC
      (by
        rintro _ ⟨j, hj, q, rfl⟩
        exact ⟨(ih j hj q).1, (ih j hj q).2.1⟩)
      (words k p s) (outside k p s) (count k p) hr
    have drift (x : ℝ) : |deriv F.gap x - deriv F.bare x| ≤ 6*r/(1-r) := by
      have hd := (((bare k p).1.differentiable (by norm_num) x).hasDerivAt).add
        ((((hs true).1.differentiable (by norm_num) x).hasDerivAt).sub
          (((hs false).1.differentiable (by norm_num) x).hasDerivAt))
      change |deriv ((E k p).bare + (F.shift true - F.shift false)) x - deriv (E k p).bare x| ≤ _
      rw [hd.deriv, add_sub_cancel_left]
      calc
        _ ≤ _ := abs_sub _ _
        _ ≤ _ := (add_le_add ((hs true).2 x) ((hs false).2 x)).trans_eq (by dsimp [r]; ring)
    refine ⟨(bare k p).1.add ((hs true).1.sub (hs false).1), ?_, drift⟩
    intro x
    calc
      _ = |(deriv F.gap x - deriv F.bare x) + deriv F.bare x| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ 3 := by linarith [(drift x).trans close, (bare k p).2 x]

/-- The count for `column_gap_slope` from a read window and a count of
classes at one site. A class of degree `n` changing at a flipped site reads
the field only within distance `R n`, and at most `A^n` such classes change
at one site. The sites are displacements from the resampled field. -/
theorem column_count_of_window {ι : Type*} [DecidableEq ι] (sites : Finset ℤ)
    (terms reads : ℤ → Finset ι) (R n : ℕ) {A P : ℝ} (hA : 0 ≤ A)
    (window : ∀ y ∈ sites, (R : ℤ) < |y| → reads y = ∅)
    (anchored : ∀ y ∈ sites, ((terms y ∩ reads y).card : ℝ) ≤ A^n)
    (width : (2*R+1 : ℝ) ≤ P^n) :
    ∑ y ∈ sites, ((terms y ∩ reads y).card : ℝ) ≤ (P*A)^n := by
  classical
  let near := sites.filter fun y : ℤ => |y| ≤ (R : ℤ)
  have sub : near ⊆ Finset.Icc (-(R : ℤ)) R := fun y hy =>
    Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp hy).2)
  have card := Finset.card_le_card sub
  rw [Int.card_Icc] at card
  have size : ((R : ℤ) + 1 - (-(R : ℤ))).toNat = 2*R+1 := by omega
  rw [size] at card
  have cardR : (near.card : ℝ) ≤ 2*R+1 := by exact_mod_cast card
  have far : ∑ y ∈ sites, ((terms y ∩ reads y).card : ℝ) =
      ∑ y ∈ near, ((terms y ∩ reads y).card : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro y hy miss
    have out : (R : ℤ) < |y| := by
      by_contra h
      exact miss (Finset.mem_filter.mpr ⟨hy, not_lt.mp h⟩)
    rw [window y hy out]
    simp
  rw [far]
  have An : 0 ≤ A^n := pow_nonneg hA n
  calc
    _ ≤ ∑ _y ∈ near, A^n :=
      Finset.sum_le_sum fun y hy => anchored y (Finset.mem_filter.mp hy).1
    _ = near.card*A^n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2*R+1)*A^n := mul_le_mul_of_nonneg_right cardR An
    _ ≤ P^n*A^n := mul_le_mul_of_nonneg_right width An
    _ = _ := (mul_pow ..).symm

end ImbrieModel.GraphFloorResponse
