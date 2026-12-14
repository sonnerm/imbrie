import imbrie.SJParams

/-! # SJ · one-site prefix helpers and the sample `ω1`

One-site prefix leaf `x1` and generator `g1`, stage-carry/word membership lemmas
(`mem_advance_carry`, `mem_advance_word`), the unit-box sample `ω1` (`h ≡ 1`, `Γ ≡ 1`, `J ≡ 0`),
and basic facts (`aP_two`, `γJ_pos`). -/

noncomputable section
open scoped Classical

namespace PX.SJ

open MBL ImbrieModel PX.PW PX.RP.NVP
open Birth.Stage (Numerics Cutoff)
open Birth.Geometry (Ival)
open ImbrieModel.Prefix (Regular Generator)

/-! ## The prefix on one hard site -/

section OneSite
variable (χ : Cutoff) (n : Numerics) (γ : ℝ) (ω : Disorder) (o : ℤ)

/-- The off part of the leaf at site `0` (the leaf itself: its flip is nonzero). -/
def x1 : Regular 1 := Prefix.offPart (Prefix.leaf γ ω o 0)
/-- Its generator `f_δ(ad E_0) x`. -/
def g1 : Generator 1 := Prefix.invert χ n ω o (x1 γ ω o)

/-- The flip of site `0`. -/
def f0 : Config 1 := Pi.single 0 1

theorem f0_ne : f0 ≠ 0 := by
  intro h; have := congrFun h 0; simp [f0] at this

theorem f0_f0 : f0 + f0 = (0 : Config 1) := by
  funext i; fin_cases i; decide

theorem x1_flip : (x1 γ ω o).flip = f0 := rfl
theorem g1_flip : (g1 χ n γ ω o).flip = f0 := rfl

theorem x1_row (s : Config 1) : (x1 γ ω o).row s = γ * transverse ω (o + 0) := by
  simp [x1, Prefix.offPart, Prefix.scale, Prefix.leaf]

theorem g1_paired (s : Config 1) : (g1 χ n γ ω o).row (s + f0) = -(g1 χ n γ ω o).row s := by
  have := (g1 χ n γ ω o).paired s
  rw [g1_flip] at this
  simpa using this

theorem point_joins : Prefix.Joins (Ival.point 0) (Ival.point 0) := by
  simp [Prefix.Joins, Ival.point, Ival.hi]

theorem x1_visit : (x1 γ ω o).visit = Ival.point 0 := by
  simp [x1, Prefix.offPart, Prefix.scale, Prefix.leaf]

theorem g1_visit : (g1 χ n γ ω o).visit = Ival.point 0 := x1_visit γ ω o

end OneSite

/-! ## Membership in the prefix's regular list -/

section Mem
variable {L N : ℕ}

/-- A regular record of degree `≠ j` is carried by stage `j`. -/
theorem mem_advance_carry (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (j : ℕ)
    (s : Prefix.State L N) {x : Regular L} (hx : x ∈ s.regular) (hd : x.degree ≠ j) :
    x ∈ (Prefix.advance χ n ω o j s).regular := by
  unfold Prefix.advance
  exact List.mem_append_left _ (List.mem_filter.2 ⟨hx, by simp [Prefix.select, hd]⟩)

/-- A principal word of depth `k + 1 ≤ N` of stage `j` is stored in the regular list. -/
theorem mem_advance_word (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (j : ℕ)
    (s : Prefix.State L N) {k : ℕ} (hk : k < N) {z : Regular L}
    (hz : z ∈ Prefix.layer (Prefix.generators χ n ω o j s)
      ((s.regular.filter (Prefix.select j)).map Prefix.offPart) (k + 1)) :
    Prefix.scale (((k + 1 : ℕ) : ℝ) / ((k + 2).factorial : ℝ)) z ∈
      (Prefix.advance χ n ω o j s).regular := by
  unfold Prefix.advance Prefix.finiteWords
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk,
    List.mem_append_left _ (List.mem_map.2 ⟨z, hz, rfl⟩)⟩)

end Mem

/-! ## The sample and the numbers -/

/-- **The sample**: field `1`, transverse `1`, bonds `0`, everywhere. -/
def ω1 : Disorder := (fun _ => 1, (fun _ => 1, fun _ => 0))

theorem ω1_unit : AJGood.UnitBox ω1 := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> norm_num [ω1, transverse, field, bond]

theorem aP_two : aP 2 = 6 := by
  show PX.CrowdInst.a1 3 = 6
  have := PX.CrowdInst.a1_odd 0
  simpa using this

theorem γJ_pos : 0 < PJ.γ := by
  unfold Params.γ
  have : PJ.ε = εJ := rfl
  rw [this]; exact Real.rpow_pos_of_pos εJ_pos _

end PX.SJ
