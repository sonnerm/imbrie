import imbrie.PVTelescope

/-! # PV, points 10–11 of `cap_price.md`: commutator locality, shell goodness, and Δ/eI/bI/dI bounds

* `comm_local`: a matrix local on `B` that commutes with every atom not inside `B` has its
  commutator with the diagonal reference `D` local on `B`.
* `shells_good`: every shell belongs to `goodSub (B₁ pos)` (one layer around `P`).
* Entrywise difference bounds: `Δ_abs`, `eI_abs`, `bI_abs`, `dI_abs`. -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace PV

variable {n : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

namespace Frame
variable {ι : Type*} [Fintype ι] (F : Frame n σ ι)

/-- The diagonal reference `D`. -/
def Dm : Mat n σ := Matrix.diagonal fun u => (F.E u : ℂ)

theorem comm_apply (X : Mat n σ) (u v : Cfg n σ) :
    (X * F.Dm - F.Dm * X) u v = X u v * ((F.E v - F.E u : ℝ) : ℂ) := by
  simp only [Dm, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  push_cast
  ring

/-- Local on `B`, and commuting with every atom whose support is not inside `B`. -/
structure Good (B : Finset (Fin n)) (X : Mat n σ) : Prop where
  loc : Local B X
  comm : ∀ j, ¬ (F.atom j).sup ⊆ B → Commutes (F.atom j) X

def goodSub (B : Finset (Fin n)) : Submodule ℂ (Mat n σ) where
  carrier := {X | F.Good B X}
  add_mem' := by
    intro X Y hX hY
    refine ⟨hX.loc.add hY.loc, fun j hj u v h => ?_⟩
    by_cases hx : X u v = 0
    · have hy : Y u v ≠ 0 := by simpa [Matrix.add_apply, hx] using h
      exact hY.comm j hj u v hy
    · exact hX.comm j hj u v hx
  zero_mem' := ⟨Local.zero_mat B, fun _ _ _ _ h => absurd rfl h⟩
  smul_mem' := by
    intro c X hX
    refine ⟨hX.loc.smul c, fun j hj u v h => hX.comm j hj u v ?_⟩
    intro hx
    exact h (by simp [hx])

/-- **Point 10, commutator.** Only atoms inside `B` survive in `[X, D]`. -/
theorem comm_local {B : Finset (Fin n)} {X : Mat n σ} (hX : F.Good B X) :
    Local B (X * F.Dm - F.Dm * X) := by
  let g : Cfg n σ → Cfg n σ → ℂ := fun u v =>
    ((∑ j ∈ univ.filter (fun j => (F.atom j).sup ⊆ B), ((F.atom j).val v - (F.atom j).val u) : ℝ) : ℂ)
  have eq : X * F.Dm - F.Dm * X = (fun u v => g u v * X u v : Mat n σ) := by
    ext u v
    rw [F.comm_apply]
    by_cases hx : X u v = 0
    · simp [hx]
    rw [mul_comm]
    congr 2
    simp only [E, ← sum_sub_distrib]
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    split_ifs with hj
    · rfl
    · rw [hX.comm j hj u v hx, sub_self]
  rw [eq]
  apply hX.loc.scalar g
  intro u v w _
  simp only [g]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mem_filter] at hj
  have r : ∀ x : Cfg n σ, (F.atom j).val (PV.splice B x w) = (F.atom j).val x := fun x =>
    (F.atom j).reads _ _ (fun i hi => by simp [PV.splice, hj.2 hi])
  rw [r, r]

/-- One layer: the principal and the positive atoms meeting it. -/
def B₁ (pos : Set ι) : Finset (Fin n) := F.P ∪ (F.conn pos).biUnion fun j => (F.atom j).sup

theorem sub_B₁ {pos : Set ι} {j : ι} (hj : j ∈ F.conn pos) : (F.atom j).sup ⊆ F.B₁ pos :=
  (subset_biUnion_of_mem (fun j => (F.atom j).sup) hj).trans subset_union_right

theorem P_sub_B₁ (pos : Set ι) : F.P ⊆ F.B₁ pos := subset_union_left

/-- All shells, each indexed by its corner and at most two atoms. -/
def shells (f : ℝ → ℝ) (W : Mat n σ) : Set (Mat n σ) :=
  {F.base f W} ∪ Set.range (fun x : ℕ × ι => F.oneL f W x.1 x.2) ∪
    Set.range (fun x : ℕ × ι => F.oneR f W x.1 x.2) ∪
    Set.range (fun x : ℕ × ℕ × ι => F.mixD f W x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : ℕ × ℕ × ι × ι => F.mixBC f W x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
    Set.range (fun x : ℕ × ℕ × ι × ι => F.mixBE f W x.1 x.2.1 x.2.2.1 x.2.2.2)

section residual
variable {pos : Set ι} {W : Mat n σ} (hW : Local F.P W) (h07 : F.BareBuffer pos W)
  (hconv : ∀ j ∈ pos, IsIval (F.atom j).sup)
include hW h07

/-- Atoms not inside `B₁` commute with `W` (this is where 07 enters). -/
theorem commutes_outside {j : ι} (hj : ¬ (F.atom j).sup ⊆ F.B₁ pos) : Commutes (F.atom j) W := by
  intro u v huv
  by_cases hm : ∃ i ∈ (F.atom j).sup, i ∈ F.P
  · by_contra hc
    have hs : ¬ (F.atom j).sup ⊆ F.P := fun hs => hj (hs.trans (F.P_sub_B₁ pos))
    exact hj (F.sub_B₁ (F.mem_conn_of h07 hm (fun h => hc (h u v huv)) hs))
  · push Not at hm
    exact (F.atom j).reads _ _ fun i hi => hW.agree huv i (hm i hi)

theorem good_of_local {s : Cfg n σ → Cfg n σ → ℝ} (hl : Local (F.B₁ pos) (ofScalar s W)) :
    F.Good (F.B₁ pos) (ofScalar s W) :=
  ⟨hl, fun _ hj u v h => F.commutes_outside hW h07 hj u v (ofScalar_ne h).2⟩

include hconv

theorem shells_good (f : ℝ → ℝ) : F.shells f W ⊆ F.goodSub (F.B₁ pos) := by
  have conv : ∀ {j}, j ∈ F.conn pos → IsIval (F.atom j).sup := fun hj =>
    hconv _ (by simp only [conn, mem_filter] at hj; exact hj.2.1)
  have one : ∀ {j}, j ∈ F.conn pos → F.P ∪ (F.atom j).sup ⊆ F.B₁ pos := fun hj =>
    union_subset (F.P_sub_B₁ pos) (F.sub_B₁ hj)
  have two : ∀ {j k}, j ∈ F.conn pos → k ∈ F.conn pos →
      F.P ∪ (F.atom k).sup ∪ (F.atom j).sup ⊆ F.B₁ pos := fun hj hk =>
    union_subset (one hk) (F.sub_B₁ hj)
  intro X hX
  simp only [shells, Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hX
  rcases hX with ((((hX | ⟨⟨l, j⟩, rfl⟩) | ⟨⟨r, j⟩, rfl⟩) | ⟨⟨l, r, j⟩, rfl⟩) | ⟨⟨l, r, j, k⟩, rfl⟩) |
    ⟨⟨l, r, j, k⟩, rfl⟩
  · subst hX
    exact F.good_of_local hW h07 ((F.phi_local hW f 0 0).mono (F.P_sub_B₁ pos))
  · by_cases hj : j ∈ F.conn pos
    · exact F.good_of_local hW h07 ((F.oneL_local hW f l (conv hj)).mono (one hj))
    · rw [F.oneL_eq_zero hW h07 f l hj]; exact Submodule.zero_mem _
  · by_cases hj : j ∈ F.conn pos
    · exact F.good_of_local hW h07 ((F.oneR_local hW f r (conv hj)).mono (one hj))
    · rw [F.oneR_eq_zero hW h07 f r hj]; exact Submodule.zero_mem _
  · by_cases hj : j ∈ F.conn pos
    · exact F.good_of_local hW h07 ((F.mixD_local hW f l r (conv hj)).mono (one hj))
    · rw [F.mixD_eq_zero hW h07 f l r hj]; exact Submodule.zero_mem _
  · by_cases hjk : j ∈ F.conn pos ∧ k ∈ F.conn pos
    · exact F.good_of_local hW h07
        ((F.mixBC_local hW f l r (conv hjk.1) (conv hjk.2)).mono (two hjk.1 hjk.2))
    · rw [not_and_or] at hjk
      rw [F.mixBC_eq_zero hW h07 f l r hjk]; exact Submodule.zero_mem _
  · by_cases hjk : j ∈ F.conn pos ∧ k ∈ F.conn pos
    · exact F.good_of_local hW h07
        ((F.mixBE_local hW f l r (conv hjk.1) (conv hjk.2)).mono (two hjk.1 hjk.2))
    · rw [not_and_or] at hjk
      rw [F.mixBE_eq_zero hW h07 f l r hjk]; exact Submodule.zero_mem _

end residual

/-! ### Entrywise bounds (point 11) -/

section bounds
variable {M : ι → ℝ} (hM : ∀ j u, |(F.atom j).val u| ≤ M j)
include hM

theorem Δ_abs (j : ι) (l r : ℕ) (u v : Cfg n σ) : |F.Δ j l r u v| ≤ 2 * M j := by
  rw [Δ]
  have := abs_sub ((F.atom j).val (F.ev (F.win l r) u)) ((F.atom j).val (F.ev (F.win l r) v))
  linarith [hM j (F.ev (F.win l r) u), hM j (F.ev (F.win l r) v)]

theorem eI_abs (j : ι) (l r : ℕ) (u v : Cfg n σ) : |F.eI j l r u v| ≤ 4 * M j := by
  rw [eI]
  have := abs_sub (F.Δ j (l+1) r u v) (F.Δ j l r u v)
  linarith [F.Δ_abs hM j (l+1) r u v, F.Δ_abs hM j l r u v]

theorem bI_abs (j : ι) (l r : ℕ) (u v : Cfg n σ) : |F.bI j l r u v| ≤ 4 * M j := by
  rw [bI]
  have := abs_sub (F.Δ j l (r+1) u v) (F.Δ j l r u v)
  linarith [F.Δ_abs hM j l (r+1) u v, F.Δ_abs hM j l r u v]

theorem dI_abs (j : ι) (l r : ℕ) (u v : Cfg n σ) : |F.dI j l r u v| ≤ 8 * M j := by
  rw [dI]
  have h₁ := abs_add_le (F.Δ j (l+1) (r+1) u v - F.Δ j (l+1) r u v - F.Δ j l (r+1) u v)
    (F.Δ j l r u v)
  have h₂ := abs_sub (F.Δ j (l+1) (r+1) u v - F.Δ j (l+1) r u v) (F.Δ j l (r+1) u v)
  have h₃ := abs_sub (F.Δ j (l+1) (r+1) u v) (F.Δ j (l+1) r u v)
  linarith [F.Δ_abs hM j (l+1) (r+1) u v, F.Δ_abs hM j (l+1) r u v, F.Δ_abs hM j l (r+1) u v,
    F.Δ_abs hM j l r u v]

end bounds

end Frame

end PV
