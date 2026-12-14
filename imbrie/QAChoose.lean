import imbrie.I1TStep
import imbrie.I1TStepAux
import imbrie.I1OpStep
import imbrie.I1OpRun

/-!
# Choice of a radial coordinate from the row history

If some changed spin is never inside a quantum block, use its field.
Otherwise take the earliest among the last births of all changed spins.
The absorption rule protects the whole guard of this block from every
later quantum interval. All changes on this guard are inside the block.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RS I1OpStep I1OpRun I1TStep I1TStepAux

namespace QAChoose

variable {L : ℕ} {H : I1Hist.Hist} {J k : ℕ} {d : Fin L}

def Touch (H : I1Hist.Hist) (d : Fin L) (k : ℕ) : Prop :=
  ∃ τ : TIx L (birthsAt H k), d ∈ clip L (tB τ)

def Clear (H : I1Hist.Hist) (J : ℕ) (d : Fin L) : Prop :=
  ∀ k < J, ¬ Touch H d k

def Final (H : I1Hist.Hist) (J : ℕ) (d : Fin L) (k : ℕ) : Prop :=
  k < J ∧ Touch H d k ∧ ∀ j, k < j → j < J → ¬ Touch H d j

theorem final_of_not_clear (hn : ¬ Clear H J d) : ∃ k, Final H J d k := by
  let s := (Finset.range J).filter (Touch H d)
  have hne : s.Nonempty := by
    by_contra hem
    exact hn fun k hk ht => hem ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ht⟩⟩
  obtain ⟨hm, ht⟩ := Finset.mem_filter.mp (s.max'_mem hne)
  exact ⟨s.max' hne, Finset.mem_range.mp hm, ht, fun j hj hJ h =>
    (not_le.mpr hj) (s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJ, h⟩))⟩

/-- This selection uses only a finite, nonempty set of changed sites. -/
theorem choose (H : I1Hist.Hist) (J : ℕ) (D : Finset (Fin L)) (hne : D.Nonempty) :
    (∃ d ∈ D, Clear H J d) ∨
    ∃ k, (∃ d ∈ D, Final H J d k) ∧ ∀ z ∈ D, ∃ j, k ≤ j ∧ Final H J z j := by
  by_cases h : ∃ d ∈ D, Clear H J d
  · exact Or.inl h
  right
  have hall : ∀ z ∈ D, ∃ j, Final H J z j :=
    fun z hz => final_of_not_clear (fun hc => h ⟨z, hz, hc⟩)
  let R := fun k => ∃ d ∈ D, Final H J d k
  have he : ∃ k, R k := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨j, hj⟩ := hall z hz
    exact ⟨j, z, hz, hj⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  intro z hz
  obtain ⟨j, hj⟩ := hall z hz
  exact ⟨j, Nat.find_min' he ⟨z, hz, hj⟩, hj⟩

structure Chain (H : I1Hist.Hist) (J : ℕ) where
  R : ℕ → PP.Reg
  clock : ∀ j < J, ClockH (R j) (birthsAt H j)
  step : ∀ j < J, ∃ c, (R (j + 1)).cores = (commitBs c (R j) (birthsAt H j)).cores

theorem no_sub (hf : Final H J d k) (τ : TIx L (birthsAt H k)) (hd : d ∈ clip L (tB τ))
    {j : ℕ} (hj : k < j) (hJ : j < J) {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ birthsAt H j) :
    ¬ (tB τ).Sub q.2.1 := by
  intro hs
  have hm := clip_mono hs hd
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
  exact hf.2.2 j hj hJ ⟨⟨i, d, hm⟩, hm⟩

theorem registered (A : Chain H J) (hf : Final H J d k)
    (τ : TIx L (birthsAt H k)) (hd : d ∈ clip L (tB τ)) :
    ∀ j, k + 1 ≤ j → j ≤ J →
      ∃ P ∈ (A.R j).cores, P.iv = tB τ ∧ P.guard = I1VCompose.tS τ := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨c, hc⟩ := A.step k hf.1
    rw [hc, commitBs_cores c _ _ (bs_notSub (A.clock k hf.1))]
    exact ⟨newCore c ((birthsAt H k).get τ.1),
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, List.get_mem _ τ.1, rfl⟩)), rfl, rfl⟩
  | succ j hj ih =>
    intro hJ
    have hjJ : j < J := hJ
    obtain ⟨P, hp, hB, hS⟩ := ih hjJ.le
    obtain ⟨c, hc⟩ := A.step j hjJ
    rw [hc, commitBs_cores c _ _ (bs_notSub (A.clock j hjJ))]
    refine ⟨P, List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hp, ?_⟩)), hB, hS⟩
    rw [List.all_eq_true]
    intro q hq
    rw [Bool.not_eq_true', decide_eq_false_iff_not, hB]
    exact no_sub hf τ hd hj hjJ hq

theorem protected_guard (A : Chain H J) (hf : Final H J d k)
    (τ : TIx L (birthsAt H k)) (hd : d ∈ clip L (tB τ))
    {j : ℕ} (hj : k < j) (hJ : j < J) {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ birthsAt H j) :
    ¬ (I1VCompose.tS τ).Meets q.2.1 := by
  obtain ⟨P, hp, hB, hS⟩ := registered A hf τ hd j hj hJ.le
  intro hm
  rw [← hS] at hm
  apply no_sub hf τ hd hj hJ hq
  rw [← hB]
  exact (A.clock j hJ).absorb q hq P hp hm

theorem changes_inside (A : Chain H J) (hf : Final H J d k)
    (τ : TIx L (birthsAt H k)) (hd : d ∈ clip L (tB τ))
    {z : Fin L} {j : ℕ} (hkj : k ≤ j) (hz : Final H J z j)
    (hs : z ∈ clip L (I1VCompose.tS τ)) : z ∈ clip L (tB τ) := by
  obtain ⟨t, ht⟩ := hz.2.1
  rcases hkj.eq_or_lt with rfl | h
  · by_cases he : τ = t
    · exact he.symm ▸ ht
    exact (Finset.disjoint_left.mp (disj_S (A.clock _ hf.1) he) hs
      (clip_mono ((A.clock _ hf.1).BS _ (List.get_mem _ _)) ht)).elim
  · exact (protected_guard A hf τ hd h hz.1 (List.get_mem _ t.1)
      (I1UBirth.meets_of_clip (Finset.not_disjoint_iff.mpr ⟨z, hs, ht⟩))).elim

end QAChoose
