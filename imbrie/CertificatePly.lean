import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval

/-! # Two colours for an inclusion-minimal cover by closed integer intervals -/

namespace ImbrieModel.CertificatePly

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Removing any one member changes the union. For a finite cover this is
equivalent to inclusion-minimality among subfamilies with the same union. -/
def Minimal (s : Finset ι) (lo hi : ι → ℤ) : Prop :=
  ∀ i ∈ s, (s.erase i).biUnion (fun j => Icc (lo j) (hi j)) ≠
    s.biUnion (fun j => Icc (lo j) (hi j))

private def PrivateSites (s : Finset ι) (lo hi : ι → ℤ) : Prop :=
  ∀ i ∈ s, ∃ x, (lo i ≤ x ∧ x ≤ hi i) ∧
    ∀ j ∈ s, j ≠ i → ¬ (lo j ≤ x ∧ x ≤ hi j)

private lemma privateSites_of_minimal {s : Finset ι} {lo hi : ι → ℤ}
    (h : Minimal s lo hi) : PrivateSites s lo hi := by
  classical
  intro i hiS
  by_contra! bad
  apply h i hiS
  ext x
  simp only [mem_biUnion, mem_erase, mem_Icc]
  constructor
  · rintro ⟨j, ⟨_, hj⟩, hx⟩
    exact ⟨j, hj, hx⟩
  · rintro ⟨j, hj, hx⟩
    by_cases e : j = i
    · subst j
      obtain ⟨k,hk,hne,hx'⟩ := bad x hx
      exact ⟨k, ⟨hne,hk⟩, hx'⟩
    · exact ⟨j, ⟨e,hj⟩, hx⟩

private lemma colour_of_private (lo hi : ι → ℤ) (s : Finset ι) :
    PrivateSites s lo hi → ∃ c : ι → Bool,
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j →
        Disjoint (Icc (lo i) (hi i)) (Icc (lo j) (hi j)) := by
  classical
  induction s using Finset.induction_on_max_value lo with
  | empty => exact fun _ => ⟨fun _ => false, by simp⟩
  | insert a s ha hmax ih =>
    intro priv
    have sub := Finset.subset_insert a s
    obtain ⟨c, hc⟩ := ih fun i hiS => by
      obtain ⟨x,hx,hj⟩ := priv i (sub hiS)
      exact ⟨x,hx, fun j hjS => hj j (sub hjS)⟩
    have uniq : ∀ i ∈ s, ∀ j ∈ s, lo a ≤ hi i → lo a ≤ hi j → i = j := by
      suffices ordered : ∀ i ∈ s, ∀ j ∈ s, lo i ≤ lo j →
          lo a ≤ hi i → lo a ≤ hi j → i = j by
        intro i hiS j hjS h₁ h₂
        rcases le_total (lo i) (lo j) with h | h
        · exact ordered i hiS j hjS h h₁ h₂
        · exact (ordered j hjS i hiS h h₂ h₁).symm
      intro i hiS j hjS hij hia _
      by_contra ne
      obtain ⟨x, hx, px⟩ := priv j (sub hjS)
      obtain ⟨y, hy, py⟩ := priv a (mem_insert_self ..)
      have ja : j ≠ a := ne_of_mem_of_not_mem hjS ha
      have hja := hmax j hjS
      have h₁ := px i (sub hiS) ne
      have h₂ := px a (mem_insert_self ..) ja.symm
      have h₃ := py j (sub hjS) ja
      omega
    let colour := if h : ∃ i ∈ s, lo a ≤ hi i then !(c h.choose) else false
    have fresh (i) (hiS : i ∈ s) (same : colour = c i) : hi i < lo a := by
      by_contra! le
      have ex : ∃ j ∈ s, lo a ≤ hi j := ⟨i,hiS,le⟩
      have eq := uniq ex.choose ex.choose_spec.1 i hiS ex.choose_spec.2 le
      simp [colour, ex, eq] at same
    refine ⟨Function.update c a colour, ?_⟩
    intro i hiS j hjS ne eq
    rcases mem_insert.mp hiS with rfl | his
    · have hj := (mem_insert.mp hjS).resolve_left ne.symm
      simp [Function.update, ne.symm] at eq
      exact disjoint_left.mpr fun x hx hy => by
        have := fresh j hj eq
        have := (mem_Icc.mp hx).1
        have := (mem_Icc.mp hy).2
        omega
    · have nia := ne_of_mem_of_not_mem his ha
      rcases mem_insert.mp hjS with rfl | hjs
      · simp [Function.update, nia] at eq
        exact disjoint_left.mpr fun x hx hy => by
          have := fresh i his eq.symm
          have := (mem_Icc.mp hx).2
          have := (mem_Icc.mp hy).1
          omega
      · have nja := ne_of_mem_of_not_mem hjs ha
        exact hc i his j hjs ne (by simpa [Function.update, nia, nja] using eq)

theorem two_colours {s : Finset ι} {lo hi : ι → ℤ} (h : Minimal s lo hi) :
    ∃ c : ι → Bool, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j →
      Disjoint (Icc (lo i) (hi i)) (Icc (lo j) (hi j)) :=
  colour_of_private lo hi s (privateSites_of_minimal h)

end ImbrieModel.CertificatePly
