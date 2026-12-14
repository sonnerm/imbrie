import imbrie.FrozenEpochTrial
import imbrie.LogCubedEpochFootprint

/-! # Common trial decisions on clear field fibers -/

noncomputable section

open MBL BoundedMBL BoundedMBL.Multiscale
open scoped Classical

namespace ImbrieModel.Multiscale.FrozenEpoch

open LogCubedEpochFootprint

variable {L : ℕ}

/-- Updating outside a support's disorder footprint leaves its complete
three-channel sample unchanged. -/
theorem vary_agree_of_outside (o : ℤ) (ω : Disorder) {S : Region L}
    (r : ℕ) (i : Fin L) (out : i ∉ pad r S) (x y : ℝ) :
    Agree o r S (vary ω (o+i.val) x) (vary ω (o+i.val) y) := by
  intro j hj k lo hi
  have away : i ∉ ball j r := fun hit => out (Finset.mem_biUnion.mpr ⟨j,hj,hit⟩)
  have ne : k ≠ o+(i.val:ℤ) := by
    intro eq
    rw [eq] at lo hi
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at away
    omega
  simp [vary, field, transverse, bond, Function.update_of_ne ne]

/-- An anchored mask is constant on clear fibers if its paid hull covers
every marked center's disorder footprint. This also applies to masks from
earlier epochs, when those footprints are included in the new paid set. -/
theorem mask_eq_of_clear (o : ℤ) (r : ℕ) (mark : Disorder → Region L)
    (paid : Disorder → Hulls L)
    (reads : ∀ ω ω' (j : Fin L), Agree o r {j} ω ω' → (j ∈ mark ω ↔ j ∈ mark ω'))
    (cover : ∀ ω j, j ∈ mark ω → ∃ I ∈ paid ω, ball j r ⊆ I)
    (ω : Disorder) (i : Fin L) (x y : ℝ)
    (hx : Clear (paid (vary ω (o+i.val) x)) i)
    (hy : Clear (paid (vary ω (o+i.val) y)) i) :
    mark (vary ω (o+i.val) x) = mark (vary ω (o+i.val) y) := by
  ext j
  by_cases near : i ∈ ball j r
  · have missed (v : ℝ) (hc : Clear (paid (vary ω (o+i.val) v)) i) :
        j ∉ mark (vary ω (o+i.val) v) := by
      intro h
      obtain ⟨I,hm,fit⟩ := cover _ j h
      exact hc I hm (fit near)
    exact iff_of_false (missed x hx) (missed y hy)
  · apply reads _ _ j
    apply vary_agree_of_outside o ω r i _ x y
    intro bad
    obtain ⟨l,hl,hit⟩ := Finset.mem_biUnion.mp bad
    obtain rfl : l = j := Finset.mem_singleton.mp hl
    exact near hit

/-- A failed, eligible term may change its test only by paying its entire
disorder footprint. Ineligibility itself is fixed by the inherited mask.
No continuity of the hard selector is asserted at a paid pivot. -/
theorem pass_eq_of_clear (o : ℤ) (e : Disorder → Config L → ℝ) (g : ℝ)
    (d r : ℕ) (old : Disorder → Region L) (paid : Disorder → Hulls L)
    (read : ∀ ω ω' F, Agree o r F ω ω' → ∀ s u : Config L,
      (∀ j ∉ F, s j = u j) → e ω s-e ω u = e ω' s-e ω' u)
    (ω : Disorder) (i : Fin L) (x y : ℝ) (F : Region L)
    (hx : Clear (paid (vary ω (o+i.val) x)) i)
    (hy : Clear (paid (vary ω (o+i.val) y)) i)
    (stable : old (vary ω (o+i.val) x) = old (vary ω (o+i.val) y))
    (pay : ∀ ω', Disjoint (pad d F) (old ω') → ¬ Pass (e ω') g d (old ω') F →
      i ∈ pad r F → ¬ Clear (paid ω') i) :
    Pass (e (vary ω (o+i.val) x)) g d (old (vary ω (o+i.val) x)) F ↔
      Pass (e (vary ω (o+i.val) y)) g d (old (vary ω (o+i.val) y)) F := by
  let X := vary ω (o+i.val) x
  let Y := vary ω (o+i.val) y
  by_cases eligible : Disjoint (pad d F) (old X)
  · have eligible' : Disjoint (pad d F) (old Y) := stable ▸ eligible
    by_cases near : i ∈ pad r F
    · exact iff_of_true
        (of_not_not fun fail => pay X eligible fail near hx)
        (of_not_not fun fail => pay Y eligible' fail near hy)
    · have eg := read X Y F (vary_agree_of_outside o ω r i near x y)
      constructor <;> intro pass
      · exact ⟨eligible', fun s u ne same => (eg s u same) ▸ pass.2 s u ne same⟩
      · exact ⟨eligible, fun s u ne same => (eg s u same).symm ▸ pass.2 s u ne same⟩
  · exact iff_of_false (fun pass => eligible pass.1)
      (fun pass => eligible (stable.symm ▸ pass.1))

/-- A mark paying radius `W + r` covers every site that can affect a
failed tested support. The premise is the same support cover used by the
physical frozen-epoch iteration. -/
theorem rejected_support_pays_reads {W r : ℕ} {F : Region L} {j i : Fin L}
    {H : Hulls L} (fit : F ⊆ ball j W)
    (paid : ∃ I ∈ H, ball j (W+r) ⊆ I) (hit : i ∈ pad r F) : ¬ Clear H i := by
  intro clear
  obtain ⟨k,hk,near⟩ := Finset.mem_biUnion.mp hit
  obtain ⟨I,hI,cover⟩ := paid
  have inW := fit hk
  apply clear I hI (cover ?_)
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at inW near ⊢
  omega

end ImbrieModel.Multiscale.FrozenEpoch
