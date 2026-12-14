import imbrie.RPDefs

/-! # QPCIScGeo (package SCENE): the window, the guard, the strips

Round QA (2026-12-07), package **SCENE**. Log: `QP_SCENE_log.md`.

`guard_window`: for `J = clip(S^{(r)}) = boxOf 0 L S r` and `β ≤ r`, the sites of the guard `S` lie
in the window and miss its strips of width `β` (CP2 (24) in the form used by the S-frame proof:
only `K_strip ≤ K_cmp` is needed, no witness length). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPCI.Sc

open ImbrieModel ImbrieModel.LLAStep PX.RS PX.RP
open ImbrieModel.FrozenSector (Interval)

theorem guard_window {L n : ℕ} (I : Interval L n) (G : PP.Iv) {r β : ℕ} (hβ : β ≤ r)
    (hIs : (I.start : ℤ) = (boxOf 0 L G r).lo)
    (hn : (n : ℤ) = (boxOf 0 L G r).hi - (boxOf 0 L G r).lo + 1) :
    clip L G ⊆ sites I ∧ Disjoint (clip L G) (strip I β) := by
  have hlo : (boxOf 0 L G r).lo = max (G.lo - r) 0 := by
    simp [boxOf, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.ofEnds, Birth.Geometry.Ival.pad,
      absIv]
  have hhi : (boxOf 0 L G r).hi = max (G.lo - r) 0 +
      (min (G.hi + r) ((L : ℤ) - 1) - max (G.lo - r) 0).toNat := by
    have hG := G.le
    simp only [boxOf, Birth.Geometry.Ival.clip, Birth.Geometry.Ival.ofEnds,
      Birth.Geometry.Ival.pad, absIv, Birth.Geometry.Ival.hi, zero_add]
    congr 3
    omega
  rw [hlo] at hIs
  rw [hhi, hlo] at hn
  have hfit := I.fits
  constructor
  · intro i hi
    rw [mem_clip] at hi
    rw [mem_sites]
    have := i.isLt
    omega
  · rw [Finset.disjoint_left]
    intro i hi hs
    rw [mem_clip] at hi
    simp only [strip, Finset.mem_filter] at hs
    have := i.isLt
    omega

end QPCI.Sc
