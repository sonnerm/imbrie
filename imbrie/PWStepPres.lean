import imbrie.PWStep
import imbrie.PXRunWF

/-! # PW · a gated step preserves the invariants: the base file (`PW_workorder.md` §3)

**Split on 2026-12-06 (second round)** so that parallel workers touch disjoint files: the open
items S-1…S-15 are in `PWStepA` (S-1, S-3, S-5, S-8), `PWStepB` (S-4, S-13, S-14, S-15),
`PWStepC` (S-7, S-11, S-12), `PWStepD` (S-6, S-10), each importing this file. This file keeps
`PendInter` and the proved items: (J1), (J8).table, (O), (W), (Of), (Z).

Input: an intermediate `GState` `Z` with `InterWF` of `Z.inter`, history, graded finiteness,
the pending clauses (P2), (P3), `RegBound` and (O).live; a step `g` with `IsGated P g`. No
`Clears`. Output: `g.out`.

The items mirror the PX items `strong_j*`; those carry `Clears` through `include` but do not use
it, so their proofs are the model (copy, then add the released records, which enter the
ordinary ledger booked on their rebooked extent). Proved here: (J1), (J8).table, (O), (W). -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace PX.PW

open MBL ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

/-- The pending clauses of an intermediate state (between pass and step). (O).waits and (W) are
not required there: the step establishes them (`IsGated.waits'`, `floor'`). -/
structure PendInter (Z : GState L) : Prop where
  p2 : P2 Z
  p3 : P3 P Z
  reg : RegBound P Z
  live : ∀ q, Z.geo.live (Z.orig q) = true
  /-- (Of) with the floor `b_k` (2026-12-06, second round). -/
  ofl : OFloor Z (P.b Z.st.k)
  /-- (Z) (2026-12-06, second round). -/
  zero : ZeroO Z

section T1S
variable {Z : GState L} (g : GData Z) (hP : P.Valid) (hI : InterWF P ω o Z.inter)
  (hg : IsGated P g)
include hP hI hg

/-- S-2 (J1) after the step: from `FlagOk` (`strong_j1'`). -/
theorem gstrong_j1 : J1 g.outSt := by
  have h := strong_j1' g.toStrongData hI.j1 hg.strong hg.flag
  exact ⟨h.gate, h.single⟩

/-- S-9 (J8), table clause: atoms are those of `StrongData.out` (`strong_j8_table`). -/
theorem gstrong_j8t : ∀ j K ρ, (g.outSt.atom j).kind = .table K ρ → ∃ c, (g.outSt.atom j).book = {c} ∧
    MFI.SupportedOn (g.outSt.part.cell c) (g.outSt.atom j).op ∧ K ⊆ g.outSt.part.cell c :=
  strong_j8_table P g.toStrongData hg.strong hI.j8

end T1S

section Geo
variable {Z : GState L} (g : GData Z) (hg : IsGated P g)
include hg

/-- S-16 **(O)** after the step: a staying record's origin is not retired (whole retirement), so
it is live; waiting part from the interface. -/
theorem gstrong_O (hlive : ∀ q, Z.geo.live (Z.orig q) = true) : O g.out := by
  refine ⟨fun q => ?_, hg.waits'⟩
  obtain ⟨q, ha, hr⟩ := q
  show g.geo'.live (g.omap (Z.orig q)) = true
  rw [hg.live', hlive q]
  cases hret : g.ret (Z.orig q)
  · rfl
  · rcases hg.whole q hret with h | h
    · rw [ha] at h; exact absurd h (by simp)
    · rw [hr] at h; exact absurd h (by simp)

/-- S-17 **(W)** after the step. -/
theorem gstrong_W : W P g.out := by
  intro j hj w
  have : g.outSt.k = Z.st.k + 1 := rfl
  have hk : Z.st.k = j := by have := hj; simp only [GData.out] at this; omega
  rw [← hk]
  exact hg.floor' w

/-- S-18 **(Of) after the step**: every output origin is an old one (`onto`), live only if it was
live (`live'`), with the same grade (`origin'`); the floor `b_k = a_{k+1}`. -/
theorem gstrong_ofl (h : OFloor Z (P.b Z.st.k)) : OFloor g.out (P.a g.out.st.k) := by
  intro o' hl
  obtain ⟨o0, rfl⟩ := hg.onto o'
  have hl' : g.geo'.live (g.omap o0) = true := hl
  rw [hg.live'] at hl'
  have h1 : Z.geo.live o0 = true := by
    cases h2 : Z.geo.live o0
    · rw [h2] at hl'; exact absurd hl' (by simp)
    · rfl
  show (g.geo'.origin (g.omap o0)).n < P.a (Z.st.k + 1)
  rw [hg.origin']
  exact h o0 h1

/-- S-19 **(Z) after the step**: a staying record keeps its origin (`origin'`) and is conjugated,
`T · 0 · T* = 0`. -/
theorem gstrong_zero (h : ZeroO Z) : ZeroO g.out := by
  rintro ⟨q, hq⟩ hz
  have hz' : (Z.ori q).nz = false := by
    have : (g.geo'.origin (g.omap (Z.orig q))).nz = false := hz
    rwa [hg.origin'] at this
  show (g.Tall : Op L) * (Z.st.pend.entry q).op * star (g.Tall : Op L) = 0
  rw [h q hz', mul_zero, zero_mul]

end Geo

end PX.PW
