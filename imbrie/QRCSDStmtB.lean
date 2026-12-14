import imbrie.QRCSDStmtA

/-! # QRCSDStmtB · the witness-link predicates `HLink`, `HLinkPad`, `HLinkCell` (`QR_ADVISOR.md` §14 item 1)

Log: `QR_CSDLINK_log.md`. Source: `QR_CSDT1_log.md` §1–2 (the t = 1 counter-configuration: two adjacent soft
witness sites at the collar, a local even diagonal chain word at `{c}` booked on the pad and reading the bond
`(c, c+1)`; the former `CDRelT1AStmt` (now in the attic), hence `CDRelAStmt` / `CDRelRStmt`, false as frozen).

* `HLink s e Z` (**the witness link, atom level**): a non-table atom of `Z` whose physical booking contains a site
  outward of the collar of side `s` (`dS < 0`) and a site at `dS ≥ 1`. Read at `Z = WRun … t` (the witness pass
  state of clock `t`, whose atom ledger is the one `guardIv` reads). `HLinkPad` is the same with the outward site
  replaced by the pad site itself (`PadIn`, CDCore's sense); `HLinkPad → HLink`. The frozen statements use the
  WEAKER `HLink` (so they are the stronger statements): `HLink` is what the guard gives definitionally
  (`QRCSDLink.LinkOfBirthStmt`), while `HLinkPad` would need a booking-convexity / junction fact about the witness
  run (log §2).
* `HLinkCell s e Z`: the collar cell of `Z` contains a site at `dS ≥ 1` (the cell alternative of the coarse case:
  there the register cell itself may cross the collar).
* Toy checks that `HLink`, `HLinkPad`, `HLinkCell` are satisfiable and not tautological.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCSD

open ImbrieModel PX PX.PW

variable {L : ℕ}

/-! ## 1. The link predicates -/

/-- **The witness link (`hlink`, atom level; FROZEN).** A non-table atom of `Z` whose physical booking contains a
site outward of the collar of side `s` (`dS < 0`) and a site at inward distance `≥ 1`. -/
def HLink (s : Side) (e : CD.Key) (Z : GState L) : Prop :=
  ∃ a : Z.st.aIdx, ¬ (Z.st.atom a).IsTable ∧
    (∃ z ∈ Z.st.part.phys (Z.st.atom a).book, dS s e (z.val : ℤ) < 0) ∧
    ∃ w ∈ Z.st.part.phys (Z.st.atom a).book, 1 ≤ dS s e (w.val : ℤ)

/-- The pad form: the outward site is the pad site (`PadIn`, as in `CDCore`). Stronger than `HLink`. -/
def HLinkPad (s : Side) (e : CD.Key) (Z : GState L) : Prop :=
  ∃ a : Z.st.aIdx, ¬ (Z.st.atom a).IsTable ∧ PadIn s e Z (Z.st.atom a).book ∧
    ∃ w ∈ Z.st.part.phys (Z.st.atom a).book, 1 ≤ dS s e (w.val : ℤ)

theorem HLinkPad.hlink {s : Side} {e : CD.Key} {Z : GState L} (h : HLinkPad s e Z) : HLink s e Z := by
  obtain ⟨a, hnt, ⟨z, hz, hzp⟩, hw⟩ := h
  refine ⟨a, hnt, ⟨z, hz, ?_⟩, hw⟩
  rw [hzp, dS_pad]
  omega

/-- **The cell link (FROZEN).** The collar cell of `Z` contains a site at inward distance `≥ 1`. -/
def HLinkCell (s : Side) (e : CD.Key) (Z : GState L) : Prop :=
  ∃ x y : Fin L, (x.val : ℤ) = colS s e ∧ 1 ≤ dS s e (y.val : ℤ) ∧ Z.st.part.cellOf x = Z.st.part.cellOf y

/-! ## 2. Toy checks of the link predicate -/

namespace ToyB

/-- Three sites, singleton cells, one bare atom booked on every cell. -/
def gs3 (ι : Type) [Fintype ι] : GState 3 :=
  ⟨{ k := 0, part := Partition.single 3, isPart := fun _ => false, gate := fun _ => 1, U := 1, plus := 0,
     aIdx := ι, aFin := inferInstance,
     atom := fun _ => ⟨0, .bare (.inl 0), Finset.univ⟩,
     ord := ⟨Empty, fun q => q.elim⟩, pend := ⟨Empty, fun q => q.elim⟩,
     Npos := fun _ _ => 0, Nres := fun _ _ => 0 }, Geo.empty 3, fun q => q.elim⟩

/-- The key `(0, 1, 1)`, side `L`: pad `0`, collar `1`, site `2` at `dS = 1`. -/
def e1 : CD.Key := (0, 1, 1)

/-- **Satisfiable**: the atom booked on `{0, 1, 2}` links the pad to `dS = 1` (pad form, hence `HLink`). -/
theorem hlinkPad_sat : HLinkPad .L e1 (gs3 Unit) := by
  refine ⟨(), ?_, ⟨0, (Partition.mem_phys _).2 (Finset.mem_univ _), by simp [padS, e1, CD.lo]⟩,
    2, (Partition.mem_phys _).2 (Finset.mem_univ _), by simp [dS, e1, CD.lo]⟩
  rintro ⟨K, ρ, hK⟩
  cases hK

theorem hlink_sat : HLink .L e1 (gs3 Unit) := hlinkPad_sat.hlink

/-- **Not a tautology**: with no atom, `HLink` fails. -/
theorem not_hlink_empty : ¬ HLink .L e1 (gs3 Empty) := by
  rintro ⟨a, -⟩
  exact a.elim

/-- **Not a tautology (cells)**: in the all-singletons partition the collar cell has no site at `dS ≥ 1`. -/
theorem not_hlinkCell_single : ¬ HLinkCell .L e1 (gs3 Unit) := by
  rintro ⟨x, y, hx, hy, hc⟩
  have hc' : (Partition.single 3).cellOf x = (Partition.single 3).cellOf y := hc
  have hm := (Partition.single 3).mem_cellOf y
  rw [← hc', Partition.single_cell] at hm
  have hm0 := (Partition.single 3).mem_cellOf x
  rw [Partition.single_cell] at hm0
  have hxy := (Finset.mem_singleton.1 hm0).trans (Finset.mem_singleton.1 hm).symm
  have h1 : (x.val : ℤ) = (y.val : ℤ) := by
    have := congrArg Fin.val hxy
    exact_mod_cast this
  simp only [dS, colS, e1, CD.lo] at hx hy
  omega

end ToyB

end QRCSD
