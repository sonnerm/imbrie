import imbrie.I1FTens
import imbrie.I1MSupp
import imbrie.I1WPrim
import imbrie.QUZpPass

/-! # QUZpLk · the bare-buffer clause `PassZ.lk` from (J5) inside the zone and a pad outside (block Z2)

Round of 2026-12-08 00:25, worker QUZ. Log: `imbrie/QU_Z_log.md` §3.

`QUZp.PassZ.lk` is the one operator clause of the pass in zone form: a bare atom commutes with every
shell, or its sites lie in the cells that carry the residual of the shell's principal. Here it is reduced
to what a run can carry:

* `j5` — the bare buffer (J5) for the records booked INSIDE the zone (a bare atom not inside the booking
  of such a record commutes with it): the clause `j5o` of upstream's `I1MPass.SInv`, asked in the zone only;
* `pad` — metadata: a bare atom that touches the cells carrying a shell of a record NOT inside the zone is
  booked inside the base of that record or on the cells given up (so the new zone must stay one bare
  term away from such shells).

For a record inside the zone: `I1MSupp.EC_of_comm` and `I1MSupp.commute_shellS` (the completed shell
commutes with every diagonal operator that commutes entrywise with `g^off`; no support hypothesis). For a
record not inside the zone no commutation is known, and none is needed: the bare atom either misses the
cells carrying the shell (disjoint supports) or is covered by the pad.

* `ord_hat0`, `A_hat0` (the two lemmas of `QUZpPass` that do not read `lk`, from their own hypotheses);
* **`lk_of`**: the clause `lk`;
* **`passZ_of`**: `QUZp.PassZ` from `FrS`, `ZInv`, the metadata, `j5` and `pad`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZp

open ImbrieModel PX I1FTens I1WPrim I1MSupp

variable {L : ℕ} {par : I1FRun.Params} {P : PX.Params} {X : State L} {F : PP.Reg}
  {gt : PP.Iv → ℝ × ℝ} {Z Z' : Finset (Fin L)} {Oh : Finset (Fin X.part.n)}

theorem ord_hat0 (hz : QUSv.ZInv Z X) (i : X.ord.idx) :
    MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book))
      (X.ord.entry i).op :=
  hat_of_tiers (hz.ord i) (hz.ordIn i)

/-- The completed shell of an admissible index acts on the cells `hatC` of its booking (no `lk`). -/
theorem A_hat0 (hz : QUSv.ZInv Z X) (hbk : ∀ i, X.part.IsBooking (X.ord.entry i).book)
    (hpos : PosIval X) {i : X.ord.idx} {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t)))
      ((I1WTRun.compPrimT par P F gt X).A i t) := by
  have hF := ord_hat0 hz i
  have hg : MFI.SupportedOn (X.part.phys (hatC Z X (outCells Z X) (X.ord.entry i).book))
      (Weak.goff X i) := by
    have hd := CrowdedRun.diagonal_supported hF
    intro j hj Q
    exact (hF j hj Q).sub_right (hd j hj Q)
  have hs := shellS_suppU P (coreUnits F gt) ht (hbk i) hpos hg
  exact hs.mono (X.part.phys_mono (union_subset (hatC_mono (book_sub_tBook X i t)) self_sub_hatC))

/-- **The bare-buffer clause of the pass** from (J5) inside the zone and the pad outside. -/
theorem lk_of (hz : QUSv.ZInv Z X) (hbk : ∀ i, X.part.IsBooking (X.ord.entry i).book)
    (hpos : PosIval X) (hZ : Z' ⊆ Z)
    (hbd : ∀ j src, (X.atom j).kind = .bare src → (X.atom j).op.IsDiag ∧
      MFI.SupportedOn (bareSites src) (X.atom j).op ∧ bareSites src ⊆ X.part.phys (X.atom j).book)
    (hj5 : ∀ j src i, (X.atom j).kind = .bare src → X.part.phys (X.ord.entry i).book ⊆ Z →
      ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book →
      Commute (X.atom j).op (X.ord.entry i).op)
    (hpad : ∀ j src i t, (X.atom j).kind = .bare src → t ∈ Weak.shells X i →
      ¬ X.part.phys (X.ord.entry i).book ⊆ Z →
      ¬ Disjoint (bareSites src) (X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t))) →
      (X.atom j).book ⊆ Weak.base X i ∪ Oh) :
    ∀ j src, (X.atom j).kind = .bare src → ∀ i, ∀ t ∈ Weak.shells X i,
      Commute (X.atom j).op ((I1WTRun.compPrimT par P F gt X).A i t) ∨
        bareSites src ⊆ X.part.phys (hatC Z' X Oh (Weak.base X i)) := by
  intro j src hk i t ht
  obtain ⟨hd, hs, hsb⟩ := hbd j src hk
  by_cases hi : X.part.phys (X.ord.entry i).book ⊆ Z
  · by_cases hin : bareSites src ⊆ X.part.phys (X.ord.entry i).book
    · exact Or.inr (hin.trans (X.part.phys_mono ((book_sub_base' X i).trans self_sub_hatC)))
    · exact Or.inl (commute_shellS P (coreUnits F gt) i t hd (EC_of_comm hd (hj5 j src i hk hi hin)))
  · by_cases hdj : Disjoint (bareSites src)
        (X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t)))
    · exact Or.inl (Loc.commute hs (A_hat0 hz hbk hpos ht) hdj)
    · right
      have hb : ¬ X.part.phys (Weak.base X i) ⊆ Z' := fun hb =>
        hi (((X.part.phys_mono (book_sub_base' X i)).trans hb).trans hZ)
      rw [hatC_of_out hb]
      exact hsb.trans (X.part.phys_mono (hpad j src i t hk ht hi hdj))

/-- **`PassZ` from what a run can carry**: the support-level frame clauses, the zone invariant, the
metadata, (J5) inside the zone and the pad. -/
theorem passZ_of (frs : FrS Z X F) (hz : QUSv.ZInv Z X)
    (hbk : ∀ i, X.part.IsBooking (X.ord.entry i).book) (hpos : PosIval X)
    (htab : ∀ j, (X.atom j).IsTable → ∃ c, (X.atom j).book = {c}) (hZ : Z' ⊆ Z)
    (hO : outCells Z X ⊆ Oh)
    (hleave : ∀ j, ¬ X.part.phys (X.atom j).book ⊆ Z → (X.atom j).book ⊆ Oh)
    (hdis : Disjoint Z' (X.part.phys Oh))
    (hbd : ∀ j src, (X.atom j).kind = .bare src → (X.atom j).op.IsDiag ∧
      MFI.SupportedOn (bareSites src) (X.atom j).op ∧ bareSites src ⊆ X.part.phys (X.atom j).book)
    (hj5 : ∀ j src i, (X.atom j).kind = .bare src → X.part.phys (X.ord.entry i).book ⊆ Z →
      ¬ bareSites src ⊆ X.part.phys (X.ord.entry i).book →
      Commute (X.atom j).op (X.ord.entry i).op)
    (hpad : ∀ j src i t, (X.atom j).kind = .bare src → t ∈ Weak.shells X i →
      ¬ X.part.phys (X.ord.entry i).book ⊆ Z →
      ¬ Disjoint (bareSites src) (X.part.phys (hatC Z X (outCells Z X) (Weak.tBook X i t))) →
      (X.atom j).book ⊆ Weak.base X i ∪ Oh) :
    PassZ par P X F gt Z Z' Oh :=
  ⟨frs, hz, hbk, hpos, fun j src hk => (hbd j src hk).2.1, htab, hZ, hO, hleave, hdis,
    lk_of hz hbk hpos hZ hbd hj5 hpad⟩

end QUZp
