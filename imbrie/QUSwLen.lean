import imbrie.GFDefs
import imbrie.RPLen

/-! # QUSwLen · the length half of the refusal test vanishes on a state with a well-formed register

Round of 2026-12-07 21:00 (UPDATE 22:25), worker `QUSw`. Log: `imbrie/QU_SW_log.md`.

The refusal of the completed pass (and of the formal pass) is `I1JPass.IsLongF`: physically long (W2),
or crowded with a shell failing the length screen (W6ᶜ). Both halves are length screens. Upstream's
Lemma N (`RP.booking_length_beta`, through `PP.A7_lemmaN`) bounds the physical length of every booking
`Σ` with `|Σ| ≤ s m`, `m ≥ β' a_k`, by `C_ph m`, as soon as the partition of the state is coherent with
a WELL-FORMED register (`PP.WFReg`, `RS.PCoh`). Upstream applies it along the rule's run under
`WellFormed` (`RP.not_longPhys`, `RP.shells_accepted`, `RP.isLong_iff_norm`), which reads only the
booking clauses of (J2), (J3) and (J4). Here the same proofs with exactly the metadata clauses of GF's
roster invariant `GF.RosterSt` (bookings are bookings, (J3) for records and positive atoms) and the floor
`a_k ≤ p` of the record (true for every SELECTED record):

* `book_union_R`, `tbook_R`: the booking of a shell is a booking with `|Σ_t| ≤ s p_t` (copies of
  `PX.book_union'`, `PX.T2c'` with `RosterSt` in place of (J2), (J3));
* `grade_of_sel`: a selected record has grade `≥ a_k`;
* **`not_isLongF`**: at a state with a well-formed register, coherent partition and `RosterSt`, no record
  of grade `≥ a_k` is refused by `IsLongF` (`C_ph ≥ 4/3 (s + G/(q_- β'))`, `β' a_k ≤ a′_k`);
* **`short_eq_sel`**: the completed pass with this refusal promotes EVERY selected record.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUSw

open MBL ImbrieModel PX PX.PW PX.RS

variable {L : ℕ}

/-- **`PX.book_union'` with the metadata clauses of `GF.RosterSt`** in place of (J2), (J3): the union of
a record's booking with the bookings of some of its connectors is a booking, of at most
`s (n + Σ p_C)` cells when the record's booking has at most `s n`. -/
theorem book_union_R {P : Params} {X : State L} (hR : GF.RosterSt P X) (i : X.ord.idx) (n : ℕ)
    (hn : (X.ord.entry i).book.card ≤ P.s * n) :
    ∀ cs : List X.aIdx, (∀ j ∈ cs, j ∈ Weak.conn X i) →
      X.part.IsBooking ((X.ord.entry i).book ∪ (cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅) ∧
      ((X.ord.entry i).book ∪ (cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅).card ≤
        P.s * (n + (cs.map fun j => (X.atom j).grade).sum) := by
  have hbk := hR.ordBk i
  have hPb : (Weak.frame X i).P = (X.ord.entry i).book := X.pvFrame_P hbk
  intro cs
  induction cs with
  | nil =>
    intro _
    simp only [List.map_nil, List.foldr_nil, union_empty, List.sum_nil, add_zero]
    exact ⟨hbk, hn⟩
  | cons j cs ih =>
    intro hcs
    obtain ⟨ih1, ih2⟩ := ih (fun k hk => hcs k (List.mem_cons_of_mem _ hk))
    have hjc := hcs j List.mem_cons_self
    simp only [Weak.conn, PV.Frame.conn, mem_filter, mem_univ, true_and] at hjc
    obtain ⟨⟨p, x, α, I0, hk⟩, m, hm, hmP⟩ := hjc
    have hjb := hR.posBk j p x α I0 hk
    have hj3 := hR.posJ3 j p x α I0 hk
    have hgr : (X.atom j).grade = p := by simp [Atom.grade, hk]
    have hmb : m ∈ (X.ord.entry i).book := by rw [← hPb]; exact hmP
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, hgr]
    generalize ((cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅) = F' at ih1 ih2 ⊢
    have heq : (X.ord.entry i).book ∪ ((X.atom j).book ∪ F') =
        ((X.ord.entry i).book ∪ F') ∪ (X.atom j).book := by
      ext y; simp only [mem_union]; tauto
    rw [heq]
    refine ⟨⟨ih1.1.mono (subset_union_left), PX.ival_union ih1.2 hjb.2 ⟨m, ?_⟩⟩, ?_⟩
    · exact mem_inter.mpr ⟨mem_union_left _ hmb, hm⟩
    · calc _ ≤ ((X.ord.entry i).book ∪ F').card + (X.atom j).book.card := card_union_le _ _
        _ ≤ _ := by
          have : P.s * (n + ((cs.map fun j => (X.atom j).grade).sum)) + P.s * p
            = P.s * (n + (p + (cs.map fun j => (X.atom j).grade).sum)) := by ring
          omega

/-- **`PX.T2c'` from `GF.RosterSt`**: the booking of a shell of `𝒯(g)` is a booking of at most
`s p_t` cells. -/
theorem tbook_R {P : Params} {X : State L} (hR : GF.RosterSt P X) {i : X.ord.idx}
    {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    X.part.IsBooking (Weak.tBook X i t) ∧ (Weak.tBook X i t).card ≤ P.s * Weak.tGrade P X i t :=
  book_union_R hR i (Weak.reset P X i) (Weak.card_book_le_reset P X i (hR.ordJ3 i)) t.conns
    fun _ hj => PX.conns_mem ht hj

/-- A selected record has grade at least `a_k` (W1). -/
theorem grade_of_sel {P : Params} {X : State L} {i : X.ord.idx} (hi : i ∈ Weak.sel P X) :
    P.a X.k ≤ (X.ord.entry i).grade := by
  unfold Weak.sel at hi
  split_ifs at hi with h
  · exact ((Set.Finite.mem_toFinset h).1 hi).1
  · simp at hi

/-- **No record of grade `≥ a_k` is refused by the length tests** (`I1JPass.IsLongF` is false) at a
state whose partition is coherent with a well-formed register: Lemma N for the record's booking (W2) and
for the booking of every shell (W6ᶜ). Metadata only (`GF.RosterSt`). -/
theorem not_isLongF {P : Params} {par : PP.RegParams} {k : ℕ} {R : PP.Reg} {X : State L}
    (hP : P.Valid) (hWF : PP.WFReg par k R) (hPC : PCoh X R) (hR : GF.RosterSt P X)
    (ha : P.a X.k = par.a (k + 1)) (hs : P.s = PP.sCells) (β' : ℝ) (hβ0 : 0 < β') (hβ1 : β' ≤ 1)
    (hCph : 4 / 3 * ((PP.sCells : ℝ) + par.G / (par.qm * β')) ≤ P.Cph)
    (hβa : β' * par.a (k + 1) ≤ (P.ashell X.k : ℝ))
    {i : X.ord.idx} (hi : P.a X.k ≤ (X.ord.entry i).grade) :
    ¬ I1JPass.IsLongF P X i := by
  rintro (hL | ⟨-, hA⟩)
  · unfold Weak.IsLongPhys at hL
    have hm : β' * par.a (k + 1) ≤ ((X.ord.entry i).grade : ℝ) := by
      rw [← ha]
      have h1 : (P.a X.k : ℝ) ≤ (X.ord.entry i).grade := by exact_mod_cast hi
      have h2 : (0 : ℝ) ≤ P.a X.k := Nat.cast_nonneg _
      nlinarith
    have hb := RP.booking_length_beta hWF hPC β' P.Cph hβ0 hβ1 hCph _ (hR.ordBk i)
      (X.ord.entry i).grade hm (by rw [← hs]; exact hR.ordJ3 i)
    linarith
  · apply hA
    intro t ht
    obtain ⟨hb, hc⟩ := tbook_R hR ht
    unfold Weak.Accepted
    refine RP.booking_length_beta hWF hPC β' P.Cph hβ0 hβ1 hCph _ hb (Weak.tGrade P X i t) ?_
      (by rw [← hs]; exact hc)
    refine hβa.trans ?_
    exact_mod_cast (Weak.ashell_le_reset' P X hP hi).trans (Weak.reset_le_tGrade P X i t)

/-- **The completed pass with the refusal `IsLongF` promotes every selected record** at such a state:
its short set is the selected set. -/
theorem short_eq_sel {P : Params} {par : PP.RegParams} {k : ℕ} {R : PP.Reg} {X : State L}
    (hP : P.Valid) (hWF : PP.WFReg par k R) (hPC : PCoh X R) (hR : GF.RosterSt P X)
    (ha : P.a X.k = par.a (k + 1)) (hs : P.s = PP.sCells) (β' : ℝ) (hβ0 : 0 < β') (hβ1 : β' ≤ 1)
    (hCph : 4 / 3 * ((PP.sCells : ℝ) + par.G / (par.qm * β')) ≤ P.Cph)
    (hβa : β' * par.a (k + 1) ≤ (P.ashell X.k : ℝ)) (π : I1WPass.Prim X) :
    FC.short P X π (I1JPass.IsLongF P X) = Weak.sel P X := by
  unfold FC.short
  exact Finset.filter_true_of_mem fun i hi =>
    not_isLongF hP hWF hPC hR ha hs β' hβ0 hβ1 hCph hβa (grade_of_sel hi)

end QUSw
