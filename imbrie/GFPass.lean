import imbrie.GFPassAux

/-!
# GFPass · the roster invariant through the completed pass, for every primitive and refusal (GF round)

Design: `GF_design.md` §3.2. Work order: `GF_workorder.md` items P1–P4.

`FC.cpassC P Y π lng` reads the primitives `π` (split, shells) and the refusal `lng` in the values of
its records only, and in the split of the residual words into `R`-words (`R_g ≠ 0`) and (ZN) words
(`R_g = 0`), which carry the same grade, anchor, extent and origin. So the roster invariant passes
through it for **every** `π` and `lng`: at the completed primitives with (f3) (`FC.wPassC`), and at the
rule's primitives (`I1JPass.gpassF`, `RP.gpassZ`, by `FC.cpassC_rulePrim`).

The models are the rule's proofs: `PWWeakPres.gweak_p2`, `gweak_p3`, `RPZero.gweakZ_p2`, `gweakZ_p3`
(P2, P3), `I1JIso.pendGF_pass` (per-grade finiteness), the (J2), (J3) clauses of the rule's pass
(`PXInvWeakB`, `PXSkelShell.T2c'`/`book_union'`), and T7's metadata-only `I1MSupp.base_booking`,
`tBook_booking`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.GF

open PX PX.PW PX.FC

variable {L : ℕ} (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)

/-- **P1.** The ordinary records after the pass: anchor in the booking, booking a booking, (J3),
grade `≥ 1`. -/
theorem ord_cpassC (hP : P.Valid) (h : Roster P Y) :
    (∀ i, ((cpassC P Y π lng).st.ord.entry i).anchor ∈
        (cpassC P Y π lng).st.part.phys ((cpassC P Y π lng).st.ord.entry i).book) ∧
      (∀ i, (cpassC P Y π lng).st.part.IsBooking ((cpassC P Y π lng).st.ord.entry i).book) ∧
      (∀ i, ((cpassC P Y π lng).st.ord.entry i).book.card ≤
        P.s * ((cpassC P Y π lng).st.ord.entry i).grade) ∧
      (∀ i, 1 ≤ ((cpassC P Y π lng).st.ord.entry i).grade) := by
  exact PassAux.ord_cpassC P Y π lng hP h

/-- **P1′.** The positive atoms after the pass (old ones and the promoted short records): booking a
booking, (J3). -/
theorem pos_cpassC (hP : P.Valid) (h : Roster P Y) :
    (∀ j p x α I0, ((cpassC P Y π lng).st.atom j).kind = .pos p x α I0 →
        (cpassC P Y π lng).st.part.IsBooking ((cpassC P Y π lng).st.atom j).book) ∧
      (∀ j p x α I0, ((cpassC P Y π lng).st.atom j).kind = .pos p x α I0 →
        ((cpassC P Y π lng).st.atom j).book.card ≤ P.s * p) := by
  exact PassAux.pos_cpassC P Y π lng hP h

/-- **P2.** Every pending base after the pass is a booking. -/
theorem pendBk_cpassC (hP : P.Valid) (h : Roster P Y) :
    ∀ q, (cpassC P Y π lng).st.part.IsBooking ((cpassC P Y π lng).st.pend.entry q).base := by
  exact PassAux.pendBk_cpassC P Y π lng hP h

/-- **P3.** The pending records after the pass are finitely many per grade (as
`I1JIso.pendGF_pass`). -/
theorem pendGF_cpassC (hP : P.Valid) (h : Roster P Y) :
    ∀ p, Set.Finite {q | ((cpassC P Y π lng).st.pend.entry q).grade = p} := by
  exact PassAux.pendGF_cpassC P Y π lng hP h

/-- **P4.** (P2) after the pass (as `gweak_p2`, `gweakZ_p2`). -/
theorem p2_cpassC (hP : P.Valid) (h : Roster P Y) : P2 (cpassC P Y π lng) := by
  exact PassAux.p2_cpassC P Y π lng hP h

/-- **P4′.** (P3) after the pass, reach form (as `gweak_p3`, `gweakZ_p3`). -/
theorem p3_cpassC (hP : P.Valid) (h : Roster P Y) : P3 P (cpassC P Y π lng) := by
  exact PassAux.p3_cpassC P Y π lng hP h

/-- **The roster invariant through the completed pass**, every primitive and refusal (assembled). -/
theorem roster_cpassC (hP : P.Valid) (h : Roster P Y) : Roster P (cpassC P Y π lng) := by
  obtain ⟨h1, h2, h3, h4⟩ := ord_cpassC P Y π lng hP h
  obtain ⟨h5, h6⟩ := pos_cpassC P Y π lng hP h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, pendBk_cpassC P Y π lng hP h, pendGF_cpassC P Y π lng hP h⟩,
    p2_cpassC P Y π lng hP h, p3_cpassC P Y π lng hP h⟩

/-- At the completed primitives with (f3): the pass of `wRunC`. -/
theorem roster_wPassC (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L) (hP : W.P.Valid)
    (h : Roster W.P x.Y) : Roster W.P (wPassC par W x) :=
  roster_cpassC W.P x.Y _ _ hP h

end PX.GF
