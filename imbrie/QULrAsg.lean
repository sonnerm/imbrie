import imbrie.QULhAsg
import imbrie.I1RLDefs
import imbrie.QLRun

/-! # QULrAsg · the assignment transfer with the reach of ATOMS only; pending records through (G4)

Worker QULr, round of 2026-12-07 (after UPDATE 22:25); log `QU_LR_log.md`.

QULh's transfer `QULh.asgInM_transfer` (consumed by `QULh.asgMR_of_agree`, hence by `QULh.cClockGR_loc`,
`QULh.cClockGR_loc'`, `QUFinPKB.locRestR_of_post`) asks the reach `QULh.Reach V A Z` of atoms AND pending
records. Its pending half is false in general (`QULrMech`: the pass creates pending words of every length).
What the transfer reads of it: a pending record ASSIGNED to a birth `(C, B, S)` (`AsgPend`: grade `< b`,
live origin, `I_o ⊆ C`) lies in `clip S`. That follows on the LOCAL state itself from (G4) (the base of an
assigned pending record lies in `clip B`: QUSur's `g4_loc`), the pending clause `book ⊆ base` and (P2)
(`I_o ⊆ phys base`, anchor in `I_o`); no correspondence with the witness is needed for pending records.

* `ReachAtom V A Z` (atoms only), `reachAtom_of_reach`, `ReachAtom.mono`, `ReachAtom.of_diam`;
* `pSupp_sub_of_g4` (an assigned pending record lies in `clip S`);
* **`asgInM_transferA`**: `asgInM_transfer` with `ReachAtom` and (G4) in place of `Reach`;
* **`asgMR_of_agreeA`**: `QULh.asgMR_of_agree` with `ReachAtom` and (G4) at every birth. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULr

open MBL ImbrieModel PX PX.PW PX.RS PX.FH I1RLDefs QLRun

variable {L : ℕ}

/-! ## 1. The reach of atoms -/

/-- **The reach of `V` in `A`, atoms only**: every atom of `Z` whose support meets `V` lies in `A`. -/
structure ReachAtom (V A : Finset (Fin L)) (Z : GState L) : Prop where
  atom : ∀ j, (aSupp Z j ∩ V).Nonempty → aSupp Z j ⊆ A

/-- QULh's reach gives the reach of atoms. -/
theorem reachAtom_of_reach {V A : Finset (Fin L)} {Z : GState L} (h : QULh.Reach V A Z) :
    ReachAtom V A Z :=
  ⟨h.atom⟩

theorem ReachAtom.mono {V V' A A' : Finset (Fin L)} {Z : GState L} (h : ReachAtom V A Z) (hV : V' ⊆ V)
    (hA : A ⊆ A') : ReachAtom V' A' Z :=
  ⟨fun j hj => (h.atom j (hj.mono (Finset.inter_subset_inter_left hV))).trans hA⟩

/-- **A diameter bound on the atoms gives their reach**: if every atom has its support in an interval of
`d + 1` sites and every site within `d` of `V` lies in `A`. -/
theorem ReachAtom.of_diam {V A : Finset (Fin L)} {Z : GState L} {d : ℕ}
    (hA : ∀ x ∈ V, ∀ y : Fin L, y.val ≤ x.val + d → x.val ≤ y.val + d → y ∈ A)
    (ha : QLPass.AllDiam d Z) : ReachAtom V A Z := by
  refine ⟨fun j ⟨x, hx⟩ y hy => ?_⟩
  rw [Finset.mem_inter] at hx
  exact hA x hx.2 y (ha j x hx.1 y hy) (ha j y hy x hx.1)

/-! ## 2. Pending records assigned to a birth, through (G4) -/

/-- **A pending record whose base lies in `clip B` lies in `clip S`** (`B ⊆ S`), by the pending clause
`book ⊆ base` and (P2) (anchor in `I_o`, `I_o ⊆ phys base`). With (G4) this places every pending record
assigned to a birth inside its guard. -/
theorem pSupp_sub_of_g4 {Z : GState L} {B S : PP.Iv} (hBS : B.Sub S) (hp2 : PW.P2 Z)
    (hbb : ∀ q, (Z.st.pend.entry q).book ⊆ (Z.st.pend.entry q).base) {q : Z.st.pend.idx}
    (hG4 : Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L B) :
    pSupp Z q ⊆ clip L S := by
  have hBc : clip L B ⊆ clip L S := clip_mono hBS
  have hbase : Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L S := hG4.trans hBc
  have hI : (Z.ori q).I ⊆ clip L S := (hp2.sub q).trans hbase
  have hbook : Z.st.part.phys (Z.st.pend.entry q).book ⊆ clip L S :=
    (Z.st.part.phys_mono (hbb q)).trans hbase
  unfold pSupp
  exact Finset.insert_subset (hI (hp2.anchor q))
    (Finset.union_subset (Finset.union_subset hbook hbase) hI)

/-! ## 3. The transfer, one birth -/

/-- **`QULh.asgInM_transfer` with the reach of atoms only**: the atoms of `Z` assigned to `B` are matched
through `e` (they meet `V`, hence lie in `A`), the pending records assigned to `C` lie in `clip S` by (G4). -/
theorem asgInM_transferA {Pw P : Params} {Zw Z : GState L} {A V : Finset (Fin L)} (e : LocIso A Zw Z)
    (hp2 : PW.P2 Z) (hbb : ∀ q, (Z.st.pend.entry q).book ⊆ (Z.st.pend.entry q).base)
    (hR : ReachAtom V A Z) {C B S : PP.Iv} (hBS : B.Sub S)
    (hG4 : ∀ q, AsgPend P Z C q → Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L B)
    (hw : QULe.AsgInM Pw (clip L S) Zw C B) :
    QULe.AsgInM P (clip L S ∪ Vᶜ) Z C B ∧ (clip L S ⊆ V → QULe.AsgInM P (clip L S) Z C B) := by
  have hA : ∀ j, AsgAtom Z B j → (aSupp Z j ∩ V).Nonempty → aSupp Z j ⊆ clip L S := by
    intro j hj hV
    have hjA : aSupp Z j ⊆ A := hR.atom j hV
    let j0 : ASub A Zw := e.ea.symm ⟨j, hjA⟩
    have e1 : (e.ea j0).1 = j := by simp [j0]
    have hj0 : AsgAtom Zw B j0.1 := (QPGLoc.asgAtom_ea e B j0).1 (by rw [e1]; exact hj)
    rw [← e1, e.aSupp_ea j0]
    exact hw.atom j0.1 hj0
  have hP : ∀ q, AsgPend P Z C q → pSupp Z q ⊆ clip L S := fun q hq =>
    pSupp_sub_of_g4 hBS hp2 hbb (hG4 q hq)
  refine ⟨⟨fun j hj => ?_, fun q hq => ⟨(hP q hq).trans Finset.subset_union_left, (hp2.ival q).2⟩⟩,
    fun hSV => ⟨fun j hj => ?_, fun q hq => ⟨hP q hq, (hp2.ival q).2⟩⟩⟩
  · by_cases hV : (aSupp Z j ∩ V).Nonempty
    · exact (hA j hj hV).trans Finset.subset_union_left
    · intro y hy
      exact Finset.mem_union_right _
        (Finset.mem_compl.2 fun hyV => hV ⟨y, Finset.mem_inter.2 ⟨hy, hyV⟩⟩)
  · obtain ⟨s, hs⟩ := (I1RLStep.asgAtom_iff Z B j).1 hj
    have hsV : s ∈ V := hSV (clip_mono hBS (Finset.mem_inter.1 hs).2)
    have hsA : s ∈ aSupp Z j := I1RLStep.aset_sub Z j (Finset.mem_inter.1 hs).1
    exact hA j hj ⟨s, Finset.mem_inter.2 ⟨hsA, hsV⟩⟩

/-! ## 4. Every birth of the clock -/

/-- **`QULh.AsgMR` on `Z` from the metadata assignment on `Zw` at every birth, through `LocEq A`, with the
reach of ATOMS of `V` in `A` and (G4) on `Z` at every birth** (QULh's `asgMR_of_agree` without the pending
half of the reach; `InterOK Z` gives (P2) and `book ⊆ base`). -/
theorem asgMR_of_agreeA {Pw P : Params} {Zw Z : GState L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    {A V : Finset (Fin L)} (h : LocEq A Zw Z) (hi : I1RLRun.InterOK Z) (hR : ReachAtom V A Z)
    (ha0 : ∀ c ∈ bs, c.1.Sub c.2.1 ∧ c.2.1.Sub c.2.2)
    (hG4 : ∀ c ∈ bs, (clip L c.2.1).Nonempty → ∀ q, AsgPend P Z c.1 q →
      Z.st.part.phys (Z.st.pend.entry q).base ⊆ clip L c.2.1)
    (hw : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QULe.AsgInM Pw (clip L c.2.2) Zw c.1 c.2.1) :
    QULh.AsgMR P Z bs V := by
  obtain ⟨e, -⟩ := h
  exact ⟨fun c hc hB hS =>
      (asgInM_transferA e hi.1 hi.2 hR (ha0 c hc).2 (hG4 c hc hB) (hw c hc hB)).2 hS,
    fun c hc hB => (asgInM_transferA e hi.1 hi.2 hR (ha0 c hc).2 (hG4 c hc hB) (hw c hc hB)).1⟩

end QULr
