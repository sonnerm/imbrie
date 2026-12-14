import imbrie.QUZfZero
import imbrie.QULfLG
import imbrie.I1FTens
import imbrie.I1FRun
import imbrie.I1TCover
import imbrie.I1KStartAux

/-! # QUZfSplit · the completed split in the zone and Lemma G without the global `DT.FrameRes` (block Z1)

Round of 2026-12-08 00:25, worker QUZ. Plan: `imbrie/QU_PLAN_COLLAR.md` F4. Log: `imbrie/QU_Z_log.md`.

`QULfSplit.splitT_local` (the corrected split of an operator local on the cells of a booking is its
pinching) reads DT's resolution `PX.DT.FrameRes` of the frame of the WHOLE state. Here the same conclusion
from the zone-form hypotheses `QUZf.FrZ` only, for bookings inside the zone:

* `near_cell`, `core_near`: a core whose quantum interval meets the cells of the booking lies in one of
  them, is kept by the surrogate, and has the same interface data (`B`, `S`, physical table, `g`, `χ`)
  in the state and in its surrogate;
* `core_far`: a core missing those cells is `QULfSplit.Far` from them in BOTH states (its table acts on the
  cell of its guard plus the outside of the zone; no resolution, no gate condition);
* **`splitT_localZ`**: `splitT par Y.st F gt M = pinch M` for `M` local on cells inside the zone with gate one
  at the cores meeting them: `QULfSplit.tlist_eq` between the two core lists, `QULfSplit.splitT_local` at the
  surrogate (whose `FrameRes` is `QUZf.frameRes_zeroF`), `QUZf.phys_zeroF` to come back;
* **`splitT_diagZ`** (in-zone diagonality of the completed split), **`locSplitZ`** (`QULfLG.LocSplit`),
  **`lgZ`** (Lemma G of the completed pass, `QPLR.PassC.lg`, at a state with `FrZ`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZf

open MBL ImbrieModel PX PX.PW PX.RS I1FTens I1FRun I1TCover PX.DT

variable {L : ℕ}

section Cores
variable {Z : Finset (Fin L)} {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}

/-- A core whose quantum interval meets the cells of `bk` has its guard in one of those cells. -/
theorem near_cell (h : FrZ Z X F gt) (bk : Finset (Fin X.part.n)) {Pc : PP.Core} (hPc : Pc ∈ F.cores)
    (hn : (clip L Pc.iv ∩ X.part.phys bk).Nonempty) :
    ∃ c ∈ bk, clip L Pc.guard ⊆ X.part.cell c := by
  obtain ⟨x, hx⟩ := hn
  have hxK := (Finset.mem_inter.1 hx).1
  have hxU := (Finset.mem_inter.1 hx).2
  obtain ⟨c, hc⟩ := h.gcell Pc hPc ⟨x, hxK⟩
  have hxc : x ∈ X.part.cell c := hc (clip_mono (h.k3 Pc hPc) hxK)
  refine ⟨c, ?_, hc⟩
  rw [X.part.mem_phys, X.part.cellOf_eq hxc] at hxU
  exact hxU

/-- Such a core is `InZ` when the cells of `bk` lie in the zone. -/
theorem near_inZ (h : FrZ Z X F gt) (bk : Finset (Fin X.part.n)) (hbk : X.part.phys bk ⊆ Z)
    {Pc : PP.Core} (hPc : Pc ∈ F.cores) (hn : (clip L Pc.iv ∩ X.part.phys bk).Nonempty) :
    InZ Z X (clip L Pc.iv) := by
  obtain ⟨c, hcb, hc⟩ := near_cell h bk hPc hn
  exact ⟨c, (clip_mono (h.k3 Pc hPc)).trans hc, (X.part.cell_subset_phys hcb).trans hbk⟩

/-- The working tables are Hermitian. -/
theorem wtab_star (hH : I1WHerm.HermSt X) (K : Finset (Fin L)) : star (wtab X K) = wtab X K := by
  unfold wtab
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ => hH.atom j

/-- The physical value of a Hermitian operator is Hermitian. -/
theorem phys_herm (X : State L) {W : Op L} (hW : star W = W) : (I1OpPhys.phys X W).IsHermitian := by
  unfold I1OpPhys.phys
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
  simp only [star_mul, star_star, hW, mul_assoc]

/-- **A core near cells inside the zone has the same interface data in the state and in its surrogate**,
and its physical table is local on those cells. -/
theorem core_near (h : FrZ Z X F gt) (bk : Finset (Fin X.part.n)) (hbk : X.part.phys bk ⊆ Z)
    {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) F)
    (hn : (clip L Pc.iv ∩ X.part.phys bk).Nonempty) :
    coreOfReg X gt Pc = coreOfReg (zeroF Z X) (gtZ Z X gt) Pc ∧
      Loc (X.part.phys bk) (coreOfReg X gt Pc).K := by
  obtain ⟨hPcF, -⟩ := I1TCover.mem_regIn.1 hPc
  obtain ⟨c, hcb, hc⟩ := near_cell h bk hPcF hn
  have hin : InZ Z X (clip L Pc.iv) := near_inZ h bk hbk hPcF hn
  have hW : Loc (X.part.phys bk) (wtab X (clip L Pc.iv)) :=
    Loc.mono (h.tabIn Pc hPc hin) (hc.trans (X.part.cell_subset_phys hcb))
  have hp := phys_zeroF h.fa bk hbk hW
  have hK : tabSum X (clip L Pc.iv) = tabSum (zeroF Z X) (clip L Pc.iv) := by
    rw [tabSum_eq_phys_wtab, tabSum_eq_phys_wtab, wtab_zeroF, ite_eq_left hin]
    exact hp.1
  have hg : gtZ Z X gt Pc.iv = gt Pc.iv := ite_eq_left hin
  refine ⟨?_, ?_⟩
  · unfold coreOfReg
    rw [hK, hg]
  · show Loc (X.part.phys bk) (tabSum X (clip L Pc.iv))
    rw [tabSum_eq_phys_wtab]
    exact hp.2

/-- **A core away from cells inside the zone is far from them in the state and in its surrogate**
(`QULfSplit.Far`: Hermitian table local off the cells, quantum interval off the cells). No frame
resolution and no gate condition enter. -/
theorem core_far (h : FrZ Z X F gt) (bk : Finset (Fin X.part.n)) (hbk : X.part.phys bk ⊆ Z)
    {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) F)
    (hn : ¬ (clip L Pc.iv ∩ X.part.phys bk).Nonempty) :
    QULfSplit.Far (X.part.phys bk) (coreOfReg X gt Pc) ∧
      QULfSplit.Far (X.part.phys bk) (coreOfReg (zeroF Z X) (gtZ Z X gt) Pc) := by
  obtain ⟨hPcF, hne⟩ := I1TCover.mem_regIn.1 hPc
  obtain ⟨c, hc⟩ := h.gcell Pc hPcF hne
  have hKc : clip L Pc.iv ⊆ X.part.cell c := (clip_mono (h.k3 Pc hPcF)).trans hc
  have hcb : c ∉ bk := by
    intro hcb
    obtain ⟨x, hx⟩ := hne
    exact hn ⟨x, Finset.mem_inter.2 ⟨hx, X.part.cell_subset_phys hcb (hKc hx)⟩⟩
  have hsub : X.part.cell c ∪ Zᶜ ⊆ (X.part.phys bk)ᶜ := by
    intro y hy
    rw [Finset.mem_compl]
    intro hyU
    rcases Finset.mem_union.1 hy with h' | h'
    · exact Finset.disjoint_left.1 (QULfSplit.cell_disj_phys hcb) h' hyU
    · exact (Finset.mem_compl.1 h') (hbk hyU)
  have hd : Disjoint (clip L Pc.iv) (X.part.phys bk) :=
    Finset.disjoint_left.2 fun x hx hxU => hn ⟨x, Finset.mem_inter.2 ⟨hx, hxU⟩⟩
  have hW : Loc (X.part.phys bk)ᶜ (wtab X (clip L Pc.iv)) := Loc.mono (h.tabOut Pc hPc c hc) hsub
  refine ⟨⟨?_, ?_, hd⟩, ⟨?_, ?_, hd⟩⟩
  · show (tabSum X (clip L Pc.iv)).IsHermitian
    rw [tabSum_eq_phys_wtab]
    exact phys_herm X (wtab_star h.herm _)
  · show Loc (X.part.phys bk)ᶜ (tabSum X (clip L Pc.iv))
    rw [tabSum_eq_phys_wtab]
    exact phys_loc_out h.fa bk hbk hW
  · show (tabSum (zeroF Z X) (clip L Pc.iv)).IsHermitian
    rw [tabSum_eq_phys_wtab]
    exact phys_herm _ (wtab_star (herm_zeroF h) _)
  · show Loc (X.part.phys bk)ᶜ (tabSum (zeroF Z X) (clip L Pc.iv))
    rw [tabSum_eq_phys_wtab, wtab_zeroF]
    refine phys_loc_out (X := zeroF Z X) (faz_zeroF h.fa) bk hbk ?_
    by_cases hin : InZ Z X (clip L Pc.iv)
    · rw [ite_eq_left hin]
      exact hW
    · rw [ite_eq_right hin]
      exact loc_zero _

end Cores

/-! ## The completed split of an operator local on cells inside the zone -/

/-- **F4: the local split agreement in the zone.** `splitT M = pinch M` for an operator `M` local on the
cells of a booking `bk` inside the zone `Z`, given the zone-form frame hypotheses `FrZ` and gate one at
every core meeting the cells of `bk`. No `DT.FrameRes` of the state is asked: the frame may be unresolved
(tables and rotations of births near the collar acting off their cells) outside the zone. -/
theorem splitT_localZ (par : I1FRun.Params) {Y : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    {Z : Finset (Fin L)} (h : FrZ Z Y.st F gt) (bk : Finset (Fin Y.st.part.n))
    (hbk : Y.st.part.phys bk ⊆ Z) {M : Op L} (hM : Loc (Y.st.part.phys bk) M)
    (h1 : ∀ c ∈ I1WPrim.coreUnits (L := L) F gt, (c.1 ∩ Y.st.part.phys bk).Nonempty → c.2 = 1) :
    I1WTRun.splitT par Y.st F gt M = PX.pinch M := by
  -- the split of the surrogate, by upstream's local split agreement at a resolved frame
  have h0 : I1WTRun.splitT par (zeroF Z Y.st) F (gtZ Z Y.st gt) M = PX.pinch M := by
    refine QULfSplit.splitT_local par (Y := ⟨zeroF Z Y.st, Y.geo, Y.orig⟩) (frameRes_zeroF h)
      (fa_zeroF h.fa) (tabLoc_zeroF h) h.gcell h.k3 bk hM ?_
    intro c hc hne
    obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.1 hc
    have hin : InZ Z Y.st (clip L Pc.iv) := near_inZ h bk hbk hPc hne
    show (gtZ Z Y.st gt Pc.iv).1 = 1
    rw [show gtZ Z Y.st gt Pc.iv = gt Pc.iv from ite_eq_left hin]
    exact h1 _ (List.mem_map.2 ⟨Pc, hPc, rfl⟩) hne
  -- physical values of `M` and of `pinch M` agree in the two states
  have hp := phys_zeroF h.fa bk hbk hM
  have hpin : Loc (Y.st.part.phys bk) (PX.pinch M) := by
    rw [show PX.pinch M = I1FTens.pinch Finset.univ M from
      (I1KStartAux.pinch_univ_eq_diag M).symm]
    exact hM.pinch_mem
  have hpp := phys_zeroF h.fa bk hbk hpin
  -- the two core lists act alike on operators local on the cells
  have hT : TmapL par (coreList Y.st F gt) (I1OpPhys.phys Y.st M) =
      TmapL par (coreList (zeroF Z Y.st) F (gtZ Z Y.st gt)) (I1OpPhys.phys Y.st M) := by
    have hfree : freeL (coreList (zeroF Z Y.st) F (gtZ Z Y.st gt)) = freeL (coreList Y.st F gt) := by
      unfold freeL coreList
      refine Finset.filter_congr fun i _ => ?_
      simp only [List.forall_mem_map]
      rfl
    unfold TmapL
    rw [hfree]
    refine QULfSplit.tlist_eq par ?_ ?_ _ hp.2.pinch_mem
    · unfold coreList
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro Pc hPc
      by_cases hn : (clip L Pc.iv ∩ Y.st.part.phys bk).Nonempty
      · exact Or.inl (core_near h bk hbk hPc hn).1
      · exact Or.inr (core_far h bk hbk hPc hn)
    · intro P hP
      obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.1 hP
      by_cases hn : (clip L Pc.iv ∩ Y.st.part.phys bk).Nonempty
      · exact Or.inl (core_near h bk hbk hPc hn).2
      · exact Or.inr (core_far h bk hbk hPc hn).1
  have e0 : TmapL par (coreList (zeroF Z Y.st) F (gtZ Z Y.st gt))
      (I1OpPhys.phys (zeroF Z Y.st) M) = I1OpPhys.phys (zeroF Z Y.st) (PX.pinch M) := by
    rw [← I1WTRun.phys_splitT, h0]
  have hVs : (Y.st.S : Op L) * star (Y.st.S : Op L) = 1 := I1VFrame.S_mul_star Y.st
  unfold I1WTRun.splitT
  rw [hT, hp.1, e0, ← hpp.1]
  unfold I1OpPhys.phys
  calc (Y.st.S : Op L) * (star (Y.st.S : Op L) * PX.pinch M * (Y.st.S : Op L)) * star (Y.st.S : Op L)
      = ((Y.st.S : Op L) * star (Y.st.S : Op L)) * PX.pinch M *
          ((Y.st.S : Op L) * star (Y.st.S : Op L)) := by simp only [mul_assoc]
    _ = PX.pinch M := by rw [hVs, one_mul, mul_one]

/-- **In-zone diagonality of the completed split** (DT2 inside the zone): under the hypotheses of
`splitT_localZ` the corrected split is diagonal. -/
theorem splitT_diagZ (par : I1FRun.Params) {Y : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    {Z : Finset (Fin L)} (h : FrZ Z Y.st F gt) (bk : Finset (Fin Y.st.part.n))
    (hbk : Y.st.part.phys bk ⊆ Z) {M : Op L} (hM : Loc (Y.st.part.phys bk) M)
    (h1 : ∀ c ∈ I1WPrim.coreUnits (L := L) F gt, (c.1 ∩ Y.st.part.phys bk).Nonempty → c.2 = 1) :
    (I1WTRun.splitT par Y.st F gt M).IsDiag := by
  rw [splitT_localZ par h bk hbk hM h1]
  unfold PX.pinch
  exact Matrix.isDiag_diagonal _

/-! ## `LocSplit` and Lemma G of the completed pass -/

/-- **`QULfLG.LocSplit` in the zone**: at every record booked inside `Km ⊆ Z`, supported on its booking,
with gate one at the cores meeting its closure, the corrected split is the pinching. The zone twin of
`QULfLG.locSplit_dt` (which asks the global `DT.FrameRes`, (F-a) and `TabLoc`). -/
theorem locSplitZ (par : I1FRun.Params) {x : I1WRun.WSt L} {Z Km : Finset (Fin L)}
    (h : FrZ Z x.Y.st x.F x.gt) (hKm : Km ⊆ Z)
    (hsup : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      MFI.SupportedOn (x.Y.st.part.phys (x.Y.st.ord.entry i).book) (x.Y.st.ord.entry i).op)
    (hg : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ QULocShell.recClos x.Y i).Nonempty → c.2 = 1) :
    QULfLG.LocSplit par x Km := fun i hi =>
  splitT_localZ par h (x.Y.st.ord.entry i).book (hi.trans hKm) (hsup i hi)
    fun c hc hne => hg i hi c hc (hne.mono
      (Finset.inter_subset_inter (Finset.Subset.refl _) (QULocShell.book_sub_recClos x.Y i)))

/-- **Lemma G of the completed pass in the zone** (`QPLR.PassC.lg`): the completed pass and the formal pass
of a state agree on `Km ⊆ Z`, from the zone-form frame hypotheses `FrZ`, pairwise disjoint cores, `Book`,
the records booked inside `Km` supported on their bookings, and gate one at every core meeting the closure
of such a record. The zone twin of `QULfLG.lg_dt` / `QULfRun.lg_of_stInv`: no global `DT.FrameRes`. -/
theorem lgZ (par : I1FRun.Params) (W : I1WRun.WPar) {x : I1WRun.WSt L} {Z Km : Finset (Fin L)}
    (h : FrZ Z x.Y.st x.F x.gt) (hKm : Km ⊆ Z)
    (hd : (I1WPrim.coreUnits (L := L) x.F x.gt).Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hb : I1RPShell.Book x.Y)
    (hsup : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      MFI.SupportedOn (x.Y.st.part.phys (x.Y.st.ord.entry i).book) (x.Y.st.ord.entry i).op)
    (hg : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ QULocShell.recClos x.Y i).Nonempty → c.2 = 1) :
    QLRun.LocEq Km (PX.FC.wPassC par W x) (I1JPass.gpassF W.P x.Y) :=
  QULfLG.lg_recClosS par W x Km (locSplitZ par h hKm hsup hg) hd hb hsup hg

end QUZf
