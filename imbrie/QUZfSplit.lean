import imbrie.QUZfSurr
import imbrie.QULfSplit
import imbrie.I1FTens
import imbrie.I1TCover
import imbrie.I1WRun

/-! # QUZfSplit · F4 (`splitT` in the zone) and F5 (support of `splitT` with no resolution, repaired)

Paper plan `imbrie/QU_PLAN_COLLAR.md` §4 F4, F5; log `imbrie/QU_ZF_log.md`.

* **F4 `splitT_localZ`**: under the zone bundle `ZC Z x` and the register facts `RegF x`, the corrected
  split of an operator local on the cells `U = phys bk ⊆ Z` is its pinching, given gate one at the cores
  meeting `U`. Proof as in the plan: the physical value is the surrogate's (F3), the two core lists agree
  core by core near `U` and are far from `U` elsewhere (`QULfSplit.tlist_eq`), and upstream's
  `QULfSplit.splitT_local` applies at the surrogate (F1, F2).
* **F5**: AS TYPED IN THE PLAN (support `U ∪ Zᶜ`) F5 IS FALSE (`QUZfCex`: a cell straddling the edge of the
  zone). Repaired form **`splitT_suppZ`**: the same statement at the cellular interior `cellInt Z X` of
  the zone (the sites whose cell lies in `Z`); for a zone that is a union of cells this is the plan's
  statement (`cellInt_eq_of_union`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZ

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1FTens I1TCover I1WRun

variable {L : ℕ}

namespace F

/-- The surrogate as a state of the completed run (same geometry). -/
def zeroG (Z : Finset (Fin L)) (Y : GState L) : GState L := ⟨zero Z Y.st, Y.geo, Y.orig⟩

theorem conj_inv (S : unitaryGroup (Config L) ℂ) {T P : Op L} (h : (S : Op L) * T * star (S : Op L) = P) :
    T = star (S : Op L) * P * (S : Op L) := by
  rw [← h]
  have h1 : star (S : Op L) * (S : Op L) = 1 := S.property.1
  calc T = (star (S : Op L) * (S : Op L)) * T * (star (S : Op L) * (S : Op L)) := by
        rw [h1, one_mul, mul_one]
    _ = _ := by simp only [mul_assoc]

theorem loc_pinchPX {U : Finset (Fin L)} {M : Op L} (h : Loc U M) : Loc U (PX.pinch M) := by
  have e : PX.pinch M = I1FTens.pinch Finset.univ M := (I1KStartAux.pinch_univ_eq_diag M).symm
  rw [e]
  exact h.pinch_mem

theorem freeL_coreList (X X' : PX.State L) (F : PP.Reg) (gt gt' : PP.Iv → ℝ × ℝ) :
    freeL (coreList X F gt) = freeL (coreList X' F gt') := by
  unfold freeL coreList
  simp [coreOfReg]

/-- The physical table of a core acts off `U` when its table atoms do (`FAZ`, `U = phys bk ⊆ Z`). -/
theorem tabSum_out {Z : Finset (Fin L)} {Y : PX.State L} (hA : FAZ Z Y) (bk : Finset (Fin Y.part.n))
    (hbk : Y.part.phys bk ⊆ Z) {K : Finset (Fin L)}
    (hj : ∀ j, IsTabOf Y j K → Loc (Y.part.phys bk)ᶜ (Y.atom j).op) :
    Loc (Y.part.phys bk)ᶜ (tabSum Y K) :=
  IntervalAverage.SupportedOn.sum' _ fun j hj' =>
    physOutZ hA bk hbk (hj j (Finset.mem_filter.1 hj').2)

section F4
variable {Z : Finset (Fin L)} {x : WSt L}

/-- The cell of a core meeting `Λ`, and the near/far dichotomy relative to the cells `bk`. -/
theorem core_cell (hr : RegF x) {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) x.F) :
    ∃ c, clip L Pc.guard ⊆ x.Y.st.part.cell c ∧ clip L Pc.iv ⊆ x.Y.st.part.cell c := by
  obtain ⟨hPcF, hne⟩ := mem_regIn.mp hPc
  obtain ⟨c, hc⟩ := hr.gcell Pc hPcF hne
  exact ⟨c, hc, (clip_mono (hr.K3 Pc hPcF)).trans hc⟩

theorem gtZ_eq (hr : RegF x) {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) x.F)
    {c : Fin x.Y.st.part.n} (hc : clip L Pc.guard ⊆ x.Y.st.part.cell c) (hcZ : x.Y.st.part.cell c ⊆ Z) :
    gtZ Z x.Y.st x.F x.gt Pc.iv = x.gt Pc.iv := by
  unfold gtZ
  have hex : ∃ Pc' ∈ x.F.cores, Pc'.iv = Pc.iv ∧ CellIn Z x.Y.st (clip L Pc'.guard) :=
    ⟨Pc, (mem_regIn.mp hPc).1, rfl, (cellIn_iff hr hPc hc).2 hcZ⟩
  simp only [hex, ite_true]

/-- Near cores: the interface core of the surrogate is the true one. -/
theorem coreOfReg_zero_near (h : ZC Z x) (hr : RegF x) {Pc : PP.Core} (hPc : Pc ∈ regIn (L := L) x.F)
    {c : Fin x.Y.st.part.n} (hc : clip L Pc.guard ⊆ x.Y.st.part.cell c) (hcZ : x.Y.st.part.cell c ⊆ Z) :
    coreOfReg x.Y.st x.gt Pc = coreOfReg (zero Z x.Y.st) (gtZ Z x.Y.st x.F x.gt) Pc := by
  have htab : tabSum x.Y.st (clip L Pc.iv) = tabSum (zero Z x.Y.st) (clip L Pc.iv) := by
    unfold tabSum
    refine Finset.sum_congr (Finset.filter_congr fun j _ => (isTabOf_zero Z x.Y.st j _).symm)
      fun j hj => ?_
    have hb := (tab_book_cell hr hPc hc
      ((isTabOf_zero Z x.Y.st j _).1 (Finset.mem_filter.1 hj).2)).trans hcZ
    rw [zero_atom_op Z x.Y.st j]
    simp only [hb, ite_true]
    exact phys_zero h.fa _ hb (h.s.atomIn j hb)
  unfold coreOfReg
  rw [gtZ_eq hr hPc hc hcZ, htab]

/-- **F4. The corrected split in the zone.** Under the zone bundle `ZC Z x` and the register facts
`RegF x`, the corrected split of an operator `M` local on the cells `U = phys bk ⊆ Z` is its pinching,
given gate one at every core meeting `U`. No global frame resolution of `x` is asked. -/
theorem splitT_localZ (par : I1FRun.Params) (h : ZC Z x) (hr : RegF x)
    (bk : Finset (Fin x.Y.st.part.n)) (hbk : x.Y.st.part.phys bk ⊆ Z) {M : Op L}
    (hM : Loc (x.Y.st.part.phys bk) M)
    (h1 : ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ x.Y.st.part.phys bk).Nonempty → c.2 = 1) :
    I1WTRun.splitT par x.Y.st x.F x.gt M = PX.pinch M := by
  -- near cores lie in cells of `bk`
  have hnear : ∀ Pc ∈ regIn (L := L) x.F, ∀ c, clip L Pc.iv ⊆ x.Y.st.part.cell c →
      (clip L Pc.iv ∩ (x.Y.st.part.phys bk)).Nonempty → c ∈ bk := by
    intro Pc _ c hc ⟨y, hy⟩
    have hyU := (Finset.mem_inter.1 hy).2
    rw [x.Y.st.part.mem_phys, x.Y.st.part.cellOf_eq (hc (Finset.mem_inter.1 hy).1)] at hyU
    exact hyU
  -- A: the surrogate
  have hsurr : I1WTRun.splitT par (zeroG Z x.Y).st x.F (gtZ Z x.Y.st x.F x.gt) M = PX.pinch M := by
    refine QULfSplit.splitT_local par (Y := zeroG Z x.Y) (frameRes_zero h hr) (fa_zero h)
      (tabLoc_zero h hr) hr.gcell hr.K3 bk hM ?_
    intro u hu hne
    obtain ⟨Pc, hPcF, rfl⟩ := List.mem_map.1 hu
    obtain ⟨y, hy⟩ := hne
    have hPc : Pc ∈ regIn (L := L) x.F := mem_regIn.mpr ⟨hPcF, ⟨y, (Finset.mem_inter.1 hy).1⟩⟩
    obtain ⟨c, hc, hcB⟩ := core_cell hr hPc
    have hcb := hnear Pc hPc c hcB ⟨y, hy⟩
    have hcZ : x.Y.st.part.cell c ⊆ Z := (x.Y.st.part.cell_subset_phys hcb).trans hbk
    show ((gtZ Z x.Y.st x.F x.gt) Pc.iv).1 = 1
    rw [gtZ_eq hr hPc hc hcZ]
    exact h1 _ (List.mem_map.2 ⟨Pc, hPcF, rfl⟩) ⟨y, hy⟩
  -- B: the two core lists
  have hΦ : Loc (x.Y.st.part.phys bk) (I1OpPhys.phys (zero Z x.Y.st) M) := physLocZ (faz_zero h.fa) bk hbk hM
  have hfar : ∀ Pc ∈ regIn (L := L) x.F, ∀ c, clip L Pc.guard ⊆ x.Y.st.part.cell c → c ∉ bk →
      QULfSplit.Far (x.Y.st.part.phys bk) (coreOfReg x.Y.st x.gt Pc) ∧ QULfSplit.Far (x.Y.st.part.phys bk) (coreOfReg (zero Z x.Y.st) (gtZ Z x.Y.st x.F x.gt) Pc) := by
    intro Pc hPc c hc hcb
    obtain ⟨hPcF, -⟩ := mem_regIn.mp hPc
    have hBc : clip L Pc.iv ⊆ x.Y.st.part.cell c := (clip_mono (hr.K3 Pc hPcF)).trans hc
    have hdisj : Disjoint (clip L Pc.iv) (x.Y.st.part.phys bk) :=
      Finset.disjoint_of_subset_left hBc (I1MPass.disj_cell_phys _ hcb)
    have hout : x.Y.st.part.cell c ∪ Zᶜ ⊆ (x.Y.st.part.phys bk)ᶜ := cell_disj_compl hbk (I1MPass.disj_cell_phys _ hcb)
    have hXj : ∀ j, IsTabOf x.Y.st j (clip L Pc.iv) → Loc (x.Y.st.part.phys bk)ᶜ (x.Y.st.atom j).op := fun j hj =>
      (h.s.atom j).mono ((Finset.union_subset_union (tab_book_cell hr hPc hc hj) subset_rfl).trans hout)
    refine ⟨⟨PX.GF.SP2.tabSum_herm hr.herm _, tabSum_out h.fa bk hbk hXj, hdisj⟩,
      ⟨PX.GF.SP2.tabSum_herm (herm_zero hr) _, tabSum_out (faz_zero h.fa) bk hbk fun j hj => ?_, hdisj⟩⟩
    rw [zero_atom_op Z x.Y.st j]
    split_ifs
    · exact hXj j ((isTabOf_zero Z x.Y.st j _).1 hj)
    · exact loc_zero _
  have hT : TmapL par (coreList x.Y.st x.F x.gt) (I1OpPhys.phys x.Y.st M) =
      TmapL par (coreList (zero Z x.Y.st) x.F (gtZ Z x.Y.st x.F x.gt)) (I1OpPhys.phys (zero Z x.Y.st) M) := by
    rw [phys_zero h.fa bk hbk hM]
    unfold TmapL
    rw [freeL_coreList x.Y.st (zero Z x.Y.st) x.F x.gt (gtZ Z x.Y.st x.F x.gt)]
    refine QULfSplit.tlist_eq par ?_ ?_ _ hΦ.pinch_mem
    · unfold coreList
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro Pc hPc
      obtain ⟨c, hc, hcB⟩ := core_cell hr hPc
      by_cases hcb : c ∈ bk
      · exact Or.inl (coreOfReg_zero_near h hr hPc hc ((x.Y.st.part.cell_subset_phys hcb).trans hbk))
      · exact Or.inr (hfar Pc hPc c hc hcb)
    · intro P hP
      unfold coreList at hP
      obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.1 hP
      obtain ⟨c, hc, hcB⟩ := core_cell hr hPc
      by_cases hcb : c ∈ bk
      · left
        have hcU := x.Y.st.part.cell_subset_phys hcb
        refine IntervalAverage.SupportedOn.sum' _ fun j hj => ?_
        have hb := tab_book_cell hr hPc hc (Finset.mem_filter.1 hj).2
        exact (physLocZ h.fa _ (hb.trans (hcU.trans hbk)) (h.s.atomIn j (hb.trans (hcU.trans hbk)))).mono
          (hb.trans hcU)
      · exact Or.inr (hfar Pc hPc c hc hcb).1
  -- C: back to the true frame
  have hinv := conj_inv (zero Z x.Y.st).S hsurr
  have hp : Loc (x.Y.st.part.phys bk) (PX.pinch M) := loc_pinchPX hM
  show (x.Y.st.S : Op L) * TmapL par (coreList x.Y.st x.F x.gt) (I1OpPhys.phys x.Y.st M) * star (x.Y.st.S : Op L) = _
  rw [hT]
  change TmapL par (coreList (zero Z x.Y.st) x.F (gtZ Z x.Y.st x.F x.gt)) (I1OpPhys.phys (zero Z x.Y.st) M) = _ at hinv
  rw [hinv]
  change (x.Y.st.S : Op L) * I1OpPhys.phys (zero Z x.Y.st) (PX.pinch M) * star (x.Y.st.S : Op L) = _
  rw [← phys_zero h.fa bk hbk hp]
  change (x.Y.st.S : Op L) * (star (x.Y.st.S : Op L) * PX.pinch M * (x.Y.st.S : Op L)) *
    star (x.Y.st.S : Op L) = _
  have hs : (x.Y.st.S : Op L) * star (x.Y.st.S : Op L) = 1 := I1VFrame.S_mul_star x.Y.st
  calc (x.Y.st.S : Op L) * (star (x.Y.st.S : Op L) * PX.pinch M * (x.Y.st.S : Op L)) * star (x.Y.st.S : Op L) =
        ((x.Y.st.S : Op L) * star (x.Y.st.S : Op L)) * PX.pinch M * ((x.Y.st.S : Op L) * star (x.Y.st.S : Op L)) := by
          simp only [mul_assoc]
    _ = PX.pinch M := by rw [hs, one_mul, mul_one]

end F4

/-! ## F5, repaired: supports of `splitT` with no resolution -/

section F5
variable {ι : Type*}

/-- Conjugation `P A P*` by a product of unitaries keeps a support `W` when every factor acts inside `W`
or outside it. -/
theorem conjR_loc (u : ι → unitaryGroup (Config L) ℂ) (W : Finset (Fin L)) :
    ∀ l : List ι, (∀ c ∈ l, Loc W (u c : Op L) ∨ Loc Wᶜ (u c : Op L)) → ∀ A : Op L, Loc W A →
      Loc W ((l.map fun c => (u c : Op L)).prod * A * star ((l.map fun c => (u c : Op L)).prod))
  | [], _, A, hA => by simpa using hA
  | c :: l, h, A, hA => by
    have ih := conjR_loc u W l (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) A hA
    have e : ((c :: l).map fun c => (u c : Op L)).prod * A * star (((c :: l).map fun c => (u c : Op L)).prod) =
        (u c : Op L) * (((l.map fun c => (u c : Op L)).prod * A * star ((l.map fun c => (u c : Op L)).prod))) *
          star (u c : Op L) := by
      simp only [List.map_cons, List.prod_cons, star_mul, mul_assoc]
    rw [e]
    rcases h c List.mem_cons_self with hc | hc
    · exact (Loc.mul hc ih).mul (IntervalAverage.SupportedOn.star' hc)
    · rw [(hc.commute ih disjoint_compl_left).eq, mul_assoc, (u c).property.2, mul_one]
      exact ih

variable {Z : Finset (Fin L)} {X : PX.State L}

/-- **`W` is cut along cells compatibly with `Z`**: every cell, with the outside of `Z`, lies in `W`, or
lies in `Z` and misses `W`. -/
def Cut (Z : Finset (Fin L)) (X : PX.State L) (W : Finset (Fin L)) : Prop :=
  ∀ c, X.part.cell c ∪ Zᶜ ⊆ W ∨ (X.part.cell c ⊆ Z ∧ Disjoint (X.part.cell c) W)

theorem gate_cut (hA : FAZ Z X) {W : Finset (Fin L)} (hW : Cut Z X W) (c : Fin X.part.n) :
    Loc W (X.gate c : Op L) ∨ Loc Wᶜ (X.gate c : Op L) := by
  rcases hW c with h | ⟨h1, h2⟩
  · exact Or.inl ((hA c).1.mono h)
  · exact Or.inr (((hA c).2 h1).mono fun y hy => Finset.mem_compl.2 (Finset.disjoint_left.1 h2 hy))

theorem cut_compl {W : Finset (Fin L)} (hW : Cut Z X W) (hA : FAZ Z X) (c : Fin X.part.n) :
    Loc Wᶜ (X.gate c : Op L) ∨ Loc Wᶜᶜ (X.gate c : Op L) := by
  rw [compl_compl]
  exact (gate_cut hA hW c).symm

theorem physCut (hA : FAZ Z X) {W : Finset (Fin L)} (hW : Cut Z X W) {A : Op L} (h : Loc W A) :
    Loc W (I1OpPhys.phys X A) := by
  rw [phys_eq_conjL]
  exact conjL_loc X.gate W _ (fun c _ => gate_cut hA hW c) A h

theorem physCut_compl (hA : FAZ Z X) {W : Finset (Fin L)} (hW : Cut Z X W) {A : Op L}
    (h : Loc Wᶜ A) : Loc Wᶜ (I1OpPhys.phys X A) := by
  rw [phys_eq_conjL]
  exact conjL_loc X.gate Wᶜ _ (fun c _ => cut_compl hW hA c) A h

theorem mem_cellInt {y : Fin L} : y ∈ cellInt Z X ↔ X.part.cell (X.part.cellOf y) ⊆ Z := by
  unfold cellInt
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h (X.part.mem_cellOf y), h⟩⟩

theorem cellInt_sub : cellInt Z X ⊆ Z := Finset.filter_subset _ _

/-- For a zone that is a union of cells, the cellular interior is the zone. -/
theorem cellInt_eq_of_union (hZ : ∀ c, X.part.cell c ⊆ Z ∨ Disjoint (X.part.cell c) Z) :
    cellInt Z X = Z := by
  refine Finset.Subset.antisymm cellInt_sub fun y hy => mem_cellInt.2 ?_
  rcases hZ (X.part.cellOf y) with h | h
  · exact h
  · exact absurd hy (Finset.disjoint_left.1 h (X.part.mem_cellOf y))

/-- The support `phys bk ∪ (cellInt Z X)ᶜ` is cut along cells compatibly with `Z`. -/
theorem cut_cellInt (bk : Finset (Fin X.part.n)) :
    Cut Z X (X.part.phys bk ∪ (cellInt Z X)ᶜ) := by
  intro c
  by_cases hcb : c ∈ bk
  · left
    refine Finset.union_subset ((X.part.cell_subset_phys hcb).trans subset_union_left) ?_
    exact (Finset.compl_subset_compl.2 cellInt_sub).trans subset_union_right
  · by_cases hcZ : X.part.cell c ⊆ Z
    · right
      refine ⟨hcZ, Finset.disjoint_union_right.2 ⟨I1MPass.disj_cell_phys _ hcb, ?_⟩⟩
      refine Finset.disjoint_left.2 fun y hy hy' => (Finset.mem_compl.1 hy') (mem_cellInt.2 ?_)
      rw [X.part.cellOf_eq hy]
      exact hcZ
    · left
      refine Finset.union_subset (fun y hy => ?_) ((Finset.compl_subset_compl.2 cellInt_sub).trans
        subset_union_right)
      refine Finset.mem_union_right _ (Finset.mem_compl.2 fun hy' => hcZ ?_)
      have := mem_cellInt.1 hy'
      rwa [X.part.cellOf_eq hy] at this

variable {x : WSt L}

/-- **F5 (repaired). Support of the corrected split with no frame resolution.** Under `ZC Z x` and the
register facts, an operator acting on the cells `U = phys bk` plus the outside of the CELLULAR INTERIOR
of `Z` has its corrected split acting there too. For a zone that is a union of cells
(`cellInt_eq_of_union`) this is the plan's F5; as typed in the plan (with `Zᶜ`) F5 is false
(`QUZfCex.not_F5`). -/
theorem splitT_suppZ (par : I1FRun.Params) (h : ZC Z x) (hr : RegF x)
    (bk : Finset (Fin x.Y.st.part.n)) {M : Op L}
    (hM : Loc (x.Y.st.part.phys bk ∪ (cellInt Z x.Y.st)ᶜ) M) :
    Loc (x.Y.st.part.phys bk ∪ (cellInt Z x.Y.st)ᶜ) (I1WTRun.splitT par x.Y.st x.F x.gt M) := by
  have hW := cut_cellInt (Z := Z) (X := x.Y.st) bk
  generalize x.Y.st.part.phys bk ∪ (cellInt Z x.Y.st)ᶜ = W at hW hM ⊢
  have key : ∀ (Ps : List (I1FRun.Core L)), (∀ P ∈ Ps, P ∈ coreList x.Y.st x.F x.gt) → ∀ A : Op L,
      Loc W A → Loc W (I1FRun.Tlist par Ps A) := by
    intro Ps
    induction Ps with
    | nil => intro _ A hA; exact hA
    | cons P Ps ih =>
      intro hPs A hA
      refine ih (fun P' hP' => hPs P' (List.mem_cons_of_mem _ hP')) _ ?_
      have hP := hPs P List.mem_cons_self
      unfold coreList at hP
      obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.mp hP
      obtain ⟨c, hc, hcB⟩ := core_cell hr hPc
      rcases hW c with hcW | ⟨hcZ, hcd⟩
      · refine I1FSplit.Tcore_loc par _ ?_ hA
        refine IntervalAverage.SupportedOn.sum' _ fun j hj => physCut h.fa hW ?_
        have hb := tab_book_cell hr hPc hc (Finset.mem_filter.1 hj).2
        exact (h.s.atom j).mono ((Finset.union_subset_union hb subset_rfl).trans hcW)
      · have hsub : x.Y.st.part.cell c ⊆ Wᶜ := fun y hy =>
          Finset.mem_compl.2 (Finset.disjoint_left.1 hcd hy)
        have hF : QULfSplit.Far W (coreOfReg x.Y.st x.gt Pc) := by
          refine ⟨PX.GF.SP2.tabSum_herm hr.herm _, ?_, Finset.disjoint_of_subset_left hcB hcd⟩
          refine IntervalAverage.SupportedOn.sum' _ fun j hj => physCut_compl h.fa hW ?_
          have hb := tab_book_cell hr hPc hc (Finset.mem_filter.1 hj).2
          exact (h.s.atomIn j (hb.trans hcZ)).mono (hb.trans hsub)
        rw [QULfSplit.tcore_fix par hF hA]
        exact hA
  show Loc W ((x.Y.st.S : Op L) * TmapL par (coreList x.Y.st x.F x.gt) (I1OpPhys.phys x.Y.st M) *
    star (x.Y.st.S : Op L))
  rw [I1VCompose.S_eq_prod]
  refine conjR_loc x.Y.st.gate W _ (fun c _ => gate_cut h.fa hW c) _ ?_
  exact key _ (fun _ h => h) _ (physCut h.fa hW hM).pinch_mem

end F5

end F

end QUZ
