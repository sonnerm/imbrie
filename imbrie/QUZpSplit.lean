import imbrie.QUZfSplitL
import imbrie.I1FTens
import imbrie.I1FRun
import imbrie.I1TCover

/-! # QUZpSplit · the support of the completed split with NO frame resolution (worker QUZ, block Z2, F5)

Round of 2026-12-08 00:25. Plan: `imbrie/QU_PLAN_COLLAR.md` F5 / C2. Log: `imbrie/QU_Z_log.md`.

Upstream's support of the completed split (`GF.SP2.primOK_TC` → `splitT_suppC`) is stated for an operator
on the cells of a booking under the GLOBAL (F-a), (X2), Hermiticity. For the pass in zone form the split of
a record that is NOT inside the zone must stay on its booking plus the outside of the zone. That needs no
resolution of the frame, only that every map is support-local:

* `conj_out`: `V A V^*` stays local on `T` when every factor of `V` is local on `T` or supported off `T`;
* `tlist_loc`: `I1FRun.Tlist` keeps "local on `U`" when every core has its table local on `U`
  (`I1FSplit.Tcore_loc`) or is `QULfSplit.Far` from `U` (`QULfSplit.tcore_fix`);
* **`splitT_suppU`**: `Loc U M → Loc U (splitT par X F gt M)` for ANY set of sites `U` such that every gate
  is local on `U` or supported off `U`, and every interface core has its table local on `U` or is far
  from `U`;
* `outCells Z X` (the cells not inside the zone), `compl_sub_out`, `FrS` (the support-level frame clauses:
  `fa`, `herm`, `tabIn`, `tabOut`, `gcell`, `k3`), and **`splitT_suppZU`**: for every set of
  cells `K ⊇ outCells Z X`, `Loc (phys K) M → Loc (phys K) (splitT par X F gt M)`. With `K = book ∪ outCells`
  this is the completed split of a record supported on its booking plus the outside of the zone. No
  `FrameInv`, no gap clause, no gate condition, no diagonality. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZp

open MBL ImbrieModel PX PX.RS I1FTens I1FRun I1TCover PX.DT QUZf

variable {L : ℕ}

/-! ## 1. Conjugation and the list of core maps -/

/-- **`V A V^*` stays local on `T`** when every factor of the product `V` is local on `T` or supported
off `T`. -/
theorem conj_out {ι : Type*} (T : Finset (Fin L)) (g : ι → Op L) (hu : ∀ j, I1UGate.IsU (g j))
    (hg : ∀ j, Loc T (g j) ∨ ∃ D, Loc D (g j) ∧ Disjoint D T) {A : Op L} (hA : Loc T A) :
    ∀ cs : List ι, Loc T ((cs.map g).prod * A * star (cs.map g).prod) := by
  intro cs
  induction cs with
  | nil => simpa only [List.map_nil, List.prod_nil, star_one, one_mul, mul_one] using hA
  | cons j cs ih =>
    have e : ((j :: cs).map g).prod * A * star ((j :: cs).map g).prod =
        g j * ((cs.map g).prod * A * star (cs.map g).prod) * star (g j) := by
      simp only [List.map_cons, List.prod_cons, star_mul, mul_assoc]
    rw [e]
    rcases hg j with hl | ⟨D, hD, hd⟩
    · exact (hl.mul ih).mul (I1UGate.loc_star hl)
    · have c : Commute (g j) ((cs.map g).prod * A * star (cs.map g).prod) := hD.commute ih hd
      rw [c.eq, mul_assoc, (hu j).2, mul_one]
      exact ih

/-- **The list of core maps keeps "local on `U`"** when every core has its table local on `U` or is far
from `U`. -/
theorem tlist_loc (par : I1FRun.Params) {U : Finset (Fin L)} :
    ∀ cl : List (I1FRun.Core L), (∀ P ∈ cl, Loc U P.K ∨ QULfSplit.Far U P) →
      ∀ A : Op L, Loc U A → Loc U (Tlist par cl A)
  | [], _, A, hA => hA
  | P :: cl, h, A, hA => by
    show Loc U (Tlist par cl (Tcore par P A))
    refine tlist_loc par cl (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)) _ ?_
    rcases h P List.mem_cons_self with hK | hF
    · exact I1FSplit.Tcore_loc par P hK hA
    · rw [QULfSplit.tcore_fix par hF hA]
      exact hA

/-! ## 2. The completed split keeps every "saturated" support -/

/-- **F5: the completed split keeps the support `U`**, for every set of sites `U` such that each gate is
local on `U` or supported off `U` and each interface core has its table local on `U` or is far from `U`.
No frame resolution. -/
theorem splitT_suppU (par : I1FRun.Params) {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    {U : Finset (Fin L)}
    (hg : ∀ c, Loc U (X.gate c : Op L) ∨ ∃ D, Loc D (X.gate c : Op L) ∧ Disjoint D U)
    (hc : ∀ P ∈ coreList X F gt, Loc U P.K ∨ QULfSplit.Far U P) {M : Op L} (hM : Loc U M) :
    Loc U (I1WTRun.splitT par X F gt M) := by
  have hR : ∀ c, QUZf.Rel U (X.gate c : Op L) (X.gate c : Op L) := by
    intro c
    rcases hg c with h | ⟨D, hD, hd⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨⟨D, hD, hd⟩, ⟨D, hD, hd⟩⟩
  have h1 : Loc U (I1OpPhys.phys X M) :=
    (phys_two (X := X) (fun c => (X.gate c : Op L)) (isU_gate X) hR hM).2
  have h2 : Loc U (TmapL par (coreList X F gt) (I1OpPhys.phys X M)) := by
    unfold TmapL
    exact tlist_loc par _ hc _ h1.pinch_mem
  unfold I1WTRun.splitT
  rw [I1VCompose.S_eq_prod X]
  exact conj_out U (fun c => (X.gate c : Op L)) (isU_gate X) hg h2 (List.finRange X.part.n)

/-! ## 3. The zone instance -/

/-- **The cells not inside the zone.** -/
def outCells (Z : Finset (Fin L)) (X : State L) : Finset (Fin X.part.n) :=
  univ.filter fun c => ¬ X.part.cell c ⊆ Z

/-- The outside of the zone lies in the cells not inside the zone (with equality iff the zone is a
union of cells). -/
theorem compl_sub_out (Z : Finset (Fin L)) (X : State L) : Zᶜ ⊆ X.part.phys (outCells Z X) := by
  intro y hy
  rw [X.part.mem_phys]
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
  exact (Finset.mem_compl.1 hy) (h (X.part.mem_cellOf y))

/-- **The support-level frame clauses in zone form** (a part of `QUZf.FrZ`: no `FrameInv`, no gap clause,
no diagonality). -/
structure FrS (Z : Finset (Fin L)) (X : State L) (F : PP.Reg) : Prop where
  fa : FAZ Z X
  herm : I1WHerm.HermSt X
  tabIn : ∀ Pc ∈ regIn (L := L) F, InZ Z X (clip L Pc.iv) →
    Loc (clip L Pc.guard) (wtab X (clip L Pc.iv))
  tabOut : ∀ Pc ∈ regIn (L := L) F, ∀ c, clip L Pc.guard ⊆ X.part.cell c →
    Loc (X.part.cell c ∪ Zᶜ) (wtab X (clip L Pc.iv))
  gcell : ∀ Pc ∈ F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ X.part.cell c
  k3 : ∀ Pc ∈ F.cores, Pc.iv.Sub Pc.guard

/-- **The completed split of an operator supported on cells that contain every cell not inside the zone
stays there.** With `K = book ∪ outCells Z X`: the split of a record supported on its booking plus the
outside of the zone is supported on the cells of its booking plus the cells not inside the zone. -/
theorem splitT_suppZU (par : I1FRun.Params) {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    {Z : Finset (Fin L)} (h : FrS Z X F) (K : Finset (Fin X.part.n)) (hK : outCells Z X ⊆ K)
    {M : Op L} (hM : Loc (X.part.phys K) M) :
    Loc (X.part.phys K) (I1WTRun.splitT par X F gt M) := by
  have hZc : Zᶜ ⊆ X.part.phys K := (compl_sub_out Z X).trans (X.part.phys_mono hK)
  -- a cell not in `K` lies in the zone
  have hin : ∀ c, c ∉ K → X.part.cell c ⊆ Z := by
    intro c hc
    by_contra hcZ
    exact hc (hK (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcZ⟩))
  have hgate : ∀ c, Loc (X.part.phys K) (X.gate c : Op L) ∨
      ∃ D, Loc D (X.gate c : Op L) ∧ Disjoint D (X.part.phys K) := by
    intro c
    by_cases hc : c ∈ K
    · exact Or.inl (Loc.mono (h.fa c).1 (Finset.union_subset (X.part.cell_subset_phys hc) hZc))
    · exact Or.inr ⟨_, (h.fa c).2 (hin c hc), QULfSplit.cell_disj_phys hc⟩
  refine splitT_suppU par hgate ?_ hM
  intro P hP
  unfold coreList at hP
  obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.1 hP
  obtain ⟨hPcF, hne⟩ := I1TCover.mem_regIn.1 hPc
  obtain ⟨c, hc⟩ := h.gcell Pc hPcF hne
  have hKc : clip L Pc.iv ⊆ X.part.cell c := (clip_mono (h.k3 Pc hPcF)).trans hc
  have hRU : ∀ c', QUZf.Rel (X.part.phys K) (X.gate c' : Op L) (X.gate c' : Op L) := by
    intro c'
    rcases hgate c' with h' | ⟨D, hD, hd⟩
    · exact Or.inl ⟨rfl, h'⟩
    · exact Or.inr ⟨⟨D, hD, hd⟩, ⟨D, hD, hd⟩⟩
  by_cases hcK : c ∈ K
  · -- the table acts on the cell of its guard plus the outside of the zone, inside `phys K`
    left
    show Loc (X.part.phys K) (tabSum X (clip L Pc.iv))
    rw [tabSum_eq_phys_wtab]
    exact (phys_two (X := X) (fun c' => (X.gate c' : Op L)) (isU_gate X) hRU
      (Loc.mono (h.tabOut Pc hPc c hc) (Finset.union_subset (X.part.cell_subset_phys hcK) hZc))).2
  · -- the core is inside the zone and its cell is off `phys K`: far
    right
    have hcZ : X.part.cell c ⊆ Z := hin c hcK
    have hd : Disjoint (X.part.cell c) (X.part.phys K) := QULfSplit.cell_disj_phys hcK
    have hW : Loc (X.part.cell c) (wtab X (clip L Pc.iv)) :=
      Loc.mono (h.tabIn Pc hPc ⟨c, hKc, hcZ⟩) hc
    -- gates relative to the complement of `phys K`
    have hRC : ∀ c', QUZf.Rel (X.part.phys K)ᶜ (X.gate c' : Op L) (X.gate c' : Op L) := by
      intro c'
      by_cases hc' : c' ∈ K
      · have hl : Loc (X.part.phys K) (X.gate c' : Op L) :=
          Loc.mono (h.fa c').1 (Finset.union_subset (X.part.cell_subset_phys hc') hZc)
        exact Or.inr ⟨⟨_, hl, disjoint_compl_right⟩, ⟨_, hl, disjoint_compl_right⟩⟩
      · refine Or.inl ⟨rfl, Loc.mono ((h.fa c').2 (hin c' hc')) ?_⟩
        intro y hy
        rw [Finset.mem_compl]
        exact fun hyU => Finset.disjoint_left.1 (QULfSplit.cell_disj_phys hc') hy hyU
    have hsubC : X.part.cell c ⊆ (X.part.phys K)ᶜ := fun y hy =>
      Finset.mem_compl.2 fun hyU => Finset.disjoint_left.1 hd hy hyU
    refine ⟨?_, ?_, Finset.disjoint_of_subset_left hKc hd⟩
    · show (tabSum X (clip L Pc.iv)).IsHermitian
      rw [tabSum_eq_phys_wtab]
      exact phys_herm X (wtab_star h.herm _)
    · show Loc (X.part.phys K)ᶜ (tabSum X (clip L Pc.iv))
      rw [tabSum_eq_phys_wtab]
      exact (phys_two (X := X) (fun c' => (X.gate c' : Op L)) (isU_gate X) hRC
        (Loc.mono hW hsubC)).2

end QUZp
