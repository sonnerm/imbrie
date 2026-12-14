import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.QPRLT1
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QRColP

/-! # QRCLS · the collar strip: the cell cover (reduction of `CollarStripAt` to a witness-side leaf)

Round of 2026-12-09, item `QRCLS` (items 1–3 of `QRCL_workorder.md`). Log: `QR_CL_log.md`, section "Strip".

The paper reduction of the strip (`QR_CL_log.md`, Strip §S2) ends in a witness-side statement with TWO ways to
cover a site of the local atom: the hull of `B_τ` and the physical bookings of the witness's non-table atoms
assigned to `B_τ` (`QRColP`'s reach form, the live shadow), or a **stored witness cell meeting that hull** (the
shadow was absorbed by an earlier birth, whose guard is now a cell of the witness register). The earlier
reductions (`QRColP.CollarCoverPos`, `CollarReachPos`) only allowed the first, so they can fail exactly where
earlier births absorbed the shadow. This file defines the witness sites of the two-way form (the cell cover leaf
and its reduction to the strip were removed as unused in the restructure) and proves their containments:

* `wSites Z R B` (hull plus stored cells meeting it), `wSites_sub_guard` (inside the G5 guard, any state and
  register, no disjointness), `wSites_sub_tS_of_mem` (inside `clip S_τ` for every witness birth of the clock;
  `GF.guard_of_admC`), `wSites_sub_tS` (local-history instance);
* `phys_sub_wSites`: a live assigned witness atom is inside.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCLS

open ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun QPRun QPT1Def QPT1Price QPRLT1
open Finset

/-! ## 1. Stored cells meeting an interval lie in its snap -/

theorem foldl_min_le_lo (l : List PP.Iv) (x : ℤ) {d : PP.Iv} (hd : d ∈ l) :
    l.foldl (fun m c => min m c.lo) x ≤ d.lo := by
  induction l generalizing x with
  | nil => exact absurd hd (List.not_mem_nil)
  | cons c l ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact (PP.foldl_min_le l _).trans (min_le_right _ _)
    · exact ih _ hd

theorem hi_le_foldl_max (l : List PP.Iv) (x : ℤ) {d : PP.Iv} (hd : d ∈ l) :
    d.hi ≤ l.foldl (fun m c => max m c.hi) x := by
  induction l generalizing x with
  | nil => exact absurd hd (List.not_mem_nil)
  | cons c l ih =>
    rcases List.mem_cons.1 hd with rfl | hd
    · exact (le_max_right _ _).trans (PP.le_foldl_max l _)
    · exact ih _ hd

/-- A cell of the list meeting `I` lies in `snap cells I` (no disjointness needed). -/
theorem cell_sub_snap {cells : List PP.Iv} {d I : PP.Iv} (hd : d ∈ cells) (hm : d.Meets I) :
    d.Sub (PP.snap cells I) := by
  have hf : d ∈ cells.filter (fun c => decide (c.Meets I)) := List.mem_filter.2 ⟨hd, by simpa using hm⟩
  exact ⟨foldl_min_le_lo _ _ hf, hi_le_foldl_max _ _ hf⟩

theorem meets_mono {d I J : PP.Iv} (hm : d.Meets I) (h : I.Sub J) : d.Meets J :=
  ⟨hm.1.trans h.2, h.1.trans hm.2⟩

/-! ## 2. The witness sites and the guard -/

/-- The sites of the stored cells of the register `R` that meet `I`. -/
def cellSites (R : PP.Reg) (L : ℕ) (I : PP.Iv) : Finset (Fin L) :=
  univ.filter fun z => ∃ d ∈ R.cells, d.Meets I ∧ z ∈ clip L d

/-- **The witness sites of `B`** at a state `Z` with register `R`: the hull of `B` and the physical bookings of
the non-table atoms assigned to `B` (`QRColP`'s reach form), together with every stored cell meeting that hull. -/
def wSites {L : ℕ} (Z : GState L) (R : PP.Reg) (B : PP.Iv) : Finset (Fin L) :=
  clip L (hullS B (asgSites Z B)) ∪ cellSites R L (hullS B (asgSites Z B))

theorem hullS_sub_hullS_snap {L : ℕ} (Z : GState L) (R : PP.Reg) (B : PP.Iv) :
    (hullS B (asgSites Z B)).Sub (hullS (PP.snap R.cells B) (asgSites Z B)) := by
  have hB := I1UBirth.sub_snap R.cells B
  unfold hullS
  split_ifs
  · exact ⟨min_le_min_right _ hB.1, max_le_max_right _ hB.2⟩
  · exact hB

/-- **The witness sites of `B` lie in the G5 guard of `B`**, for any state and register (no disjointness). -/
theorem wSites_sub_guard {L : ℕ} (Z : GState L) (R : PP.Reg) (B : PP.Iv) :
    wSites Z R B ⊆ clip L (guardIv Z R B) := by
  refine Finset.union_subset (QRColP.hull_sub_guard Z R B) ?_
  intro z hz
  obtain ⟨d, hd, hm, hzd⟩ := (Finset.mem_filter.1 hz).2
  have h1 := hullS_sub_hullS_snap Z R B
  have hsub := cell_sub_snap hd (meets_mono hm h1)
  exact clip_mono hsub hzd

/-- A birth of any list whose entry is a birth of clock `t` of `H` has a twin index of `birthsAt H t` with the same
`B` and `S` (QUSw's `witTIx`, for an arbitrary list). -/
theorem tix_of_mem {L : ℕ} {bs : List (PP.Iv × PP.Iv × PP.Iv)} {H : I1Hist.Hist} {t : ℕ} (τ : TIx L bs)
    (hm : bs.get τ.1 ∈ birthsAt H t) :
    ∃ τ' : TIx L (birthsAt H t), tB τ' = tB τ ∧ I1VCompose.tS τ' = I1VCompose.tS τ := by
  obtain ⟨m, hmget⟩ := List.get_of_mem hm
  refine ⟨⟨m, ?_⟩, ?_, ?_⟩
  · show (clip L ((birthsAt H t).get m).2.1).Nonempty
    rw [hmget]
    exact τ.2
  · show ((birthsAt H t).get m).2.1 = (bs.get τ.1).2.1
    rw [hmget]
  · show ((birthsAt H t).get m).2.2 = (bs.get τ.1).2.2
    rw [hmget]

/-- **The witness sites at a row witness lie in `clip S_τ`**, for any birth that is a witness birth of clock `t`
(`GF.guard_of_admC`). Serves the local runs (births of `decH r.1`) and the class runs (births of `c.hist`). -/
theorem wSites_sub_tS_of_mem {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} (τ : TIx L bs) (hm : bs.get τ.1 ∈ birthsAt H t) :
    wSites (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)) (runT F par' γ L ω μ H t).F (tB τ) ⊆
      clip L (I1VCompose.tS τ) := by
  obtain ⟨τ', hB, hS⟩ := tix_of_mem τ hm
  have hg := GF.guard_of_admC hW.2.1 t τ'
  rw [hB, hS] at hg
  rw [hg]
  exact wSites_sub_guard _ _ _

/-- The local-history instance (`QUGCdReg.births_decH`). -/
theorem wSites_sub_tS {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {r : RowKey}
    {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ}
    (τ : TIx L (birthsAt (decH r.1) t)) :
    wSites (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H t)) (runT F par' γ L ω μ H t).F (tB τ) ⊆
      clip L (I1VCompose.tS τ) :=
  wSites_sub_tS_of_mem hW τ (QUGCdReg.births_decH hW (List.get_mem _ _))

/-- The witness sites contain the physical booking of every non-table atom assigned to `B` (a live shadow) and
every stored cell meeting `B` (an absorbed shadow). -/
theorem phys_sub_wSites {L : ℕ} {Z : GState L} {R : PP.Reg} {B : PP.Iv} {i : Z.st.aIdx}
    (ha : AsgAtom Z B i) (hnt : ¬ (Z.st.atom i).IsTable) :
    Z.st.part.phys (Z.st.atom i).book ⊆ wSites Z R B := by
  refine (QUSw.phys_sub_asgSites ha hnt).trans (subset_trans ?_ Finset.subset_union_left)
  intro z hz
  have hne : (asgSites Z B).Nonempty := ⟨z, hz⟩
  unfold hullS
  rw [ite_eq_left hne]
  exact clip_mono ⟨min_le_right _ _, le_max_right _ _⟩ (I1UBirth.mem_clip_ivOf hz)

end QRCLS
