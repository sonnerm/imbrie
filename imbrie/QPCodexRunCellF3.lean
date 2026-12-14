import imbrie.QPBXBitsGeo
import imbrie.QPBXEncF
import imbrie.QPBXEncFChkFix
import imbrie.QPBXEncFRun
import imbrie.QPBXRec
import imbrie.QPLiveMSum
import imbrie.QPT2Cover
import imbrie.QUDelRun
import imbrie.QUY1Tree

/-! # M2. A connected run of new sites lies in one later cell

The table born at a site identifies a guard and its cell at the next clock.
Guards of distinct cores with the same birth tag have a vacant site between
them. The actual partitions coarsen at every later clock. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset ImbrieModel PX PX.PW PX.RS PX.RP QPT2Cover QPBXT QPBXEncF
open QUY1Tree (rootCell)

namespace QPCodex

private theorem guard_gap_of_same_tag {par : PP.RegParams} {k : ℕ} {R : PP.Reg}
    (hw : PP.WFReg par k R) {p q : PP.Core} (hp : p ∈ R.cores) (hq : q ∈ R.cores)
    (ht : p.tag = q.tag) (hpos : 1 ≤ p.tag) (hne : p.guard ≠ q.guard) :
    0 < p.guard.gap q.guard := by
  have hsep := PP.A5b.k1_sym par R hw.k1 hp hq (fun he => hne (congrArg PP.Core.guard he))
  rw [← ht, min_self] at hsep
  obtain ⟨hsub, hlen⟩ := hw.k3 p hp
  obtain ⟨hsub', hlen'⟩ := hw.k3 q hq
  rw [← ht] at hlen'
  have hg := PP.A5c.gap_le _ _ _ _ hsub hsub'
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, zero_add] at hg
  have hle : (p.iv.gap q.iv : ℝ) ≤ p.guard.len + q.guard.len := by exact_mod_cast hg
  have hbig := (PP.A4d.sep_big par k p.tag hpos).1
  have hnonneg : (0 : ℝ) ≤ p.tag := Nat.cast_nonneg _
  linarith

/-- A run that starts in a guard cannot pass either neighboring integer. -/
private theorem mem_guard_of_sameRun {ι : Type*} {L : ℕ} {N : Finset (Fin L)}
    (G : ι → PP.Iv) (hcover : ∀ z ∈ N, ∃ t, z ∈ clip L (G t))
    (hsep : ∀ t u, G t ≠ G u → 0 < (G t).gap (G u))
    {t : ι} {x y : Fin L} (hx : x ∈ clip L (G t))
    (hr : sameRun (img N) x.val y.val) : y ∈ clip L (G t) := by
  obtain ⟨hxlo, hxhi⟩ := mem_clip.mp hx
  apply mem_clip.mpr
  by_contra hout
  have hole (z : ℤ) (hz : z = (G t).lo - 1 ∨ z = (G t).hi + 1)
      (hlo : min (x.val : ℤ) y.val ≤ z) (hhi : z ≤ max (x.val : ℤ) y.val) : False := by
    obtain ⟨i, hi, he⟩ := QPBXBitsGeo.mem_img'.mp (hr z hlo hhi)
    obtain ⟨u, hu⟩ := hcover i hi
    obtain ⟨hul, huh⟩ := mem_clip.mp hu
    by_cases h : G t = G u
    · rw [← h] at hul huh
      omega
    have hg := hsep t u h
    have := (G t).le
    have := (G u).le
    unfold PP.Iv.gap at hg
    omega
  by_cases hleft : (y.val : ℤ) < (G t).lo
  · exact hole _ (Or.inl rfl) (by omega) (by omega)
  · exact hole _ (Or.inr rfl) (by omega) (by omega)

section Run

variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
  (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
  {ω : Disorder} (hω : AJGood.UnitBox ω) {L : ℕ}

include h hω in
/-- The next physical partition is the partition used to define the new tables. -/
private theorem part_next (s : ℕ) :
    (St F γ ω L (s + 1)).part = partG (F.Pr γ ω) F.par (F.gate γ ω L) (gpassZ (F.Pr γ ω))
      (F.runAt γ ω L s).1 (F.runAt γ ω L s).2 := by
  have hs : QUDelRun.takenStep F γ ω L s = QUDelRun.ruleStep F γ ω L s :=
    ((FC.rule_run_legalY_of h F.bp ω hω 0 (F.plus L) (F.D L)).1 s).1.1.2.2.2.2.2.1
  exact congrArg (fun g => g.out.st.part) hs

include h in
private theorem run_part_refines {s j : ℕ} (hsj : s ≤ j) :
    (St F γ ω L s).part.Refines (St F γ ω L j).part := by
  induction j, hsj using Nat.le_induction with
  | base => exact Partition.Refines.refl _
  | succ j _ ih =>
    apply ih.trans
    have hg := safeZ_isGated (L := L) (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (PX.SH.withRq_valid F.bp h.valid).a_mono (F.runAt γ ω L j).1 (F.runAt γ ω L j).2
    exact hg.strong.coarsen

include h hω in
/-- All sites of one run of new tables at step `s` have the same root cell
at every clock `j > s` of the legal run. -/
theorem rootCell_eq_of_newCells_sameRun {s j : ℕ} (hsj : s < j) {x y : Fin L}
    (hr : sameRun (img (newCells F γ ω L s)) x.val y.val) :
    rootCell (St F γ ω L j) x.val = rootCell (St F γ ω L j) y.val := by
  let Y := (F.runAt γ ω L s).1
  let R := (F.runAt γ ω L s).2
  let Pr := F.Pr γ ω
  let gate := F.gate γ ω L
  let T := TIdxG Pr F.par gate (gpassZ Pr) Y R
  let entry (t : T) := (bsG Pr F.par gate (gpassZ Pr) Y R).get t.1
  let core (t : T) : PP.Core := ⟨(entry t).2.1, F.par.a Y.st.k, (entry t).2.2⟩
  let B := partG Pr F.par gate (gpassZ Pr) Y R
  let cell := tCellG Pr F.par gate (gpassZ Pr) Y R
  have hS : Sched Pr F.par := PX.SJ.withRq_sched F.bp (F.P γ) ω 0 h.sched
  have hI : InterWF Pr ω 0 (gpassZ Pr Y).inter := QPCI.passZ_interWF h hω L s
  have hp : PendInter Pr (gpassZ Pr Y) := QPCI.passZ_pendInter h hω L s
  have hR : RInv F.par Y R := (QPFacts.run_inv h hω L s).2.1
  have hf := I1MRule.facts Pr F.par gate Y R hS hI hp hR
  have hc (t : T) : core t ∈ (regG Pr F.par gate (gpassZ Pr) Y R).cores :=
    hf.cores (entry t) (List.get_mem _ _)
  have hcell (t : T) : B.cell (cell t) = clip L (core t).guard :=
    RS.tCell_cell (rpstGate Pr gate Y) hS (rpst_interWF hI) (rpst_pendInter hp) hR t
  have cover (z : Fin L) (hz : z ∈ newCells F γ ω L s) : ∃ t : T, z ∈ clip L (core t).guard := by
    delta newCells at hz
    rw [mem_biUnion] at hz
    obtain ⟨t, _, ht⟩ := hz
    exact ⟨t, (hcell t) ▸ ht⟩
  have sep (t u : T) : (core t).guard ≠ (core u).guard → 0 < (core t).guard.gap (core u).guard :=
    guard_gap_of_same_tag hf.wf (hc t) (hc u) rfl (F.par.a_pos Y.st.k)
  -- `N` as a variable: elaborating against `_ ∈ newCells …` otherwise unfolds the finset.
  generalize newCells F γ ω L s = N at hr cover
  have hx : x ∈ N := by
    obtain ⟨i, hi, he⟩ := QPBXBitsGeo.mem_img'.mp (hr _ (min_le_left ..) (le_max_left ..))
    have hie : i = x := Fin.ext (by exact_mod_cast he)
    exact hie ▸ hi
  obtain ⟨t, hxt⟩ := cover x hx
  have hyt := mem_guard_of_sameRun (fun u : T => (core u).guard) cover sep hxt hr
  have hnext : (St F γ ω L (s + 1)).part = B := part_next h hω s
  have hco : B.Refines (St F γ ω L j).part := by
    rw [← hnext]
    exact run_part_refines h hsj
  obtain ⟨c, hsub⟩ := hco (cell t)
  rw [hcell t] at hsub
  rw [QUTreeLeaf.rootCell_val, QUTreeLeaf.rootCell_val,
    Partition.cellOf_eq _ (hsub hxt), Partition.cellOf_eq _ (hsub hyt)]

end Run

/-- One run of sites born at `s` has one root cell at `j` in the actual F3 family. -/
theorem rootCell_eq_of_newCells_sameRun_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω)
    {L s j : ℕ} (hsj : s < j) {x y : Fin L}
    (hr : sameRun (img (newCells (QXFinal3.F3 P q) γ ω L s)) x.val y.val) :
    rootCell (St (QXFinal3.F3 P q) γ ω L j) x.val =
      rootCell (St (QXFinal3.F3 P q) γ ω L j) y.val :=
  rootCell_eq_of_newCells_sameRun (QXFinal.legal_X P.densityBound hγ) hω hsj @hr

section Counts

open QPBXEncFChk QPLiveM

variable {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
  {ω : Disorder} (hω : AJGood.UnitBox ω) {L s j : ℕ} (hsj : s < j)

local notation "N" => newCells (QXFinal3.F3 P q) γ ω L s
local notation "ρ" => (fun z : Fin L => rootCell (St (QXFinal3.F3 P q) γ ω L j) (Fin.val z))

include hγ hω hsj

/-- Adding the whole new runs that meet a window adds no root cells to its image. -/
theorem rootCell_image_runsMeet_subset_F3 (W : Finset (Fin L)) :
    (runsMeet N W).image ρ ⊆ W.image ρ := by
  have key : ∀ {x y : Fin L}, sameRun (img N) x.val y.val → ρ x = ρ y :=
    fun hr => rootCell_eq_of_newCells_sameRun_F3 hγ hω hsj @hr
  -- `N` as a variable: elaborating against `_ ∈ N` otherwise unfolds the finset.
  generalize N = M at key ⊢
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨_, y, hy, hr⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨y, (mem_inter.mp hy).1, (key hr).symm⟩

/-- The active occurrences charged at a site are bounded by the active
occurrences whose windows meet its root cell. Both counts retain multiplicity. -/
theorem countP_runsMeet_le_rootCell_F3 (entries : List (Ent L)) (x : Fin L) :
    entries.countP (fun e => decide (Act s e ∧ x ∈ runsMeet N e.1)) ≤
      entries.countP (fun e => decide (Act s e ∧ ρ x ∈ e.1.image ρ)) := by
  apply List.countP_mono_left
  intro e _ he
  rw [decide_eq_true_eq] at he ⊢
  have hsub := rootCell_image_runsMeet_subset_F3 hγ hω hsj e.1
  generalize runsMeet N e.1 = R at hsub he
  exact ⟨he.1, hsub (mem_image_of_mem ρ he.2)⟩

end Counts
end QPCodex
