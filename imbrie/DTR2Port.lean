import imbrie.DTDefs
import imbrie.FCCover
import imbrie.FCRun
import imbrie.I1TAdmOp
import imbrie.I1TAdmRun

/-!
# DTR2Port · `I1WTAdm` §§2–3 ported to the completed run `wRunC` (DT round, item R2)

Work order: `DT_workorder.md` item R2 (the port). Log: `DT_R2_log.md`.

`I1WTAdm`'s invariant, its start, the register facts and the birth facts along `wRunT`, restated along
`FC.wRunC`. The pass is `FC.cpassC` (refusal `IsLongF`) in place of `cpassZ`; it keeps the frame, the
gates, the partition and the clock, so every register fact is `wRunT`'s proof verbatim. The two places
where the pass is read:

* (X2) through the pass: `FC.tabCoh_cpassC` (in place of `tabCoh_cpassZ`);
* Hermiticity through the pass: **`herm_cpassC`** (new here; `I1WHerm.herm_cpassZ` for `cpassC`'s ledgers);
* (F-c) after the pass: **`FC_wPassC`**, from DT2 (`DiagAll`) at the state, since `cpassC` promotes the
  split of every `IsLongF`-short record (not `I1WPass.short`'s).

Contents: `wRunC_F`, `F_eqC`, `cells_nextC`, `clockH_jC`, `regDisj_C`, `herm_cpassC`, `w12_wRunC'`,
`herm_ZC`, `FC_wPassC`, `wtab_cpassC`, `tabLoc_cpassC`, `gapInv_cpassC`, `wRunC_FBf`, `InvC`, `inv_zeroC`, `locSepC`, `inv_succC`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace PX.DT

open MBL ImbrieModel PX.PW PX.RS PX.FC

variable {L : ℕ}

/-! ## Hermiticity through `cpassC` -/

section HermC
variable (P : PX.Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)

theorem nest_hermC {m : ℕ} (F₀ : Op L) (w : Fin m → FC.AccIx P X π lng) (h : star F₀ = F₀) :
    star (FC.nest P X π lng F₀ w) = FC.nest P X π lng F₀ w :=
  I1WHerm.foldl_comm_herm (fun t : FC.AccIx P X π lng => I1WPass.Ahat P X π t.1.1 t.1.2)
    (fun t => I1WHerm.Ahat_skew P X π t.1.1 t.1.2) _ _ h

theorem R_hermC (hX : I1WHerm.HermSt X) (hπ : ∀ i, star (π.gd i) = π.gd i) (i : X.ord.idx) :
    star (FC.R P X π lng i) = FC.R P X π lng i := by
  unfold FC.R
  split_ifs
  · exact hX.ord i
  · rw [star_add, I1WHerm.goff_herm X π hX hπ i,
      I1WHerm.herm_comm (I1WHerm.Aghat_skew P X π i) (I1WHerm.D_herm X hX)]

theorem sOp_hermC (hX : I1WHerm.HermSt X) (hπ : ∀ i, star (π.gd i) = π.gd i)
    (s : FC.Seed P X π lng) : star (FC.sOp P X π lng s) = FC.sOp P X π lng s := by
  obtain ⟨⟨i, κ⟩, h⟩ := s
  cases κ
  · exact hX.ord i
  · exact hπ i
  · exact I1WHerm.goff_herm X π hX hπ i
  · exact R_hermC P X π lng hX hπ i
  · exact hX.ord i

theorem wOp_hermC (hX : I1WHerm.HermSt X) (hπ : ∀ i, star (π.gd i) = π.gd i)
    (w : FC.Word P X π lng) : star (FC.wOp P X π lng w) = FC.wOp P X π lng w :=
  I1WHerm.herm_real_smul _ (nest_hermC P X π lng _ _ (sOp_hermC P X π lng hX hπ _))

end HermC

/-- **`cpassC` keeps every operator Hermitian** (`I1WHerm.herm_cpassZ` for the pass with (f3)). -/
theorem herm_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (hY : I1WHerm.HermSt Y.st) (hπ : ∀ i, star (π.gd i) = π.gd i) :
    I1WHerm.HermSt (cpassC P Y π lng).st := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rcases i with i | w
    · exact hY.ord i.1
    · exact wOp_hermC P Y.st π lng hY hπ w.1
  · intro q
    rcases q with (q | (i | w | w)) | z
    · exact hY.pend q
    · exact R_hermC P Y.st π lng hY hπ i.1
    · exact wOp_hermC P Y.st π lng hY hπ w.1
    · exact I1WHerm.herm_real_smul _ (nest_hermC P Y.st π lng _ _ (hY.pend _))
    · exact I1WHerm.herm_real_smul _ (nest_hermC P Y.st π lng _ _ (R_hermC P Y.st π lng hY hπ _))
  · intro j
    rcases j with j | i
    · exact hY.atom j
    · exact hπ i.1

/-! ## The pass changes no working table -/

theorem wtab_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (K : Finset (Fin L)) : wtab (cpassC P Y π lng).st K = wtab Y.st K := by
  unfold wtab
  rw [Finset.sum_filter, Finset.sum_filter]
  have e : (∑ x : Y.st.aIdx ⊕ {i // i ∈ FC.short P Y.st π lng},
      if I1TCover.IsTabOf (cpassC P Y π lng).st x K then ((cpassC P Y π lng).st.atom x).op else 0) =
      ∑ j : Y.st.aIdx, if I1TCover.IsTabOf Y.st j K then (Y.st.atom j).op else 0 := by
    rw [Fintype.sum_sum_type]
    have h0 : (∑ i : {i // i ∈ FC.short P Y.st π lng},
        if I1TCover.IsTabOf (cpassC P Y π lng).st (Sum.inr i) K then
          ((cpassC P Y π lng).st.atom (Sum.inr i)).op else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp only [not_isTabOf_inr_C i K, ↓reduceIte]
    rw [h0, add_zero]
    rfl
  exact e

theorem tabLoc_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    {F : PP.Reg} (h : TabLoc Y.st F) : TabLoc (cpassC P Y π lng).st F := by
  intro Pc hPc
  rw [wtab_cpassC]
  exact h Pc hPc

theorem gapInv_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} (h : GapInv Y.st F gt) : GapInv (cpassC P Y π lng).st F gt := by
  intro Pc hPc
  rw [wtab_cpassC]
  exact h Pc hPc

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The register and the clock of `wRunC` are those of T1's run** (`I1WTRun.wRunT_F`). -/
theorem wRunC_F :
    ∀ j, (wRunC par W D ω o Y0 F0 H j).F = (I1WRun.wRun W D ω o Y0 F0 H j).F ∧
      (wRunC par W D ω o Y0 F0 H j).Y.st.k = (I1WRun.wRun W D ω o Y0 F0 H j).Y.st.k := by
  intro j
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨hF, hk⟩ := ih
    refine ⟨?_, ?_⟩
    · show I1OpStep.cc (I1OpStep.commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
          (wRunC par W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j)) =
        I1OpStep.cc (I1OpStep.commitBs (cfg W.par (I1WRun.wRun W D ω o Y0 F0 H j).Y.st.k)
          (I1WRun.wRun W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j))
      rw [hF, hk]
    · show (wRunC par W D ω o Y0 F0 H j).Y.st.k + 1 =
        (I1WRun.wRun W D ω o Y0 F0 H j).Y.st.k + 1
      rw [hk]

/-- **W12 along `wRunC`** from a Hermitian start, along every history. -/
theorem w12_wRunC' (h0 : I1WHerm.HermSt Y0.st) :
    ∀ j, I1WHerm.HermSt (wRunC par W D ω o Y0 F0 H j).Y.st := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hp : I1WHerm.HermSt (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st :=
      herm_cpassC W.P _ _ _ ih fun i => I1WTRun.splitT_herm par _ _ _ (ih.ord i)
    exact I1WHerm.herm_out _ hp

/-- **(F-b) at the free sites along `wRunC`** (`I1WTAdm.wRunT_FBf`). -/
theorem wRunC_FBf (h0 : I1VFrame.FBf Y0.st (I1OpStep.cc F0)) :
    ∀ j, I1VFrame.FBf (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    exact I1VFrame.FBf_opStep W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H j))
      (I1OpRun.birthsAt H j) _ _ ih

/-- The invariant of `I1WTAdm.InvT` along `wRunC`. -/
structure InvC (j : ℕ) : Prop where
  FA : I1VFrame.FA (wRunC par W D ω o Y0 F0 H j).Y.st
  FC : I1VFrame.FC (wRunC par W D ω o Y0 F0 H j).Y.st
  tab : I1TCover.TabCoh (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  part : I1TAdm.PartOK (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  stored : I1TAdm.StoredOK (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F

/-- (F-c) after the completed pass with (f3), from DT2 at the state. -/
theorem FC_wPassC (x : I1WRun.WSt L) (hY : I1VFrame.FC x.Y.st) (hd : DiagAll par x) :
    I1VFrame.FC (wPassC par W x).st := by
  intro j
  rcases j with j | i
  · exact hY j
  · exact hd _

variable {par W D ω o Y0 F0 H}

theorem inv_zeroC (hs : I1TAdmRun.StartH Y0 F0) : InvC par W D ω o Y0 F0 H 0 := by
  have h := I1TAdmRun.inv_zero (W := W) (D := D) (ω := ω) (o := o) (H := H) hs
  exact ⟨h.FA, h.FC, h.tab, h.part, h.stored⟩

theorem F_eqC (hH : I1Geom.Adm W.par H) (hs : I1TAdmRun.StartH Y0 F0) (j : ℕ) :
    (wRunC par W D ω o Y0 F0 H j).F = I1Geom.fReg W.par H j := by
  rw [(wRunC_F par W D ω o Y0 F0 H j).1]
  exact I1TAdmRun.F_eq (D := D) (ω := ω) (o := o) hH hs j

theorem cells_nextC (hH : I1Geom.Adm W.par H) (hs : I1TAdmRun.StartH Y0 F0) (j : ℕ) :
    (I1OpStep.commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
      (wRunC par W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j)).cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
  have e : (wRunC par W D ω o Y0 F0 H (j + 1)).F.cells =
      (I1OpStep.commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
        (wRunC par W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j)).cells := rfl
  rw [← e, F_eqC hH hs (j + 1)]
  exact (I1Geom.fwf hH (j + 1)).cells_disjoint

theorem clockH_jC (hH : I1Geom.Adm W.par H) (hs : I1TAdmRun.StartH Y0 F0) (j : ℕ) :
    I1TStep.ClockH (wRunC par W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j) := by
  rw [F_eqC hH hs j]
  exact I1TAdm.clockH_of_adm hH j

theorem regDisj_C (hH : I1Geom.Adm W.par H) (hs : I1TAdmRun.StartH Y0 F0) (j : ℕ) :
    I1TCover.RegDisj (wRunC par W D ω o Y0 F0 H j).F := by
  rw [F_eqC hH hs j]
  exact I1Geom.cores_disjoint hH j

theorem herm_ZC (hs : I1TAdmRun.StartH Y0 F0) (j : ℕ) :
    I1WHerm.HermSt (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st := by
  have hHj := w12_wRunC' par W D ω o Y0 F0 H hs.herm j
  exact herm_cpassC W.P _ _ _ hHj fun i => I1WTRun.splitT_herm par _ _ _ (hHj.ord i)

/-- **(BL) and (BS) at a clock of `wRunC`**, from (A2), (G4), the rest of `OpH` and DT2 at the clock. -/
theorem locSepC (hH : I1Geom.Adm W.par H) (hs : I1TAdmRun.StartH Y0 F0) {j : ℕ}
    (hI : InvC par W D ω o Y0 F0 H j)
    (hO : I1TAdmOp.OpH W (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
      (I1OpRun.birthsAt H j))
    (hd : DiagAll par (wRunC par W D ω o Y0 F0 H j)) :
    I1VFrame.BirthLoc W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
        (I1OpStep.cc (I1OpStep.commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
          (wRunC par W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j))) (I1OpRun.birthsAt H j) ∧
      I1VFrame.BirthSep W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
        (I1OpStep.cc (I1OpStep.commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
          (wRunC par W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j))) (I1OpRun.birthsAt H j) := by
  have hR := clockH_jC (par := par) (D := D) (ω := ω) (o := o) hH hs j
  have hcell := I1TAdm.cellS_of (L := L) hR
    (cells_nextC (par := par) (D := D) (ω := ω) (o := o) hH hs j)
  have hTZ := tabCoh_cpassC W.P (I1WTRun.compPrimT par W.P (wRunC par W D ω o Y0 F0 H j).F
    (wRunC par W D ω o Y0 F0 H j).gt (wRunC par W D ω o Y0 F0 H j).Y.st)
    (I1JPass.IsLongF W.P (wRunC par W D ω o Y0 F0 H j).Y.st) hI.tab
  exact ⟨I1TAdmOp.birthLoc_of hR hTZ hO hcell,
    I1TAdmOp.birthSep_of hR hTZ hO (FC_wPassC par W _ hI.FC hd) hcell⟩

/-- The invariant through one clock of `wRunC`. -/
theorem inv_succC (hH : I1Geom.Adm W.par H) (hs : I1TAdmRun.StartH Y0 F0) {j : ℕ}
    (hI : InvC par W D ω o Y0 F0 H j)
    (hO : I1TAdmOp.OpH W (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (wRunC par W D ω o Y0 F0 H j).F
      (I1OpRun.birthsAt H j))
    (hd : DiagAll par (wRunC par W D ω o Y0 F0 H j)) :
    InvC par W D ω o Y0 F0 H (j + 1) := by
  have hR := clockH_jC (par := par) (D := D) (ω := ω) (o := o) hH hs j
  obtain ⟨hloc, hsep⟩ := locSepC hH hs hI hO hd
  have hTZ := tabCoh_cpassC W.P (I1WTRun.compPrimT par W.P (wRunC par W D ω o Y0 F0 H j).F
    (wRunC par W D ω o Y0 F0 H j).gt (wRunC par W D ω o Y0 F0 H j).Y.st)
    (I1JPass.IsLongF W.P (wRunC par W D ω o Y0 F0 H j).Y.st) hI.tab
  have hd' := cells_nextC (par := par) (D := D) (ω := ω) (o := o) hH hs j
  have hP := I1TAdm.partOK_partOf (L := L)
    (I1OpStep.cc (I1OpStep.commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k)
      (wRunC par W D ω o Y0 F0 H j).F (I1OpRun.birthsAt H j))) hd'
  refine ⟨?_, ?_, ?_, hP.1, hP.2⟩
  · exact I1VFrame.FA_opStep W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H j))
      (I1OpRun.birthsAt H j) _ _ hI.FA hloc
  · exact I1VFrame.FC_opStep W.P D (wPassC par W (wRunC par W D ω o Y0 F0 H j))
      (I1OpRun.birthsAt H j) _ _ (FC_wPassC par W _ hI.FC hd) (herm_ZC hs j) hloc hsep
  · exact I1TStep.tabCoh_opStep D hTZ hR

end Run

end PX.DT
