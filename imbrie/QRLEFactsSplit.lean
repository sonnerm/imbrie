import imbrie.QRLEFactsAsm
import imbrie.I1OpRun
import imbrie.I1RLDefs
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRM11L

/-! # QRLEFactsSplit · `HLFSplitStmt` at every record class

**The chain adds nothing.** The booking of a principal is a set of cells of the partition, so `phys book` is a
union of cells. Every core of the register has its block, its guard and the bookings of its tables inside ONE cell
of the partition (`gcell`, `K3`, `TabBook`, `StoredOK`), so `coreRd` of a core meets a union of cells only if it lies
in it. Hence `chainS` is the identity on unions of cells and

  `splitRd x (phys book) = phys book`,

which lies in the pass box `KmR ⊆ KR`. No arithmetic and no guard length is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QRLE
open QPBXTCCertP QPBXTCCert QPT2Cat QPT2Cover QPT2Code QPBXTCStop I1RLDefs QRM11L I1OpRun

/-! ## 1. Generic: `splitRd` of a union of cells -/

section Gen
variable {L : ℕ}

/-- The cell hull of a union of cells is itself. -/
theorem cellHull_phys (X : State L) (B : Finset (Fin X.part.n)) :
    cellHull X (X.part.phys B) = X.part.phys B := by
  apply Finset.Subset.antisymm
  · intro z hz
    unfold cellHull at hz
    rcases Finset.mem_union.1 hz with h | h
    · exact h
    · obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.1 h
      obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hc).2
      rw [Finset.mem_inter] at hy
      have h1 := X.part.cellOf_eq hy.1
      have h2 := (X.part.mem_phys).1 hy.2
      rw [X.part.mem_phys, X.part.cellOf_eq hzc, ← h1]
      exact h2
  · exact Finset.subset_union_left

/-- The cell hull of a subset of a cell lies in the cell. -/
theorem cellHull_sub_cell (X : State L) {S : Finset (Fin L)} {c0 : Fin X.part.n} (h : S ⊆ X.part.cell c0) :
    cellHull X S ⊆ X.part.cell c0 := by
  intro z hz
  unfold cellHull at hz
  rcases Finset.mem_union.1 hz with h' | h'
  · exact h h'
  · obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.1 h'
    obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hc).2
    rw [Finset.mem_inter] at hy
    have h1 := X.part.cellOf_eq hy.1
    have h2 := X.part.cellOf_eq (h hy.2)
    have : c = c0 := h1.symm.trans h2
    rw [← this]
    exact hzc

/-- The chain of the cores is the identity on a union of cells when every core's read set lies in one cell. -/
theorem chainS_phys (Y : GState L) (B : Finset (Fin Y.st.part.n)) :
    ∀ cs : List (I1FRun.Core L), (∀ c ∈ cs, ∃ c0, coreRd Y c ⊆ Y.st.part.cell c0) →
      chainS Y cs (Y.st.part.phys B) = Y.st.part.phys B
  | [], _ => rfl
  | c :: cs, h => by
    have hc := h c List.mem_cons_self
    have hcs : ∀ c' ∈ cs, ∃ c0, coreRd Y c' ⊆ Y.st.part.cell c0 :=
      fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    have hstep : (if (coreRd Y c ∩ Y.st.part.phys B).Nonempty then
        Y.st.part.phys B ∪ coreRd Y c else Y.st.part.phys B) = Y.st.part.phys B := by
      split_ifs with hne
      · obtain ⟨c0, hc0⟩ := hc
        obtain ⟨y, hy⟩ := hne
        rw [Finset.mem_inter] at hy
        have h1 := Y.st.part.cellOf_eq (hc0 hy.1)
        have h2 := (Y.st.part.mem_phys).1 hy.2
        rw [h1] at h2
        apply Finset.union_eq_left.2
        exact hc0.trans (Y.st.part.cell_subset_phys h2)
      · rfl
    show chainS Y cs (if (coreRd Y c ∩ Y.st.part.phys B).Nonempty then
        Y.st.part.phys B ∪ coreRd Y c else Y.st.part.phys B) = _
    rw [hstep]
    exact chainS_phys Y B cs hcs

/-- **The read set of the core of a register core lies in one cell.** -/
theorem coreRd_sub_cell (x : I1WRun.WSt L) (hS : I1TAdm.StoredOK x.Y.st x.F) (hT : QUGSep.TabBook x.Y.st x.F)
    (hg : ∀ Pc ∈ x.F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ x.Y.st.part.cell c)
    (hK3 : ∀ Pc ∈ x.F.cores, Pc.iv.Sub Pc.guard) :
    ∀ c ∈ I1TCover.coreList x.Y.st x.F x.gt, ∃ c0, coreRd x.Y c ⊆ x.Y.st.part.cell c0 := by
  intro c hc
  unfold I1TCover.coreList at hc
  obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hPcF, hne⟩ := I1TCover.mem_regIn.1 hPc
  obtain ⟨c0, hc0⟩ := hg Pc hPcF hne
  have hB : clip L Pc.iv ⊆ x.Y.st.part.cell c0 := (clip_mono (hK3 Pc hPcF)).trans hc0
  refine ⟨c0, ?_⟩
  unfold coreRd
  refine Finset.union_subset hB (cellHull_sub_cell x.Y.st ?_)
  intro y hy
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 hy
  obtain ⟨ρ, hρ⟩ := (Finset.mem_filter.1 hj).2
  obtain ⟨d, hd, hKd, hbd⟩ := hT j _ ρ hρ
  obtain ⟨i, hi⟩ := hne
  have hi' : i ∈ clip L d := hKd (by
    show i ∈ (I1TCover.coreOfReg x.Y.st x.gt Pc).B
    exact hi)
  have e1 := hS d hd i hi'
  have e2 := x.Y.st.part.cellOf_eq (hB hi)
  have hcl : clip L d = x.Y.st.part.cell c0 := by rw [← e1, e2]
  unfold aSupp at hyj
  rcases Finset.mem_union.1 hyj with h | h
  · rw [← hcl]; exact hbd h
  · rw [hρ] at h
    exact hB h

/-- **`splitRd` of a union of cells is the union of cells.** -/
theorem splitRd_phys (x : I1WRun.WSt L) (hS : I1TAdm.StoredOK x.Y.st x.F) (hT : QUGSep.TabBook x.Y.st x.F)
    (hg : ∀ Pc ∈ x.F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ x.Y.st.part.cell c)
    (hK3 : ∀ Pc ∈ x.F.cores, Pc.iv.Sub Pc.guard) (B : Finset (Fin x.Y.st.part.n)) :
    splitRd x (x.Y.st.part.phys B) = x.Y.st.part.phys B := by
  unfold splitRd
  rw [cellHull_phys, chainS_phys x.Y B _ (coreRd_sub_cell x hS hT hg hK3), cellHull_phys]

end Gen

/-! ## 2. The class run -/

section Cls
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder)

/-- The class run as `FC.wRunC`. -/
abbrev Rn (j : ℕ) : I1WRun.WSt L :=
  FC.wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0 (startD T F γ L e c ω) I1Geom.reg0 c.hist j

theorem rS_eq (j : ℕ) : rS T F γ L e c ω j = Rn T F γ L e c ω j :=
  run_mSide T F γ L e c ω j

variable {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : PX.FH.Hist} {Q : PP.Iv}

theorem kF_cls (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hh : c.hist = PX.FH.Hist.restrict Q H) (j : ℕ) :
    (Rn T F γ L e c ω j).Y.st.k = j + 1 ∧ (Rn T F γ L e c ω j).F = I1Geom.fReg F.par c.hist j :=
  GF.kF_wRunC (par := T.fp) (W := WT F T.fp γ ω) (D := F.D L) (ω := ω) (o := 0)
    (Y0 := startD T F γ L e c ω) (F0 := I1Geom.reg0) (H := c.hist) rfl rfl (hh ▸ QULt.restrict_sorted hA Q) j

theorem clockH_cls (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hh : c.hist = PX.FH.Hist.restrict Q H) (j : ℕ) :
    I1TStep.ClockH (Rn T F γ L e c ω j).F (birthsAt c.hist j) := by
  rw [(kF_cls T F γ L e c ω hA hh j).2, hh]
  exact QPD3.clockH_res hA Q j

theorem cellsC_cls (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hh : c.hist = PX.FH.Hist.restrict Q H) (j : ℕ) :
    (I1OpStep.commitBs (cfg (WT F T.fp γ ω).par (Rn T F γ L e c ω j).Y.st.k) (Rn T F γ L e c ω j).F
      (birthsAt c.hist j)).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  have e1 : (I1OpStep.commitBs (cfg (WT F T.fp γ ω).par (Rn T F γ L e c ω j).Y.st.k) (Rn T F γ L e c ω j).F
      (birthsAt c.hist j)).cells = (Rn T F γ L e c ω (j + 1)).F.cells := rfl
  rw [e1, (kF_cls T F γ L e c ω hA hh (j + 1)).2, hh]
  exact QPD3.cells_res hA Q (j + 1)

theorem storedOK_cls (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hh : c.hist = PX.FH.Hist.restrict Q H) :
    ∀ j, I1TAdm.StoredOK (Rn T F γ L e c ω j).Y.st (Rn T F γ L e c ω j).F
  | 0 => by
    intro d hd
    exact absurd hd (by simp [Rn, FC.wRunC, I1WRun.wStart, I1OpStep.cc, I1Geom.reg0])
  | j + 1 => (I1TAdm.partOK_partOf (L := L) _ (cellsC_cls T F γ L e c ω hA hh j)).2

theorem gcell_cls (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hh : c.hist = PX.FH.Hist.restrict Q H) (j : ℕ) :
    ∀ Pc ∈ (Rn T F γ L e c ω j).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (Rn T F γ L e c ω j).Y.st.part.cell c' := by
  have hAd := QPD3.adm_res hA
  have hF := (kF_cls T F γ L e c ω hA hh j).2
  refine I1TAdm.gcell_of (storedOK_cls T F γ L e c ω hA hh j) ?_ ((clockH_cls T F γ L e c ω hA hh j).K3)
  intro Pc hPc
  rw [hF] at hPc ⊢
  have hPc' := hPc
  rw [hh, (QPD3.fReg_res hA Q j).1] at hPc'
  obtain ⟨hPcH, hPQ⟩ := List.mem_filter.1 hPc'
  rw [decide_eq_true_iff] at hPQ
  obtain ⟨d, hd, hsub⟩ := I1Geom.guard_in_cell hAd j Pc hPcH
  refine ⟨d, ?_, hsub⟩
  rw [hh, (QPD3.fReg_res hA Q j).2]
  exact List.mem_filter.2 ⟨hd, decide_eq_true (I1Geom.meets_of_sub_of_meets hsub hPQ)⟩

theorem tabBook_cls (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hh : c.hist = PX.FH.Hist.restrict Q H) :
    ∀ j, QUGSep.TabBook (Rn T F γ L e c ω j).Y.st (Rn T F γ L e c ω j).F := by
  intro j
  induction j with
  | zero =>
    rintro ((b | b) | i) K ρ hk <;> cases hk
  | succ j ih =>
    exact QUGSep.tabBook_step (WT F T.fp γ ω).P (F.D L) _ _ _ (birthsAt c.hist j) (clockH_cls T F γ L e c ω hA hh j)
      (cellsC_cls T F γ L e c ω hA hh j) (QUGSep.tabBook_wPassC_of _ ih)

/-- **SPLIT at one state of the class run.** -/
theorem splitRd_cls (hA : PX.FH.Adm (PX.FH.FPar.ofReg F.par) g hard PX.FH.CC.empty H)
    (hh : c.hist = PX.FH.Hist.restrict Q H) (j : ℕ) (x : I1WRun.WSt L) (hx : x = Rn T F γ L e c ω j)
    (b : PX.FH.BirthRec) (i : x.Y.st.ord.idx)
    (hi : x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ KmR F γ L b j) :
    splitRd x (x.Y.st.part.phys (x.Y.st.ord.entry i).book) ⊆ KR F γ L b j := by
  subst hx
  rw [splitRd_phys _ (storedOK_cls T F γ L e c ω hA hh j) (tabBook_cls T F γ L e c ω hA hh j)
    (gcell_cls T F γ L e c ω hA hh j) (clockH_cls T F γ L e c ω hA hh j).K3]
  exact hi.trans (kmR_sub_kR b j)

end Cls

/-! ## 3. At every record class -/

/-- **`HLFSplitStmt` at every record class** (hypothesis: `LegalRunHyp`, only to get admissibility of the
actual history; no family arithmetic). -/
theorem allRec_hlfSplit (T : T2Par) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) {F : RuleFam} {γ : ℝ}
    (cut : CutFam F γ) {C' : _} {θ0 β' : ℝ} {Kc : _}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C' θ0 β' Kc) :
    AllRec F γ cut fun L e n c => HLFSplitStmt T F γ G C dstar L e n c := by
  intro L ω j i t hcap pv τ hτ hne keep P _ v bv _ b _ _ _ ω' j' _ i' hi
  have eH : (recC F γ L ω j i pv keep τ).hist = locHist F γ L ω j (key F γ ω L j i) :=
    QUBxRowsRef.recSt_hist F γ L ω j i _
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  exact splitRd_cls T F γ L _ _ ω' hA eH j' _ (rS_eq T F γ L _ _ ω' j') b i' hi

end QRLE
