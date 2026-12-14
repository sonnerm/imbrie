import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUGCdReg

/-! # QUGCdReg2 · partition coherence and guards in cells along the local run; `ClockLoc` from the rest

Round of 2026-12-07 20:00, row `QUGCd`. Log: `imbrie/QU_GCD_log.md` §4.

The remaining register clauses of `QUGCdRun.ClockLoc` on the local run, from the row witness:

* `pcoh_start` (the canonical start at ANY mask is coherent with the empty register), **`pcoh_runLD`**
  (`ClockLoc.pcoh` at every clock `t ≤ j + 1`: the step's coherence needs only disjoint cells after the
  commits, `GF.pcoh_opStep`);
* `storedOK_runLD`, **`gcell_runLD`** (`ClockLoc.gcell`: every current core's guard lies in one cell, from
  the witness's `I1Geom.guard_in_cell` through `I1HistLoc.fReg_restrict`);
* **`clockLoc_of_wit`**: `QUGCdRun.ClockLoc` of the local run (any input, any rule) at a clock `t ≤ j`
  from a row witness and ONLY the non-register clauses: `diag` (completed split diagonal), `orig`, `opIn`,
  `one`, `G4`, `pendFin`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGCdReg2

open MBL ImbrieModel PX PX.RS I1OpStep I1OpRun QPT1Price QPRLT1

variable {L : ℕ}

/-- **The canonical start at any mask is coherent with the empty register** (singleton cells, no stored
cell). -/
theorem pcoh_start (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) : PCoh (FC.fstartY P n μ ω o L plus).st (cc I1Geom.reg0) where
  stored c h := absurd h (by simp [FC.fstartY, FC.startStYm])
  free c _ := ⟨(c : Fin L), Partition.single_cell c, fun d hd => absurd hd (by simp [cc, I1Geom.reg0])⟩

section Wit
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`ClockLoc.pcoh` along the local run** (any input, any rule), every clock `t ≤ j + 1`. -/
theorem pcoh_runLD (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) :
    ∀ t ≤ j + 1, PCoh (QUGCbStmt.runLD F par' γ L e r D x t).Y.st
      (QUGCbStmt.runLD F par' γ L e r D x t).F
  | 0, _ => pcoh_start _ _ _ _ _ _
  | t + 1, ht =>
    GF.pcoh_opStep (F.Pr γ (ofBox e x)) D _ _ _ _ (QUGCdReg.cells_runLD hW D x (by omega))

/-- The partition of the local run against its register (`StoredOK`), every clock `t ≤ j + 1`. -/
theorem storedOK_runLD (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) :
    ∀ t ≤ j + 1, I1TAdm.StoredOK (QUGCbStmt.runLD F par' γ L e r D x t).Y.st
      (QUGCbStmt.runLD F par' γ L e r D x t).F
  | 0, _ => by
    intro d hd
    exact absurd hd (by simp [QUGCbStmt.runLD, FC.wRunPC, FC.wRunC, I1WRun.wStart, cc, I1Geom.reg0])
  | t + 1, ht =>
    (I1TAdm.partOK_partOf (L := L) _ (QUGCdReg.cells_runLD hW D x (by omega))).2

/-- **`ClockLoc.gcell` along the local run**: every guard of a current core lies in one cell, every clock
`t ≤ j + 1`. -/
theorem gcell_runLD (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ}
    (ht : t ≤ j + 1) :
    ∀ Pc ∈ (QUGCbStmt.runLD F par' γ L e r D x t).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.part.cell c := by
  have hA := QUGSep.admG_wit hW
  have hF : (QUGCbStmt.runLD F par' γ L e r D x t).F = I1Geom.fReg F.par (decH r.1) t :=
    QUGCdPair.runLD_F (F := F) (par' := par') (γ := γ) (e := e) (r := r) D x t
  refine I1TAdm.gcell_of (storedOK_runLD hW D x t ht) ?_ ?_
  · intro Pc hPc
    rw [hF] at hPc ⊢
    have hPc' := hPc
    rw [QUGCdReg.fReg_decH hW ht, (I1HistLoc.fReg_restrict hA (Qiv e) t).1] at hPc'
    obtain ⟨hPcH, hPQ⟩ := List.mem_filter.1 hPc'
    rw [decide_eq_true_iff] at hPQ
    obtain ⟨d, hd, hsub⟩ := I1Geom.guard_in_cell hA t Pc hPcH
    refine ⟨d, ?_, hsub⟩
    rw [QUGCdReg.fReg_decH hW ht, (I1HistLoc.fReg_restrict hA (Qiv e) t).2]
    exact List.mem_filter.2 ⟨hd, decide_eq_true (I1Geom.meets_of_sub_of_meets hsub hPQ)⟩
  · intro Pc hPc
    exact (QUGCdReg.reg_runLD hW D x ht).K3 Pc hPc

/-- **`QUGCdRun.ClockLoc` of the local run from a row witness and the non-register clauses** (any input,
any rule, clock `t ≤ j`): the register clauses `reg`, `cells`, `pcoh`, `gcell`, `CB` are proved
(`QUGCdReg`, above); left: `diag`, `orig`, `opIn`, `one`, `G4`, `pendFin`. -/
theorem clockLoc_of_wit (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ)
    {t : ℕ} (ht : t ≤ j)
    (hdiag : PX.GF.SP2.diagC par' (QPT1Def.WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) t)
    (horig : ∀ q, ((QUGCdStmt.passD F par' γ L e r D x t).ori q).I.Nonempty)
    (hopIn : ∀ (τ : TIx L (birthsAt (decH r.1) t)) (i : (QUGCdStmt.passD F par' γ L e r D x t).st.aIdx),
      AsgAtom (QUGCdStmt.passD F par' γ L e r D x t) (tB τ) i →
      ¬ ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).IsTable →
      MFI.SupportedOn (clip L (I1VCompose.tS τ)) ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).op)
    (hone : ∀ (τ τ' : TIx L (birthsAt (decH r.1) t)) (i : (QUGCdStmt.passD F par' γ L e r D x t).st.aIdx),
      AsgAtom (QUGCdStmt.passD F par' γ L e r D x t) (tB τ) i →
      AsgAtom (QUGCdStmt.passD F par' γ L e r D x t) (tB τ') i →
      ¬ ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).IsTable → τ = τ')
    (hG4 : ∀ (τ : TIx L (birthsAt (decH r.1) t)) (q : (QUGCdStmt.passD F par' γ L e r D x t).st.pend.idx),
      AsgPend (F.Pr γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x t) (tC τ) q →
      (QUGCdStmt.passD F par' γ L e r D x t).st.part.phys
        ((QUGCdStmt.passD F par' γ L e r D x t).st.pend.entry q).base ⊆ clip L (tB τ))
    (hfin : ∀ τ : TIx L (birthsAt (decH r.1) t),
      {q | AsgPend (F.Pr γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x t) (tC τ) q ∧
        ((QUGCdStmt.passD F par' γ L e r D x t).st.pend.entry q).op ≠ 0}.Finite) :
    QUGCdRun.ClockLoc par' (QPT1Def.WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (FC.fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) t :=
  ⟨QUGCdReg.reg_runLD hW D x (by omega), QUGCdReg.cells_runLD hW D x ht,
    pcoh_runLD hW D x t (by omega), gcell_runLD hW D x (by omega), hdiag,
    QUGCdReg.cb_runLD hW t, horig, hopIn, hone, hG4, hfin⟩

end Wit

end QUGCdReg2
