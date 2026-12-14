import imbrie.QUGCdPair
import imbrie.QUGSepT1
import imbrie.I1OpRun
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUGCdReg · the register clauses of the local history, from the row witness

Round of 2026-12-07 20:00, row `QUGCd`. Log: `imbrie/QU_GCD_log.md` §4.

The register clauses of `QUGCdRun.ClockLoc` (and QUGCe's `QUGCeRoster.ZoneIn3.hfd`, `hck`) are facts of
the local history `decH r.1` and its formal register `I1Geom.fReg F.par (decH r.1) t` alone (no sample,
no rule, no mask). At a row witness `(ω, H, μ, j)`, `decH r.1 = (H.restrict Q).before (j + 1)`
(`QPRLT1.decH_of_rowWit`), whose register is the witness's register seen through `Q`
(`I1HistLoc.fReg_restrict`): its cores and stored cells are sublists of the witness's. So the clauses
follow from the witness's admissibility (`QUGSep.admG_wit`) and the separation of the local history
(`QUGSep.sep_loc`), at every clock `t ≤ j + 1`:

* `fReg_decH` (the before-cut does not change the register up to `j + 1`), `cores_decH`,
  `births_decH`;
* **`cells_decH`** (stored cells pairwise disjoint: QUGCe's `hfd`, `ClockLoc.cells`),
  **`clockH_decH`** (`I1TStep.ClockH` of the local register and the local births: QUGCe's `hck`,
  `ClockLoc.reg`), `cb_decH` ((A0): `ClockLoc.CB`);
* at the local run with any sample and rule (`QUGCbStmt.runLD`): **`reg_runLD`**, **`cells_runLD`**,
  **`cb_runLD`**, the three fields `reg`, `cells`, `CB` of `QUGCdRun.ClockLoc` at every clock `t ≤ j`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGCdReg

open ImbrieModel PX.RS I1OpRun
open QPT1Price QPRLT1

variable {L : ℕ}

section Wit
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The register of the local history up to the horizon is the register of the restricted witness
history.** -/
theorem fReg_decH (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ} (ht : t ≤ j + 1) :
    I1Geom.fReg F.par (decH r.1) t = I1Geom.fReg F.par (H.restrict (Qiv e)) t := by
  rw [decH_of_rowWit hW]
  unfold I1Geom.fReg
  congr 1
  simp only [PX.FH.Hist.before, List.filter_filter]
  apply List.filter_congr
  intro β _
  by_cases h : β.k < t
  · have h' : β.k < j + 1 := by omega
    simp [h, h']
  · simp [h]

/-- A core of the local register is a core of the witness's register. -/
theorem cores_decH (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ} (ht : t ≤ j + 1) {Pc : PP.Core}
    (hPc : Pc ∈ (I1Geom.fReg F.par (decH r.1) t).cores) : Pc ∈ (I1Geom.fReg F.par H t).cores := by
  rw [fReg_decH hW ht, (I1HistLoc.fReg_restrict (QUGSep.admG_wit hW) (Qiv e) t).1] at hPc
  exact (List.mem_filter.1 hPc).1

/-- A birth of the local history is a birth of the witness's history at the same clock. -/
theorem births_decH (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ birthsAt (decH r.1) t) : q ∈ birthsAt H t := by
  obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  exact I1TAdm.mem_birthsAt.2 ⟨β, ((QUGSep.mem_loc hW).1 hβ).1, hk, rfl⟩

/-- **The stored cells of the local register are pairwise disjoint** (every clock `t ≤ j + 1`). -/
theorem cells_decH (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ} (ht : t ≤ j + 1) :
    (I1Geom.fReg F.par (decH r.1) t).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  rw [fReg_decH hW ht, (I1HistLoc.fReg_restrict (QUGSep.admG_wit hW) (Qiv e) t).2]
  exact (I1Geom.fwf (QUGSep.admG_wit hW) t).cells_disjoint.filter _

/-- **(A0) at the births of the local history.** -/
theorem cb_decH (hW : RowWit F par' γ L e r ω H μ j) (t : ℕ) :
    ∀ q ∈ birthsAt (decH r.1) t, q.1.Sub q.2.1 := by
  intro q hq
  obtain ⟨β, hβ, -, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  exact (QUGSep.hAL_wit hW β hβ).1

/-- **The register clauses of the step (`I1TStep.ClockH`) for the local register and the local births**
at every clock `t ≤ j + 1`: from the witness's `ClockH` (`I1TAdm.clockH_of_adm`) on the sublists, and the
separation of the local history for the guards of one clock. -/
theorem clockH_decH (hW : RowWit F par' γ L e r ω H μ j) {t : ℕ} (ht : t ≤ j + 1) :
    I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) t) (birthsAt (decH r.1) t) := by
  have hA := QUGSep.admG_wit hW
  have hC := I1TAdm.clockH_of_adm hA t
  have hcore : ∀ Pc ∈ (I1Geom.fReg F.par (decH r.1) t).cores, Pc ∈ (I1Geom.fReg F.par H t).cores :=
    fun Pc hPc => cores_decH hW ht hPc
  refine ⟨fun q hq => hC.BS q (births_decH hW hq), ?_,
    fun q hq Pc hPc hm => hC.absorb q (births_decH hW hq) Pc (hcore Pc hPc) hm,
    fun q hq Pc hPc hm => hC.gsub q (births_decH hW hq) Pc (hcore Pc hPc) hm,
    fun Pc hPc => hC.K3 Pc (hcore Pc hPc), ?_⟩
  · intro i i' hii'
    set l := (decH r.1).filter (fun β => decide (β.k = t)) with hl
    have hb : birthsAt (decH r.1) t = l.map (fun β => (β.C, β.B, β.S)) := rfl
    have hlen : (birthsAt (decH r.1) t).length = l.length := by rw [hb, List.length_map]
    have hnd : l.Nodup := (QUGSep.sep_loc hW).nodup.filter _
    have hget : ∀ x : Fin (birthsAt (decH r.1) t).length, (birthsAt (decH r.1) t).get x =
        (fun β : I1Geom.BirthRec => (β.C, β.B, β.S)) (l[x.1]'(hlen ▸ x.2)) := by
      intro x
      rw [List.get_eq_getElem]
      simp only [hb, List.getElem_map]
    rw [hget i, hget i']
    have hm : ∀ x : Fin (birthsAt (decH r.1) t).length,
        l[x.1]'(hlen ▸ x.2) ∈ decH r.1 ∧ (l[x.1]'(hlen ▸ x.2)).k = t := by
      intro x
      have h1 : l[x.1]'(hlen ▸ x.2) ∈ (decH r.1).filter (fun β => decide (β.k = t)) :=
        List.getElem_mem _
      rw [List.mem_filter, decide_eq_true_iff] at h1
      exact h1
    have hne : l[i.1]'(hlen ▸ i.2) ≠ l[i'.1]'(hlen ▸ i'.2) := by
      intro h
      apply hii'
      exact Fin.ext ((hnd.getElem_inj_iff).mp h)
    exact (QUGSep.sep_loc hW).apart _ (hm i).1 _ (hm i').1 hne ((hm i).2.trans (hm i').2.symm)
  · show (I1Geom.fReg F.par (decH r.1) t).cores.Pairwise fun P Q => ¬ P.iv.Meets Q.iv
    rw [fReg_decH hW ht, (I1HistLoc.fReg_restrict hA (Qiv e) t).1]
    exact hC.regDisj.filter _

end Wit

/-! ## The fields `reg`, `cells`, `CB` of `ClockLoc` on the local run -/

section Run
variable {F : QPRun.RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **`ClockLoc.reg` on the local run** (any input, any rule), at every clock `t ≤ j + 1`. -/
theorem reg_runLD (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ}
    (ht : t ≤ j + 1) :
    I1TStep.ClockH (QUGCbStmt.runLD F par' γ L e r D x t).F (birthsAt (decH r.1) t) := by
  rw [QUGCdPair.runLD_F]
  exact clockH_decH hW ht

/-- **`ClockLoc.cells` on the local run** (any input, any rule), at every clock `t ≤ j`. -/
theorem cells_runLD (hW : RowWit F par' γ L e r ω H μ j) (D : Diag L) (x : coords e → ℝ) {t : ℕ}
    (ht : t ≤ j) :
    (I1OpStep.commitBs (cfg (QPT1Def.WT F par' γ (ofBox e x)).par (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.k)
      (QUGCbStmt.runLD F par' γ L e r D x t).F (birthsAt (decH r.1) t)).cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
  have e1 : (I1OpStep.commitBs (cfg (QPT1Def.WT F par' γ (ofBox e x)).par (QUGCbStmt.runLD F par' γ L e r D x t).Y.st.k)
      (QUGCbStmt.runLD F par' γ L e r D x t).F (birthsAt (decH r.1) t)).cells =
      (QUGCbStmt.runLD F par' γ L e r D x (t + 1)).F.cells := rfl
  rw [e1, QUGCdPair.runLD_F]
  exact cells_decH hW (by omega)

/-- **`ClockLoc.CB` on the local run**, at every clock. -/
theorem cb_runLD (hW : RowWit F par' γ L e r ω H μ j) (t : ℕ) :
    ∀ q ∈ birthsAt (decH r.1) t, q.1.Sub q.2.1 :=
  cb_decH hW t

/-- **QUGCe's `hfd`, `hck`** (`QUGCeRoster.ZoneIn3`) at a row witness whose clock bounds the row's clock
(`jOf F.par e ≤ j + 1`; the witness's schedule gives `jOf F.par e = j`). -/
theorem hfd_hck (hW : RowWit F par' γ L e r ω H μ j) (hJ : jOf F.par e ≤ j + 1) :
    (∀ t ≤ jOf F.par e, (I1Geom.fReg F.par (decH r.1) t).cells.Pairwise (fun c c' => ¬ c.Meets c')) ∧
      ∀ t < jOf F.par e, I1TStep.ClockH (I1Geom.fReg F.par (decH r.1) t) (birthsAt (decH r.1) t) :=
  ⟨fun t ht => cells_decH hW (by omega), fun t ht => clockH_decH hW (by omega)⟩

end Run

end QUGCdReg
