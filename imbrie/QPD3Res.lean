import imbrie.QULtRest
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT2CatDef

/-! # QPD3Res · the register and roster clauses of `ClockLoc` on the UNFILTERED class run (roadmap D3)

Log: `QP_D3_log.md`. Ladder step 1, first half.

The class run is the completed run at any sample `ω'` and mask `μ'` along a RESTRICTION `H.restrict Q` of an
admissible history `H` (`FH.Adm`). QUSur proved the clauses `reg`, `cells`, `pcoh`, `gcell`, `CB`, `orig`,
`pendFin`, `G4`, `one` of QUGCd's `ClockLoc` on Type I's local run; its proofs read the row witness only for
"the local history is the restriction of an admissible history". Here the same clauses at EVERY clock of the
restricted run, any sample, any mask:

* `clockH_res`, `cells_res`, `cellsC_res` (register), `pcoh_res`, `storedOK_res`, `gcell_res`, `cb_res`;
* `runM_res` (GF's `RunM`), `orig_res`, `pendFin_res`, `collar_res`, `g4_res`;
* `coarsen_res`, `bareCell_res`, `posGeo_res`, `cell_sub_guard_res`, **`one_res`** (needs
  `C_ph q₊ + 2 G ≤ A`).

None reads an operator except through the roster; `opIn` is not here. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPD3

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpStep I1OpRun I1WRun PX.FC
open QPRun QPT2Cat

variable {L : ℕ}

/-- **The completed class run** at the sample `ω'`, mask `μ'`, history `H'` (unfiltered; route C's `frun`). -/
abbrev RC (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : FH.Hist) (k : ℕ) :
    WSt L :=
  FC.wRunC T.fp (wpar T F γ ω') (F.D L) ω' 0 (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L))
    I1Geom.reg0 H' k

/-- Its state after the pass. -/
abbrev PC (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (H' : FH.Hist) (k : ℕ) :
    GState L :=
  FC.wPassC T.fp (wpar T F γ ω') (RC T F γ L ω' μ' H' k)

section Res
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-! ## 1. The register of a restriction -/

theorem adm_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) : I1Geom.Adm F.par H :=
  (I1HistAdm.adm_of_FH hA).1

/-- `I1HistLoc.fReg_restrict` in `FH`'s argument order. -/
theorem fReg_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) (t : ℕ) :
    (I1Geom.fReg F.par (FH.Hist.restrict Q H) t).cores =
        (I1Geom.fReg F.par H t).cores.filter (fun P => decide (P.guard.Meets Q)) ∧
      (I1Geom.fReg F.par (FH.Hist.restrict Q H) t).cells =
        (I1Geom.fReg F.par H t).cells.filter (fun c => decide (c.Meets Q)) :=
  I1HistLoc.fReg_restrict (adm_res hA) Q t

theorem cores_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) (t : ℕ) {Pc : PP.Core}
    (hPc : Pc ∈ (I1Geom.fReg F.par (FH.Hist.restrict Q H) t).cores) : Pc ∈ (I1Geom.fReg F.par H t).cores := by
  rw [(fReg_res hA Q t).1] at hPc
  exact (List.mem_filter.1 hPc).1

theorem births_res {Q : PP.Iv} {t : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ birthsAt (FH.Hist.restrict Q H) t) : q ∈ birthsAt H t := by
  obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  exact I1TAdm.mem_birthsAt.2 ⟨β, QULt.mem_of_restrict hβ, hk, rfl⟩

/-- **The stored cells of the restricted register are pairwise disjoint** (every clock). -/
theorem cells_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) (t : ℕ) :
    (I1Geom.fReg F.par (FH.Hist.restrict Q H) t).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  rw [(fReg_res hA Q t).2]
  exact (I1Geom.fwf (adm_res hA) t).cells_disjoint.filter _

/-- **`ClockH` of the restricted register and births** (every clock): the full history's `ClockH` on the
sublists, and (A4) of the restriction for the guards of one clock (port of `QUGCdReg.clockH_decH`). -/
theorem clockH_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) (t : ℕ) :
    I1TStep.ClockH (I1Geom.fReg F.par (FH.Hist.restrict Q H) t) (birthsAt (FH.Hist.restrict Q H) t) := by
  have hAd := adm_res hA
  have hC := I1TAdm.clockH_of_adm hAd t
  have hcore : ∀ Pc ∈ (I1Geom.fReg F.par (FH.Hist.restrict Q H) t).cores, Pc ∈ (I1Geom.fReg F.par H t).cores :=
    fun Pc hPc => cores_res hA Q t hPc
  refine ⟨fun q hq => hC.BS q (births_res hq), ?_,
    fun q hq Pc hPc hm => hC.absorb q (births_res hq) Pc (hcore Pc hPc) hm,
    fun q hq Pc hPc hm => hC.gsub q (births_res hq) Pc (hcore Pc hPc) hm,
    fun Pc hPc => hC.K3 Pc (hcore Pc hPc), ?_⟩
  · intro i i' hii'
    set l := (FH.Hist.restrict Q H).filter (fun β => decide (β.k = t)) with hl
    have hb : birthsAt (FH.Hist.restrict Q H) t = l.map (fun β => (β.C, β.B, β.S)) := rfl
    have hlen : (birthsAt (FH.Hist.restrict Q H) t).length = l.length := by rw [hb, List.length_map]
    have hnd : l.Nodup := (QULt.restrict_nodup hA Q).filter _
    have hget : ∀ x : Fin (birthsAt (FH.Hist.restrict Q H) t).length,
        (birthsAt (FH.Hist.restrict Q H) t).get x =
        (fun β : I1Geom.BirthRec => (β.C, β.B, β.S)) (l[x.1]'(hlen ▸ x.2)) := by
      intro x
      rw [List.get_eq_getElem]
      simp only [hb, List.getElem_map]
    rw [hget i, hget i']
    have hm : ∀ x : Fin (birthsAt (FH.Hist.restrict Q H) t).length,
        l[x.1]'(hlen ▸ x.2) ∈ FH.Hist.restrict Q H ∧ (l[x.1]'(hlen ▸ x.2)).k = t := by
      intro x
      have h1 : l[x.1]'(hlen ▸ x.2) ∈ (FH.Hist.restrict Q H).filter (fun β => decide (β.k = t)) :=
        List.getElem_mem _
      rw [List.mem_filter, decide_eq_true_iff] at h1
      exact h1
    have hne : l[i.1]'(hlen ▸ i.2) ≠ l[i'.1]'(hlen ▸ i'.2) := by
      intro h
      apply hii'
      exact Fin.ext ((hnd.getElem_inj_iff).mp h)
    exact (QULt.restrict_sep hA Q).apart _ (hm i).1 _ (hm i').1 hne ((hm i).2.trans (hm i').2.symm)
  · show (I1Geom.fReg F.par (FH.Hist.restrict Q H) t).cores.Pairwise fun P Q => ¬ P.iv.Meets Q.iv
    rw [(fReg_res hA Q t).1]
    exact hC.regDisj.filter _

/-- **(A0) at the restricted births.** -/
theorem cb_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) (t : ℕ) :
    ∀ q ∈ birthsAt (FH.Hist.restrict Q H) t, q.1.Sub q.2.1 := by
  intro q hq
  obtain ⟨β, hβ, -, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  exact (hA.recs β (QULt.mem_of_restrict hβ)).CB

/-! ## 2. Along the completed class run -/

variable (T F γ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)

theorem kF_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).Y.st.k = t + 1 ∧
      (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).F = I1Geom.fReg F.par (FH.Hist.restrict Q H) t :=
  GF.kF_wRunC rfl rfl (QULt.restrict_sorted hA Q) t

theorem reg_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    I1TStep.ClockH (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).F (birthsAt (FH.Hist.restrict Q H) t) := by
  rw [(kF_res T F γ L ω' μ' Q hA t).2]
  exact clockH_res hA Q t

/-- **`ClockLoc.cells`** on the class run, every clock. -/
theorem cellsC_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    (commitBs (cfg (wpar T F γ ω').par (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).Y.st.k)
      (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).F (birthsAt (FH.Hist.restrict Q H) t)).cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
  have e1 : (commitBs (cfg (wpar T F γ ω').par (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).Y.st.k)
      (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).F (birthsAt (FH.Hist.restrict Q H) t)).cells =
      (RC T F γ L ω' μ' (FH.Hist.restrict Q H) (t + 1)).F.cells := rfl
  rw [e1, (kF_res T F γ L ω' μ' Q hA (t + 1)).2]
  exact cells_res hA Q (t + 1)

/-- **`ClockLoc.pcoh`** along the class run, every clock. -/
theorem pcoh_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) :
    ∀ t, PCoh (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).Y.st (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).F
  | 0 => QUGCdReg2.pcoh_start _ _ _ _ _ _
  | t + 1 => GF.pcoh_opStep (wpar T F γ ω').P (F.D L) _ _ _ _ (cellsC_res T F γ L ω' μ' Q hA t)

theorem storedOK_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) :
    ∀ t, I1TAdm.StoredOK (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).Y.st
      (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).F
  | 0 => by
    intro d hd
    exact absurd hd (by simp [FC.wRunC, wStart, cc, I1Geom.reg0])
  | t + 1 => (I1TAdm.partOK_partOf (L := L) _ (cellsC_res T F γ L ω' μ' Q hA t)).2

/-- **`ClockLoc.gcell`** along the class run, every clock. -/
theorem gcell_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    ∀ Pc ∈ (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).Y.st.part.cell c := by
  have hAd := adm_res hA
  have hF := (kF_res T F γ L ω' μ' Q hA t).2
  refine I1TAdm.gcell_of (storedOK_res T F γ L ω' μ' Q hA t) ?_ ?_
  · intro Pc hPc
    rw [hF] at hPc ⊢
    have hPc' := hPc
    rw [(fReg_res hA Q t).1] at hPc'
    obtain ⟨hPcH, hPQ⟩ := List.mem_filter.1 hPc'
    rw [decide_eq_true_iff] at hPQ
    obtain ⟨d, hd, hsub⟩ := I1Geom.guard_in_cell hAd t Pc hPcH
    refine ⟨d, ?_, hsub⟩
    rw [(fReg_res hA Q t).2]
    exact List.mem_filter.2 ⟨hd, decide_eq_true (I1Geom.meets_of_sub_of_meets hsub hPQ)⟩
  · intro Pc hPc
    exact (reg_res T F γ L ω' μ' Q hA t).K3 Pc hPc

/-! ## 3. GF's metadata invariant: `orig`, `pendFin`, `G4` -/

/-- **GF's `RunM` along the class run**, every clock (QUGCe's `runM_of_reg`). -/
theorem runM_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    GF.RunM T.fp (wpar T F γ ω') (F.D L) ω' 0 (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L))
      I1Geom.reg0 (FH.Hist.restrict Q H) t :=
  QUGCeRoster.runM_of_reg (PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid)
    (QUSur.startM_free hL ω' μ' ω' 0 (F.plus L)) (QULt.restrict_sorted hA Q)
    (fun β hβ => ⟨(hA.recs β (QULt.mem_of_restrict hβ)).CB, (hA.recs β (QULt.mem_of_restrict hβ)).BS⟩) t
    (fun t' _ => cells_res hA Q t') (fun t' _ => clockH_res hA Q t') t le_rfl

/-- **`ClockLoc.orig`** on the class run, every clock. -/
theorem orig_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    ∀ q, ((PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).ori q).I.Nonempty := fun q =>
  ((runM_res T F γ L ω' μ' Q hL hA t).rosterZ.p2.ival q).2

/-- Per-grade finiteness of the pending records after the pass. -/
theorem pendGF_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    I1QPass.PendGF (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st :=
  (runM_res T F γ L ω' μ' Q hL hA t).rosterZ.st.pendGF

/-- **The collar clause of (A1) at every restricted birth**, in the restricted register (port of
`QUSur.collar_loc`). -/
theorem collar_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ)
    (τ : TIx L (birthsAt (FH.Hist.restrict Q H) t)) :
    (PP.preimage (I1Geom.fReg F.par (FH.Hist.restrict Q H) t).cells (tC τ) (F.par.cfg t).collar).Sub
      (tB τ) := by
  have hAd := adm_res hA
  obtain ⟨β, hβ, hk, he⟩ := GF.rec_of_tix (H := FH.Hist.restrict Q H) τ
  have hC : tC τ = β.C := by
    show ((birthsAt (FH.Hist.restrict Q H) t).get τ.1).1 = β.C
    rw [he]
  have hB : tB τ = β.B := by
    show ((birthsAt (FH.Hist.restrict Q H) t).get τ.1).2.1 = β.B
    rw [he]
  have hcol := GF.collar_sub_B hAd (QULt.mem_of_restrict hβ)
  rw [hk] at hcol
  rw [hC, hB, (fReg_res hA Q t).2]
  exact PP.A2.sub_trans (QUSur.preimage_filter_sub (I1Geom.fwf hAd t).cells_disjoint _ _ _) hcol

/-- **`ClockLoc.G4`** on the class run, every clock. -/
theorem g4_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    ∀ (τ : TIx L (birthsAt (FH.Hist.restrict Q H) t)) (q : (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.pend.idx),
      AsgPend (wpar T F γ ω').P (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t) (tC τ) q →
      (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.part.phys
        ((PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.pend.entry q).base ⊆ clip L (tB τ) := by
  have hM := runM_res T F γ L ω' μ' Q hL hA t
  refine QUSur.g4_of_runM (W := wpar T F γ ω') (PX.SJ.withRq_sched F.bp (F.P γ) ω' 0 hL.sched) hM ?_ ?_
  · rw [hM.F]
    exact cells_res hA Q t
  · intro τ
    rw [hM.F]
    exact collar_res F L Q hA t τ

/-- **`ClockLoc.pendFin`** on the class run, every clock. -/
theorem pendFin_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    ∀ τ : TIx L (birthsAt (FH.Hist.restrict Q H) t),
      {q | AsgPend (wpar T F γ ω').P (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t) (tC τ) q ∧
        ((PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.pend.entry q).op ≠ 0}.Finite := by
  intro τ
  have hGF := pendGF_res T F γ L ω' μ' Q hL hA t
  set Z := PC T F γ L ω' μ' (FH.Hist.restrict Q H) t
  have hfin : {q | (Z.st.pend.entry q).grade < (wpar T F γ ω').P.b Z.st.k}.Finite := by
    have e1 : {q | (Z.st.pend.entry q).grade < (wpar T F γ ω').P.b Z.st.k} =
        ⋃ p ∈ Finset.range ((wpar T F γ ω').P.b Z.st.k), {q | (Z.st.pend.entry q).grade = p} := by
      ext q
      simp
    rw [e1]
    exact Set.Finite.biUnion (Finset.finite_toSet _) fun p _ => hGF p
  exact hfin.subset fun q hq => hq.1.1

/-! ## 4. `one`, by (A4) separation (port of `QUSurOne.one_loc`) -/

theorem coarsen_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    I1VCompose.Coarsen (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t)
      (cc (commitBs (cfg (wpar T F γ ω').par (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).Y.st.k)
        (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).F (birthsAt (FH.Hist.restrict Q H) t))) := by
  have hpc := pcoh_res T F γ L ω' μ' Q hA t
  have hPO : I1TAdm.PartOK (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st
      (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).F := fun c => by
    rcases hb : (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).Y.st.isPart c with _ | _
    · obtain ⟨i, hi, -⟩ := hpc.free c hb
      exact Or.inr ⟨i, hi⟩
    · obtain ⟨d, hd, he⟩ := hpc.stored c hb
      exact Or.inl ⟨d, hd, he⟩
  exact I1TAdm.coarsen_of (Z := PC T F γ L ω' μ' (FH.Hist.restrict Q H) t)
    (c := cfg (wpar T F γ ω').par (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).Y.st.k)
    (bs := birthsAt (FH.Hist.restrict Q H) t) hPO (cellsC_res T F γ L ω' μ' Q hA t)

theorem bareCell_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    QUSur.BareCell (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st :=
  (QUSur.bareCell_wRunC (par := T.fp) (W := wpar T F γ ω') (D := F.D L) (ω := ω') (o := 0)
    (Y0 := FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L))
    (F0 := I1Geom.reg0) (H := FH.Hist.restrict Q H) (QUSur.bareCell_start _ _ _ _ _ _) t
    (fun k _ => coarsen_res T F γ L ω' μ' Q hA k) t le_rfl).2

theorem posGeo_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    QUSur.PosGeo (F.Pr γ ω').Cph ((F.Pr γ ω').b (1 + t)) (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st := by
  have hP := PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid
  obtain ⟨hM, -, hk⟩ := QULt.minv_runC hL hA Q ω' μ' L t
  have hM' : LR.MInv (F.Pr γ ω') ((F.Pr γ ω').a
      (LR.fRun (F.Pr γ ω') (F.D L) F.par (F.n γ) μ' ω' 0 (F.plus L) (FH.Hist.restrict Q H) t).st.k)
      (LR.fRun (F.Pr γ ω') (F.D L) F.par (F.n γ) μ' ω' 0 (F.plus L) (FH.Hist.restrict Q H) t) := by
    rw [hk]
    exact hM
  have hG := (LR.minv_gpassF' hP hM').1
  rw [hk] at hG
  obtain ⟨e'⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω' μ' t).2
  exact QUSur.posGeo_rIso e' (QUSur.posGeo_of_minv hG)

theorem cell_sub_guard_res (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ)
    (τ : TIx L (birthsAt (FH.Hist.restrict Q H) t))
    (c : Fin (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.part.n)
    (hc : ((PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.part.cell c ∩ clip L (tB τ)).Nonempty) :
    (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.part.cell c ⊆ clip L (I1VCompose.tS τ) := by
  have hAd := adm_res hA
  obtain ⟨β, hβ, hk, he⟩ := GF.rec_of_tix (H := FH.Hist.restrict Q H) τ
  have hB : tB τ = β.B := by
    show ((birthsAt (FH.Hist.restrict Q H) t).get τ.1).2.1 = β.B
    rw [he]
  have hS : I1VCompose.tS τ = β.S := by
    show ((birthsAt (FH.Hist.restrict Q H) t).get τ.1).2.2 = β.S
    rw [he]
  have hβH : β ∈ H := QULt.mem_of_restrict hβ
  have hR := hAd.2.2 β hβH
  rw [hB] at hc
  rw [hS]
  have hpc0 := pcoh_res T F γ L ω' μ' Q hA t
  have hpc : PCoh (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st (RC T F γ L ω' μ' (FH.Hist.restrict Q H) t).F :=
    ⟨hpc0.stored, hpc0.free⟩
  rcases hb : (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.isPart c with _ | _
  · obtain ⟨i, hi, -⟩ := hpc.free c hb
    rw [hi] at hc ⊢
    obtain ⟨y, hy⟩ := hc
    rw [Finset.mem_inter, Finset.mem_singleton] at hy
    rw [Finset.singleton_subset_iff, ← hy.1]
    exact clip_mono hR.BS hy.2
  · obtain ⟨d, hd, he'⟩ := hpc.stored c hb
    rw [he'] at hc ⊢
    rw [(kF_res T F γ L ω' μ' Q hA t).2, (fReg_res hA Q t).2] at hd
    have hdH := (List.mem_filter.1 hd).1
    have hm : d.Meets β.B := I1UBirth.meets_of_clip (Finset.not_disjoint_iff_nonempty_inter.mpr hc)
    have hmS : d.Meets β.S := by
      obtain ⟨h1, h2⟩ := hR.BS
      obtain ⟨m1, m2⟩ := hm
      exact ⟨by omega, by omega⟩
    rw [← hk] at hdH
    exact clip_mono (hR.guard d hdH hmS)

/-- **`ClockLoc.one`** on the class run, every clock, from `LegalRunHyp` and `C_ph q₊ + 2 G ≤ A`. -/
theorem one_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    ∀ (τ τ' : TIx L (birthsAt (FH.Hist.restrict Q H) t)) (i : (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.aIdx),
      AsgAtom (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t) (tB τ) i →
      AsgAtom (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t) (tB τ') i →
      ¬ ((PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.atom i).IsTable → τ = τ' := by
  intro τ τ' i ha ha' hnt
  by_contra hne
  have hAd := adm_res hA
  obtain ⟨β, hβ, hk, he⟩ := GF.rec_of_tix (H := FH.Hist.restrict Q H) τ
  obtain ⟨β', hβ', hk', he'⟩ := GF.rec_of_tix (H := FH.Hist.restrict Q H) τ'
  have hS : I1VCompose.tS τ = β.S := by
    show ((birthsAt (FH.Hist.restrict Q H) t).get τ.1).2.2 = β.S
    rw [he]
  have hS' : I1VCompose.tS τ' = β'.S := by
    show ((birthsAt (FH.Hist.restrict Q H) t).get τ'.1).2.2 = β'.S
    rw [he']
  have hβH : β ∈ H := QULt.mem_of_restrict hβ
  have hβH' : β' ∈ H := QULt.mem_of_restrict hβ'
  have hap := (clockH_res hA Q t).apart τ.1 τ'.1 (fun h => hne (Subtype.ext h))
  have hne' : β ≠ β' := by
    intro h
    apply hap
    rw [he, he', ← h]
    exact ⟨β.S.le, β.S.le⟩
  have hR := hAd.2.2 β hβH
  have hR' := hAd.2.2 β' hβH'
  have hgap := hR.apart β' hβH' (Ne.symm hne') (hk'.trans hk.symm)
  have hlen' : (β'.S.len : ℝ) ≤ F.par.G * (F.par.cfg β.k).a := by
    rw [hk, ← hk']
    exact hR'.len
  obtain ⟨c1, hc1, hm1⟩ := (I1UBirth.asgAtom_iff hnt).1 ha
  obtain ⟨c2, hc2, hm2⟩ := (I1UBirth.asgAtom_iff hnt).1 ha'
  have hs1 := cell_sub_guard_res T F γ L ω' μ' Q hA t τ c1 hm1
  have hs2 := cell_sub_guard_res T F γ L ω' μ' Q hA t τ' c2 hm2
  rw [hS] at hs1
  rw [hS'] at hs2
  have hfar : ∀ y ∈ (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.part.cell c1,
      ∀ y' ∈ (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.part.cell c2,
      F.par.A * ((F.par.cfg β.k).a : ℝ) ^ F.par.p + 1 - 2 * (F.par.G * (F.par.cfg β.k).a) <
        ((|(y.val : ℤ) - y'.val| : ℤ) : ℝ) := by
    intro y hy y' hy'
    exact QUSur.far_of_gap hR.BS hR'.BS hR.len hlen' hgap (mem_clip.1 (hs1 hy)) (mem_clip.1 (hs2 hy'))
  have h1a : 1 ≤ (F.par.cfg β.k).a := F.par.a_pos (β.k + 1)
  have ha1 : (1 : ℝ) ≤ (F.par.cfg β.k).a := by exact_mod_cast h1a
  have hbig := (PP.A4d.sep_big F.par β.k ((F.par.cfg β.k).a) h1a).1
  have hA0 := PP.A5Constants.A_pos F.par
  have hpow : ((F.par.cfg β.k).a : ℝ) ≤ ((F.par.cfg β.k).a : ℝ) ^ F.par.p :=
    Real.self_le_rpow_of_one_le ha1 F.par.p_gt.le
  rcases hkind : ((PC T F γ L ω' μ' (FH.Hist.restrict Q H) t).st.atom i).kind with src | ⟨p, x0, α, I0⟩ | ⟨K0, ρ⟩
  · have hbc := bareCell_res T F γ L ω' μ' Q hA t
    obtain ⟨y1, hy1⟩ := hbc i src hkind c1 hc1
    obtain ⟨y2, hy2⟩ := hbc i src hkind c2 hc2
    rw [Finset.mem_inter] at hy1 hy2
    have hcl : ((|(y1.val : ℤ) - y2.val| : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast QUSur.bareSites_close hy1.2 hy2.2
    have hf := hfar y1 hy1.1 y2 hy2.1
    linarith
  · have hpg := posGeo_res T F γ L ω' μ' Q hL hA t
    obtain ⟨y1, hy1⟩ := hpg.cell i p x0 α I0 hkind c1 hc1
    obtain ⟨y2, hy2⟩ := hpg.cell i p x0 α I0 hkind c2 hc2
    rw [Finset.mem_inter] at hy1 hy2
    have hsp : ((|(y1.val : ℤ) - y2.val| : ℤ) : ℝ) + 1 ≤ (I0.card : ℝ) := by
      exact_mod_cast QUSur.interval_span (hpg.iv i p x0 α I0 hkind) hy1.2 hy2.2
    have hlen : (I0.card : ℝ) ≤ (F.P γ).Cph * p := hpg.len i p x0 α I0 hkind
    have hgr : p < (F.P γ).a (1 + t + 1) := hpg.grade i p x0 α I0 hkind
    rw [hL.sched.a, show 1 + t + 1 = t + 1 + 1 by omega] at hgr
    have hka : (F.par.cfg β.k).a = F.par.a (t + 1) := by
      rw [hk]
      rfl
    have hr := F.par.hi_ratio (t + 1)
    have hp1 : (p : ℝ) ≤ F.par.qp * (F.par.cfg β.k).a := by
      rw [hka]
      exact (by exact_mod_cast hgr.le : (p : ℝ) ≤ F.par.a (t + 1 + 1)).trans hr
    have hCph : (0 : ℝ) ≤ (F.P γ).Cph := by linarith [hL.valid.Cph]
    have h1 : (F.P γ).Cph * p ≤ (F.P γ).Cph * (F.par.qp * (F.par.cfg β.k).a) :=
      mul_le_mul_of_nonneg_left hp1 hCph
    have h2 : ((F.P γ).Cph * F.par.qp + 2 * F.par.G) * ((F.par.cfg β.k).a : ℝ) ≤
        F.par.A * ((F.par.cfg β.k).a : ℝ) :=
      mul_le_mul_of_nonneg_right hCA (by positivity)
    have h3 : F.par.A * ((F.par.cfg β.k).a : ℝ) ≤ F.par.A * ((F.par.cfg β.k).a : ℝ) ^ F.par.p :=
      mul_le_mul_of_nonneg_left hpow hA0.le
    have hf := hfar y1 hy1.1 y2 hy2.1
    linarith
  · exact hnt ⟨K0, ρ, hkind⟩

end Res

end QPD3
