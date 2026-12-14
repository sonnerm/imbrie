import imbrie.QUGCdRun
import imbrie.QULhAsg
import imbrie.QULeSupp
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUGCdOut · (H1)'s reduction gives QULh's `SuppOut` (supports of the local items outside the boxes)

Round of 2026-12-07 20:00, row `QUGCd`. Log: `imbrie/QU_GCD_log.md` §3 (coordinator's request: state the
corollary in the exact form of `QULh.SuppOut`, fields `outC`, `outF` of `QULh.LocIn`).

`QULh.SuppOut V Z` asks the supports of the items of `Z` not inside `V`. Full support facts (T7's `SInv`
and `QUDRSupp.TabSupp`) give it for every `V` (`suppOut_of`). They come:
* on the local COMPLETED state after the pass of clock `k` (`outC`): from `QUGCdRun.h1_wRunC` and the pass
  (`h1_pass`), i.e. from the support start and the clauses `QUGCdRun.ClockLoc` at the clocks `≤ k`
  (`outC_of`, `outC_rowWit`);
* on the local FORMAL state after the formal pass of clock `k` (`outF`): from the support induction along
  the formal run with (A2) in operator form (`suppF_step_o`, `suppF_run_o`; QULe's `suppF_run` with
  `QUGCdRun.OpHo` in place of `OpH`), i.e. from the support start, the start's partition coherence, the
  register clauses of the clocks `< k` and the assignment clauses `FormalLoc` of the formal states at the
  clocks `< k` (`outF_of`, `outF_rowWit`).

So `SuppOut` is REDUCED, not closed: to the same operator clause (`opIn`: every atom the local state
assigns to a birth acts inside the birth's declared guard) and `one`, on the completed and on the formal
local run, plus routine register/roster clauses.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUGCdOut

open ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun PX.FC PX.GF
open QPRun QPT1Def QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. Full supports give `SuppOut` -/

/-- **T7's `SInv` and `TabSupp` give QULh's `SuppOut` for every box.** -/
theorem suppOut_of {Z : GState L} (hs : I1MPass.SInv Z.st) (ht : QUDRSupp.TabSupp Z.st)
    (V : Finset (Fin L)) : QULh.SuppOut V Z :=
  ⟨fun i _ => (hs.ord i).1, fun q _ => (hs.pend q).1,
    fun j _ => (QUDRSupp.atomSupp_of hs ht j).mono Finset.subset_union_left⟩

/-! ## 2. The completed run -/

section Completed
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **The support facts after the pass of clock `j`**, from those before it and the clauses of clock `j`
(the split diagonal, the guards in single cells, (K3)). -/
theorem h1_pass {j : ℕ} (hR : SP2.RunSC par W D ω o Y0 F0 H j)
    (hT : QUDRSupp.TabSupp (wRunC par W D ω o Y0 F0 H j).Y.st)
    (hc : QUGCdRun.ClockLoc par W D ω o Y0 F0 H j) :
    I1MPass.SInv (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st ∧
      QUDRSupp.TabSupp (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st := by
  set x := wRunC par W D ω o Y0 F0 H j
  have hπ := SP2.primOK_TC par W.P x.gt hR.s.passSupp hR.FA hR.herm hR.x2 hc.gcell hc.reg.K3 hc.diag
  exact ⟨SP2.sinv_cpassC W.P x.Y _ _ hπ hR.s, QUDRSupp.tabSupp_cpassC _ _ _ _ hT⟩

/-- **`SuppOut` of the completed state after the pass of clock `k`**, for every box, from the support
start and `ClockLoc` at the clocks `≤ k`. -/
theorem outC_of (h0 : StartS Y0) (hc0 : (cc F0).cores = []) {k : ℕ}
    (hc : ∀ j ≤ k, QUGCdRun.ClockLoc par W D ω o Y0 F0 H j) (V : Finset (Fin L)) :
    QULh.SuppOut V (wPassC par W (wRunC par W D ω o Y0 F0 H k)) := by
  have hrun := QUGCdRun.h1_wRunC h0 hc0 (k + 1) (fun j hj => hc j (by omega))
  obtain ⟨⟨hR, hT⟩, -⟩ := hrun k (by omega)
  obtain ⟨hs, ht⟩ := h1_pass hR hT (hc k le_rfl)
  exact suppOut_of hs ht V

end Completed

/-! ## 3. The formal run -/

section Formal
variable {L : ℕ}

/-- **The formal step keeps `SuppF` and `PCoh` with (A2) in operator form** (QULe's `suppF_step` with
`QUGCdRun.OpHo` in place of T5's `OpH`). -/
theorem suppF_step_o {W : WPar} (D : Diag L) {Z : GState L} {F : PP.Reg} {c : PP.StepCfg}
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} (hZ : QULe.SuppF Z.st F) (hpc : PCoh Z.st F)
    (hC : I1TStep.ClockH F bs) (hd' : (commitBs c F bs).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hO : QUGCdRun.OpHo W Z F bs) :
    QULe.SuppF (I1OpStep.opStep W.P D c Z F bs).1.st (cc (commitBs c F bs)) ∧
      PCoh (I1OpStep.opStep W.P D c Z F bs).1.st (cc (commitBs c F bs)) := by
  have hcell := I1TAdm.cellS_of (L := L) (c := c) hC hd'
  have hloc := QUGCdRun.birthLoc_of_o hC hZ.tab hO hcell
  have hsep := QUGCdRun.birthSep_of_o hC hZ.tab hO (fun k => hZ.s.diag k) hcell
  have hPO : I1TAdm.PartOK Z.st F := fun c' => by
    rcases hb : Z.st.isPart c' with _ | _
    · obtain ⟨i, hi, -⟩ := hpc.free c' hb
      exact Or.inr ⟨i, hi⟩
    · obtain ⟨d, hd, he⟩ := hpc.stored c' hb
      exact Or.inl ⟨d, hd, he⟩
  have hco := I1TAdm.coarsen_of (Z := Z) (c := c) (bs := bs) hPO hd'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, GF.pcoh_opStep W.P D c Z F bs hd'⟩
  · exact I1MStep.sinv_step W.P D Z _ bs hZ.s hZ.herm hloc hsep hco
  · exact I1MStep.x2_opStep W.P D _ _ _ _ hZ.x2 hZ.tab hC hloc hsep hcell
  · exact I1VFrame.FA_opStep W.P D Z bs _ _ hZ.FA hloc
  · exact I1WHerm.herm_out _ hZ.herm
  · exact I1TStep.tabCoh_opStep D hZ.tab hC
  · exact QUDRSupp.tabSupp_step W.P D Z _ bs hZ.ts hloc hsep

variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **The assignment clauses of `OpHo` at the FORMAL state after the formal pass of clock `j`**, against
the register of the clock (`(wRunC … j).F`, the register of both runs): `CB`, `orig`, `opIn`, `one`,
`G4`, `pendFin`, named as in `QUGCdRun.OpHo`. -/
structure FormalLoc (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (j : ℕ) : Prop where
  CB : ∀ q ∈ birthsAt H j, q.1.Sub q.2.1
  orig : ∀ q, ((I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).ori q).I.Nonempty
  opIn : ∀ (τ : TIx L (birthsAt H j)) (i : (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st.aIdx),
    AsgAtom (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (tB τ) i →
    ¬ ((I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st.atom i).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) ((I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st.atom i).op
  one : ∀ (τ τ' : TIx L (birthsAt H j)) (i : (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st.aIdx),
    AsgAtom (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (tB τ) i →
    AsgAtom (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (tB τ') i →
    ¬ ((I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st.atom i).IsTable → τ = τ'
  G4 : ∀ (τ : TIx L (birthsAt H j)) (q : (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st.pend.idx),
    AsgPend W.P (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (tC τ) q →
    (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st.part.phys
      ((I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st.pend.entry q).base ⊆ clip L (tB τ)
  pendFin : ∀ τ : TIx L (birthsAt H j),
    {q | AsgPend W.P (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (tC τ) q ∧
      ((I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st.pend.entry q).op ≠ 0}.Finite

/-- **The support invariant along the formal run with (A2) in operator form**: from the support start,
the start's partition coherence, the register clauses of the clocks `< N` (`ClockH`, disjoint cells after
the commits; the register of the formal run is the completed run's, `QULe.fZ_succ_st`) and `FormalLoc` at
the clocks `< N`: `QULe.SuppF` and `PCoh` at every clock `≤ N` (start at PX clock `1`, sorted history). -/
theorem suppF_run_o (hk : Y0.st.k = 1) (hsort : H.Pairwise (fun β β' => β.k ≤ β'.k))
    (h0 : StartS Y0) (hp0 : PCoh Y0.st (cc F0)) (hc0 : (cc F0).cores = []) (N : ℕ)
    (hreg : ∀ j < N, I1TStep.ClockH (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j) ∧
      (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
        (birthsAt H j)).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hf : ∀ j < N, FormalLoc par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, QULe.SuppF (QPLR.fZ W D Y0 F0 H j).st (wRunC par W D ω o Y0 F0 H j).F ∧
      PCoh (QPLR.fZ W D Y0 F0 H j).st (wRunC par W D ω o Y0 F0 H j).F := by
  intro j
  induction j with
  | zero =>
    intro _
    have hc : (wRunC par W D ω o Y0 F0 H 0).F.cores = [] := hc0
    refine ⟨⟨h0.s, fun j K ρ hk => absurd ⟨K, ρ, hk⟩ (h0.notab j), h0.FA, h0.herm, ⟨?_, ?_, ?_⟩,
      fun k hk => absurd hk (h0.notab k)⟩, hp0⟩
    · intro j K ρ hk
      exact absurd ⟨K, ρ, hk⟩ (h0.notab j)
    · intro Pc hPc
      rw [hc] at hPc
      exact absurd hPc List.not_mem_nil
    · intro j _ K hj
      obtain ⟨ρ, hρ⟩ := hj
      exact absurd ⟨K, ρ, hρ⟩ (h0.notab j)
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hZ := QULe.suppF_gpassF W.P ih'.1
    have hpc : PCoh (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)).st (wRunC par W D ω o Y0 F0 H j).F :=
      ⟨ih'.2.stored, ih'.2.free⟩
    have hfj := hf j (by omega)
    have hO : QUGCdRun.OpHo W (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j))
        (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j) :=
      ⟨hfj.CB, fun k K ρ hk Pc hPc hcl => hZ.x2 k K ρ hk Pc hPc hcl, I1MPass.suppP_of hZ.s, hfj.orig,
        hfj.opIn, hfj.one, hfj.G4, hfj.pendFin⟩
    have hst := suppF_step_o D hZ hpc (hreg j (by omega)).1 (hreg j (by omega)).2 hO
    rw [QULe.fZ_succ_st (par := par) (W := W) (D := D) (ω := ω) (o := o) (Y0 := Y0) (F0 := F0)
      (H := H) hk hsort j]
    exact hst

/-- **`SuppOut` of the formal state after the formal pass of clock `k`**, for every box. -/
theorem outF_of (hk : Y0.st.k = 1) (hsort : H.Pairwise (fun β β' => β.k ≤ β'.k))
    (h0 : StartS Y0) (hp0 : PCoh Y0.st (cc F0)) (hc0 : (cc F0).cores = []) {k : ℕ}
    (hreg : ∀ j < k, I1TStep.ClockH (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j) ∧
      (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
        (birthsAt H j)).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hf : ∀ j < k, FormalLoc par W D ω o Y0 F0 H j) (V : Finset (Fin L)) :
    QULh.SuppOut V (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H k)) := by
  have h := (suppF_run_o hk hsort h0 hp0 hc0 k hreg hf k le_rfl).1
  have hZ := QULe.suppF_gpassF W.P h
  exact suppOut_of hZ.s hZ.ts V

end Formal

/-! ## 4. In the exact form of `QULh.LocIn.outC`, `outF` (local run of a row witness) -/

section Row
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}

/-- **The field `outC` of `QULh.LocIn`** (any box `Km k`), from the support start of the local start and
`ClockLoc` of the local completed run (sample `QPLR.wL e ω`, rule `F.D L`) at the clocks `≤ k`. -/
theorem outC_rowWit
    (h0 : StartS (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)))
    {k : ℕ} (hc : ∀ j ≤ k, QUGCdRun.ClockLoc par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) j)
    (Km : Finset (Fin L)) :
    QULh.SuppOut Km
      (FC.wPassC par' (WT F par' γ (QPLR.wL e ω))
        (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
          (decH r.1) k)) :=
  outC_of h0 rfl hc Km

/-- **The field `outF` of `QULh.LocIn`** (any box `A k`), from the support start and the partition
coherence of the local start, the register clauses of the local run and `FormalLoc` of the local formal run
at the clocks `< k`. -/
theorem outF_rowWit
    (h0 : StartS (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)))
    (hp0 : PCoh (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)).st
      (cc I1Geom.reg0))
    {k : ℕ}
    (hreg : ∀ j < k, I1TStep.ClockH (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
        (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
        (decH r.1) j).F (birthsAt (decH r.1) j) ∧
      (commitBs (cfg (WT F par' γ (QPLR.wL e ω)).par (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L)
          (QPLR.wL e ω) 0 (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L
            (F.plus L)) I1Geom.reg0 (decH r.1) j).Y.st.k)
        (FC.wRunC par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
          (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
          (decH r.1) j).F (birthsAt (decH r.1) j)).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hf : ∀ j < k, FormalLoc par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) j)
    (A : Finset (Fin L)) :
    QULh.SuppOut A
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k)) :=
  outF_of rfl (decH_sorted r.1) h0 hp0 rfl hreg hf A

end Row

end QUGCdOut
