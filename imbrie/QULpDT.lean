import imbrie.QUGCdRun
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1TCover
import imbrie.I1TStep
import imbrie.I1H5Frame

/-! # QULpDT · DT's frame clauses along a completed run WITHOUT admissibility (worker QULp)

Round of 2026-12-07 21:00, item 3, row `QULp`; log `QU_LP_log.md`.

Upstream carries DT's frame invariant (`DT.DTInvC`: the frame invariant (H-1), the order of the
register, `TabLoc`, the gap clause) along `wRunC` only for an `I1Geom.Adm` history and with T5's `OpH`
at every clock (`DT.dtInv_succC`). Its proof reads the admissibility only through the register
clauses of the clock (`ClockH`, disjoint stored cells after the commits) and `OpH` only through (BL),
(BS), the supports of the atoms and (X2) after the pass. QUGCd's `QUGCdRun.ClockLoc` gives all of these
WITHOUT admissibility (`QUGCdRun.h1_succ`: (BL), (BS), T7's `RunSC`, `TabSupp`). So:

* `DTF` (the four DT clauses at a clock), `dtf_zero` (start: singleton cells, empty register, (F-a)),
  **`dtf_succ`** (one clock, from `RunSC`, `TabSupp` and `ClockLoc` of the clock), **`dtf_wRunC`** (every
  clock `≤ N` from the support start and `ClockLoc` at the clocks `< N`);
* **`frameRes_wRunC`**: DT's frame resolution (`DT.FrameRes`, the input `res` of `QULfRun.StInv`) at every
  clock `≤ N`, from the same, the register order and disjointness of the clock and (F-b) at the start.

Any completed run (any start, any register, any history, any rule, any sample): the per-clock clauses
are hypotheses. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULp

open MBL ImbrieModel PX.PW PX.RS I1OpStep I1OpRun I1WRun I1TCover I1TStep I1H5Frame PX.FC PX.GF

variable {L : ℕ}

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **DT's frame clauses at clock `j` of a completed run**: the frame invariant (H-1), the order of
the register, the tables on their guards, the gap clause. -/
structure DTF (j : ℕ) : Prop where
  frame : FrameInv (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  ord : PX.DT.RegOrd (wRunC par W D ω o Y0 F0 H j).F
  tabLoc : PX.DT.TabLoc (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  gap : PX.DT.GapInv (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
    (wRunC par W D ω o Y0 F0 H j).gt

variable {par W D ω o Y0 F0 H}

/-- **The start**: singleton cells, empty register, (F-a). -/
theorem dtf_zero (hA : I1VFrame.FA Y0.st) (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i})
    (hc0 : (cc F0).cores = []) : DTF par W D ω o Y0 F0 H 0 := by
  have hc : (wRunC par W D ω o Y0 F0 H 0).F.cores = [] := hc0
  have hr : regIn (L := L) (wRunC par W D ω o Y0 F0 H 0).F = [] := by
    unfold regIn
    rw [hc]
    rfl
  refine ⟨frameInv_single Y0.st (cc F0) hA hsingle, ?_, ?_, ?_⟩
  · unfold PX.DT.RegOrd
    rw [hc]
    exact List.Pairwise.nil
  · intro Pc hPc
    rw [hr] at hPc
    exact absurd hPc List.not_mem_nil
  · intro Pc hPc
    rw [hr] at hPc
    exact absurd hPc List.not_mem_nil

/-- **One clock of DT's frame clauses without admissibility**: from the clauses at clock `j`, T7's support
invariant and `TabSupp` at clock `j`, and QUGCd's `ClockLoc` of clock `j` (register clauses, the split
diagonal, (A2) in operator form, ...). -/
theorem dtf_succ (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) {j : ℕ} (hI : DTF par W D ω o Y0 F0 H j)
    (hR : SP2.RunSC par W D ω o Y0 F0 H j) (hT : QUDRSupp.TabSupp (wRunC par W D ω o Y0 F0 H j).Y.st)
    (hc : QUGCdRun.ClockLoc par W D ω o Y0 F0 H j) : DTF par W D ω o Y0 F0 H (j + 1) := by
  obtain ⟨hloc, hsep, -, -⟩ := QUGCdRun.h1_succ hR hT hc
  set x := wRunC par W D ω o Y0 F0 H j with hx
  have hπ := SP2.primOK_TC par W.P x.gt hR.s.passSupp hR.FA hR.herm hR.x2 hc.gcell hc.reg.K3 hc.diag
  have hZs : I1MPass.SInv (wPassC par W x).st := SP2.sinv_cpassC W.P x.Y _ _ hπ hR.s
  have hZx2 : I1MStep.X2 (wPassC par W x).st x.F := SP2.x2_cpassC W.P x.Y _ _ _ hR.x2
  have hZFA : I1VFrame.FA (wPassC par W x).st := SP2.FA_cpassC W.P x.Y _ _ hR.FA
  have hZtab : TabCoh (wPassC par W x).st x.F := tabCoh_cpassC W.P _ _ hR.tab
  have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hc.reg hc.cells
  have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
    rcases hb : x.Y.st.isPart c with _ | _
    · obtain ⟨i, hi, -⟩ := hc.pcoh.free c hb
      exact Or.inr ⟨i, hi⟩
    · obtain ⟨d, hd, he⟩ := hc.pcoh.stored c hb
      exact Or.inl ⟨d, hd, he⟩
  have hco := I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k)
    (bs := birthsAt H j) hPO hc.cells
  have hW : PX.DT.StepW W (cfg W.par x.Y.st.k) (wPassC par W x) x.F (birthsAt H j) :=
    ⟨hc.reg, hZtab, hZFA, fun k => hZs.diag k, hloc, hsep, hco, I1MPass.suppA_of hZs,
      fun k K ρ hk Pc hPc hcl => hZx2 k K ρ hk Pc hPc hcl, hcell⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact frameInv_step_of D hI.frame ⟨hc.reg, hZFA, hloc, hco, hcell⟩
  · exact PX.DT.regOrd_commitBs hc.reg hI.ord
  · exact PX.DT.tabLoc_step D hW (PX.DT.tabLoc_cpassC W.P _ _ _ hI.tabLoc)
  · exact PX.DT.gapInv_step D par hϑ hε hW (PX.DT.gapInv_cpassC W.P _ _ _ hI.gap)

/-- **DT's frame clauses at every clock `≤ N` of a completed run**, from the support start, singleton
cells at the start, the empty register, and QUGCd's `ClockLoc` at the clocks `< N`. -/
theorem dtf_wRunC (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = []) (N : ℕ)
    (hc : ∀ j < N, QUGCdRun.ClockLoc par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, DTF par W D ω o Y0 F0 H j := by
  have hrun := QUGCdRun.h1_wRunC h0 hc0 N hc
  intro j
  induction j with
  | zero => exact fun _ => dtf_zero h0.FA hsingle hc0
  | succ j ih =>
    intro hj
    obtain ⟨⟨hR, hT⟩, -⟩ := hrun j (by omega)
    exact dtf_succ hϑ hε (ih (by omega)) hR hT (hc j (by omega))

/-- **DT's frame resolution at every clock `≤ N`** (the input `res` of `QULfRun.StInv`), from the same
hypotheses, the register clauses `ClockH` of the clock (for `RegDisj`) and (F-b) at the start. -/
theorem frameRes_wRunC (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (N : ℕ)
    (hc : ∀ j < N, QUGCdRun.ClockLoc par W D ω o Y0 F0 H j) {j : ℕ} (hj : j ≤ N)
    (hreg : ClockH (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j)) :
    PX.DT.FrameRes ((wRunC par W D ω o Y0 F0 H j).Y.st.S : Op L)
      (coreList (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
        (wRunC par W D ω o Y0 F0 H j).gt)
      (PX.DT.eT (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F) := by
  have hI := dtf_wRunC hϑ hε h0 hsingle hc0 N hc j hj
  obtain ⟨⟨hR, -⟩, -⟩ := QUGCdRun.h1_wRunC h0 hc0 N hc j hj
  exact PX.DT.frameRes_of hI.frame hreg.regDisj hI.ord
    (PX.DT.wRunC_FBf par W D ω o Y0 F0 H hB0 j) (fun k => hR.s.diag k) hR.herm hI.tabLoc hI.gap

end Run

end QULp
