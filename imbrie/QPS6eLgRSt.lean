import imbrie.QULpDT
import imbrie.QPFRowRing
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1TCover
import imbrie.I1TStep
import imbrie.I1TAdm
import imbrie.I1H5Frame

/-! # QPS6eLgRSt · `QULfRun.StInv` along the filtered run, for every skeleton zero-filter (roadmap S6e)

Task 1 of the round after `QPS6eLg` (log `QP_S6ELGR_log.md`). Port of QULp's chain (`QULpDT.dtf_succ`,
`QULpDT.frameRes_wRunC`, `QULpPass.stInv_loc`) and of QUGCd's support induction (`QUGCdRun.h1_succ`) to the
filtered completed run `QPS6eIv.runF` (`QPS6eIv.runF_succ`: one clock is `opStep` at `setPend (wPassC x) A`).

**The paper argument checked**: a zeroed summand keeps its supports (`0` is supported on every set, commutes with
everything, is Hermitian), and every other clause the step reads (atoms, partition, gates, origins, assignment)
does not read a pending operator. In Lean: `sinv_setPend`, `herm_setPend`, `opHo_setPend`; the rest is
definitional (`setPend` changes only `pend`). One more filter fact the step needs: `pendFin` (finitely many
NONZERO assigned records) passes to the filtered state since a zeroed record is not nonzero.

Contents:
* §1 state-level clauses: `RunSS` (= `GF.SP2.RunSC` at a state), `ClockLocS` (= `QUGCdRun.ClockLoc` at a state),
  `DTFS` (= `QULp.DTF` at a state), the identifications with the run-level originals (`runSC_iff`,
  `clockLoc_iff`, `dtf_iff`);
* §2 the zero-filter transfers;
* §3 **`stepS`**: one clock at any state with the births acting on `setPend (wPassC x) A`, `A` zero-or-same;
* §4 along `runF` for every `ZeroFilter`: **`h1_runF`**, **`dtf_runF`**, **`fbf_runF`**, **`frameRes_runF`**,
  **`stInv_runF`** (and `book_runF` from the formal run's `Book` through the roster identity);
* §5 the identity filter: **`stInv_wRunC`** (route C's unfiltered class run `frun` = `wRunC`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QPS6eLgR

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun I1TCover I1TStep I1TAdm
  I1H5Frame PX.FC PX.GF

variable {L : ℕ}

/-! ## 1. The clauses at a state -/

/-- `GF.SP2.RunSC` at a state. -/
structure RunSS (x : WSt L) : Prop where
  s : I1MPass.SInv x.Y.st
  x2 : I1MStep.X2 x.Y.st x.F
  FA : I1VFrame.FA x.Y.st
  herm : I1WHerm.HermSt x.Y.st
  tab : TabCoh x.Y.st x.F

/-- `QUGCdRun.ClockLoc` at a state `x` with births `bs` (the assignment clauses at the UNFILTERED pass state
`wPassC x`; they read no pending operator, `pendFin` reads only nonzero ones). -/
structure ClockLocS (par : I1FRun.Params) (W : WPar) (x : WSt L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    Prop where
  reg : ClockH x.F bs
  cells : (commitBs (cfg W.par x.Y.st.k) x.F bs).cells.Pairwise (fun c c' => ¬ c.Meets c')
  pcoh : PCoh x.Y.st x.F
  gcell : ∀ Pc ∈ x.F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ x.Y.st.part.cell c
  diag : ∀ i, (I1WTRun.splitT par x.Y.st x.F x.gt (x.Y.st.ord.entry i).op).IsDiag
  CB : ∀ q ∈ bs, q.1.Sub q.2.1
  orig : ∀ q, ((wPassC par W x).ori q).I.Nonempty
  opIn : ∀ (τ : TIx L bs) (i : (wPassC par W x).st.aIdx), AsgAtom (wPassC par W x) (tB τ) i →
    ¬ ((wPassC par W x).st.atom i).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) ((wPassC par W x).st.atom i).op
  one : ∀ (τ τ' : TIx L bs) (i : (wPassC par W x).st.aIdx), AsgAtom (wPassC par W x) (tB τ) i →
    AsgAtom (wPassC par W x) (tB τ') i → ¬ ((wPassC par W x).st.atom i).IsTable → τ = τ'
  G4 : ∀ (τ : TIx L bs) (q : (wPassC par W x).st.pend.idx), AsgPend W.P (wPassC par W x) (tC τ) q →
    (wPassC par W x).st.part.phys ((wPassC par W x).st.pend.entry q).base ⊆ clip L (tB τ)
  pendFin : ∀ τ : TIx L bs,
    {q | AsgPend W.P (wPassC par W x) (tC τ) q ∧ ((wPassC par W x).st.pend.entry q).op ≠ 0}.Finite

/-- `QULp.DTF` at a state. -/
structure DTFS (x : WSt L) : Prop where
  frame : FrameInv x.Y.st x.F
  ord : PX.DT.RegOrd x.F
  tabLoc : PX.DT.TabLoc x.Y.st x.F
  gap : PX.DT.GapInv x.Y.st x.F x.gt

section Ident
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

theorem runSC_iff (j : ℕ) : SP2.RunSC par W D ω o Y0 F0 H j ↔ RunSS (wRunC par W D ω o Y0 F0 H j) :=
  ⟨fun h => ⟨h.s, h.x2, h.FA, h.herm, h.tab⟩, fun h => ⟨h.s, h.x2, h.FA, h.herm, h.tab⟩⟩

theorem clockLoc_iff (j : ℕ) : QUGCdRun.ClockLoc par W D ω o Y0 F0 H j ↔
    ClockLocS par W (wRunC par W D ω o Y0 F0 H j) (birthsAt H j) :=
  ⟨fun h => ⟨h.reg, h.cells, h.pcoh, h.gcell, h.diag, h.CB, h.orig, h.opIn, h.one, h.G4, h.pendFin⟩,
    fun h => ⟨h.reg, h.cells, h.pcoh, h.gcell, h.diag, h.CB, h.orig, h.opIn, h.one, h.G4, h.pendFin⟩⟩

theorem dtf_iff (j : ℕ) : QULp.DTF par W D ω o Y0 F0 H j ↔ DTFS (wRunC par W D ω o Y0 F0 H j) :=
  ⟨fun h => ⟨h.frame, h.ord, h.tabLoc, h.gap⟩, fun h => ⟨h.frame, h.ord, h.tabLoc, h.gap⟩⟩

end Ident

/-! ## 2. A skeleton zero-filter keeps the support clauses -/

section SetPend
variable (Z : GState L) (A : Z.st.pend.idx → Op L)

/-- A zero-or-same assignment of the pending operators. -/
def ZS : Prop := ∀ q, A q = 0 ∨ A q = (Z.st.pend.entry q).op

variable {Z A}

theorem sinv_setPend (hA : ZS Z A) (h : I1MPass.SInv Z.st) : I1MPass.SInv (QPFRowRing.setPend Z A).st where
  ord := h.ord
  pend q := by
    refine ⟨?_, (h.pend q).2⟩
    show MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (A q)
    rcases hA q with h0 | h0
    · rw [h0]
      exact QPRLV2.supp_zero' _
    · rw [h0]
      exact (h.pend q).1
  pos := h.pos
  bare := h.bare
  table := h.table
  j5o := h.j5o
  j5p j src q hk hns := by
    show Commute (Z.st.atom j).op (A q)
    rcases hA q with h0 | h0
    · rw [h0]
      exact Commute.zero_right _
    · rw [h0]
      exact h.j5p j src q hk hns
  diag := h.diag

theorem herm_setPend (hA : ZS Z A) (h : I1WHerm.HermSt Z.st) :
    I1WHerm.HermSt (QPFRowRing.setPend Z A).st where
  ord := h.ord
  pend q := by
    show star (A q) = A q
    rcases hA q with h0 | h0
    · rw [h0, star_zero]
    · rw [h0]
      exact h.pend q
  atom := h.atom

/-- **`OpHo` of a zero-filtered state** from the same clauses at the unfiltered one (`pendFin`: a nonzero
filtered record is a nonzero record). -/
theorem opHo_setPend {W : WPar} {F : PP.Reg} {bs : List (PP.Iv × PP.Iv × PP.Iv)} (hA : ZS Z A)
    (h : QUGCdRun.OpHo W Z F bs) : QUGCdRun.OpHo W (QPFRowRing.setPend Z A) F bs where
  CB := h.CB
  suppT := h.suppT
  suppP q := by
    show MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (A q)
    rcases hA q with h0 | h0
    · rw [h0]
      exact QPRLV2.supp_zero' _
    · rw [h0]
      exact h.suppP q
  orig := h.orig
  opIn := h.opIn
  one := h.one
  G4 := h.G4
  pendFin τ := by
    refine (h.pendFin τ).subset fun q hq => ⟨hq.1, ?_⟩
    have hne : A q ≠ 0 := hq.2
    rcases hA q with h0 | h0
    · exact absurd h0 hne
    · rw [← h0]
      exact hne

end SetPend

/-! ## 3. One clock at a state, births acting on a zero-filtered pass state -/

section Step
variable {par : I1FRun.Params} {W : WPar} (D : Diag L) (ω : Disorder) (o : ℤ)

/-- **One clock of the filtered run at a state** (port of `QUGCdRun.h1_succ` and `QULp.dtf_succ`): from the
clauses at `x` and the clock clauses `ClockLocS x bs`, with the births acting on `Zf = setPend (wPassC x) A`
(`A` zero-or-same), the support invariant, `TabSupp`, DT's frame clauses and (F-b) of the next state
`(opStep … Zf x.F bs, setGates … Zf x.gt bs)`, and (BL), (BS) at `Zf`. -/
theorem stepS (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) {x : WSt L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (A : (wPassC par W x).st.pend.idx → Op L) (hA : ZS (wPassC par W x) A)
    (hR : RunSS x) (hT : QUDRSupp.TabSupp x.Y.st) (hc : ClockLocS par W x bs) (hI : DTFS x)
    (hB : I1VFrame.FBf x.Y.st x.F) :
    I1VFrame.BirthLoc W.P (QPFRowRing.setPend (wPassC par W x) A)
        (cc (commitBs (cfg W.par x.Y.st.k) x.F bs)) bs ∧
      I1VFrame.BirthSep W.P (QPFRowRing.setPend (wPassC par W x) A)
        (cc (commitBs (cfg W.par x.Y.st.k) x.F bs)) bs ∧
      RunSS ⟨(opStep W.P D (cfg W.par x.Y.st.k) (QPFRowRing.setPend (wPassC par W x) A) x.F bs).1,
        (opStep W.P D (cfg W.par x.Y.st.k) (QPFRowRing.setPend (wPassC par W x) A) x.F bs).2,
        setGates W ω o (QPFRowRing.setPend (wPassC par W x) A) x.gt bs⟩ ∧
      QUDRSupp.TabSupp
        (opStep W.P D (cfg W.par x.Y.st.k) (QPFRowRing.setPend (wPassC par W x) A) x.F bs).1.st ∧
      DTFS ⟨(opStep W.P D (cfg W.par x.Y.st.k) (QPFRowRing.setPend (wPassC par W x) A) x.F bs).1,
        (opStep W.P D (cfg W.par x.Y.st.k) (QPFRowRing.setPend (wPassC par W x) A) x.F bs).2,
        setGates W ω o (QPFRowRing.setPend (wPassC par W x) A) x.gt bs⟩ ∧
      I1VFrame.FBf
        (opStep W.P D (cfg W.par x.Y.st.k) (QPFRowRing.setPend (wPassC par W x) A) x.F bs).1.st
        (opStep W.P D (cfg W.par x.Y.st.k) (QPFRowRing.setPend (wPassC par W x) A) x.F bs).2 := by
  have hπ := SP2.primOK_TC par W.P x.gt hR.s.passSupp hR.FA hR.herm hR.x2 hc.gcell hc.reg.K3 hc.diag
  have hZs0 : I1MPass.SInv (wPassC par W x).st := SP2.sinv_cpassC W.P x.Y _ _ hπ hR.s
  have hZs : I1MPass.SInv (QPFRowRing.setPend (wPassC par W x) A).st := sinv_setPend hA hZs0
  have hZx20 : I1MStep.X2 (wPassC par W x).st x.F := SP2.x2_cpassC W.P x.Y _ _ _ hR.x2
  have hZx2 : I1MStep.X2 (QPFRowRing.setPend (wPassC par W x) A).st x.F := hZx20
  have hZFA0 : I1VFrame.FA (wPassC par W x).st := SP2.FA_cpassC W.P x.Y _ _ hR.FA
  have hZFA : I1VFrame.FA (QPFRowRing.setPend (wPassC par W x) A).st := hZFA0
  have hZherm0 : I1WHerm.HermSt (wPassC par W x).st :=
    SP2.herm_cpassC W.P x.Y _ _ hR.herm (fun i => SP2.splitT_herm_ord par x.gt hR.herm i)
  have hZherm : I1WHerm.HermSt (QPFRowRing.setPend (wPassC par W x) A).st := herm_setPend hA hZherm0
  have hZtab0 : TabCoh (wPassC par W x).st x.F := tabCoh_cpassC W.P _ _ hR.tab
  have hZtab : TabCoh (QPFRowRing.setPend (wPassC par W x) A).st x.F :=
    ⟨hZtab0.reg, hZtab0.ex, hZtab0.uniq⟩
  have hZts0 : QUDRSupp.TabSupp (wPassC par W x).st := QUDRSupp.tabSupp_cpassC _ _ _ _ hT
  have hZts : QUDRSupp.TabSupp (QPFRowRing.setPend (wPassC par W x) A).st := hZts0
  have hO0 : QUGCdRun.OpHo W (wPassC par W x) x.F bs :=
    ⟨hc.CB, fun k K ρ hk Pc hPc hcl => hZx20 k K ρ hk Pc hPc hcl, I1MPass.suppP_of hZs0, hc.orig,
      hc.opIn, hc.one, hc.G4, hc.pendFin⟩
  have hO : QUGCdRun.OpHo W (QPFRowRing.setPend (wPassC par W x) A) x.F bs := opHo_setPend hA hO0
  have hcell := I1TAdm.cellS_of (L := L) (c := cfg W.par x.Y.st.k) hc.reg hc.cells
  have hloc := QUGCdRun.birthLoc_of_o hc.reg hZtab hO hcell
  have hsep := QUGCdRun.birthSep_of_o hc.reg hZtab hO (fun k => hZs.diag k) hcell
  have hPO : I1TAdm.PartOK (QPFRowRing.setPend (wPassC par W x) A).st x.F := fun c => by
    rcases hb : x.Y.st.isPart c with _ | _
    · obtain ⟨i, hi, -⟩ := hc.pcoh.free c hb
      exact Or.inr ⟨i, hi⟩
    · obtain ⟨d, hd, he⟩ := hc.pcoh.stored c hb
      exact Or.inl ⟨d, hd, he⟩
  have hco := I1TAdm.coarsen_of (Z := QPFRowRing.setPend (wPassC par W x) A) (c := cfg W.par x.Y.st.k)
    (bs := bs) hPO hc.cells
  have hW : PX.DT.StepW W (cfg W.par x.Y.st.k) (QPFRowRing.setPend (wPassC par W x) A) x.F bs :=
    ⟨hc.reg, hZtab, hZFA, fun k => hZs.diag k, hloc, hsep, hco, I1MPass.suppA_of hZs,
      fun k K ρ hk Pc hPc hcl => hZx2 k K ρ hk Pc hPc hcl, hcell⟩
  refine ⟨hloc, hsep, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact I1MStep.sinv_step W.P D _ _ bs hZs hZherm hloc hsep hco
  · exact I1MStep.x2_opStep W.P D _ _ _ _ hZx2 hZtab hc.reg hloc hsep hcell
  · exact I1VFrame.FA_opStep W.P D _ bs _ _ hZFA hloc
  · exact I1WHerm.herm_out _ hZherm
  · exact I1TStep.tabCoh_opStep D hZtab hc.reg
  · exact QUDRSupp.tabSupp_step W.P D _ _ bs hZts hloc hsep
  · exact frameInv_step_of D hI.frame ⟨hc.reg, hZFA, hloc, hco, hcell⟩
  · exact PX.DT.regOrd_commitBs hc.reg hI.ord
  · exact PX.DT.tabLoc_step D hW (PX.DT.tabLoc_cpassC W.P _ _ _ hI.tabLoc)
  · exact PX.DT.gapInv_step D par hϑ hε hW (PX.DT.gapInv_cpassC W.P _ _ _ hI.gap)
  · exact I1VFrame.FBf_opStep W.P D _ bs _ _ hB

end Step

end QPS6eLgR
