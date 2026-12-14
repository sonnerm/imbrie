import imbrie.QPS6eLgRSt
import imbrie.QULpDiag
import imbrie.QULpDiam
import imbrie.QPS6eRunZ
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1TCover
import imbrie.I1TStep

/-! # QPS6eLgRRun · `QULfRun.StInv` at every clock of the filtered run, for every `ZeroFilter` (roadmap S6e)

Task 1, run level (log `QP_S6ELGR_log.md`). Port of `QUGCdRun.h1_wRunC`, `QULp.dtf_wRunC`, `DT.wRunC_FBf`,
`QULp.frameRes_wRunC` and the assembly of `QULp.stInv_loc` to `QPS6eIv.runF` at any skeleton zero-filter
(`QPS6eRun.ZeroFilter`).

* **`h1_runF`**: the support invariant (`RunSS`), `TabSupp`, DT's frame clauses (`DTFS`) and (F-b) at every clock
  `≤ N` of the filtered run, from the support start, singleton cells, empty register, (F-b) at the start, and
  `ClockLocS` at the clocks `< N` (exactly `QUGCdRun.ClockLoc`'s clauses, read at the filtered run's states).
* **`stInv_runF`**: `QULfRun.StInv (runF k)` from the same, the register clauses `ClockH` and guards-in-cells at
  clock `k`, and `Book`. `book_runF`: `Book` from the UNFILTERED formal run's `Book` (roster identity
  `QPS6eRun.sameRoster_runF`). `clockH_runF`, `cells_runF`: the register clauses of `runF` are those of `wRunC`.
* **`stInv_wRunC`** (identity filter): the same for the unfiltered completed run `wRunC` (route C's `frun`) with
  QUGCd's `ClockLoc` (witness of non-vacuity: the hypotheses are QULp's). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QPS6eLgR

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun I1TCover I1TStep PX.FC PX.GF

variable {L : ℕ}

section Run
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist} {fl : ℕ → GState L → GState L}

/-- **One clock of the filtered run, filter unfolded**: `runF (j+1)` is the step at `setPend (wPassC x) A`. -/
theorem runF_succ_set (j : ℕ) (A : (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j)).st.pend.idx → Op L)
    (he : fl j (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j)) =
      QPFRowRing.setPend (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j)) A) :
    QPS6eIv.runF par W D ω o Y0 F0 H fl (j + 1) =
      ⟨(opStep W.P D (cfg W.par (QPS6eIv.runF par W D ω o Y0 F0 H fl j).Y.st.k)
          (QPFRowRing.setPend (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j)) A)
          (QPS6eIv.runF par W D ω o Y0 F0 H fl j).F (birthsAt H j)).1,
        (opStep W.P D (cfg W.par (QPS6eIv.runF par W D ω o Y0 F0 H fl j).Y.st.k)
          (QPFRowRing.setPend (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j)) A)
          (QPS6eIv.runF par W D ω o Y0 F0 H fl j).F (birthsAt H j)).2,
        setGates W ω o (QPFRowRing.setPend (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j)) A)
          (QPS6eIv.runF par W D ω o Y0 F0 H fl j).gt (birthsAt H j)⟩ := by
  rw [QPS6eIv.runF_succ]
  simp only [QPS6eIv.zS]
  rw [he]

/-- **The support invariant, `TabSupp`, DT's frame clauses and (F-b) at every clock `≤ N` of the filtered run**
(port of `QUGCdRun.h1_wRunC`, `QULp.dtf_wRunC`, `DT.wRunC_FBf`), any skeleton zero-filter. -/
theorem h1_runF (hfl : QPS6eRun.ZeroFilter fl) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (N : ℕ)
    (hc : ∀ j < N, ClockLocS par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j) (birthsAt H j)) :
    ∀ j ≤ N, RunSS (QPS6eIv.runF par W D ω o Y0 F0 H fl j) ∧
      QUDRSupp.TabSupp (QPS6eIv.runF par W D ω o Y0 F0 H fl j).Y.st ∧
      DTFS (QPS6eIv.runF par W D ω o Y0 F0 H fl j) ∧
      I1VFrame.FBf (QPS6eIv.runF par W D ω o Y0 F0 H fl j).Y.st (QPS6eIv.runF par W D ω o Y0 F0 H fl j).F := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨hR, hT⟩ := QUGCdRun.h1_zero (par := par) (W := W) (D := D) (ω := ω) (o := o) (H := H) h0 hc0
    have hI := QULp.dtf_zero (par := par) (W := W) (D := D) (ω := ω) (o := o) (H := H) h0.FA hsingle hc0
    exact ⟨(runSC_iff 0).1 hR, hT, (dtf_iff 0).1 hI, hB0⟩
  | succ j ih =>
    intro hj
    obtain ⟨hR, hT, hI, hB⟩ := ih (by omega)
    obtain ⟨A, hA, he⟩ := hfl j (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j))
    rw [runF_succ_set j A he]
    obtain ⟨-, -, h1, h2, h3, h4⟩ := stepS D ω o hϑ hε A hA hR hT (hc j (by omega)) hI hB
    exact ⟨h1, h2, h3, h4⟩

/-- The register of the filtered run is that of `wRunC`, so its register clauses are those of `wRunC`. -/
theorem clockH_runF (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ)
    (h : ClockH (wRunC par W D ω o Y0 F0 H k).F (birthsAt H k)) :
    ClockH (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F (birthsAt H k) := by
  rw [QPS6eIv.runF_F par W D ω o Y0 F0 H hfl.clock]
  exact h

/-- The cells after the commits of the filtered run are those of `wRunC`. -/
theorem cells_runF (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ)
    (h : (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H k).Y.st.k) (wRunC par W D ω o Y0 F0 H k).F
      (birthsAt H k)).cells.Pairwise (fun c c' => ¬ c.Meets c')) :
    (commitBs (cfg W.par (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.k)
      (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F (birthsAt H k)).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
  rw [QPS6eIv.runF_F par W D ω o Y0 F0 H hfl.clock, QPS6eIv.runF_clock par W D ω o Y0 F0 H hfl.clock,
    ← QPLR.wRunC_clock par W D ω o Y0 F0 H]
  exact h

/-- **`Book` of the filtered run from `Book` of the UNFILTERED formal run** (roster identity
`QPS6eRun.sameRoster_runF`; `Book` reads only the roster). -/
theorem book_runF (hfl : QPS6eRun.ZeroFilter fl) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (k : ℕ)
    (h : I1RPShell.Book (QPLR.fZ W D Y0 F0 H k)) :
    I1RPShell.Book (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y := by
  obtain ⟨e⟩ := (QPS6eRun.sameRoster_runF (par := par) (ω := ω) (o := o) hfl hk hs hP hgf k).1
  exact QULp.book_of_rIso e h

/-- Disjoint cores from (G1) of the register (the gates are not read). -/
theorem disj_of_regDisj {F : PP.Reg} (gt : PP.Iv → ℝ × ℝ) (h : RegDisj F) :
    (I1WPrim.coreUnits (L := L) F gt).Pairwise (fun c c' => Disjoint c.1 c'.1) := by
  unfold I1WPrim.coreUnits
  rw [List.pairwise_map]
  exact h.imp fun hm => I1UBirth.disjoint_clip hm

/-- **`QULfRun.StInv` at clock `k` of the filtered run, any skeleton zero-filter** (port of `QULp.stInv_loc`):
from the support start, singleton cells, empty register and (F-b) at the start, QUGCd's clock clauses
`ClockLocS` at the clocks `< k`, the register clauses `ClockH` and the guards in cells at clock `k`, and `Book`. -/
theorem stInv_runF (hfl : QPS6eRun.ZeroFilter fl) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (k : ℕ)
    (hc : ∀ j < k, ClockLocS par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j) (birthsAt H j))
    (hreg : ClockH (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F (birthsAt H k))
    (hg : ∀ Pc ∈ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.part.cell c)
    (hbook : I1RPShell.Book (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y) :
    QULfRun.StInv (QPS6eIv.runF par W D ω o Y0 F0 H fl k) := by
  obtain ⟨hR, -, hI, hB⟩ := h1_runF hfl hϑ hε h0 hsingle hc0 hB0 k hc k le_rfl
  exact ⟨PX.DT.frameRes_of hI.frame hreg.regDisj hI.ord hB (fun i => hR.s.diag i) hR.herm hI.tabLoc hI.gap,
    hR.FA, hI.tabLoc, hg, hreg.K3, disj_of_regDisj _ hreg.regDisj, hbook, fun i => (hR.s.ord i).1⟩

/-- **The record supports along the filtered run** (`StInv.osup`, i.e. `QPS6eLg.lg_of_osup`'s input): from the
support start and `ClockLocS` at the clocks `< k` alone. -/
theorem osup_runF (hfl : QPS6eRun.ZeroFilter fl) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (k : ℕ)
    (hc : ∀ j < k, ClockLocS par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j) (birthsAt H j)) (i) :
    MFI.SupportedOn ((QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.part.phys
      ((QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.ord.entry i).book)
      ((QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.ord.entry i).op :=
  ((h1_runF hfl hϑ hε h0 hsingle hc0 hB0 k hc k le_rfl).1.s.ord i).1

end Run

/-! ## The identity filter: the unfiltered completed run (route C's `frun`) -/

section Id
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

theorem runF_id_eq (j : ℕ) :
    QPS6eIv.runF par W D ω o Y0 F0 H (fun _ => id) j = wRunC par W D ω o Y0 F0 H j := by
  show QPFRowRing.wRunF par W _ _ ω o (fun _ => id) Y0 F0 H j = _
  rw [QPFRowRing.wRunF_id, QUO2aRun.wRunR_own]

/-- **`QULfRun.StInv` along the UNFILTERED completed run** (`wRunC`; route C's class run `frun` is `wRunC` at the
class sample): the identity-filter instance of `stInv_runF`, with QUGCd's `ClockLoc` at the clocks `< k`.
This is the missing `StInv` along `frun` named in `QP_S6ELG_log.md` (Open 1), under the same per-clock clauses
as QULp's local run. -/
theorem stInv_wRunC (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (k : ℕ)
    (hc : ∀ j < k, QUGCdRun.ClockLoc par W D ω o Y0 F0 H j)
    (hreg : ClockH (wRunC par W D ω o Y0 F0 H k).F (birthsAt H k))
    (hg : ∀ Pc ∈ (wRunC par W D ω o Y0 F0 H k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (wRunC par W D ω o Y0 F0 H k).Y.st.part.cell c)
    (hbook : I1RPShell.Book (wRunC par W D ω o Y0 F0 H k).Y) :
    QULfRun.StInv (wRunC par W D ω o Y0 F0 H k) := by
  have h := stInv_runF (fl := fun _ => id) QPS6eRun.zeroFilter_id hϑ hε h0 hsingle hc0 hB0 k
    (fun j hj => by rw [runF_id_eq j]; exact (clockLoc_iff j).1 (hc j hj))
    (by rw [runF_id_eq k]; exact hreg) (by rw [runF_id_eq k]; exact hg) (by rw [runF_id_eq k]; exact hbook)
  rw [runF_id_eq k] at h
  exact h

end Id

/-! ## Without the clause `diag` (port of `QULpDiag`): the per-clock residual reads no gate -/

/-- **`ClockLocS` without `diag`** (`QULp.ClockLocND` at a state). -/
structure ClockLocNDS (par : I1FRun.Params) (W : WPar) (x : WSt L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) :
    Prop where
  reg : ClockH x.F bs
  cells : (commitBs (cfg W.par x.Y.st.k) x.F bs).cells.Pairwise (fun c c' => ¬ c.Meets c')
  pcoh : PCoh x.Y.st x.F
  gcell : ∀ Pc ∈ x.F.cores, (clip L Pc.iv).Nonempty → ∃ c, clip L Pc.guard ⊆ x.Y.st.part.cell c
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

theorem clockLocND_iff {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} (j : ℕ) :
    QULp.ClockLocND par W D ω o Y0 F0 H j ↔ ClockLocNDS par W (wRunC par W D ω o Y0 F0 H j) (birthsAt H j) :=
  ⟨fun h => ⟨h.reg, h.cells, h.pcoh, h.gcell, h.CB, h.orig, h.opIn, h.one, h.G4, h.pendFin⟩,
    fun h => ⟨h.reg, h.cells, h.pcoh, h.gcell, h.CB, h.orig, h.opIn, h.one, h.G4, h.pendFin⟩⟩

/-- **`diag` at a state from DT2** (`QULp.clockLoc_of_nd` at a state). -/
theorem clockLocS_of_nd {par : I1FRun.Params} {W : WPar} {x : WSt L} {bs : List (PP.Iv × PP.Iv × PP.Iv)}
    (hR : RunSS x) (hD : DTFS x) (hB : I1VFrame.FBf x.Y.st x.F) (hc : ClockLocNDS par W x bs) :
    ClockLocS par W x bs :=
  ⟨hc.reg, hc.cells, hc.pcoh, hc.gcell,
    PX.DT.gd_diag_of_diagAll (PX.DT.diagAll_of par hD.frame hc.reg.regDisj hD.ord hB
      (fun k => hR.s.diag k) hR.herm hD.tabLoc hD.gap),
    hc.CB, hc.orig, hc.opIn, hc.one, hc.G4, hc.pendFin⟩

section RunND
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist} {fl : ℕ → GState L → GState L}

/-- **The joint induction along the filtered run without `diag`** (port of `QULp.joint_wRunC`). -/
theorem h1_runF_nd (hfl : QPS6eRun.ZeroFilter fl) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (N : ℕ)
    (hc : ∀ j < N, ClockLocNDS par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j) (birthsAt H j)) :
    ∀ j ≤ N, RunSS (QPS6eIv.runF par W D ω o Y0 F0 H fl j) ∧
      QUDRSupp.TabSupp (QPS6eIv.runF par W D ω o Y0 F0 H fl j).Y.st ∧
      DTFS (QPS6eIv.runF par W D ω o Y0 F0 H fl j) ∧
      I1VFrame.FBf (QPS6eIv.runF par W D ω o Y0 F0 H fl j).Y.st (QPS6eIv.runF par W D ω o Y0 F0 H fl j).F := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨hR, hT⟩ := QUGCdRun.h1_zero (par := par) (W := W) (D := D) (ω := ω) (o := o) (H := H) h0 hc0
    have hI := QULp.dtf_zero (par := par) (W := W) (D := D) (ω := ω) (o := o) (H := H) h0.FA hsingle hc0
    exact ⟨(runSC_iff 0).1 hR, hT, (dtf_iff 0).1 hI, hB0⟩
  | succ j ih =>
    intro hj
    obtain ⟨hR, hT, hI, hB⟩ := ih (by omega)
    have hcl := clockLocS_of_nd hR hI hB (hc j (by omega))
    obtain ⟨A, hA, he⟩ := hfl j (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j))
    rw [runF_succ_set j A he]
    obtain ⟨-, -, h1, h2, h3, h4⟩ := stepS D ω o hϑ hε A hA hR hT hcl hI hB
    exact ⟨h1, h2, h3, h4⟩

/-- **`ClockLocS` (with `diag`) at every clock `< N` of the filtered run from `ClockLocNDS`.** -/
theorem clockLocS_runF (hfl : QPS6eRun.ZeroFilter fl) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (N : ℕ)
    (hc : ∀ j < N, ClockLocNDS par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j) (birthsAt H j)) :
    ∀ j < N, ClockLocS par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j) (birthsAt H j) := by
  intro j hj
  obtain ⟨hR, -, hI, hB⟩ := h1_runF_nd hfl hϑ hε h0 hsingle hc0 hB0 N hc j hj.le
  exact clockLocS_of_nd hR hI hB (hc j hj)

/-- **`QULfRun.StInv` at clock `k` of the filtered run from `ClockLocNDS` at the clocks `< k`** (no `diag`, so
no clause of the residual reads a gate or a split), `ClockH` and guards in cells at `k`, and `Book`. -/
theorem stInv_runF_nd (hfl : QPS6eRun.ZeroFilter fl) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (k : ℕ)
    (hc : ∀ j < k, ClockLocNDS par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j) (birthsAt H j))
    (hreg : ClockH (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F (birthsAt H k))
    (hg : ∀ Pc ∈ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.part.cell c)
    (hbook : I1RPShell.Book (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y) :
    QULfRun.StInv (QPS6eIv.runF par W D ω o Y0 F0 H fl k) :=
  stInv_runF hfl hϑ hε h0 hsingle hc0 hB0 k (clockLocS_runF hfl hϑ hε h0 hsingle hc0 hB0 k hc) hreg hg hbook

/-- **The partition of the filtered run is that of the unfiltered completed run** (both have the roster of the
formal run). -/
theorem part_runF (hfl : QPS6eRun.ZeroFilter fl) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (k : ℕ) :
    (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.part = (wRunC par W D ω o Y0 F0 H k).Y.st.part := by
  obtain ⟨e⟩ := (QPS6eRun.sameRoster_runF (par := par) (ω := ω) (o := o) hfl hk hs hP hgf k).1
  obtain ⟨e'⟩ := (QPS6eRun.sameRoster_runF (par := par) (ω := ω) (o := o) QPS6eRun.zeroFilter_id hk hs hP
    hgf k).1
  have h2 := I1QRel.RIso.part_eq e'
  rw [runF_id_eq] at h2
  rw [← I1QRel.RIso.part_eq e, h2]

/-- **Guards in cells along the filtered run from the unfiltered run** (same register, same partition). -/
theorem gcell_runF (hfl : QPS6eRun.ZeroFilter fl) (hk : Y0.st.k = 1)
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) (hP : W.P.Valid) (hgf : I1QPass.PendGF Y0.st) (k : ℕ)
    (h : ∀ Pc ∈ (wRunC par W D ω o Y0 F0 H k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (wRunC par W D ω o Y0 F0 H k).Y.st.part.cell c) :
    ∀ Pc ∈ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.part.cell c := by
  rw [part_runF hfl hk hs hP hgf k, QPS6eIv.runF_F par W D ω o Y0 F0 H hfl.clock]
  exact h

end RunND

end QPS6eLgR
