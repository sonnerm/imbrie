import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1FRun
import imbrie.I1TStep
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QULpDT
import imbrie.QUGCdReg2

/-! # QULpDiag · the clause `diag` of QUGCd's `ClockLoc` is a THEOREM along any completed run (worker QULp)

Round of 2026-12-07 21:00, item 3, row `QULp`; log `QU_LP_log.md` §1.

QUGCd's `QUGCdRun.ClockLoc` (the per-clock clauses of `LocRunHyp`) contains `diag`: the corrected split of
every ordinary record is diagonal in the working frame (GF's `SP2.diagC`). QUGCd left it open on the
local run ("GF proves it only through its joint induction under `AdmC`"). GF's joint induction reads
`AdmC` only through T5's `OpH`, i.e. through (BL), (BS) and the supports; QUGCd's `h1_succ` gives those
from the OTHER clauses of `ClockLoc`, and `QULpDT.dtf_succ` carries DT's frame clauses from them. DT2
(`DT.diagAll_of`) at a clock reads only DT's frame clauses, the support invariant (F-c, W12), the
register's disjoint cores and (F-b): so `diag` follows at every clock, by one joint induction.

* `ClockLocND` (= `ClockLoc` without `diag`), `clockLoc_of_nd` (`diag` from DT2 at the clock),
  **`joint_wRunC`** (support invariant, `TabSupp` and DT's frame clauses at every clock `≤ N` from the
  support start and `ClockLocND` at the clocks `< N`), **`clockLoc_of_ndAll`** (`ClockLoc` at every clock
  `< N`), **`locRunHyp_of_nd`**: QUGCd's `LocRunHyp` from the support start and `ClockLocND` only. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QULp

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun I1FRun I1TStep PX.FC PX.GF

variable {L : ℕ}

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **QUGCd's `ClockLoc` without the clause `diag`.** -/
structure ClockLocND (j : ℕ) : Prop where
  reg : ClockH (wRunC par W D ω o Y0 F0 H j).F (birthsAt H j)
  cells : (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
    (birthsAt H j)).cells.Pairwise (fun c c' => ¬ c.Meets c')
  pcoh : PCoh (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F
  gcell : ∀ Pc ∈ (wRunC par W D ω o Y0 F0 H j).F.cores, (clip L Pc.iv).Nonempty →
    ∃ c, clip L Pc.guard ⊆ (wRunC par W D ω o Y0 F0 H j).Y.st.part.cell c
  CB : ∀ q ∈ birthsAt H j, q.1.Sub q.2.1
  orig : ∀ q, ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).ori q).I.Nonempty
  opIn : ∀ (τ : TIx L (birthsAt H j)) (i : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.aIdx),
    AsgAtom (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tB τ) i →
    ¬ ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.atom i).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ))
      ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.atom i).op
  one : ∀ (τ τ' : TIx L (birthsAt H j)) (i : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.aIdx),
    AsgAtom (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tB τ) i →
    AsgAtom (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tB τ') i →
    ¬ ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.atom i).IsTable → τ = τ'
  G4 : ∀ (τ : TIx L (birthsAt H j)) (q : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.idx),
    AsgPend W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tC τ) q →
    (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.part.phys
      ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).base ⊆ clip L (tB τ)
  pendFin : ∀ τ : TIx L (birthsAt H j),
    {q | AsgPend W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j)) (tC τ) q ∧
      ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.pend.entry q).op ≠ 0}.Finite

variable {par W D ω o Y0 F0 H}

/-- **`diag` at a clock from DT2**: DT's frame clauses, the support invariant ((F-c), W12), the register's
disjoint cores and (F-b) at the clock give the diagonal split (`DT.diagAll_of`, `gd_diag_of_diagAll`). -/
theorem clockLoc_of_nd {j : ℕ} (hR : SP2.RunSC par W D ω o Y0 F0 H j) (hD : DTF par W D ω o Y0 F0 H j)
    (hB : I1VFrame.FBf (wRunC par W D ω o Y0 F0 H j).Y.st (wRunC par W D ω o Y0 F0 H j).F)
    (hc : ClockLocND par W D ω o Y0 F0 H j) : QUGCdRun.ClockLoc par W D ω o Y0 F0 H j :=
  ⟨hc.reg, hc.cells, hc.pcoh, hc.gcell,
    PX.DT.gd_diag_of_diagAll (PX.DT.diagAll_of par hD.frame hc.reg.regDisj hD.ord hB
      (fun k => hR.s.diag k) hR.herm hD.tabLoc hD.gap),
    hc.CB, hc.orig, hc.opIn, hc.one, hc.G4, hc.pendFin⟩

/-- **The joint induction without `diag`**: the support invariant, `TabSupp` and DT's frame clauses at every
clock `≤ N`, from the support start, singleton cells at the start, the empty register, (F-b) at the start
and `ClockLocND` at the clocks `< N`. -/
theorem joint_wRunC (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (N : ℕ)
    (hc : ∀ j < N, ClockLocND par W D ω o Y0 F0 H j) :
    ∀ j ≤ N, (SP2.RunSC par W D ω o Y0 F0 H j ∧
      QUDRSupp.TabSupp (wRunC par W D ω o Y0 F0 H j).Y.st) ∧ DTF par W D ω o Y0 F0 H j := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨QUGCdRun.h1_zero h0 hc0, dtf_zero h0.FA hsingle hc0⟩
  | succ j ih =>
    intro hj
    obtain ⟨⟨hR, hT⟩, hD⟩ := ih (by omega)
    have hcl := clockLoc_of_nd hR hD (PX.DT.wRunC_FBf par W D ω o Y0 F0 H hB0 j) (hc j (by omega))
    obtain ⟨-, -, h1, h2⟩ := QUGCdRun.h1_succ hR hT hcl
    exact ⟨⟨h1, h2⟩, dtf_succ hϑ hε hD hR hT hcl⟩

/-- **QUGCd's `ClockLoc` at every clock `< N` from `ClockLocND`** (the clause `diag` is a theorem). -/
theorem clockLoc_of_ndAll (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε) (h0 : StartS Y0)
    (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (N : ℕ)
    (hc : ∀ j < N, ClockLocND par W D ω o Y0 F0 H j) :
    ∀ j < N, QUGCdRun.ClockLoc par W D ω o Y0 F0 H j := by
  intro j hj
  obtain ⟨⟨hR, -⟩, hD⟩ := joint_wRunC hϑ hε h0 hsingle hc0 hB0 N hc j hj.le
  exact clockLoc_of_nd hR hD (PX.DT.wRunC_FBf par W D ω o Y0 F0 H hB0 j) (hc j hj)

end Run

/-! ## The local run: `LocRunHyp` without `diag` -/

section Local
open QPRun QPT1Def QPT1Price QPRLT1
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **QUGCd's `LocRunHyp` from the support start and `ClockLocND`** (the clause `diag` of every clock is
derived), at every input `x`, every rule `D`, given `0 ≤ ε`. -/
theorem locRunHyp_of_nd {L : ℕ} {e : CD.Key} {r : RowKey} {D : Diag L} {x : coords e → ℝ}
    (hε : 0 ≤ (F.P γ).ε)
    (h0 : StartS (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)))
    (hc : ∀ j < jOf F.par e, ClockLocND par' (WT F par' γ (ofBox e x)) D (ofBox e x) 0
      (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) I1Geom.reg0
      (decH r.1) j) :
    QUGCdRun.LocRunHyp F par' γ L e r D x :=
  ⟨h0, clockLoc_of_ndAll rfl hε h0 (fun c => ⟨c, Partition.single_cell c⟩) rfl
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) (jOf F.par e) hc⟩

end Local

/-! ## At a row witness: `LocRunHyp` from the start and the five operator/roster clauses -/

section Wit
open QPRun QPT1Def QPT1Price QPRLT1
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- **The clauses of QUGCd's `ClockLoc` that are neither register clauses nor `diag`**, at clock `t` of the
local run (input `x`, rule `D`): `orig`, `opIn` ((A2) in operator form), `one`, `G4`, `pendFin`, in the
exact types of `QUGCdReg2.clockLoc_of_wit`. -/
structure ClockOp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (D : Diag L) (x : coords e → ℝ) (t : ℕ) : Prop where
  orig : ∀ q, ((QUGCdStmt.passD F par' γ L e r D x t).ori q).I.Nonempty
  opIn : ∀ (τ : TIx L (birthsAt (decH r.1) t)) (i : (QUGCdStmt.passD F par' γ L e r D x t).st.aIdx),
    AsgAtom (QUGCdStmt.passD F par' γ L e r D x t) (tB τ) i →
    ¬ ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).op
  one : ∀ (τ τ' : TIx L (birthsAt (decH r.1) t)) (i : (QUGCdStmt.passD F par' γ L e r D x t).st.aIdx),
    AsgAtom (QUGCdStmt.passD F par' γ L e r D x t) (tB τ) i →
    AsgAtom (QUGCdStmt.passD F par' γ L e r D x t) (tB τ') i →
    ¬ ((QUGCdStmt.passD F par' γ L e r D x t).st.atom i).IsTable → τ = τ'
  G4 : ∀ (τ : TIx L (birthsAt (decH r.1) t)) (q : (QUGCdStmt.passD F par' γ L e r D x t).st.pend.idx),
    AsgPend (F.Pr γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x t) (tC τ) q →
    (QUGCdStmt.passD F par' γ L e r D x t).st.part.phys
      ((QUGCdStmt.passD F par' γ L e r D x t).st.pend.entry q).base ⊆ clip L (tB τ)
  pendFin : ∀ τ : TIx L (birthsAt (decH r.1) t),
    {q | AsgPend (F.Pr γ (ofBox e x)) (QUGCdStmt.passD F par' γ L e r D x t) (tC τ) q ∧
      ((QUGCdStmt.passD F par' γ L e r D x t).st.pend.entry q).op ≠ 0}.Finite

/-- **QUGCd's `LocRunHyp` at a row witness from the support start and `ClockOp` at the clocks `< jOf`**: the
register clauses are QUGCd's theorems (`QUGCdReg`, `QUGCdReg2`), and `diag` is derived (`joint_wRunC`). -/
theorem locRunHyp_of_wit {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (hJ : jOf F.par e ≤ j + 1) (D : Diag L) (x : coords e → ℝ)
    (h0 : StartS (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)))
    (hc : ∀ t < jOf F.par e, ClockOp F par' γ L e r D x t) :
    QUGCdRun.LocRunHyp F par' γ L e r D x :=
  locRunHyp_of_nd hL.valid.ε_pos.le h0 fun t ht =>
    ⟨QUGCdReg.reg_runLD hW D x (by omega), QUGCdReg.cells_runLD hW D x (by omega),
      QUGCdReg2.pcoh_runLD hW D x t (by omega), QUGCdReg2.gcell_runLD hW D x (by omega),
      QUGCdReg.cb_runLD hW t, (hc t ht).orig, (hc t ht).opIn, (hc t ht).one, (hc t ht).G4,
      (hc t ht).pendFin⟩

end Wit

end QULp
