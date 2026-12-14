import imbrie.QULfVal
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPRLT1
import imbrie.QLRun
import imbrie.QUGSepF3

/-! # QULfAsm · the completed side of `QPLR.CClock`, assembled (worker QULf; log `QU_LF_log.md` §5)

* `CClockC` (the fields of `QPLR.CClock` at clock `j` that read the completed run: `pass.lg`,
  `pass.nearC`, the completed clauses of `pass.val`, `interC`), `CClockFm` (the formal-side fields:
  `pass.nearF`, `val.asup'`, `val.clos'`, `interF`), **`cclock_of`** (`QPLR.CClock` from both and RLV's
  `StepSt2`), `cclockF_of` (`QUGSep.CClockF` from both and the formal state's `AsgSt`);
* **`cclockC_runT`**: `CClockC` at every clock of the witness's completed run, from `LegalRunHyp`, the
  row witness, the box families (`Km k ⊆ Kg k ⊆ K k`, `Kg` decreasing with the gate margin
  `GateMarginF`) and ONE per-clock input, the reach `AllClos (Km k) (Kg k)` of the completed state;
* `WitClockRest` (what is left of the witness's clock: the reach, the formal side, the formal state's
  `AsgSt`), **`cRunCF_wit`**: `QUGSep.CRunCF` of the witness's run from it;
* `T1RunsLf` (= `QUGSep.T1RunsW` with the witness's run replaced by `WitClockRest`, the box inclusions,
  the intermediate family `Kg` and its gate margin), `T1RunsLf.toT1RunsW`, `T1LocLf`, `Remaining3Lf`,
  **`qaStatement_of_remaining3Lf`**.

The gate margin sits on `Kg`, between `Km` and `K`, not on `K`: `QPLR.PrinRest` puts the principal in
the outer box `K j`, and a birth of the clock just before the principal may have its guard reach
`⌊G a_j⌋` sites past its box edge, which lies only `3 a_j − 2` sites outside the principal's context
(log §2). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULfAsm

open ImbrieModel PX PX.PW PX.RS I1WRun PX.FC QPRun QPT1Def QPRLT1 QLRun

variable {L : ℕ}

/-! ## 1. The two halves of a clock -/

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The completed-side fields of `QPLR.CClock` at clock `j`.** -/
structure CClockC (K Km : ℕ → Finset (Fin L)) (j : ℕ) : Prop where
  lg : LocEq (Km j) (wPassC par W (wRunC par W D ω o Y0 F0 H j))
    (I1JPass.gpassF W.P (wRunC par W D ω o Y0 F0 H j).Y)
  nearC : I1RPPass.NearOK W.P (Km j) (K j) (wRunC par W D ω o Y0 F0 H j).Y
  val : QULfVal.ValC W.P (Km j) (K j) (wRunC par W D ω o Y0 F0 H j).Y (QPLR.fZ W D Y0 F0 H j)
  interC : I1RLRun.InterOK (wPassC par W (wRunC par W D ω o Y0 F0 H j))

/-- **The formal-side fields of `QPLR.CClock` at clock `j`** (besides `step`). -/
structure CClockFm (K Km : ℕ → Finset (Fin L)) (j : ℕ) : Prop where
  nearF : I1RPPass.NearOK W.P (Km j) (K j) (QPLR.fZ W D Y0 F0 H j)
  asupF : ∀ a, MFI.SupportedOn ((QPLR.fZ W D Y0 F0 H j).st.part.phys ((QPLR.fZ W D Y0 F0 H j).st.atom a).book)
    ((QPLR.fZ W D Y0 F0 H j).st.atom a).op
  closF : QLShell.AllClos (Km j) (K j) (QPLR.fZ W D Y0 F0 H j)
  interF : I1RLRun.InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j))

variable {par W D ω o Y0 F0 H}

/-- **`QPLR.CClock` from its completed side, its formal side and RLV's `StepSt2`.** -/
theorem cclock_of {K Km : ℕ → Finset (Fin L)} {j : ℕ} (hc : CClockC par W D ω o Y0 F0 H K Km j)
    (hf : CClockFm W D Y0 F0 H K Km j)
    (hst : QPRLV2.StepSt2 W.P W.P (wPassC par W (wRunC par W D ω o Y0 F0 H j))
      (I1JPass.gpassF W.P (QPLR.fZ W D Y0 F0 H j)) (H.trips j) (H.trips j)
      (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1))
      (FH.fRegFrom (FH.FPar.ofReg W.par).a (FH.Reg.cc F0) H (j + 1)) (K (j + 1)) (Km j)) :
    QPLR.CClock par W D ω o Y0 F0 H K Km j :=
  ⟨⟨hc.lg, hc.nearC, hf.nearF, QULfVal.valSt_of hc.val hf.asupF hf.closF⟩, hc.interC, hf.interF, hst⟩

/-- **`QUGSep.CClockF` from the completed side, the formal side and the formal state's `AsgSt`.** -/
theorem cclockF_of {K Km : ℕ → Finset (Fin L)} {j : ℕ}
    (hc : CClockC par W D ω o Y0 I1Geom.reg0 H K Km j) (hf : CClockFm W D Y0 I1Geom.reg0 H K Km j)
    (hst : QUGSep.AsgSt W.P (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H j)) (H.trips j)) :
    QUGSep.CClockF par W D ω o Y0 H K Km j :=
  ⟨⟨hc.lg, hc.nearC, hf.nearF, QULfVal.valSt_of hc.val hf.asupF hf.closF⟩, hc.interC, hf.interF, hst⟩

end Run

/-! ## 2. The completed side along the witness's run -/

section Wit
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {e : CD.Key} {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

theorem allClos_mono {Y : GState L} {S K K' : Finset (Fin L)} (h : QLShell.AllClos S K Y)
    (hK : K ⊆ K') : QLShell.AllClos S K' Y :=
  fun a ha => (h a ha).trans hK

/-- **The completed side of `QPLR.CClock` at every clock of the witness's completed run**: from
`LegalRunHyp`, the row witness, box families `Km k ⊆ Kg k ⊆ K k` with `Kg` decreasing and the gate
margin on `Kg`, and the reach `AllClos (Km k) (Kg k)` of the completed state at the clock. -/
theorem cclockC_runT (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) {K Kg Km : ℕ → Finset (Fin L)} (hmg : ∀ k, Km k ⊆ Kg k)
    (hgK : ∀ k, Kg k ⊆ K k) (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hm : QULfGate.GateMarginF F γ L e Kg)
    (k : ℕ) (hcl : QLShell.AllClos (Km k) (Kg k) (runT F par' γ L ω μ H k).Y) :
    CClockC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H K Km k :=
  have hclK := allClos_mono hcl (hgK k)
  ⟨QULfRun.lg_runT hL hW hmg hg1 hm k hcl, QULfVal.nearC_runT hL hW k hclK,
    QULfVal.valC_runT hL hW k hclK, QULfVal.interC_runT hL hW k⟩

/-- **What is left of the witness's clock `k`** once its completed side is proved: the reach of the
completed state (through the intermediate box `Kg k`), the formal side (`nearF`, `asup'`, `clos'`,
`interF`), and the formal state's `AsgSt` (worker `QULe`). -/
structure WitClockRest (par' : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (Y0 : GState L)
    (H : I1Hist.Hist) (K Kg Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  reach : QLShell.AllClos (Km k) (Kg k) (wRunC par' W D ω 0 Y0 I1Geom.reg0 H k).Y
  formal : CClockFm W D Y0 I1Geom.reg0 H K Km k
  st' : QUGSep.AsgSt W.P (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) (H.trips k)

/-- **`QUGSep.CRunCF` of the witness's run** (the field `w` of `QUGSep.T1RunsW`) from the box
families, the gate margin on `Kg`, and `WitClockRest` at the clocks `< N`. -/
theorem cRunCF_wit (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hW : RowWit F par' γ L e r ω H μ j) {K Kg Km : ℕ → Finset (Fin L)} (hmg : ∀ k, Km k ⊆ Kg k)
    (hgK : ∀ k, Kg k ⊆ K k) (hg1 : ∀ k, Kg (k + 1) ⊆ Kg k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : QULfGate.GateMarginF F γ L e Kg) {N : ℕ}
    (hr : ∀ k < N, WitClockRest par' (WT F par' γ ω) (F.D L) ω
      (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H K Kg Km k) :
    QUGSep.CRunCF par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      H K Km N :=
  ⟨fun k => (hmg k).trans (hgK k), hKm1, fun k hk =>
    cclockF_of (cclockC_runT hL hW hmg hgK hg1 hm k (hr k hk).reach) (hr k hk).formal (hr k hk).st'⟩

end Wit

/-! ## 3. `QUGSep.T1RunsW` with the witness's completed side discharged -/

/-- **`QUGSep.T1RunsW` with the witness's run replaced by its remainder**: the box inclusions
`Km ⊆ Kg ⊆ K`, `K (k+1) ⊆ Km k`, `Kg` decreasing with the gate margin (conditions on the families, as
`margin`), `WitClockRest` at every clock of every witness; `l`, `iv`, `mid`, `margin` as in
`T1RunsW`. -/
structure T1RunsLf (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Kg Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  mg : ∀ L e j k, Km L e j k ⊆ Kg L e j k
  gK : ∀ L e j k, Kg L e j k ⊆ K L e j k
  g1 : ∀ L e j k, Kg L e j (k + 1) ⊆ Kg L e j k
  Km1 : ∀ L e j k, K L e j (k + 1) ⊆ Km L e j k
  gmargin : ∀ L e j, QULfGate.GateMarginF F γ L e (Kg L e j)
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    WitClockRest par' (WT F par' γ ω) (F.D L) ω (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (K L e j) (Kg L e j) (Km L e j) k
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j →
    QUGSep.CRunCG par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) (j + 1)
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
    LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  margin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QUGSep.Margin (K L e j (k + 1)) (Km L e j k) (QUGSep.gk F.par k)

theorem T1RunsLf.toT1RunsW {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {K Kg Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)} (h : T1RunsLf F par' γ K Kg Km) :
    QUGSep.T1RunsW F par' γ K Km :=
  ⟨fun L e r ω H μ j hW => cRunCF_wit hL hW (h.mg L e j) (h.gK L e j) (h.g1 L e j) (h.Km1 L e j)
      (h.gmargin L e j) (h.w L e r ω H μ j hW),
    h.l, h.iv, h.mid, h.margin⟩

/-- **`QPLR.T1Loc` with `T1RunsLf`.** -/
def T1LocLf (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∃ K Kg Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L),
    T1RunsLf F par' γ K Kg Km ∧ QPLR.PrinRest F par' γ (fun L e j => K L e j j) ∧
      QPLR.GateRest F par' γ Km

/-- **`QPLR.Remaining3L` with `t1loc` replaced by `T1LocLf`.** -/
structure Remaining3Lf (P : DisorderLaw) (q : QXFinal3.Par) : Prop where
  S_pos : 0 < q.S
  bx : ∀ γ, (QXFinal3.F3 P q).InRange γ →
    QPBX.BXTheorem (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ (QXFinal3.cBX q)
  t2loc : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPLR.T2Loc (QXFinal3.T3 P q) (QXFinal3.F3 P q) γ
  iso : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPCI.Reg.IsoHyp (QXFinal3.F3 P q) γ
  t1locLf : ∀ γ, (QXFinal3.F3 P q).InRange γ → T1LocLf (QXFinal3.F3 P q) q.par1 γ
  meas : ∀ γ, (QXFinal3.F3 P q).InRange γ → QXFinal3.Meas'' (QXFinal3.F3 P q) q.par1 γ
  dr : ∀ γ, (QXFinal3.F3 P q).InRange γ → QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1

theorem Remaining3Lf.toRemaining3LW {P : DisorderLaw} {q : QXFinal3.Par} (h : Remaining3Lf P q) :
    QUGSep.Remaining3LW P q := by
  refine ⟨h.S_pos, h.bx, h.t2loc, h.iso, fun γ hγ => ?_, h.meas, h.dr⟩
  obtain ⟨K, Kg, Km, hr, hp, hg⟩ := h.t1locLf γ hγ
  exact ⟨K, Km, hr.toT1RunsW (QXFinal.legal_X P.densityBound hγ), hp, hg⟩

/-- **`QAStatement P` from `Remaining3Lf`.** -/
theorem qaStatement_of_remaining3Lf (P : DisorderLaw) {q : QXFinal3.Par} (h : Remaining3Lf P q) :
    ImbrieModel.QAStatement P :=
  QUGSep.qaStatement_of_remaining3LW P h.toRemaining3LW

end QULfAsm
