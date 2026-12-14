import imbrie.QULkDiam
import imbrie.QULkF3
import imbrie.QULeBB
import imbrie.QULfAsm
import imbrie.QULdR
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3

/-! # QULkAsm · the witness's clocks at the families with a gate margin, closed at `F3` (worker QULk)

Round of 2026-12-07 20:00; log `QU_LK_log.md` §3. At `F3`, the families `KT`, `KgT`, `KmT` of `QULkBox`
with pass increment `pF c_p` (`617 ≤ c_p`), guard bound `gk`, gate depth `gdT` (`QULkF3`):

* `reach_wit`: the reach `AllClos (Km k) (Kg k)` of the witness's completed state at every clock
  (`QULkDiam.allDiam_wit` and the reach margin `dKm − dKg = p`);
* `formal_wit`: QULf's formal side `QULfAsm.CClockFm` (`nearF` from LR's `MInv` and the diameter,
  `asup'` from QULe's `suppF_run`, `clos'` from the diameter and the pass margin, `interF` from QULe);
* `witRest`: QULf's `WitClockRest` (with QULe's `st'_wit`);
* **`w_F3`**: the field `w` of `QULdR.T1RunsDR` (QULb's repaired clock `CClockFR` at every clock
  `k ≤ j` of every row witness), at these families, from `LegalRunHyp` ALONE, at every `L` (also
  `L = 0`);
* `T1RunsKL` (`T1RunsDR` without `w` at these families), `PrinRestKF3` (QULd's `PrinRestD` plus the
  diameter of the LOCAL run at the principal's clock `j ≥ 1`), `t1LocWR_F3K` (`QULb.T1LocWR` at `F3`),
  `Remaining3LKR`, **`qaStatement_of_remaining3LKR`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULk

open ImbrieModel PX QPT1Def QPT1Price QPRLT1 QXFinal3

/-! ## 1. The witness's clocks at `F3` -/

section Wit
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {cp : ℕ}

/-- `AllDiam (c_p a_{k+1})` on the witness's formal and completed states, for `617 ≤ c_p`. -/
theorem allDiam_wit_cp (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (k : ℕ) :
    QLPass.AllDiam (QULd.pF cp k) (QPLR.fZ (WT (F3 P q) par' γ ω) ((F3 P q).D L)
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) I1Geom.reg0 H k) ∧
      QLPass.AllDiam (QULd.pF cp k) (runT (F3 P q) par' γ L ω μ H k).Y := by
  have h := allDiam_wit P q hL hW k
  have hm : 617 * QPConstEx.aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
  exact ⟨allDiam_mono h.1 hm, allDiam_mono h.2 hm⟩

/-- **The reach of the witness's completed state**: every atom whose booking meets `Km k` lies in
`Kg k` (the input `QULfAsm.WitClockRest.reach`). -/
theorem reach_wit (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (r0 : ℕ) (g gd : ℕ → ℕ) (k : ℕ) :
    QLShell.AllClos (KmT r0 (QULd.pF cp) g gd L e j k) (KgT r0 (QULd.pF cp) g gd L e j k)
      (runT (F3 P q) par' γ L ω μ H k).Y :=
  QLPass.allClos_of_diam (allDiam_wit_cp P q hcp hL hW k).2 (reachMargin r0 (QULd.pF cp) g gd L e j k)

/-- **QULf's formal side of the witness's clock** (`QULfAsm.CClockFm`: `nearF`, `asup'`, `clos'`,
`interF`) at every clock. -/
theorem formal_wit (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (r0 : ℕ) (g gd : ℕ → ℕ) (k : ℕ) :
    QULfAsm.CClockFm (WT (F3 P q) par' γ ω) ((F3 P q).D L)
      (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) I1Geom.reg0 H
      (KT r0 (QULd.pF cp) g gd L e j) (KmT r0 (QULd.pF cp) g gd L e j) k := by
  have hd := (allDiam_wit_cp P q hcp hL hW k).1
  have hA : PX.FH.Adm (PX.FH.FPar.ofReg (F3 P q).par) _ _ PX.FH.CC.empty H := hW.2.1
  have hM := (PX.LR.minv_run_core (lrParHyp_F3 P q γ hL ω) ((F3 P q).D L) μ ω 0 ((F3 P q).plus L)
    hA k).1
  have hI := QULe.interF_wit hL hW k
  refine ⟨?_, ?_, ?_, hI⟩
  · exact I1RPRun.NearOK.of hM.nearInv
      (I1RPRun.posClos_of_diam (posDiam_of_allDiam hd) (pass r0 (QULd.pF cp) g gd L e j k))
  · obtain ⟨hu, hA', hμ, -⟩ := hW
    obtain ⟨hY, hS, hP, -⟩ := QUDRSupp.hyp_pr hL hu
    have hμ' : SB.mask ((F3 P q).n γ) ω = μ := hμ
    subst hμ'
    have hs := QULe.suppF_run hA' hS hP (GF.startM_fstartY hY 0 L ((F3 P q).plus L))
      (GF.startS_fstartY hY 0 L ((F3 P q).plus L)) k
    exact QUDRSupp.atomSupp_of hs.1.s hs.1.ts
  · exact QLPass.allClos_of_diam hd (pass r0 (QULd.pF cp) g gd L e j k)

/-- **QULf's `WitClockRest` at every clock** (reach, formal side, QULe's `st'`). -/
theorem witRest (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3 P q) par' γ L e r ω H μ j) (r0 : ℕ) (g gd : ℕ → ℕ) (k : ℕ) :
    QULfAsm.WitClockRest par' (WT (F3 P q) par' γ ω) ((F3 P q).D L) ω
      (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
      (KT r0 (QULd.pF cp) g gd L e j) (KgT r0 (QULd.pF cp) g gd L e j)
      (KmT r0 (QULd.pF cp) g gd L e j) k :=
  ⟨reach_wit P q hcp hL hW r0 g gd k, formal_wit P q hcp hL hW r0 g gd k, QULe.st'_wit hL hW k⟩

/-- **The field `w` of `QULdR.T1RunsDR`, at the families with a gate margin, at `F3`**: QULb's
repaired clock `CClockFR` at every clock `k ≤ j` of every row witness, from `LegalRunHyp` alone.
It holds at every volume `L` (`L = 0` included), so it also serves a `0 < L` restatement. -/
theorem w_F3 (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) (r0 : ℕ) :
    ∀ L e r ω H μ j, RowWit (F3 P q) par' γ L e r ω H μ j → ∀ k < j + 1,
      QULb.CClockFR par' (WT (F3 P q) par' γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j)
        (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j) k := by
  intro L e r ω H μ j hW k hk
  have hc := QULfAsm.cRunCF_wit hL hW
    (KmT_sub_KgT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j)
    (KgT_sub_KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j)
    (KgT_succ_sub r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j)
    (KT_succ_sub_KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j)
    (gateMargin_F3 P q γ r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L e j) (N := j + 1)
    (fun k _ => witRest P q hcp hL hW r0 (QUGSep.gk (F3 P q).par) gdT k)
  exact (QULb.CRunCFR.of hc).clock k hk

/-- The witness's run as `QULb.CRunCFR` (the field `w` of `QULb.T1RunsWR`) at the families. -/
theorem wRun_F3 (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) (r0 : ℕ) :
    ∀ L e r ω H μ j, RowWit (F3 P q) par' γ L e r ω H μ j →
      QULb.CRunCFR par' (WT (F3 P q) par' γ ω) ((F3 P q).D L) ω 0
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) H
        (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j)
        (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT L e j) (j + 1) :=
  fun L e r ω H μ j hW =>
    ⟨KmT_sub_KT r0 _ _ gdT L e j, KT_succ_sub_KmT r0 _ _ gdT L e j,
      w_F3 P q hcp hL r0 L e r ω H μ j hW⟩

end Wit

/-! ## 2. What is left of Type I at these families -/

/-- **`QULdR.T1RunsDR` without `w` (proved: `w_F3`)**, at box families `K`, `Km`: the local run's clocks
`l` and RLV's `iv`, `mid` (texts of `T1RunsDR`). -/
structure T1RunsKL (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
    QLRun.LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QLRun.LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))

/-- **The non-box part of `PrinRest` at `F3`**: QULd's `PrinRestD` (start diameter `D0` of both runs,
EXB's `selFin`, `ctx`) and the diameter of the atoms of the LOCAL run at the principal's clock `j ≥ 1`
(the witness's run has it: `allDiam_wit`; on the local run it follows from `QULkDiam.allDiam_fRun` once
`decH r.1` is `FH.Adm` for some oracles, which RLV's `rl_values2` needs for `iv` anyway). -/
structure PrinRestKF3 (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (cp D0 : ℕ) : Prop where
  d : QULd.PrinRestD F par' γ D0
  diamL : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 1 ≤ j →
    QLPass.AllDiam (QULd.pF cp j) (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y

/-- `PrinRestK` at `F3` from `PrinRestKF3` (the witness's half of the diameter at `j ≥ 1` is
`allDiam_wit`). -/
theorem prinRestK_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} {cp D0 : ℕ} (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (R : PrinRestKF3 (F3 P q) par' γ cp D0) : PrinRestK (F3 P q) par' γ (DpT cp D0) := by
  refine ⟨?_, ?_, R.d.selFin, R.d.ctx⟩
  · intro L e r ω H μ j hW
    rcases j with _ | j
    · exact (R.d.diam0 L e r ω H μ hW).1
    · exact (allDiam_wit_cp P q hcp hL hW (j + 1)).2
  · intro L e r ω H μ j hW
    rcases j with _ | j
    · exact (R.d.diam0 L e r ω H μ hW).2
    · exact R.diamL L e r ω H μ (j + 1) hW (Nat.succ_pos j)

/-- **`QULb.T1LocWR` at `F3`** from the families of `QULkBox`, `T1RunsKL`, `PrinRestKF3`, QULd's
`GateRestD`, `LegalRunHyp` (`617 ≤ c_p ≤ 4000`, `r0 + D0 ≤ 481`). The witness's run is `w_F3`. -/
theorem t1LocWR_F3K (P : DisorderLaw) (q : Par) (γ : ℝ) {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    {cp r0 D0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 + D0 ≤ 481)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hT : T1RunsKL (F3 P q) q.par1 γ (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT)
      (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT))
    (R : PrinRestKF3 (F3 P q) q.par1 γ cp D0) (G : QULd.GateRestD (F3 P q) q.par1 γ) :
    QULb.T1LocWR (F3 P q) q.par1 γ :=
  ⟨KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT, KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT,
    ⟨wRun_F3 P q hcp hL r0,
      fun L e r ω H μ j hW => ⟨KmT_sub_KT r0 _ _ gdT L e j, KT_succ_sub_KmT r0 _ _ gdT L e j,
        hT.l L e r ω H μ j hW⟩,
      hT.iv, hT.mid, fun L e r ω H μ j _ k _ => margin r0 _ _ gdT L e j k⟩,
    prinRest_ofK hL (fun _ => rfl) (hN_F3 P.densityBound (QPConstEx.epsOf γ) hcp' hr0)
      (prinRestK_F3 P q hcp hL R),
    gateRest_ofK (hB_F3 P.densityBound (QPConstEx.epsOf γ) hcp' (by omega)) G⟩

/-- **`QULb.Remaining3LSR` with Type I at the families with a gate margin**: the witness's run is
proved (`w_F3`); left of Type I: `T1RunsKL` (`l`, `iv`, `mid`), `PrinRestKF3`, QULd's `GateRestD`.
Type II as in `QULdR.Remaining3LDR` (QULd's families `KT2`, `KmT2`). -/
structure Remaining3LKR (P : DisorderLaw) (q : Par) (cp r0 D0 : ℕ) : Prop where
  hcp : 617 ≤ cp
  hcp' : cp ≤ 4000
  hr0 : r0 + D0 ≤ 481
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  t1runs : ∀ γ, (F3 P q).InRange γ → T1RunsKL (F3 P q) q.par1 γ
    (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT) (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT)
  prin : ∀ γ, (F3 P q).InRange γ → PrinRestKF3 (F3 P q) q.par1 γ cp D0
  gate : ∀ γ, (F3 P q).InRange γ → QULd.GateRestD (F3 P q) q.par1 γ
  t2runs : ∀ γ, (F3 P q).InRange γ → QULd.T2RunsDR (T3 P q) (F3 P q) γ r0 (QULd.pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    QULd.RowRestD (T3 P q) (F3 P q) γ (QULd.pF cp) (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → QULd.TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LKR.toRemaining3LSR {P : DisorderLaw} {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LKR P q cp r0 D0) : QULb.Remaining3LSR P q :=
  ⟨h.S_pos, h.bx,
    fun γ hγ => QULd.t2LocGR_F3 P q γ h.hcp' (by have := h.hr0; omega) (h.t2runs γ hγ) (h.row γ hγ)
      (h.test γ hγ),
    h.iso,
    fun γ hγ => t1LocWR_F3K P q γ h.hcp h.hcp' h.hr0 (QXFinal.legal_X P.densityBound hγ) (h.t1runs γ hγ)
      (h.prin γ hγ) (h.gate γ hγ),
    h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LKR`.** -/
theorem qaStatement_of_remaining3LKR (P : DisorderLaw) {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LKR P q cp r0 D0) : ImbrieModel.QAStatement P :=
  QULb.qaStatement_of_remaining3LSR P h.toRemaining3LSR

end QULk

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULk
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX QPT1Def QPT1Price QPRLT1 QXFinal3
variable (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
  {Kc : Count.Consts} {cp : ℕ}

theorem allDiam_wit_cpg (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (k : ℕ) :
    QLPass.AllDiam (QULd.pF cp k) (QPLR.fZ (WT (F3g Crec P q) par' γ ω) ((F3g Crec P q).D L)
        (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)) I1Geom.reg0 H k) ∧
      QLPass.AllDiam (QULd.pF cp k) (runT (F3g Crec P q) par' γ L ω μ H k).Y := by
  have h := allDiam_witg P q hL hW k
  have hm : 617 * QPConstEx.aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
  exact ⟨allDiam_mono h.1 hm, allDiam_mono h.2 hm⟩

theorem reach_witg (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (r0 : ℕ) (g gd : ℕ → ℕ) (k : ℕ) :
    QLShell.AllClos (KmT r0 (QULd.pF cp) g gd L e j k) (KgT r0 (QULd.pF cp) g gd L e j k)
      (runT (F3g Crec P q) par' γ L ω μ H k).Y :=
  QLPass.allClos_of_diam (allDiam_wit_cpg P q hcp hL hW k).2 (reachMargin r0 (QULd.pF cp) g gd L e j k)

theorem formal_witg (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (r0 : ℕ) (g gd : ℕ → ℕ) (k : ℕ) :
    QULfAsm.CClockFm (WT (F3g Crec P q) par' γ ω) ((F3g Crec P q).D L)
      (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)) I1Geom.reg0 H
      (KT r0 (QULd.pF cp) g gd L e j) (KmT r0 (QULd.pF cp) g gd L e j) k := by
  have hd := (allDiam_wit_cpg P q hcp hL hW k).1
  have hA : PX.FH.Adm (PX.FH.FPar.ofReg (F3g Crec P q).par) _ _ PX.FH.CC.empty H := hW.2.1
  have hM := (PX.LR.minv_run_core (lrParHyp_F3g P q γ hL ω) ((F3g Crec P q).D L) μ ω 0 ((F3g Crec P q).plus L)
    hA k).1
  have hI := QULe.interF_wit hL hW k
  refine ⟨?_, ?_, ?_, hI⟩
  · exact I1RPRun.NearOK.of hM.nearInv
      (I1RPRun.posClos_of_diam (posDiam_of_allDiam hd) (pass r0 (QULd.pF cp) g gd L e j k))
  · obtain ⟨hu, hA', hμ, -⟩ := hW
    obtain ⟨hY, hS, hP, -⟩ := QUDRSupp.hyp_pr hL hu
    have hμ' : SB.mask ((F3g Crec P q).n γ) ω = μ := hμ
    subst hμ'
    have hs := QULe.suppF_run hA' hS hP (GF.startM_fstartY hY 0 L ((F3g Crec P q).plus L))
      (GF.startS_fstartY hY 0 L ((F3g Crec P q).plus L)) k
    exact QUDRSupp.atomSupp_of hs.1.s hs.1.ts
  · exact QLPass.allClos_of_diam hd (pass r0 (QULd.pF cp) g gd L e j k)

theorem witRestg (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit (F3g Crec P q) par' γ L e r ω H μ j) (r0 : ℕ) (g gd : ℕ → ℕ) (k : ℕ) :
    QULfAsm.WitClockRest par' (WT (F3g Crec P q) par' γ ω) ((F3g Crec P q).D L) ω
      (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)) H
      (KT r0 (QULd.pF cp) g gd L e j) (KgT r0 (QULd.pF cp) g gd L e j)
      (KmT r0 (QULd.pF cp) g gd L e j) k :=
  ⟨reach_witg P q hcp hL hW r0 g gd k, formal_witg P q hcp hL hW r0 g gd k, QULe.st'_wit hL hW k⟩

end QULk
