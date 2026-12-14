import imbrie.QULdF3
import imbrie.QULbF3
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPRLT1
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QPConstExRule
import imbrie.QXFinal3

/-! # QULdR · the box families on QULb's repaired route (`GuardSepR`) (worker QULd)

Round of 2026-12-07 19:00, Item 3, row `QULd`. Log: `QU_LD_log.md`.

QULb (`QULbF3`, built 19:25) repairs F0 with `GuardSepR` and keeps the box families, `PrinRest`,
`GateRest`, `RowRest`, `TestRest` and the `margin` fields unchanged. The same families serve:

* `T1RunsDR` (`QULb.T1RunsWR` at `KT`, `KmT` without `margin`), `T1RunsDR.toT1RunsWR` (margin from
  `marginT1`), `T1RunsDR.passAt`, `t1LocWR_of`;
* `T2RunsDR` (`QULb.T2RunsGR` at `KT2`, `KmT2` without `margin`), `T2RunsDR.toT2RunsGR`, `t2LocGR_of`;
* at `F3`: `t1LocWR_F3`, `t2LocGR_F3`, `Remaining3LDR` (`QULb.Remaining3LSR` with the residuals at the
  explicit families), **`qaStatement_of_remaining3LDR`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULd

open ImbrieModel PX PX.RP QPRun QLRun

/-! ## 1. Type I -/

section T1
open QPT1Def QPRLT1

/-- **`QULb.T1RunsWR` at the families, without the box fields** (per clock `k ≤ j`: `CClockFR`,
`CClockGR`; the nesting and the `margin` are proved for the families). -/
structure T1RunsDR (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (r0 : ℕ) (p : ℕ → ℕ) : Prop where
  w : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QULb.CClockFR par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L)) H
      (KT r0 p (QUGSep.gk F.par) L e j) (KmT r0 p (QUGSep.gk F.par) L e j) k
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (KT r0 p (QUGSep.gk F.par) L e j) (KmT r0 p (QUGSep.gk F.par) L e j) k
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k ≤ j + 1,
    LocEq (KT r0 p (QUGSep.gk F.par) L e j k)
      (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → ∀ k < j + 1,
    LocEq (KmT r0 p (QUGSep.gk F.par) L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {r0 : ℕ} {p : ℕ → ℕ}

theorem T1RunsDR.toT1RunsWR (h : T1RunsDR F par' γ r0 p) :
    QULb.T1RunsWR F par' γ (KT r0 p (QUGSep.gk F.par)) (KmT r0 p (QUGSep.gk F.par)) :=
  ⟨fun L e r ω H μ j hW => ⟨famKm_sub (resBox e) r0 p _, famK_succ_sub (resBox e) r0 p _,
      h.w L e r ω H μ j hW⟩,
    fun L e r ω H μ j hW => ⟨famKm_sub (resBox e) r0 p _, famK_succ_sub (resBox e) r0 p _,
      h.l L e r ω H μ j hW⟩,
    h.iv, h.mid, marginT1 F par' γ r0 p⟩

theorem T1RunsDR.passAt (h : T1RunsDR F par' γ r0 p) :
    PassAtT1 F par' γ (KT r0 p (QUGSep.gk F.par)) (KmT r0 p (QUGSep.gk F.par)) :=
  fun L e r ω H μ j hW => ⟨(h.w L e r ω H μ j hW j (Nat.lt_succ_self j)).pass,
    (h.l L e r ω H μ j hW j (Nat.lt_succ_self j)).pass⟩

/-- **`QULb.T1LocWR` from the families** (the repaired twin of `t1LocW_of`). -/
theorem t1LocWR_of {D0 : ℕ} (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    (hP : ∀ j, dK r0 p (QUGSep.gk F.par) j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hN : ∀ j, 1 ≤ j →
      dKm r0 p (QUGSep.gk F.par) j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (hD0 : r0 + D0 ≤ reach F.bp (F.P γ) 1 + 1 + 12 * (F.P γ).a 1)
    (hB : ∀ k, dKm r0 p (QUGSep.gk F.par) k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (hT : T1RunsDR F par' γ r0 p) (R : PrinRestD F par' γ D0) (G : GateRestD F par' γ) :
    QULb.T1LocWR F par' γ :=
  ⟨KT r0 p (QUGSep.gk F.par), KmT r0 p (QUGSep.gk F.par), hT.toT1RunsWR,
    prinRest_of_pass hsch hT.passAt hP hN hD0 R, gateRest_of hB G⟩

end T1

/-! ## 2. Type II -/

section T2
open QPT2Cat QPT2Cover QPRLT2

/-- **`QULb.T2RunsGR` at the families, without the box fields** (per clock `k ≤ j`: `CClockGR` of the
full run and of the class run; RLV's `iv`, `mid` as in `T2RunsD`). -/
structure T2RunsDR (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 : ℕ) (p : ℕ → ℕ) : Prop where
  full : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QULb.CClockGR T.fp (wpar T F γ ω) (F.D L) ω 0
          (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L))
          (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j)
          (KT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c)
          (KmT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c) k
  cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QULb.CClockGR T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          c.hist
          (KT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c)
          (KmT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c) k
  iv : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k ≤ j + 1,
        LocEq (KT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c k)
          (QPLR.fZ (wpar T F γ ω) (F.D L)
            (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0
            (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k)
          (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
            (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
              (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
            I1Geom.reg0 c.hist k)
  mid : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        LocEq (KmT2 r0 p (QUGSep.gk F.par) L ω j (key F γ ω L j i) c k)
          (I1JPass.gpassF (wpar T F γ ω).P (QPLR.fZ (wpar T F γ ω) (F.D L)
            (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L)) I1Geom.reg0
            (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k))
          (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k))

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 : ℕ} {p : ℕ → ℕ}

theorem T2RunsDR.toT2RunsGR (h : T2RunsDR T F γ r0 p) :
    QULb.T2RunsGR T F γ (KT2 r0 p (QUGSep.gk F.par)) (KmT2 r0 p (QUGSep.gk F.par)) :=
  ⟨fun L ω j i t hf c hc =>
    ⟨⟨famKm_sub (Qu (key F γ ω L j i)) r0 p _, famK_succ_sub (Qu (key F γ ω L j i)) r0 p _,
        h.full L ω j i t hf c hc⟩,
      ⟨famKm_sub (Qu (key F γ ω L j i)) r0 p _, famK_succ_sub (Qu (key F γ ω L j i)) r0 p _,
        h.cls L ω j i t hf c hc⟩,
      h.iv L ω j i t hf c hc, h.mid L ω j i t hf c hc⟩,
    marginT2 F γ r0 p⟩

/-- **`QULb.T2LocGR` from the families** (the repaired twin of `t2LocG_of`). -/
theorem t2LocGR_of {Dw : ℕ → ℕ}
    (hW : ∀ j t, 1 ≤ j → t ≤ j →
      dK r0 p (QUGSep.gk F.par) t + Dw t ≤ reach F.bp (F.P γ) (j + 1) + 1)
    (hB : ∀ k, dKm r0 p (QUGSep.gk F.par) k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (hT : T2RunsDR T F γ r0 p) (R : RowRestD T F γ Dw (KT2 r0 p (QUGSep.gk F.par)))
    (G : TestRestD T F γ) : QULb.T2LocGR T F γ :=
  ⟨KT2 r0 p (QUGSep.gk F.par), KmT2 r0 p (QUGSep.gk F.par), hT.toT2RunsGR, rowRest_of hW R,
    testRest_of hB G⟩

end T2

/-! ## 3. At `F3` -/

section Fin
open QPConstEx QXFinal3

theorem t1LocWR_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 D0 : ℕ} (hcp : cp ≤ 4000)
    (hr0 : r0 + D0 ≤ 481) (hT : T1RunsDR (F3 P q) q.par1 γ r0 (pF cp))
    (R : PrinRestD (F3 P q) q.par1 γ D0) (G : GateRestD (F3 P q) q.par1 γ) :
    QULb.T1LocWR (F3 P q) q.par1 γ :=
  t1LocWR_of (fun _ => rfl) (hP_F3 P.densityBound (epsOf γ) hcp (by omega))
    (hN_F3 P.densityBound (epsOf γ) hcp (by omega)) (hD0_F3 P.densityBound (epsOf γ) hr0)
    (hB_F3 P.densityBound (epsOf γ) hcp (by omega)) hT R G

theorem t2LocGR_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {cp r0 : ℕ} (hcp : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hT : T2RunsDR (T3 P q) (F3 P q) γ r0 (pF cp))
    (R : RowRestD (T3 P q) (F3 P q) γ (pF cp) (KT2 r0 (pF cp) (QUGSep.gk (F3 P q).par)))
    (G : TestRestD (T3 P q) (F3 P q) γ) : QULb.T2LocGR (T3 P q) (F3 P q) γ :=
  t2LocGR_of (hW_F3 P.densityBound (epsOf γ) hcp hr0) (hB_F3 P.densityBound (epsOf γ) hcp hr0) hT R G

/-- **`QULb.Remaining3LSR` with `t1locW`, `t2locG` replaced by the residuals at the explicit families.** -/
structure Remaining3LDR (P : DisorderLaw) (q : Par) (cp r0 D0 : ℕ) : Prop where
  hcp : cp ≤ 4000
  hr0 : r0 + D0 ≤ 481
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  t1runs : ∀ γ, (F3 P q).InRange γ → T1RunsDR (F3 P q) q.par1 γ r0 (pF cp)
  prin : ∀ γ, (F3 P q).InRange γ → PrinRestD (F3 P q) q.par1 γ D0
  gate : ∀ γ, (F3 P q).InRange γ → GateRestD (F3 P q) q.par1 γ
  t2runs : ∀ γ, (F3 P q).InRange γ → T2RunsDR (T3 P q) (F3 P q) γ r0 (pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    RowRestD (T3 P q) (F3 P q) γ (pF cp) (KT2 r0 (pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LDR.toRemaining3LSR {P : DisorderLaw} {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LDR P q cp r0 D0) : QULb.Remaining3LSR P q :=
  ⟨h.S_pos, h.bx,
    fun γ hγ => t2LocGR_F3 P q γ h.hcp (by have := h.hr0; omega) (h.t2runs γ hγ) (h.row γ hγ)
      (h.test γ hγ),
    h.iso,
    fun γ hγ => t1LocWR_F3 P q γ h.hcp h.hr0 (h.t1runs γ hγ) (h.prin γ hγ) (h.gate γ hγ),
    h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LDR`** (QULb's repaired route, explicit box families). -/
theorem qaStatement_of_remaining3LDR (P : DisorderLaw) {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LDR P q cp r0 D0) : ImbrieModel.QAStatement P :=
  QULb.qaStatement_of_remaining3LSR P h.toRemaining3LSR

end Fin

end QULd
