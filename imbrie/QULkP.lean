import imbrie.QULkPos
import imbrie.QULmD
import imbrie.QPRun
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal3

/-! # QULkP · Type I on positive volume at the families with a gate margin (worker QULk; log §3)

QULm's positive-volume route (`QULmRun.T1LocWRp`, `Remaining3LSRp`, `qaStatement_of_remaining3LSRp`;
`QULmD.PrinRestDp`, `GateRestDp`; built at 20:25–20:27) at the families of `QULkBox` at `F3`:

* `PrinRestKp` (generic: diameters of both runs at the principal's clock, `selFin`, `ctx`, every clause
  under `0 < L`), **`prinRestp_ofK`** (`QULm.PrinRestp` at `KT`), `gateRestp_ofK` (`QULm.GateRestp` at `KmT`);
* `T1RunsKLp` (`l`, `iv`, `mid` under `0 < L`: QULi's `T1RunsPos` without `w`), `PrinRestKF3p` (QULm's
  `PrinRestDp` plus the local diameter at `j ≥ 1`), **`t1LocWRp_F3K`** (`QULm.T1LocWRp` at `F3`; the
  witness's run is `QULkPos.wRun_F3_pos`), `Remaining3LKRp`, **`qaStatement_of_remaining3LKRp`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULk

open ImbrieModel PX PX.RS PX.RP QPRun QLRun QPT1Def QPT1Price QPRLT1 QXFinal3

/-! ## 1. `PrinRest`, `GateRest` on positive volume -/

/-- **`PrinRestK` on positive volume.** -/
structure PrinRestKp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Dp : ℕ → ℕ) : Prop where
  diamW : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    QLPass.AllDiam (Dp j) (runT F par' γ L ω μ H j).Y
  diamL : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    QLPass.AllDiam (Dp j) (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y
  selFin : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    (Weak.selSet (F.Pr γ (QPLR.wL e ω))
      (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st).Finite
  ctx : ∀ L e n r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
      PP.preimage (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k) =
        PP.preimage (runT F par' γ L ω μ H j).F.cells
          (ivOf ((runT F par' γ L ω μ H j).Y.st.part.phys ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book))
          (12 * (F.Pr γ ω).a (runT F par' γ L ω μ H j).Y.st.k)

/-- **`QULm.PrinRestp` at the family `KT`** (`prinRest_ofK` on positive volume). -/
theorem prinRestp_ofK {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hsch : ∀ m, (F.P γ).a m = F.par.a m) {r0 : ℕ} {p g gd Dp : ℕ → ℕ}
    (hN : ∀ j, dK r0 p g gd j + Dp j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1))
    (R : PrinRestKp F par' γ Dp) :
    QULm.PrinRestp F par' γ (fun L e j => KT r0 p g gd L e j j) := by
  refine ⟨?_, ?_, ?_, R.selFin, R.ctx⟩
  · intro L e j x hx
    exact QULd.inner_mem hx
  · intro L e n r ω H μ j hW hL0 i hi
    have hd : dK r0 p g gd j ≤ reach F.bp (F.P γ) (j + 1) + 1 + 12 * (F.P γ).a (j + 1) :=
      (Nat.le_add_right _ _).trans (hN j)
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact QULd.prin_book_inner hi hd ((QULfRun.stInv_runT hL hW j).book.anchor i)
      · exact QULd.prin_book_inner hi hd hy
    · intro a ha x hx
      rw [QURLNear.mem_near_iff] at ha
      obtain ⟨y, hy⟩ := ha
      rw [Finset.mem_inter] at hy
      obtain ⟨hx1, hx2⟩ := QULd.near_of_diam (R.diamW L e r ω H μ j hW hL0) hy.1 hx
      obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
      exact QULd.prin_inner (m := Dp j) hi (hN j) (by omega) (by omega)
    · intro a _
      exact QLPass.supp_mono ((QUDRSupp.supp_rowWit hL hW j).1 a) Finset.subset_union_left
  · intro L e n r ω H μ j hW hL0 i hi
    have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
    rw [hJ]
    intro i' hb a ha x hx
    rw [QURLNear.mem_near_iff, hb] at ha
    obtain ⟨y, hy⟩ := ha
    rw [Finset.mem_inter] at hy
    obtain ⟨hx1, hx2⟩ := QULd.near_of_diam (R.diamL L e r ω H μ j hW hL0) hy.1 hx
    obtain ⟨hy1, hy2⟩ := QPKeys.ivOf_mem hy.2
    exact QULd.prin_inner (m := Dp j) hi (hN j) (by omega) (by omega)

/-- **`QULm.GateRestp` at the family `KmT`** from `hB` and QULm's `GateRestDp`. -/
theorem gateRestp_ofK {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {r0 : ℕ} {p gd : ℕ → ℕ}
    (hB : ∀ k, dKm r0 p (QUGSep.gk F.par) gd k ≤
      F.bp.Kcmp * (F.P γ).a (k + 1) + (reach F.bp (F.P γ) (k + 1) + F.bp.Cinv * (F.P γ).a (k + 1) + 3))
    (G : QULm.GateRestDp F par' γ) : QULm.GateRestp F par' γ (KmT r0 p (QUGSep.gk F.par) gd) :=
  ⟨fun L e r ω H μ j hW hL β hβ hbox => ⟨G.bvol L e r ω H μ j hW hL β hβ hbox,
    (QULd.clip_inner_of_boxS hbox).trans (QULd.inner_anti (hB β.k))⟩⟩

/-! ## 2. At `F3` -/

/-- **`T1RunsKL` on positive volume** (QULi's `T1RunsPos` without `w`). -/
structure T1RunsKLp (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
    (K Km : (L : ℕ) → CD.Key → ℕ → ℕ → Finset (Fin L)) : Prop where
  l : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    QULb.CClockGR par' (WT F par' γ (QPLR.wL e ω)) (F.D L) (QPLR.wL e ω) 0
      (FC.fstartY (F.Pr γ (QPLR.wL e ω)) (F.n γ) (maskL e r) (QPLR.wL e ω) 0 L (F.plus L)) (decH r.1)
      (K L e j) (Km L e j) k
  iv : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k ≤ j + 1,
    LocEq (K L e j k) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k)
      (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ) (maskL e r) (QPLR.wL e ω) 0 (F.plus L)
        (decH r.1) k)
  mid : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → ∀ k < j + 1,
    LocEq (Km L e j k)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))

/-- **The non-box part of `PrinRest` at `F3` on positive volume**: QULm's `PrinRestDp` and the diameter of
the local run at the principal's clock `j ≥ 1` (discharged by `QULpPrin.diamL_F3`). -/
structure PrinRestKF3p (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (cp D0 : ℕ) : Prop where
  d : QULm.PrinRestDp F par' γ D0
  diamL : ∀ L e r ω H μ j, RowWit F par' γ L e r ω H μ j → 0 < L → 1 ≤ j →
    QLPass.AllDiam (QULd.pF cp j) (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) j).Y

theorem prinRestKp_F3 (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} {cp D0 : ℕ} (hcp : 617 ≤ cp)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (R : PrinRestKF3p (F3 P q) par' γ cp D0) : PrinRestKp (F3 P q) par' γ (DpT cp D0) := by
  refine ⟨?_, ?_, R.d.selFin, R.d.ctx⟩
  · intro L e r ω H μ j hW hL0
    rcases j with _ | j
    · exact (R.d.diam0 L e r ω H μ hW hL0).1
    · exact (allDiam_wit_cp P q hcp hL hW (j + 1)).2
  · intro L e r ω H μ j hW hL0
    rcases j with _ | j
    · exact (R.d.diam0 L e r ω H μ hW hL0).2
    · exact R.diamL L e r ω H μ (j + 1) hW hL0 (Nat.succ_pos j)

/-- **`QULm.T1LocWRp` at `F3`** from the families of `QULkBox`: the witness's run proved
(`wRun_F3_pos`); `T1RunsKLp`, `PrinRestKF3p`, QULm's `GateRestDp`, `LegalRunHyp`. -/
theorem t1LocWRp_F3K (P : DisorderLaw) (q : Par) (γ : ℝ) {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    {cp r0 D0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 + D0 ≤ 481)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hT : T1RunsKLp (F3 P q) q.par1 γ (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT)
      (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT))
    (R : PrinRestKF3p (F3 P q) q.par1 γ cp D0) (G : QULm.GateRestDp (F3 P q) q.par1 γ) :
    QULm.T1LocWRp (F3 P q) q.par1 γ :=
  ⟨KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT, KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT,
    ⟨wRun_F3_pos P q hcp hL r0,
      fun L e r ω H μ j hW hL0 => ⟨KmT_sub_KT r0 _ _ gdT L e j, KT_succ_sub_KmT r0 _ _ gdT L e j,
        hT.l L e r ω H μ j hW hL0⟩,
      hT.iv, hT.mid, fun L e r ω H μ j _ _ k _ => margin r0 _ _ gdT L e j k⟩,
    prinRestp_ofK hL (fun _ => rfl) (hN_F3 P.densityBound (QPConstEx.epsOf γ) hcp' hr0)
      (prinRestKp_F3 P q hcp hL R),
    gateRestp_ofK (hB_F3 P.densityBound (QPConstEx.epsOf γ) hcp' (by omega)) G⟩

/-- **QULm's `Remaining3LSRp` with Type I at the families with a gate margin.** Type I: the witness's
run proved; left `T1RunsKLp` (`l`, `iv`, `mid`), `PrinRestKF3p`, `GateRestDp`. Type II as in
`QULdR.Remaining3LDR` (QULd's `KT2`, `KmT2`). -/
structure Remaining3LKRp (P : DisorderLaw) (q : Par) (cp r0 D0 : ℕ) : Prop where
  hcp : 617 ≤ cp
  hcp' : cp ≤ 4000
  hr0 : r0 + D0 ≤ 481
  S_pos : 0 < q.S
  bx : ∀ γ, (F3 P q).InRange γ → QPBX.BXTheorem (T3 P q) (F3 P q) γ (cBX q)
  iso : ∀ γ, (F3 P q).InRange γ → QPCI.Reg.IsoHyp (F3 P q) γ
  meas : ∀ γ, (F3 P q).InRange γ → Meas'' (F3 P q) q.par1 γ
  dr : ∀ γ, (F3 P q).InRange γ → QPRLK.DRT1Hyp'' (F3 P q) q.par1 γ QXFinal2.K1
  t1runs : ∀ γ, (F3 P q).InRange γ → T1RunsKLp (F3 P q) q.par1 γ
    (KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT) (KmT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) gdT)
  prin : ∀ γ, (F3 P q).InRange γ → PrinRestKF3p (F3 P q) q.par1 γ cp D0
  gate : ∀ γ, (F3 P q).InRange γ → QULm.GateRestDp (F3 P q) q.par1 γ
  t2runs : ∀ γ, (F3 P q).InRange γ → QULd.T2RunsDR (T3 P q) (F3 P q) γ r0 (QULd.pF cp)
  row : ∀ γ, (F3 P q).InRange γ →
    QULd.RowRestD (T3 P q) (F3 P q) γ (QULd.pF cp) (QULd.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par))
  test : ∀ γ, (F3 P q).InRange γ → QULd.TestRestD (T3 P q) (F3 P q) γ

theorem Remaining3LKRp.toRemaining3LSRp {P : DisorderLaw} {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LKRp P q cp r0 D0) : QULm.Remaining3LSRp P q :=
  ⟨h.S_pos, h.bx,
    fun γ hγ => QULd.t2LocGR_F3 P q γ h.hcp' (by have := h.hr0; omega) (h.t2runs γ hγ) (h.row γ hγ)
      (h.test γ hγ),
    h.iso,
    fun γ hγ => t1LocWRp_F3K P q γ h.hcp h.hcp' h.hr0 (QXFinal.legal_X P.densityBound hγ)
      (h.t1runs γ hγ) (h.prin γ hγ) (h.gate γ hγ),
    h.meas, h.dr⟩

/-- **`QAStatement P` from `Remaining3LKRp`** (QULm's positive-volume route). -/
theorem qaStatement_of_remaining3LKRp (P : DisorderLaw) {q : Par} {cp r0 D0 : ℕ}
    (h : Remaining3LKRp P q cp r0 D0) : ImbrieModel.QAStatement P :=
  QULm.qaStatement_of_remaining3LSRp P h.toRemaining3LSRp

end QULk
