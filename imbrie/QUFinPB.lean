import imbrie.QUFinPKB
import imbrie.QUFinPDr
import imbrie.QULnD
import imbrie.QUSupWire
import imbrie.QUP4Stmt
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QUFinPB · the final assembly: Type I at gate depth `gdB` through `opIn`, `bx` abstract (worker QUFinP)

Round of 2026-12-07, second follow-up of QUFinR (coordinator's notes after QULp, QULq, QUP5, QUSur, QUP4,
QUSup). Log: `QU_FINP_log.md`. Supersedes `QUFinP.RemainingNowP` (kept, built) as the headline structure.

One parameter record `QUConst.qStar`, one family `F3 P qStar`. **`RemainingNowPB P`** has the fields:

* **`opIn`** (shared by Type I and by `ext`): the operator clause `QUSur.OpInLoc` of the local completed run
  (rule `F.D L`) at every local run the assembly reads (`LocRead`: the witness's sample of a row witness on
  positive volume up to clock `j`, and the points of `Dr''` of a later row with a witness up to clock
  `jOf − 1`); the support start is PROVED (`QUSup.startS_fstartY_any`, through `QUSupWire`);
* **`opInF`** (Type I only): the formal operator clause `QUSur.OpInForm` at the clocks `< j` (read by QULp's
  `LocSupp.formal` and QULh's `outF`);
* **`reach`** (Type I): QULh's post-pass reach of `Km k` in `Kg k` at gate depth `gdB` (`QUFinPKB.ReachR`);
* **`t2`**: QULn's `T2RunsND` (Type II locality, six residuals) at `c_p = 4000`, `r0 = 0`;
* **`dr_route`**: the frozen statements of ONE frame route (`FrozenRoute`, any `QUO2a.Route`): QUO2b's
  `routeART` with P6 from its three hypotheses (`frozenRoute_of_ART`), or route B with QUP4's P4 from the
  endpoint inertness of the ring births and the excess of the all-frozen row state (`frozenRoute_of_B`);
* **`bx`**: upstream's `QPBX.BXTheorem` at `T3 P qStar`, `cBX qStar` (ONE abstract field: upstream re-freezes
  the Type II statements; the instance through `QUFinO.bx_nowO` is recorded in the log).

Proved on the way: `LocSupp` (`QUSup.locSupp_F3_of_opIn`), `outC`, `outF` (`QUSup.outC_of_opIn`,
`outF_of_opIn`), hence `T1ResB` (`t1ResB_of_opIn`), `prin ∧ gate` (`QUFinPKB.t1Cons_of_resB`), `ext`
(`ext_of_opInR`, through `QUSup.ext_of_opIn`), `t2_rl` (`QULn.t2_rl_N` ∘ `QULn.t2LocN_of_D`), the late statements
(`late_of_frozenRoute`), `S_pos`, `iso`, `meas`, `dr` (`QUFin.dr_now`). **`qaStatement_of_remainingNowPB`**.

The run constants of `dr` (QUP5's F4): `dr_at_consts` takes the late core rows at ANY run constants admissible
for `qStar`; `not_lateCore_of_not_Cs`: they do not escape a failure at `QUFin.Cs`, `d* = 2`;
`not_remainingNowPB_of_lateCore`: such a failure makes `RemainingNowPB P` unsatisfiable. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUFinP

open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Price QPRLT1 QPRLK QXFinal3

/-! ## 1. The local runs read by the assembly -/

/-- **The local runs the assembly reads** (key `(L, e, r)`, input `x`, horizon `N`): the witness's sample of
a row witness on positive volume up to clock `j` (`N = j + 1`, Type I: QULp's `LocSupp`, QULh's `outC`), and
the points of `Dr''` of a later row with a witness up to clock `jOf − 1` (`N = jOf`, the field `ext`). -/
def LocRead (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ) (N : ℕ) :
    Prop :=
  (∃ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
      RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j ∧ 0 < L ∧
        x = QPT2Moment.sample (coords e) ω ∧ N = j + 1) ∨
    (∃ (n : ℕ) (B : Finset ℤ),
      (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n (r, B)).Nonempty ∧
        jOf (F3 P QUConst.qStar).par e ≠ 0 ∧
        x ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n (r, B) ∧ N = jOf (F3 P QUConst.qStar).par e)

/-! ## 2. The consumers of the operator clauses -/

section Cons
variable {P : DisorderLaw} {γ : ℝ}

/-- **The field `ext` (`QPDRL.ExtLateStmt`) from the completed `opIn`** (`QUSup.ext_of_opIn`: QUSur's
`ext_of_opIn` with the support start proved; clocks `< jOf`, no formal `opIn`). -/
theorem ext_of_opInR (hγ : (F3 P QUConst.qStar).InRange γ)
    (ho : ∀ L e r x N, LocRead P γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t) :
    QPDRL.ExtLateStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ := by
  intro L e n r hne hj x hx
  exact QUSup.ext_of_opIn (QUDRFin.legal_F3 P QUConst.qStar hγ) (QUSur.hCA_F3 P QUConst.qStar γ) hne
    (fun y hy t ht => ho L e r.1 y _ (Or.inr ⟨n, r.2, hne, hj, hy, rfl⟩) t ht) x hx

/-- **The Type I residual `T1ResB` (gate depth `gdB`, `c_p = 4000`, `r0 = 0`) from the two operator clauses
and the post-pass reach**: `LocSupp` by `QUSup.locSupp_F3_of_opIn`, the outer supports by
`QUSup.outF_of_opIn` (formal `opIn`, clocks `< k`) and `QUSup.outC_of_opIn` (completed `opIn`, clocks `≤ k`). -/
theorem t1ResB_of_opIn (hγ : (F3 P QUConst.qStar).InRange γ)
    (ho : ∀ L e r x N, LocRead P γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t)
    (hF : ∀ L e r ω H μ j, RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
      ∀ t < j, QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t)
    (hreach : ReachR (F3 P QUConst.qStar) QUConst.qStar.par1 γ (KB P QUConst.qStar 4000 0)
      (KmB P QUConst.qStar 4000 0) (KgB P QUConst.qStar 4000 0)) :
    T1ResB P QUConst.qStar γ 4000 0 := by
  have hL := QUDRFin.legal_F3 P QUConst.qStar hγ
  have hCA := QUSur.hCA_F3 P QUConst.qStar γ
  refine ⟨fun L e r ω H μ j hW hL0 => ?_, fun L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid => ?_⟩
  · have hR : LocRead P γ L e r (QPT2Moment.sample (coords e) ω) (j + 1) :=
      Or.inl ⟨ω, H, μ, j, hW, hL0, rfl, rfl⟩
    have hj := QUSur.jOf_wit hL hW
    exact QUSup.locSupp_F3_of_opIn P QUConst.qStar hγ hW
      (fun t ht => ho L e r _ _ hR t (by omega)) (hF L e r ω H μ j hW hL0)
  · have hR : LocRead P γ L e r (QPT2Moment.sample (coords e) ω) (j + 1) :=
      Or.inl ⟨ω, H, μ, j, hW, hL0, rfl, rfl⟩
    exact ⟨hreach L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid,
      QUSup.outF_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => hF L e r ω H μ j hW hL0 t (by omega)) _,
      QUSup.outC_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => ho L e r _ _ hR t (by omega)) _⟩

end Cons

/-! ## 3. The `dr` route, any frame route -/

/-- **The frozen statements of ONE frame route `Rt`** at `F3 P qStar` (QUO2a's P3b, P4 free and core, P5, P6,
P7): what `QUO2a.dr_of_frozen` consumes, at any route (QUP5's F2: the route to keep is route B; at QUO2b's
`routeART` P6 follows from three hypotheses, `frozenRoute_of_ART`; at route B QUP4 reduces P4 free,
`frozenRoute_of_B`). -/
structure FrozenRoute (P : DisorderLaw) (γ : ℝ) (hγ : (F3 P QUConst.qStar).InRange γ)
    (Rt : QUO2a.Route (F3 P QUConst.qStar)) (βf : ℝ) (Jf : QUO2a.WtFam) (Mf : QUO2a.EndFam)
    (Nf : QUO2a.SumFam) : Prop where
  /-- P3b (gauge) -/
  gauge : QUO2a.GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt
  /-- P4, free rows -/
  frozen_free : QUO2a.FrozenFreeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt βf
  /-- P4, core rows with the core closure, at the run constants `QUFin.Cs`, `d* = 2` -/
  frozen_core : QUO2a.FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt (QUFin.Cs hγ) 2
    QUConst.qStar.CQ Nf
  /-- P5 (sensitivity) -/
  sens : QUO2a.SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf
  /-- P6 (endpoint moduli) -/
  endp : QUO2a.EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Mf
  /-- P7, product form -/
  prod : QUO2a.ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf Mf Nf
  /-- P7, free closure -/
  closure : QUO2a.FreeClosure (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt βf Nf

/-- **Route B with QUP4's P4** (provider `pv`): P4 free replaced by the endpoint inertness of the ring births
(`QUP4.RingInertEndStmt`) and the excess of the all-frozen row state (`QUP4.RefExcessStmt` at `βP4 = 3/10`);
the free closure at `βP4`. -/
structure FrozenRouteB (P : DisorderLaw) (γ : ℝ) (hγ : (F3 P QUConst.qStar).InRange γ)
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → QUO2aRun.Prov L) (Jf : QUO2a.WtFam)
    (Mf : QUO2a.EndFam) (Nf : QUO2a.SumFam) : Prop where
  /-- P3b (gauge), route B -/
  gauge : QUO2a.GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUO2a.routeB (F3 P QUConst.qStar) γ pv)
  /-- QUP4: the ring births are inert at the endpoints -/
  ring_inert : QUP4.RingInertEndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ pv
  /-- QUP4: the reference of the all-frozen row state moves by at most `βP4/2` beyond the bare field term -/
  ref_excess : QUP4.RefExcessStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ pv QUP4.βP4
  /-- P4, core rows with the core closure, route B, at `QUFin.Cs`, `d* = 2` -/
  frozen_core : QUO2a.FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2a.routeB (F3 P QUConst.qStar) γ pv) (QUFin.Cs hγ) 2 QUConst.qStar.CQ Nf
  /-- P5, route B (`QUP5Sens.sens_routeB_F3` from `LedgerLip`) -/
  sens : QUO2a.SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUO2a.routeB (F3 P QUConst.qStar) γ pv) Jf
  /-- P6, route B (not transported yet) -/
  endp : QUO2a.EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUO2a.routeB (F3 P QUConst.qStar) γ pv) Mf
  /-- P7, product form, route B -/
  prod : QUO2a.ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUO2a.routeB (F3 P QUConst.qStar) γ pv)
    Jf Mf Nf
  /-- P7, free closure at `βP4` (`Σ_b N_b ≤ 1/10`), route B -/
  closure : QUO2a.FreeClosure (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2a.routeB (F3 P QUConst.qStar) γ pv) QUP4.βP4 Nf

section Route
variable {P : DisorderLaw} {γ : ℝ} {hγ : (F3 P QUConst.qStar).InRange γ}
  {Rt : QUO2a.Route (F3 P QUConst.qStar)} {βf : ℝ} {Jf : QUO2a.WtFam} {Mf : QUO2a.EndFam} {Nf : QUO2a.SumFam}

/-- **The late free and core statements from the frozen statements of any route** (`QUO2a.late_free_F3`,
`late_core_F3`). -/
theorem late_of_frozenRoute (h : FrozenRoute P γ hγ Rt βf Jf Mf Nf) :
    QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧
      QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Cs hγ) 2 QUConst.qStar.CQ :=
  ⟨QUO2a.late_free_F3 h.gauge h.frozen_free h.sens h.endp h.prod h.closure,
    QUO2a.late_core_F3 hγ h.gauge h.frozen_core h.sens h.endp h.prod⟩

/-- **QUO2b's route `routeART` with P6 from its three hypotheses is a `FrozenRoute`** (moduli `MfOf θ`). -/
theorem frozenRoute_of_ART {θ : ThetaFam} (h : DrRoute P γ hγ βf Jf θ Nf) :
    FrozenRoute P γ hγ (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) βf Jf (MfOf θ) Nf :=
  ⟨h.gauge, h.frozen_free, h.frozen_core, h.sens, endStmt_of_route h, h.prod, h.closure⟩

/-- **Route B with QUP4's P4 is a `FrozenRoute`** at `βP4` (`QUP4.frozenFree_F3`). -/
theorem frozenRoute_of_B {pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → QUO2aRun.Prov L}
    (h : FrozenRouteB P γ hγ pv Jf Mf Nf) :
    FrozenRoute P γ hγ (QUO2a.routeB (F3 P QUConst.qStar) γ pv) QUP4.βP4 Jf Mf Nf :=
  ⟨h.gauge, QUP4.frozenFree_F3 pv h.ring_inert h.ref_excess, h.frozen_core, h.sens, h.endp, h.prod, h.closure⟩

/-- **The late free statement on route B through QUP4's `late_free_B_F3`.** -/
theorem late_free_of_B {pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → QUO2aRun.Prov L}
    (h : FrozenRouteB P γ hγ pv Jf Mf Nf) :
    QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  QUP4.late_free_B_F3 h.gauge h.sens h.endp h.prod h.closure h.ring_inert h.ref_excess

end Route

/-! ## 4. The structure and the theorem -/

/-- **The final input at `qStar`**: the operator clauses (completed, shared by Type I and `ext`; formal, Type I),
the post-pass reach (Type I at gate depth `gdB`), Type II locality, the `dr` route, `bx`. -/
structure RemainingNowPB (P : DisorderLaw) : Prop where
  /-- shared: the operator clause of the local completed run (rule `F.D L`), clocks `< N` -/
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  /-- Type I only: the operator clause of the local formal run, clocks `< j` -/
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  /-- Type I: QULh's post-pass reach of `Km k` in `Kg k`, gate depth `gdB`, under the premises of `LocRestR` -/
  reach : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    ReachR (F3 P QUConst.qStar) QUConst.qStar.par1 γ (KB P QUConst.qStar 4000 0) (KmB P QUConst.qStar 4000 0)
      (KgB P QUConst.qStar 4000 0)
  /-- Type II root locality: QULn's residual at QULd's families (`c_p = 4000`, `r0 = 0`) -/
  t2 : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULn.T2RunsND (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  /-- `dr`, later clocks: the frozen statements of one frame route (`routeART`: `frozenRoute_of_ART`; route B:
  `frozenRoute_of_B`) -/
  dr_route : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ), ∃ (Rt : QUO2a.Route (F3 P QUConst.qStar)) (βf : ℝ)
    (Jf : QUO2a.WtFam) (Mf : QUO2a.EndFam) (Nf : QUO2a.SumFam), FrozenRoute P γ hγ Rt βf Jf Mf Nf
  /-- Type II: upstream's `bx` field, abstract -/
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

section Thm
variable {P : DisorderLaw}

/-- **`prin ∧ gate` from the structure** (Type I at gate depth `gdB`). -/
theorem t1Cons_of_PB (h : RemainingNowPB P) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLK.PrinLocT1'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ ∧
        QPRLVGate.GateLocT1 (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  t1Cons_of_resB P QUConst.qStar (by norm_num) (by norm_num) (by norm_num)
    fun γ hγ => t1ResB_of_opIn hγ (h.opIn γ hγ) (h.opInF γ hγ) (h.reach γ hγ)

/-- **The field `dr` from the structure** (`ext` from the completed `opIn`, the late statements from the route,
`QUFin.dr_now`). -/
theorem dr_of_PB (h : RemainingNowPB P) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QPRLK.DRT1Hyp'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 := by
  intro γ hγ
  obtain ⟨Rt, βf, Jf, Mf, Nf, hd⟩ := h.dr_route γ hγ
  exact QUFin.dr_now hγ (ext_of_opInR hγ (h.opIn γ hγ)) (late_of_frozenRoute hd).1
    (late_of_frozenRoute hd).2

/-- **`QXFinal3.Remaining3 P qStar` from the structure.** -/
theorem toRemaining3B (h : RemainingNowPB P) : Remaining3 P QUConst.qStar :=
  ⟨(QUConst.condQ_qStar P).S_pos, h.bx,
    fun γ hγ => QULn.t2_rl_N P QUConst.qStar γ hγ
      (QULn.t2LocN_of_D P QUConst.qStar hγ (by norm_num) (by norm_num) (by norm_num) (h.t2 γ hγ)),
    QUFin.iso_now P,
    fun γ hγ => (t1Cons_of_PB h γ hγ).1,
    fun γ hγ => (t1Cons_of_PB h γ hγ).2,
    QPMRStar.meas_qStar P,
    dr_of_PB h⟩

end Thm

/-- **`QAStatement P` from `RemainingNowPB P`** (through `QXFinal3.qaStatement_of_remaining3`). -/
theorem qaStatement_of_remainingNowPB (P : DisorderLaw) (h : RemainingNowPB P) :
    ImbrieModel.QAStatement P :=
  qaStatement_of_remaining3 P (toRemaining3B h)

/-! ## 5. The run constants of `dr` (QUP5's F4) -/

section Consts
variable {P : DisorderLaw} {γ : ℝ}

/-- **The field `dr` at ANY run constants admissible for `qStar`** (`QPDRL.RunConstStmt`, any `C_box`,
`d*`): the late core rows there give them at `QUFin.Cs`, `d* = 2` (`QUFin.lateCoreBox_Cs_of`), then
`QUFin.dr_now`. -/
theorem dr_at_consts (hγ : (F3 P QUConst.qStar).InRange γ) {C : I1BRun.Consts} {βB dstar : ℝ}
    (hK : QPDRL.RunConstStmt P QUConst.qStar γ C βB dstar)
    (hext : QPDRL.ExtLateStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (hfree : QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (hcore : QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ C dstar QUConst.qStar.CQ) :
    QPRLK.DRT1Hyp'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 :=
  QUFin.dr_now hγ hext hfree (QUFin.lateCoreBox_Cs_of hγ hK hcore)

/-- **At `qStar` no admissible run constants escape a failure of the late core rows at `Cs`, `d* = 2`**
(contrapositive of `QUFin.lateCoreBox_Cs_of`: `RunConstStmt` pins `β_B τ / 2 − κ_B = qStar.δ = 1`, so every
admissible rate `3 b̃^{τ m}` is at most the rate `3 ε^{(1+κ_B) m}` at `Cs`, `QUFin.rate_le_s`). -/
theorem not_lateCore_of_not_Cs (hγ : (F3 P QUConst.qStar).InRange γ)
    (hno : ¬ QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Cs hγ) 2
      QUConst.qStar.CQ)
    {C : I1BRun.Consts} {βB dstar : ℝ} (hK : QPDRL.RunConstStmt P QUConst.qStar γ C βB dstar) :
    ¬ QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ C dstar QUConst.qStar.CQ :=
  fun h => hno (QUFin.lateCoreBox_Cs_of hγ hK h)

/-- **A failure of the late core rows at `Cs`, `d* = 2` at one coupling makes `RemainingNowPB P`
unsatisfiable** (every frame route gives them: `late_of_frozenRoute`). -/
theorem not_remainingNowPB_of_lateCore (hγ : (F3 P QUConst.qStar).InRange γ)
    (hno : ¬ QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Cs hγ) 2
      QUConst.qStar.CQ) : ¬ RemainingNowPB P := fun h => by
  obtain ⟨Rt, βf, Jf, Mf, Nf, hd⟩ := h.dr_route γ hγ
  exact hno (late_of_frozenRoute hd).2

end Consts

end QUFinP

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUFinP
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Price QPRLT1 QPRLK QXFinal3

def LocReadg (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ) (N : ℕ) :
    Prop :=
  (∃ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
      RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j ∧ 0 < L ∧
        x = QPT2Moment.sample (coords e) ω ∧ N = j + 1) ∨
    (∃ (n : ℕ) (B : Finset ℤ),
      (rowBase'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n (r, B)).Nonempty ∧
        jOf (F3g Crec P QUConst.qStar).par e ≠ 0 ∧
        x ∈ Dr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n (r, B) ∧ N = jOf (F3g Crec P QUConst.qStar).par e)

end QUFinP
namespace QUFinP
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Price QPRLT1 QPRLK QXFinal3
variable {P : DisorderLaw} {γ : ℝ}

theorem ext_of_opInRg (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ho : ∀ L e r x N, (LocReadg Crec) P γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L) x t) :
    QPDRL.ExtLateStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ := by
  intro L e n r hne hj x hx
  exact QUSup.ext_of_opIn (QUDRFin.legal_F3g P QUConst.qStar hγ) (QUSur.hCA_F3g (Crec := Crec) P QUConst.qStar γ) hne
    (fun y hy t ht => ho L e r.1 y _ (Or.inr ⟨n, r.2, hne, hj, hy, rfl⟩) t ht) x hx

theorem t1ResB_of_opIng (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ho : ∀ L e r x N, (LocReadg Crec) P γ L e r x N → ∀ t < N,
      QUSur.OpInLoc (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L) x t)
    (hF : ∀ L e r ω H μ j, RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L →
      ∀ t < j, QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t)
    (hreach : ReachR (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (KBg Crec P QUConst.qStar 4000 0)
      (KmBg Crec P QUConst.qStar 4000 0) (KgBg Crec P QUConst.qStar 4000 0)) :
    (T1ResBg Crec) P QUConst.qStar γ 4000 0 := by
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hCA := (QUSur.hCA_F3g (Crec := Crec)) P QUConst.qStar γ
  refine ⟨fun L e r ω H μ j hW hL0 => ?_, fun L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid => ?_⟩
  · have hR : (LocReadg Crec) P γ L e r (QPT2Moment.sample (coords e) ω) (j + 1) :=
      Or.inl ⟨ω, H, μ, j, hW, hL0, rfl, rfl⟩
    have hj := QUSur.jOf_wit hL hW
    exact QUSup.locSupp_F3_of_opIng P QUConst.qStar hγ hW
      (fun t ht => ho L e r _ _ hR t (by omega)) (hF L e r ω H μ j hW hL0)
  · have hR : (LocReadg Crec) P γ L e r (QPT2Moment.sample (coords e) ω) (j + 1) :=
      Or.inl ⟨ω, H, μ, j, hW, hL0, rfl, rfl⟩
    exact ⟨hreach L e r ω H μ j hW hL0 k hk hw hlc hpass hiv hmid,
      QUSup.outF_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => hF L e r ω H μ j hW hL0 t (by omega)) _,
      QUSup.outC_of_opIn hL hCA hW (k := k) (by omega)
        (fun t ht => ho L e r _ _ hR t (by omega)) _⟩

end QUFinP
namespace QUFinP
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Price QPRLT1 QPRLK QXFinal3

structure FrozenRouteg (P : DisorderLaw) (γ : ℝ) (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (Rt : QUO2a.Route (F3g Crec P QUConst.qStar)) (βf : ℝ) (Jf : QUO2a.WtFam) (Mf : QUO2a.EndFam)
    (Nf : QUO2a.SumFam) : Prop where
  /-- P3b (gauge) -/
  gauge : QUO2a.GaugeStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt
  /-- P4, free rows -/
  frozen_free : QUO2a.FrozenFreeStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt βf
  /-- P4, core rows with the core closure, at the run constants `(QUFin.Csg Crec)`, `d* = 2` -/
  frozen_core : QUO2a.FrozenCoreStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt (QUFin.Csg Crec hγ) 2
    QUConst.qStar.CQ Nf
  /-- P5 (sensitivity) -/
  sens : QUO2a.SensStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf
  /-- P6 (endpoint moduli) -/
  endp : QUO2a.EndStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt Mf
  /-- P7, product form -/
  prod : QUO2a.ProdStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf Mf Nf
  /-- P7, free closure -/
  closure : QUO2a.FreeClosure (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt βf Nf

end QUFinP
namespace QUFinP
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun
open QPT1Price QPRLT1 QPRLK QXFinal3
variable {P : DisorderLaw} {γ : ℝ} {hγ : (F3g Crec P QUConst.qStar).InRange γ}
  {Rt : QUO2a.Route (F3g Crec P QUConst.qStar)} {βf : ℝ} {Jf : QUO2a.WtFam} {Mf : QUO2a.EndFam} {Nf : QUO2a.SumFam}

theorem late_of_frozenRouteg (h : (FrozenRouteg Crec) P γ hγ Rt βf Jf Mf Nf) :
    QUAudDR.LateFreeExStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ ∧
      QUFin.LateCoreBoxStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Csg Crec hγ) 2 QUConst.qStar.CQ :=
  ⟨QUO2a.late_free_F3g h.gauge h.frozen_free h.sens h.endp h.prod h.closure,
    QUO2a.late_core_F3g hγ h.gauge h.frozen_core h.sens h.endp h.prod⟩

end QUFinP
