import imbrie.QRRAEnd
import imbrie.QRRAGauge
import imbrie.QRRAS2
import imbrie.QUFinPB
import imbrie.QUFinPKB
import imbrie.I1OpRun
import imbrie.QUO2aRun
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPFRowGenSens
import imbrie.QPFRowGenEnd
import imbrie.QPS2IFilt
import imbrie.QPS2Inv
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QXFinal3

/-! # QRRASpine · the repaired route wired into the spine

Log: `imbrie/QR_RA_log.md`.

The spine selects its frame route in ONE place: `QUFinP.RemainingNowPB.dr_route` (`∃ Rt …, FrozenRoute …`,
consumed by `QUFinP.dr_of_PB` → `qaStatement_of_remainingNowPB`). Here:

* `sensG_AC`, **`sensStmt_routeA_F3`**: P5 (`QUO2a.SensStmt` at `QUO2b.routeA`, weights `16·1813(1+C) ε^{160 P_b}`)
  from S2's residual `S2Res` at every pair of every witnessed row (`QRRA.sens_AC`);
* **`endStmt_routeA_F3`**: P6 at `QUO2b.routeA` from `QRD7.CollarOpIn` and `RelModGC` (`QRRA.endGR_P6_F3_AC'`);
* `FrozenRouteAC`, **`frozenRoute_of_AC`**: a `QUFinP.FrozenRoute` at `QUO2b.routeA` with P3b and P6 discharged
  (P3b from `CollarOpIn`, `QRRA.gaugeStmt_routeA_F3`);
* `RemainingNowAC`, **`qaStatement_of_remainingNowAC`**: `QAStatement P` with `dr_route` replaced by the repaired
  route; the other five fields are those of `RemainingNowPB`;
* admissibility of the route: `runG_modeOf_eq` (the canonical-table copy at the run's own rotations IS the run,
  under (TC)), `runG_modeOf_eq_of_loc` (from `LocRunHypG`).
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QRRA

open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpRun QUO2aRun QPFRow QPFRowGen QPS2
  QPRun QPT1Price QPRLT1 QPRLK

/-! ## 1. P5 as a frozen statement -/

section SensG
variable (ρ : FormalRow)

/-- **P5 (`SensGR`) on `routeAC` from S2's residual** at every pair of `Pr` (real frozen run). -/
theorem sensGR_AC {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {C ε Γ : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ)) (Pf : Bix → ℕ)
    (φ : Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ) (hθP : ∀ k, 0 ≤ θP k) (hθS : ∀ k, 0 ≤ θS k)
    (hsum : ∑ k ∈ range ρ.clock, thetaPS θP θS k ≤ 1 / 2)
    (h : ∀ x y, Pr x y → S2Res (routeAC ρ) (fun _ _ => id) x y C ε Γ Pf φ θP θS) :
    QPFRowRad.SensGR (routeAC ρ) D Pr (fun b _ => 16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ))) := by
  refine ⟨fun b _ y _ => ?_, fun x y hxy => ?_⟩
  · have := Real.rpow_nonneg hε.le ((160 : ℝ) * (Pf b : ℝ))
    positivity
  · rw [phiR_eq, phiR_eq, ← stZF_id, ← stZF_id]
    exact sens_AC (fun _ _ => id) x y metaZF_id (hermFl_id y) hC hε hε1 hΓ0 hΓ Pf φ θP θS hθP hθS hsum
      (h x y hxy)

/-- **P5 (`SensG`, the pair form) on `routeAC`.** -/
theorem sensG_AC {C ε Γ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ)
    (hΓ : Γ ≤ ε ^ (160 : ℝ)) (Pf : Bix → ℕ) (φ : Bix → Fin ρ.L → ℝ) (θP θS : ℕ → ℝ)
    (hθP : ∀ k, 0 ≤ θP k) (hθS : ∀ k, 0 ≤ θS k) (hsum : ∑ k ∈ range ρ.clock, thetaPS θP θS k ≤ 1 / 2)
    (h : ∀ x ∈ ρ.dom, ∀ y ∈ ρ.dom, S2Res (routeAC ρ) (fun _ _ => id) x y C ε Γ Pf φ θP θS) :
    SensG (routeAC ρ) (fun b _ => 16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ))) := by
  have hR := sensGR_AC ρ (D := ρ.dom) (Pr := fun x y => x ∈ ρ.dom ∧ y ∈ ρ.dom) hC hε hε1 hΓ0 hΓ Pf φ θP θS
    hθP hθS hsum (fun x y hxy => h x hxy.1 y hxy.2)
  exact ⟨hR.1, fun _ x hx y hy _ => hR.2 x y ⟨hx, hy⟩⟩

end SensG

/-! ## 2. The family statements at `F3` on `QUO2b.routeA` -/

section F3
open QXFinal3

/-- **P5 at QUO2b's `routeA` at `F3 P q`** (`QUO2a.SensStmt`), weights `16·1813(1+C) ε^{160 P_b}`, from S2's
residual `S2Res` at every pair of points of `Dr''` of every witnessed later-clock row. -/
theorem sensStmt_routeA_F3 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) {C ε Γ : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ))
    (Pf : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → ℕ) (φ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → Fin L → ℝ)
    (θP θS : (L : ℕ) → CD.Key → ℕ → RowKey'' → ℕ → ℝ)
    (hθP : ∀ L e n r k, 0 ≤ θP L e n r k) (hθS : ∀ L e n r k, 0 ≤ θS L e n r k)
    (h : QPFRow.AtRows (F3 P q) par' γ fun L e n r =>
      (∑ k ∈ range (rowI (F3 P q) par' γ L e n r).clock, thetaPS (θP L e n r) (θS L e n r) k ≤ 1 / 2) ∧
      ∀ x ∈ (rowI (F3 P q) par' γ L e n r).dom, ∀ y ∈ (rowI (F3 P q) par' γ L e n r).dom,
        S2Res (routeAC (rowI (F3 P q) par' γ L e n r)) (fun _ _ => id) x y C ε Γ (Pf L e n r) (φ L e n r)
          (θP L e n r) (θS L e n r)) :
    QUO2a.SensStmt (F3 P q) par' γ (QUO2b.routeA (F3 P q) par' γ)
      (fun L e n r b _ => 16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf L e n r b : ℝ))) := by
  refine (QPFRow.sensStmt_iff _ _).2 fun L e n r hr h0 => ?_
  beta_reduce
  rw [routeAC_rowI]
  exact sensG_AC _ hC hε hε1 hΓ0 hΓ (Pf L e n r) (φ L e n r) (θP L e n r) (θS L e n r) (hθP L e n r)
    (hθS L e n r) (h L e n r hr h0).1 (h L e n r hr h0).2

/-- The endpoint moduli of the repaired route. -/
def MfAC (θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → (e : CD.Key) → coords e → ℝ) : QUO2a.EndFam :=
  fun L e n r b _ c => 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θ L e n r b e c

/-- **P6 at QUO2b's `routeA` at `F3 P q`** from `QRD7.CollarOpIn` and the relative modulus `RelModGC` of the
repaired gauge run (on every `relP S`). -/
theorem endStmt_routeA_F3 (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ) (hcol : QRD7.CollarOpIn P q par' γ)
    (θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → (e : CD.Key) → coords e → ℝ)
    (hrel : QPFRow.AtRows (F3 P q) par' γ fun L e n r => ∀ S,
      RelModGC (rowI (F3 P q) par' γ L e n r) (relP (rowI (F3 P q) par' γ L e n r) S) S (θ L e n r · e)) :
    QUO2a.EndStmt (F3 P q) par' γ (QUO2b.routeA (F3 P q) par' γ) (MfAC θ) := by
  refine (QPFRow.endStmt_iff _ _).2 fun L e n r hr h0 => ?_
  beta_reduce
  rw [routeAC_rowI]
  have h := endG_of_GR fun S => endGR_P6_F3_AC' P q hγ hcol (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hr h0 (θ L e n r · e) (fun _ _ hxy => ⟨hxy.1, hxy.2.1⟩) (hrel L e n r hr h0 S)
  have e42 : (4 : ℝ) / 2 = 2 := by norm_num
  rw [e42] at h
  exact h

end F3

/-! ## 3. The frozen route at `qStar` and the spine -/

section Spine
open QXFinal3 QUFinP

/-- **The frozen statements of the repaired route at `F3 P qStar`**, P3b and P6 replaced by their inputs
(`CollarOpIn`, `RelModGC`). -/
structure FrozenRouteAC (P : DisorderLaw) (γ : ℝ) (hγ : (F3 P QUConst.qStar).InRange γ) (βf : ℝ)
    (Jf : QUO2a.WtFam) (θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → (e : CD.Key) → coords e → ℝ)
    (Nf : QUO2a.SumFam) : Prop where
  /-- P3b and P6 (base point): the plain operator clause at the untested births (QRD7's residual) -/
  collar : QRD7.CollarOpIn P QUConst.qStar QUConst.qStar.par1 γ
  /-- P4, free rows -/
  frozen_free : QUO2a.FrozenFreeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeA (F3 P QUConst.qStar) QUConst.qStar.par1 γ) βf
  /-- P4, core rows -/
  frozen_core : QUO2a.FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeA (F3 P QUConst.qStar) QUConst.qStar.par1 γ) (QUFin.Cs hγ) 2 QUConst.qStar.CQ Nf
  /-- P5 (`sensStmt_routeA_F3` supplies it from `S2Res`) -/
  sens : QUO2a.SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeA (F3 P QUConst.qStar) QUConst.qStar.par1 γ) Jf
  /-- P6's relative modulus on the repaired gauge run -/
  rel : QPFRow.AtRows (F3 P QUConst.qStar) QUConst.qStar.par1 γ fun L e n r => ∀ S,
    RelModGC (rowI (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (relP (rowI (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S) S (θ L e n r · e)
  /-- P7, product -/
  prod : QUO2a.ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeA (F3 P QUConst.qStar) QUConst.qStar.par1 γ) Jf (MfAC θ) Nf
  /-- P7, free closure -/
  closure : QUO2a.FreeClosure (F3 P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeA (F3 P QUConst.qStar) QUConst.qStar.par1 γ) βf Nf

/-- **The repaired route is a `QUFinP.FrozenRoute`.** -/
theorem frozenRoute_of_AC {P : DisorderLaw} {γ : ℝ} {hγ : (F3 P QUConst.qStar).InRange γ} {βf : ℝ}
    {Jf : QUO2a.WtFam} {θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → (e : CD.Key) → coords e → ℝ}
    {Nf : QUO2a.SumFam} (h : FrozenRouteAC P γ hγ βf Jf θ Nf) :
    FrozenRoute P γ hγ (QUO2b.routeA (F3 P QUConst.qStar) QUConst.qStar.par1 γ) βf Jf (MfAC θ) Nf :=
  ⟨gaugeStmt_routeA_F3 P QUConst.qStar QUConst.qStar.par1 hγ h.collar, h.frozen_free, h.frozen_core, h.sens,
    endStmt_routeA_F3 P QUConst.qStar QUConst.qStar.par1 hγ h.collar θ h.rel, h.prod, h.closure⟩

/-- **The final input on the repaired route**: `QUFinP.RemainingNowPB` with `dr_route` replaced by the frozen
statements of `QUO2b.routeA` (= `routeAC`). -/
structure RemainingNowAC (P : DisorderLaw) : Prop where
  opIn : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r x N, LocRead P γ L e r x N → ∀ t < N,
    QUSur.OpInLoc (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L) x t
  opInF : ∀ γ, (F3 P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3 P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t
  reach : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    ReachR (F3 P QUConst.qStar) QUConst.qStar.par1 γ (KB P QUConst.qStar 4000 0) (KmB P QUConst.qStar 4000 0)
      (KgB P QUConst.qStar 4000 0)
  t2 : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QULn.T2RunsND (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ 0 4000
  /-- `dr`, later clocks: the frozen statements of the repaired route -/
  dr_AC : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ), ∃ (βf : ℝ) (Jf : QUO2a.WtFam)
    (θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → (e : CD.Key) → coords e → ℝ) (Nf : QUO2a.SumFam),
    FrozenRouteAC P γ hγ βf Jf θ Nf
  bx : ∀ γ, (F3 P QUConst.qStar).InRange γ →
    QPBX.BXTheorem (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ (cBX QUConst.qStar)

/-- `RemainingNowAC` gives `RemainingNowPB` (route `QUO2b.routeA`). -/
theorem remainingNowPB_of_AC {P : DisorderLaw} (h : RemainingNowAC P) : RemainingNowPB P where
  opIn := h.opIn
  opInF := h.opInF
  reach := h.reach
  t2 := h.t2
  dr_route := fun γ hγ => by
    obtain ⟨βf, Jf, θ, Nf, hd⟩ := h.dr_AC γ hγ
    exact ⟨QUO2b.routeA (F3 P QUConst.qStar) QUConst.qStar.par1 γ, βf, Jf, MfAC θ, Nf, frozenRoute_of_AC hd⟩
  bx := h.bx

/-- **`QAStatement P` on the repaired route.** -/
theorem qaStatement_of_remainingNowAC (P : DisorderLaw) (h : RemainingNowAC P) : ImbrieModel.QAStatement P :=
  qaStatement_of_remainingNowPB P (remainingNowPB_of_AC h)

end Spine

/-! ## 4. Admissibility of the route: its copy at the run's own rotations is the run -/

section Adm
variable (ρ : FormalRow)

/-- **The canonical-table copy is a valid run**: at the run's own rotations, with the tables of `T` written
canonically, the copy IS the run (`FC.wRunC`) whenever (TC) holds at the births of `T` before the clock. -/
theorem runG_modeOf_eq (T : Bix → Prop) (x : ρ.κ → ℝ) (N : ℕ)
    (htc : ∀ j < N, QRD7.TabCanonG ρ (modeOf T) x j) :
    runG ρ (ownG ρ x) (modeOf T) x N =
      FC.wRunC ρ.par' (W ρ x) (ρ.F.D ρ.L) (ρ.emb x) 0 (start ρ x) I1Geom.reg0 ρ.hist N := by
  rw [← runG_own]
  refine wRunR_mode_congr ρ.par' (W ρ x) _ _ _ _ _ N (fun _ _ _ _ => rfl) (fun j hj τ hτ => ?_)
  have hT : T (j, (birthsAt ρ.hist j).get τ.1) := by
    by_contra hn
    exact hτ (decide_eq_false hn)
  exact htc j hj τ (decide_eq_true hT)

/-- **The same from `LocRunHypG`** (rule `D_full`): at every point where the local run satisfies QUGCd's support
hypotheses, the route's copy with canonical tables at the tested births is the run, at every clock up to the
row's. -/
theorem runG_modeOf_eq_of_loc (hD : ρ.F.D ρ.L = QPDFull.Dfull ρ.L) (x : ρ.κ → ℝ) (hloc : QRD7.LocRunHypG ρ x)
    {N : ℕ} (hN : N ≤ ρ.clock) :
    runG ρ (ownG ρ x) (modeOf ρ.tst) x N =
      FC.wRunC ρ.par' (W ρ x) (ρ.F.D ρ.L) (ρ.emb x) 0 (start ρ x) I1Geom.reg0 ρ.hist N :=
  runG_modeOf_eq ρ ρ.tst x N fun _ hj => tabCanonG_of_loc ρ hD _ x hloc (lt_of_lt_of_le hj hN)

end Adm

end QRRA

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QRRA
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpRun QUO2aRun QPFRow QPFRowGen QPS2
  QPRun QPT1Price QPRLT1 QPRLK
open QXFinal3

theorem endStmt_routeA_F3g (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (hcol : (QRD7.CollarOpIng Crec) P q par' γ)
    (θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → (e : CD.Key) → coords e → ℝ)
    (hrel : QPFRow.AtRows (F3g Crec P q) par' γ fun L e n r => ∀ S,
      RelModGC (rowI (F3g Crec P q) par' γ L e n r) (relP (rowI (F3g Crec P q) par' γ L e n r) S) S (θ L e n r · e)) :
    QUO2a.EndStmt (F3g Crec P q) par' γ (QUO2b.routeA (F3g Crec P q) par' γ) (MfAC θ) := by
  refine (QPFRow.endStmt_iff _ _).2 fun L e n r hr h0 => ?_
  beta_reduce
  rw [routeAC_rowI]
  have h := endG_of_GR fun S => endGR_P6_F3_AC'g P q hγ hcol (cp := 833) (r0 := 0) le_rfl (by norm_num)
    (by norm_num) hr h0 (θ L e n r · e) (fun _ _ hxy => ⟨hxy.1, hxy.2.1⟩) (hrel L e n r hr h0 S)
  have e42 : (4 : ℝ) / 2 = 2 := by norm_num
  rw [e42] at h
  exact h

end QRRA
namespace QRRA
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpRun QUO2aRun QPFRow QPFRowGen QPS2
  QPRun QPT1Price QPRLT1 QPRLK
open QXFinal3 QUFinP

structure FrozenRouteACg (P : DisorderLaw) (γ : ℝ) (hγ : (F3g Crec P QUConst.qStar).InRange γ) (βf : ℝ)
    (Jf : QUO2a.WtFam) (θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → (e : CD.Key) → coords e → ℝ)
    (Nf : QUO2a.SumFam) : Prop where
  /-- P3b and P6 (base point): the plain operator clause at the untested births (QRD7's residual) -/
  collar : (QRD7.CollarOpIng Crec) P QUConst.qStar QUConst.qStar.par1 γ
  /-- P4, free rows -/
  frozen_free : QUO2a.FrozenFreeStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) βf
  /-- P4, core rows -/
  frozen_core : QUO2a.FrozenCoreStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) (QUFin.Csg Crec hγ) 2 QUConst.qStar.CQ Nf
  /-- P5 (`sensStmt_routeA_F3` supplies it from `S2Res`) -/
  sens : QUO2a.SensStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) Jf
  /-- P6's relative modulus on the repaired gauge run -/
  rel : QPFRow.AtRows (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ fun L e n r => ∀ S,
    RelModGC (rowI (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
      (relP (rowI (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r) S) S (θ L e n r · e)
  /-- P7, product -/
  prod : QUO2a.ProdStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) Jf (MfAC θ) Nf
  /-- P7, free closure -/
  closure : QUO2a.FreeClosure (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ
    (QUO2b.routeA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) βf Nf

end QRRA
namespace QRRA
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpRun QUO2aRun QPFRow QPFRowGen QPS2
  QPRun QPT1Price QPRLT1 QPRLK
open QXFinal3 QUFinP

theorem frozenRoute_of_ACg {P : DisorderLaw} {γ : ℝ} {hγ : (F3g Crec P QUConst.qStar).InRange γ} {βf : ℝ}
    {Jf : QUO2a.WtFam} {θ : (L : ℕ) → CD.Key → ℕ → RowKey'' → Bix → (e : CD.Key) → coords e → ℝ}
    {Nf : QUO2a.SumFam} (h : (FrozenRouteACg Crec) P γ hγ βf Jf θ Nf) :
    (FrozenRouteg Crec) P γ hγ (QUO2b.routeA (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ) βf Jf (MfAC θ) Nf :=
  ⟨gaugeStmt_routeA_F3g P QUConst.qStar QUConst.qStar.par1 hγ h.collar, h.frozen_free, h.frozen_core, h.sens,
    endStmt_routeA_F3g P QUConst.qStar QUConst.qStar.par1 hγ h.collar θ h.rel, h.prod, h.closure⟩

end QRRA
