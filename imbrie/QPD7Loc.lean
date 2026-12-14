import imbrie.QPD7Supp
import imbrie.QUSupWire
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUO2aRun
import imbrie.QUP3Gauge
import imbrie.QUP3F3
import imbrie.QXFinal3

/-! # QPD7Loc · D7: P3b at route B from the local run's (H1) hypotheses, without admissibility

Roadmap item D7. Log: `QP_D7_log.md`.

`QPD7Supp` derives the support fields of `QPD7.ClockOwn` from `QUDRExt.LocalAdm`. That hypothesis is FALSE at
every point of `Dr''` of some row shapes (`QUExt.not_localAdm_on_Dr`: its clause (A2) fails at the collar). The
house route around it is QUGCd's (`QUGCdRun.LocRunHyp`: the support start and, per clock, `QUGCdRun.ClockLoc`
with (A2) in operator form, `opIn` and `one`); at `F3` it follows from `opIn` alone
(`QUSup.locRunHyp_F3_of_opIn`). Here:

* **`own_supp_loc`**: (F-a) after the pass, the coarsening, (BL), (F-c) after the pass, at every clock before the
  row's, from `LocRunHyp` at `y` (with the family's rule), by `QUGCdRun.h1_wRunC` and the pass lemmas of SP2;
* **`gaugeStmt_routeA_F3_opIn`** (route B, aligned provider, canonical tables on the tested births) and
  **`gaugeStmt_routeART_F3_opIn`** (run's tables), at `F3 P q`, `γ` in range, any number of new tables per
  clock, from: `QUSur.OpInLoc` (D2's completed `opIn`) of the local run at every point of `Dr''` and every clock
  before the row's, QUO2b's `SlicesOnGuard` at the tested births, and (route A only) (TC).
  (T), (UA), (FL) are no longer hypotheses.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QPD7

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun
  PX.FC PX.GF QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUO2aRun QUP3

variable {L : ℕ}

section Gen
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist}

/-- **The pass facts of clock `j` from QUGCd's clock clauses**: (F-a), the coarsening and (F-c) after the pass,
from SP2's invariant at clock `j` and `QUGCdRun.ClockLoc` at `j`. -/
theorem pass_loc {j : ℕ} (hR : SP2.RunSC par W D ω o Y0 F0 H j) (hc : QUGCdRun.ClockLoc par W D ω o Y0 F0 H j) :
    I1VFrame.FA (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st ∧
      I1VCompose.Coarsen (wPassC par W (wRunC par W D ω o Y0 F0 H j))
        (cc (commitBs (cfg W.par (wRunC par W D ω o Y0 F0 H j).Y.st.k) (wRunC par W D ω o Y0 F0 H j).F
          (birthsAt H j))) ∧
      I1VFrame.FC (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st := by
  set x := wRunC par W D ω o Y0 F0 H j with hx
  have hπ := SP2.primOK_TC par W.P x.gt hR.s.passSupp hR.FA hR.herm hR.x2 hc.gcell hc.reg.K3 hc.diag
  have hZs : I1MPass.SInv (wPassC par W x).st := SP2.sinv_cpassC W.P x.Y _ _ hπ hR.s
  have hPO : I1TAdm.PartOK (wPassC par W x).st x.F := fun c => by
    rcases hb : x.Y.st.isPart c with _ | _
    · obtain ⟨i, hi, -⟩ := hc.pcoh.free c hb
      exact Or.inr ⟨i, hi⟩
    · obtain ⟨d, hd, he⟩ := hc.pcoh.stored c hb
      exact Or.inl ⟨d, hd, he⟩
  exact ⟨SP2.FA_cpassC W.P x.Y _ _ hR.FA,
    I1TAdm.coarsen_of (Z := wPassC par W x) (c := cfg W.par x.Y.st.k) (bs := birthsAt H j) hPO hc.cells,
    fun k => hZs.diag k⟩

end Gen

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'')
  (y : coords e → ℝ)

/-- **(F-a), coarsening, (BL), (F-c) at every clock before the row's**, from QUGCd's `LocRunHyp` of the local run
at `y` with the family's rule. -/
theorem own_supp_loc (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) y) {j : ℕ} (hj : j < jOf F.par e) :
    I1VFrame.FA (ZAy F par' γ L e r y j).st ∧
      I1VCompose.Coarsen (ZAy F par' γ L e r y j) (Rj F par' γ L e r y j) ∧
      I1VFrame.BirthLoc (F.Pr γ (ofBox e y)) (ZAy F par' γ L e r y j) (Rj F par' γ L e r y j) (bsj r j) ∧
      I1VFrame.FC (ZAy F par' γ L e r y j).st := by
  have hrun := QUGCdRun.h1_wRunC (par := par') (W := WT F par' γ (ofBox e y)) (D := F.D L)
    (ω := ofBox e y) (o := 0) (F0 := I1Geom.reg0) (H := decH r.1.1) h.start rfl (jOf F.par e) h.clock
  have hR := (hrun j hj.le).1.1
  have hBL := ((hrun j hj.le).2 hj).1
  obtain ⟨hfa, hco, hfc⟩ := pass_loc hR (h.clock j hj)
  have key := And.intro hfa (And.intro hco (And.intro hBL hfc))
  have hrunEq : runAy F par' γ L e r y j =
      wRunC par' (WT F par' γ (ofBox e y)) (F.D L) (ofBox e y) 0
        (fstartY (F.Pr γ (ofBox e y)) (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L))
        I1Geom.reg0 (decH r.1.1) j := by
    rw [runAy_eq]
    rfl
  show I1VFrame.FA (wPassC par' (Wy F par' γ e y) (runAy F par' γ L e r y j)).st ∧
    I1VCompose.Coarsen (wPassC par' (Wy F par' γ e y) (runAy F par' γ L e r y j))
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)) ∧
    I1VFrame.BirthLoc (F.Pr γ (ofBox e y)) (wPassC par' (Wy F par' γ e y) (runAy F par' γ L e r y j))
      (regAt (Wy F par' γ e y) (bsj r j) (runAy F par' γ L e r y j)) (bsj r j) ∧
    I1VFrame.FC (wPassC par' (Wy F par' γ e y) (runAy F par' γ L e r y j)).st
  rw [hrunEq]
  exact key

/-- **`ClockOwn` from `LocRunHyp`**, (S) and (TC). -/
theorem clockOwn_of_loc (cn : TabMode) (h : QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) y) {j : ℕ}
    (hj : j < jOf F.par e) (hS : SimpleTested F par' γ L e r y j) (hTC : TabCanon F par' γ L e r y cn j) :
    ClockOwn F par' γ L e r y cn j := by
  obtain ⟨hfa, hco, hbl, hfc⟩ := own_supp_loc F par' γ L e r y h hj
  exact ⟨hfa, hco, hbl, hS, diagUnassigned_of_FC F par' γ L e r y j hfc, hTC⟩

/-- **P3b at route B (`QUO2b.routeA`), any rule `D_full` family**, from `LocRunHyp` on `Dr''`, (S) and (TC). -/
theorem gaugeStmt_routeA_locRun (hD : ∀ L, F.D L = QPDFull.Dfull L)
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ y ∈ Dr'' F par' γ L e n r,
        QUGCdRun.LocRunHyp F par' γ L e r.1 (F.D L) y ∧
          ∀ j < jOf F.par e, SimpleTested F par' γ L e r y j ∧
            TabCanon F par' γ L e r y (modeOf (QUO2a.Tst F γ L e r.1)) j) :
    QUO2a.GaugeStmt F par' γ (QUO2b.routeA F par' γ) :=
  gaugeStmt_routeA_own F par' γ hD fun L e n r hr h0 y hy j hj =>
    clockOwn_of_loc F par' γ L e r y _ (h L e n r hr h0 y hy).1 hj ((h L e n r hr h0 y hy).2 j hj).1
      ((h L e n r hr h0 y hy).2 j hj).2

end Row

/-! ## At `F3 P q`: from `opIn` -/

section F3
open QXFinal3

/-- A `rowBase''` witness is a row witness of the row key. -/
theorem rowWit_of_base {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty) :
    ∃ ω H μ j, RowWit F par' γ L e r.1 ω H μ j := by
  obtain ⟨ω, hu, H, μ, hA, hμ, hBt, j, hj, hk, hm, -⟩ := hne
  exact ⟨ω, H, μ, j, hu, hA, hμ, hBt, hj, hk, hm⟩

/-- **P3b at route B (`QUO2b.routeA`: aligned provider, canonical tables on the tested births) at `F3 P q`**, `γ`
in range, any number of new tables per clock, from D2's completed `opIn` (`QUSur.OpInLoc`) of the local run on
`Dr''`, QUO2b's `SlicesOnGuard` at the tested births, and (TC). -/
theorem gaugeStmt_routeA_F3_opIn (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ)
    (hop : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e,
        QUSur.OpInLoc (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t)
    (hG : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ j < jOf (F3 P q).par e,
        ∀ τ : TIx L (bsj r j), QUO2a.Tst (F3 P q) γ L e r.1 (j, (bsj r j).get τ.1) →
          QUO2b.SlicesOnGuard (F3 P q) par' γ L e r.1 j ((bsj r j).get τ.1) y)
    (hTC : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ j < jOf (F3 P q).par e,
        TabCanon (F3 P q) par' γ L e r y (modeOf (QUO2a.Tst (F3 P q) γ L e r.1)) j) :
    QUO2a.GaugeStmt (F3 P q) par' γ (QUO2b.routeA (F3 P q) par' γ) :=
  gaugeStmt_routeA_locRun (F3 P q) par' γ (QUP3.F3_D P q) fun L e n r hr h0 y hy => by
    obtain ⟨ω, H, μ, j, hW⟩ := rowWit_of_base hr
    exact ⟨QUSup.locRunHyp_F3_of_opIn P q hγ hW ((F3 P q).D L) y (hop L e n r hr h0 y hy),
      fun j hj => ⟨simpleTested_of (F3 P q) par' γ L e n r y hy (QUP3.F3_eps_nonneg P q γ) j
        (hG L e n r hr h0 y hy j hj), hTC L e n r hr h0 y hy j hj⟩⟩

/-- **P3b for `QUO2b.routeART` (run's tables) at `F3 P q`**, `γ` in range, any number of new tables per clock,
from `OpInLoc` on `Dr''` and `SlicesOnGuard` at the tested births. -/
theorem gaugeStmt_routeART_F3_opIn (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3 P q).InRange γ)
    (hop : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ t < jOf (F3 P q).par e,
        QUSur.OpInLoc (F3 P q) par' γ L e r.1 ((F3 P q).D L) y t)
    (hG : ∀ L e n (r : RowKey''), (rowBase'' (F3 P q) par' γ L e n r).Nonempty → jOf (F3 P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3 P q) par' γ L e n r, ∀ j < jOf (F3 P q).par e,
        ∀ τ : TIx L (bsj r j), QUO2a.Tst (F3 P q) γ L e r.1 (j, (bsj r j).get τ.1) →
          QUO2b.SlicesOnGuard (F3 P q) par' γ L e r.1 j ((bsj r j).get τ.1) y) :
    QUO2a.GaugeStmt (F3 P q) par' γ (QUO2b.routeART (F3 P q) par' γ) :=
  gaugeStmt_routeART_own (F3 P q) par' γ (QUP3.F3_D P q) fun L e n r hr h0 y hy j hj => by
    obtain ⟨ω, H, μ, j', hW⟩ := rowWit_of_base hr
    exact clockOwn_of_loc (F3 P q) par' γ L e r y _
      (QUSup.locRunHyp_F3_of_opIn P q hγ hW ((F3 P q).D L) y (hop L e n r hr h0 y hy)) hj
      (simpleTested_of (F3 P q) par' γ L e n r y hy (QUP3.F3_eps_nonneg P q γ) j (hG L e n r hr h0 y hy j hj))
      (tabCanon_false (F3 P q) par' γ L e r y j)

end F3

end QPD7

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QPD7
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1OpRun I1WRun
  PX.FC PX.GF QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUO2aRun QUP3
variable {L : ℕ}
open QXFinal3

theorem gaugeStmt_routeA_F3_opIng (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ)
    (hop : ∀ L e n (r : RowKey''), (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty → jOf (F3g Crec P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3g Crec P q) par' γ L e n r, ∀ t < jOf (F3g Crec P q).par e,
        QUSur.OpInLoc (F3g Crec P q) par' γ L e r.1 ((F3g Crec P q).D L) y t)
    (hG : ∀ L e n (r : RowKey''), (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty → jOf (F3g Crec P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3g Crec P q) par' γ L e n r, ∀ j < jOf (F3g Crec P q).par e,
        ∀ τ : TIx L (bsj r j), QUO2a.Tst (F3g Crec P q) γ L e r.1 (j, (bsj r j).get τ.1) →
          QUO2b.SlicesOnGuard (F3g Crec P q) par' γ L e r.1 j ((bsj r j).get τ.1) y)
    (hTC : ∀ L e n (r : RowKey''), (rowBase'' (F3g Crec P q) par' γ L e n r).Nonempty → jOf (F3g Crec P q).par e ≠ 0 →
      ∀ y ∈ Dr'' (F3g Crec P q) par' γ L e n r, ∀ j < jOf (F3g Crec P q).par e,
        TabCanon (F3g Crec P q) par' γ L e r y (modeOf (QUO2a.Tst (F3g Crec P q) γ L e r.1)) j) :
    QUO2a.GaugeStmt (F3g Crec P q) par' γ (QUO2b.routeA (F3g Crec P q) par' γ) :=
  gaugeStmt_routeA_locRun (F3g Crec P q) par' γ (QUP3.F3_Dg (Crec := Crec) P q) fun L e n r hr h0 y hy => by
    obtain ⟨ω, H, μ, j, hW⟩ := rowWit_of_base hr
    exact ⟨QUSup.locRunHyp_F3_of_opIng P q hγ hW ((F3g Crec P q).D L) y (hop L e n r hr h0 y hy),
      fun j hj => ⟨simpleTested_of (F3g Crec P q) par' γ L e n r y hy (QUP3.F3_eps_nonnegg (Crec := Crec) P q γ) j
        (hG L e n r hr h0 y hy j hj), hTC L e n r hr h0 y hy j hj⟩⟩

end QPD7
