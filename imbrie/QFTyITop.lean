import imbrie.QRSM
import imbrie.DStarPresentation
import imbrie.QPD4Wit
import imbrie.QPRLKey
import imbrie.QPRLT1
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceRow
import imbrie.QXFinal
import imbrie.QXFinal2
import imbrie.QXFinal3

/-! # QFTyITop · the Type I input `QRSM.TypeISrcg` from named leaves (QA workflow, lead file, round 1)

Log: `imbrie/QF_TYI_log.md`. New file; nothing existing is edited.

`QR3P.Gen.qaStatement_3Q_topKP` reads its field `typeI : (QRSM.TypeISrcg Crec) P` (at `Crec = ConstRec.new`), where
`TypeISrcg Crec P := RowsSrcg Crec P ∨ DRSrcg Crec P` (`QRSM.lean`, end of file).

**Route decision (lead, 2026-12-09): the disjunct `RowsSrcg`.** `DRSrcg` is not pursued:
* its field `dr_AC` contains `frozen_core : QUO2a.FrozenCoreStmt … (routeA …)`, believed FALSE as typed at large tags
  (`QR_S4C_log.md` §1: `Φ(y, π x x) − eigΛ(y)` compares base frames with moved frames; the frame gap of an early
  tested birth nested in the core does not fit `2 b̃^m` once `m ≳ u·P_b`) [paper, not re-derived here];
* its `opIn` is the plain clause at EVERY `LocReadg` point (both disjuncts), strictly more than `RowsSrcg.opIn`
  (`QRD4S.OpInWg`: row-witness samples only), and it needs `reach` and the whole frame route (P3b–P7) besides.
`RowsSrcg`'s third field `rows_late` is reduced here, through the `D*` chain without `chart`
(`DStarSpine.rowsLateC_qStar_noChart`, ported to `F3g`), to two leaves: the witness agreement `WitAgreeC` at `F3g`
(proved at `F3` as `QPD4.witAgreeC_F3`; port) and the radial row data `radD` on `D*`.

Leaves of **`typeISrcg_of_leaves`** (all at `F3g Crec P qStar`, `par' = qStar.par1`):
* `QRD4S.OpInWg Crec P` — the completed-run operator clause at row-witness samples, clocks `t < j + 1`;
* `OpInFLeaf Crec P` — the formal-run operator clause at row-witness samples, clocks `t < j`
  (verbatim the field `opInF` of `QRSM.RowsSrcg`);
* `WitAgreeLeaf Crec P` — `QPD4.WitAgreeC` at every row key with `0 < L` (the `L = 0` case is proved here);
* `RadDLeaf Crec P` — `FreeRowRad ∨ CoreRowRad` on `QCDom.DStar` at every canonical later-clock row.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel QPT1Def QXFinal QXFinal2

namespace QFTyITop
open QPT1Price QPT1PriceRow QPRLT1 QPRLK QXFinal3 QPD4

/-! ## 1. The leaves (frozen statements) -/

/-- **LEAF `opInF`**: verbatim the field `opInF` of `QRSM.RowsSrcg Crec P`. -/
def OpInFLeaf (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e r ω H μ j,
    RowWit (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ω H μ j → 0 < L → ∀ t < j,
      QUSur.OpInForm (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r ((F3g Crec P QUConst.qStar).D L)
        (QPT2Moment.sample (coords e) ω) t

/-- **LEAF (port) `WitAgreeC` at `F3g`**, for `0 < L` (the `F3` statement is `QPD4.witAgreeC_F3`, proved). -/
def WitAgreeLeaf (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey''), 0 < L →
    WitAgreeC (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r

/-- **LEAF `radD`**: radial row data on `D*` at every canonical later-clock row (the input `rad` of
`QPD4.rowsLate_dStarC`, at `F3g Crec P qStar`). -/
def RadDLeaf (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) : Prop :=
  ∀ γ, (F3g Crec P QUConst.qStar).InRange γ → ∀ L e n (r : RowKey''),
    (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
    jOf (F3g Crec P QUConst.qStar).par e ≠ 0 →
    Nonempty (QCPair.FreeRowRad e
        (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
      Nonempty (QCPair.CoreRowRad (F3g Crec P QUConst.qStar) γ e n
        (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))

/-! ## 2. The `D*` chain at `F3g` without `chart` -/

section Chain
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **Isolation sets are Borel at `F3g Crec P qStar`** (`DStarPresentation.isoMeas` with `QPMR.dBorel_F3g`). -/
theorem isoMeas_qStarg (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'') :
    QUDom.IsoMeas (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e r :=
  DStarPresentation.isoMeas _ _ γ L e r QPMRStar.parBorel_qStar
    (QPMR.dBorel_F3g (Crec := Crec) P QUConst.qStar L)

/-- **`DStarSpine.rowsLateC_qStar_noChart` at `F3g Crec`**, with the witness agreement for `0 < L` as an input. -/
theorem rowsLateC_qStar_noChartg {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (prin : PrinLocT1'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)
    (gate : QPRLVGate.GateLocT1 (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ)
    (hW : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey''), 0 < L →
      WitAgreeC (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
    (radD : ∀ L e n (r : RowKey''),
      (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3g Crec P QUConst.qStar).par e ≠ 0 →
      Nonempty (QCPair.FreeRowRad e
          (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
          (Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)) ∨
        Nonempty (QCPair.CoreRowRad (F3g Crec P QUConst.qStar) γ e n
          (QCDom.DStar (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
          (Fr'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r))) :
    ∀ L e n (r : RowKey''),
      (rowBaseC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3g Crec P QUConst.qStar).par e ≠ 0 →
      Nonempty (RowCert (coords e) (rowEvC'' (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ L e n r)
        (tI (F3g Crec P QUConst.qStar) γ n) (slopeI (F3g Crec P QUConst.qStar) K1 γ n)) :=
  rowsLate_dStarC (legal_X P.densityBound hγ) QPCI.Iso.iso_const_T K1 rfl (eps_X hγ).1 (eps_X hγ).2
    (QPDRAe.κB_F3_nonnegg (Crec := Crec) P _) (QPDRAe.qm_F3_posg (Crec := Crec) P _) prin
    (QPRLVGate.tests_of gate)
    (fun L e n r _ => by
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · exact witAgreeC_of QUFinQ.witAgree_L0
      · exact hW L e n r hL)
    (fun L e n r _ => QUDom.meas_window_dStar (QPMRStar.meas_qStarg (Crec := Crec) P γ hγ L e n r)
      (isoMeas_qStarg (Crec := Crec) P γ L e r))
    radD

end Chain

/-! ## 3. The top: `RowsSrcg` and `TypeISrcg` from the four leaves -/

section Top
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **`QRSM.RowsSrcg Crec P` from the four leaves** (`rows_late` by `rowsLateC_qStar_noChartg`, with `prin` and
`gate` from `QRD4S.t1Cons_of_opInWg`). -/
theorem rowsSrcg_of_leaves (P : DisorderLaw) (hop : QRD4S.OpInWg Crec P) (hopF : OpInFLeaf Crec P)
    (hW : WitAgreeLeaf Crec P) (hrad : RadDLeaf Crec P) : QRSM.RowsSrcg Crec P :=
  ⟨hop, hopF, fun γ hγ =>
    rowsLateC_qStar_noChartg hγ (QRD4S.t1Cons_of_opInWg hop hopF γ hγ).1
      (QRD4S.t1Cons_of_opInWg hop hopF γ hγ).2 (fun L e n r hL => hW γ hγ L e n r hL) (hrad γ hγ)⟩

/-- **The Type I input of the top theorem from the four leaves** (route `RowsSrcg`). -/
theorem typeISrcg_of_leaves (P : DisorderLaw) (hop : QRD4S.OpInWg Crec P) (hopF : OpInFLeaf Crec P)
    (hW : WitAgreeLeaf Crec P) (hrad : RadDLeaf Crec P) : QRSM.TypeISrcg Crec P :=
  Or.inl (rowsSrcg_of_leaves P hop hopF hW hrad)

end Top

end QFTyITop
