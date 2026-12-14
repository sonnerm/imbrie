import imbrie.QPS6eBr
import imbrie.QPRun
import imbrie.QCIso
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QLRun
import imbrie.QPConstExFam
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QULtBox
import imbrie.QULtDiam
import imbrie.QULtIv

/-! # QPS6eBrF3 · the Theorem-A bridge of route (e)(B) at `F3`

Log: `QP_S6EBR_log.md`. At `F3 P q` on the range every hypothesis of `QPS6eBr` is a theorem
(`QXFinal.legal_X`, `QPCI.Iso.iso_const_T`, `QPConstEx.T2of_ϑ_one`, `QPConstEx.τT_pos`), so:

* **`isoMid_formal_F3`** (unconditional): at every capped shell, every record's class and every clock, the real
  formal pass state `gpassF (ZF j k)` (the real side of Dan's `ivmid2`) is isolated at a list containing the
  class's tested births, at the class's `b`-schedule.
* **`locEq_zeroBad_real_F3`** (unconditional): the per-clock filter step of route (B) against the real side.
* **`runsR_F3`**: `QULb.T2RunsR` at QULk's families with gate depth `gdB` (`KT2`, `KmT2`) from Dan's `ClsStepB`
  and the windows `RqT2B` (route C's own chain, `QULt.t2RunsNC_of` … `T2RunsGR.toT2RunsR`, at fixed families).
* **`agreeIso_F3`**: `QPGhE.AgreeIsoStmt (T3 P q) X (KmT2 …)` from `ClsStepB` and `RqT2B`. No new hypothesis.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QCIso QPT2Cat QPT2Code QPRLT2 QLRun
  QPConstEx QXFinal3

namespace QPS6eBr

variable (P : DisorderLaw) (q : Par)

/-- **The real side of the class-step comparison is isolated at `F3`** (no hypothesis but the range and the
unit box). -/
theorem isoMid_formal_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j e c) (k : ℕ) :
    IsoAt (wpar (T3 P q) (F3 P q) γ ω).P
        (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k))
        (I1OpRun.birthsAt (QULg.HF (F3 P q) γ L ω j) k) ∧
      (∀ b ∈ QPGhE.tstCls c k, b ∈ I1OpRun.birthsAt (QULg.HF (F3 P q) γ L ω j) k) ∧
      (wpar (T3 P q) (F3 P q) γ ω').P.b = (wpar (T3 P q) (F3 P q) γ ω).P.b :=
  isoMid_formal (QXFinal.legal_X P.densityBound hγ) QPCI.Iso.iso_const_T
    (T2of_ϑ_one P.densityBound q.par1 (EencOf q)) (τT_pos P.densityBound) hu hc k

/-- **The per-clock filter step of route (B) at `F3`**, unconditional. -/
theorem locEq_zeroBad_real_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j e c) (k : ℕ) {K : Finset (Fin L)} {Z' : GState L}
    (hloc : LocEq K (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k))
      Z') :
    LocEq K (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k))
      (QPFRowRing.zeroBad (wpar (T3 P q) (F3 P q) γ ω').P (QPGhE.tstCls c k) Z') :=
  locEq_zeroBad_real (QXFinal.legal_X P.densityBound hγ) QPCI.Iso.iso_const_T
    (T2of_ϑ_one P.densityBound q.par1 (EencOf q)) (τT_pos P.densityBound) hu hc k hloc

/-- **`QULb.T2RunsR` at `F3`, at QULk's families with gate depth `gdB`, from `ClsStepB` and `RqT2B`**
(route C's chain `t2RunsNC_of` → `toB` → `T2RunsN.of_box0` → `T2LocN.toLR` → `toT2RunsGR` → `toT2RunsR`,
written at the fixed families instead of under the existential of `T2LocN`). -/
theorem runsR_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp)
    (hl : QULt.ClsStepB (T3 P q) (F3 P q) γ r0 cp) (hrq : QULt.RqT2B (T3 P q) (F3 P q) γ r0 cp) :
    QULb.T2RunsR (T3 P q) (F3 P q) γ
      (QULt.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB)
      (QULt.KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := τT_pos P.densityBound
  have h := (QULt.t2RunsNC_of P q hγ hcp hl hrq).toB P q hγ
  have hN : QULn.T2RunsN (T3 P q) (F3 P q) γ
      (QULt.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB)
      (QULt.KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB) := by
    refine QULn.T2RunsN.of_box0
      (fun L ω j i t hj hf c hc =>
        ⟨fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k, fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k,
          h.cls L ω j i t hj hf c hc⟩)
      (fun L ω j i t hj hf c hc k hk => ?_)
      (fun L ω j i t _ _ c _ x hx => QULk.KT_mem _ _ _ _ L _ j hx)
      h.iv1 h.mid
      (fun L ω j i t _ _ c _ k _ => QULk.margin _ _ _ _ L _ j k)
    have hd := h.diamF L ω j i t hj hf c hc k (Nat.lt_succ_iff.1 hk)
    have hm : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
    exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
      QULk.pass _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))
  have h0 := QULn.noCap0_F3 P q γ
  have hLR : QULg.T2RunsLR (T3 P q) (F3 P q) γ
      (QULt.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB)
      (QULt.KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB) :=
    ⟨fun L ω j i t hf => hN.cls L ω j i t (QULn.one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hN.closF L ω j i t (QULn.one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hN.iv L ω j i t (QULn.one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hN.mid L ω j i t (QULn.one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hN.margin L ω j i t (QULn.one_le_of_noCap0 h0 hf) hf⟩
  exact (hLR.toT2RunsGR hL hϑ hτ rfl).toT2RunsR hL

/-- **`AgreeIsoStmt` at `F3` on QULk's `Km` family from `ClsStepB` and `RqT2B`** (D3 and the windows: Dan's
open items for route C; nothing new). -/
theorem agreeIso_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp)
    (hl : QULt.ClsStepB (T3 P q) (F3 P q) γ r0 cp) (hrq : QULt.RqT2B (T3 P q) (F3 P q) γ r0 cp)
    (X : ActualBX (F3 P q) γ) :
    QPGhE.AgreeIsoStmt (T3 P q) X (QULt.KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB) :=
  agreeIso_of_runsR (QXFinal.legal_X P.densityBound hγ) QPCI.Iso.iso_const_T
    (T2of_ϑ_one P.densityBound q.par1 (EencOf q)) (τT_pos P.densityBound) X (runsR_F3 P q hγ hcp hl hrq)

end QPS6eBr
