import imbrie.QAEncoderProtectedRadius
import imbrie.QAEncoderProtectedTight
import imbrie.QAEncoderProtectedCanonicalStep
import imbrie.QAGaugeWindowReady

/-! # Readiness of both trajectories on the collar -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}

local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀

omit [QRPC.Adm Crec] in
theorem reach_inner (hj : j < J₀) :
    ∀ z ∈ V₀ j, ∀ w : Fin L, w.val ≤ z.val + 617 * QPConstEx.aT (j+1) →
      z.val ≤ w.val + 617 * QPConstEx.aT (j+1) → w ∈ Z₀ j := by
  rw [Local.window_step hj]
  intro z hz w hw hw'
  refine QULk.reachMargin 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀ j z hz w ?_ ?_
  all_goals unfold QULd.pF; omega

theorem ready_run {R : QUO2aRun.Prov L} {cn : QUO2aRun.TabMode}
    (hγ : (F₀).InRange γ) (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hj : j < J₀)
    (h : Access (QUO2aRun.runR F₀ p₀ γ L e r.1 R cn x j).Y (617 * QPConstEx.aT (j+1)))
    (hb : I1RPShell.Book (QUO2aRun.runR F₀ p₀ γ L e r.1 R cn x j).Y) :
    QAGauge.Ready (Z₀ j) (V₀ j) ((F₀).Pr γ (QPRLT1.ofBox e x))
      (QUO2aRun.runR F₀ p₀ γ L e r.1 R cn x j) := by
  have hh := (before_after_herm (F := F₀) (p := p₀) (γ := γ) (L := L) (e := e) (r := r)
    (x := x) (R := R) (cn := cn) (j := j)).1
  have hr' := QRS5P.rowReg (QUDRFin.legal_F3g P QUConst.qStar hγ)
    (hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) hx.1
  exact ⟨fun i _ => h.read hh hb i,hh,disjoint_reg hr' hj,local_win (R := R) (cn := cn) hγ hx hj,
    fun _ hv => QAGauge.touching_inside h.diam (reach_inner hj) hv⟩

theorem pair_ready (hs : QFTyIR3.StripNeedC Crec P) (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀) :
    QAGauge.PairReady TG j (Z₀ j) (V₀ j) := by
  have ok := shifted_ok hγ hr hx hy
  obtain ⟨ha,hb⟩ := both_access hs hγ hr hx hy hj
  refine ⟨ready_run (R := (TG).R) (cn := (TG).cn) hγ hr hx hj ha (ok.okA j hj).book,
    ready_run (R := (TG).R1) (cn := (TG).cn) hγ hr hy hj hb (ok.okB j hj).book,
    ?_,rfl,QAGauge.low_Cres,?_⟩
  · intro i hi u v huv
    unfold QAGauge.localRef QAGauge.refOn
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun a _ => ha.dg a huv
  · intro i
    exact le_trans (by rw [QPConstEx.aT_zero]; norm_num : 2 ≤ QPConstEx.aT 0)
      ((grades_here (x := x) (y := y) (r := r) (e := e) (L := L) (i := 0) hγ).ordinary
        j (Nat.zero_le j) i)

theorem earlier_shell (hγ : (F₀).InRange γ) :
    QPConstEx.ashT j ≤ (TG).W.P.ashell ((TG).rA j).Y.st.k := by
  have h := QPBXBitsGeo.ashT_le_aT j
  exact h.trans ((grades_here (x := x) (y := y) (r := r) (e := e) (L := L) (i := j) hγ).shell j le_rfl)

theorem normal_grades (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀) :
    PX.J4 (TG).W.P ((TG).rA j).Y.st := by
  let T := TG
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have ok := shifted_ok hγ hr hx hy
  exact QAGauge.wRunR_grades T.par T.W T.R T.cn T.ω T.o T.Y0 T.F0 T.H
    (grades_here (x := x) (y := y) (r := r) (e := e) (L := L) (i := 0) hγ).valid
    (QAGauge.start_grades (F := F₀) (γ := γ) hL T.ω (QPRLT1.maskL e r.1) T.ω 0 ((F₀).plus L)) J₀
    (fun i hi => (ok.okA i hi).selFin) j hj.le

end Prices
end QAProtected
