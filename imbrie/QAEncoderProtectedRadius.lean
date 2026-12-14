import imbrie.QAEncoderProtectedLocalFloor
import imbrie.QAEncoderProtectedShift
import imbrie.QADualWeak
import imbrie.QAGaugeWindowCR
import imbrie.QAGaugeWindowGrades
import imbrie.QAGaugeWindowStartRow
import imbrie.QAPairAway

/-! # Local radius and crowded shell estimates for either provider -/


set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX

namespace QAProtected
namespace Prices

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "ε₀" => QPConstEx.epsOf γ

variable {x y : QPT1Price.coords e → ℝ} {j : ℕ}
local notation "V₀" => Local.windows Crec P L e
local notation "TG" => shifted F₀ p₀ γ L e n r x y
local notation "Z₀" => QULk.KgT 0 (QULd.pF 833) (QUGSep.gk QPConstEx.parT) QULq.gdB L e J₀

theorem mark_start {μ : ℤ → Bool} (p : Params) (a : Birth.Stage.Numerics) (ω : Disorder)
    (plus : MBL.Config L) :
    PX.SH.HardInv 1 (LR.omegaOfMask μ) 0 (FC.fstartY p a μ ω 0 L plus) := by
  apply start_marked
  intro i hi
  rw [zero_add] at hi
  simp [transverse,LR.omegaOfMask,hi]

theorem book_floor {σ : ℝ} {w : QPT1Price.RowKey}
    (h : x ∈ QPDR.Prod (QPDRA.Ar σ e w)) {Y : PX.PW.GState L} {K : Finset (Fin L)}
    (hk : ∀ z ∈ K, (z.val : ℤ) ∈ QPT1Def.resBox e)
    (hh : PX.SH.HardInv 1 (LR.omegaOfMask (QPRLT1.maskL e w)) 0 Y) (i : Y.st.ord.idx)
    (hi : Y.st.part.phys (Y.st.ord.entry i).book ⊆ K) :
    ∃ z ∈ Y.st.part.phys (Y.st.ord.entry i).book, σ ≤ |transverse (QPRLT1.ofBox e x) (0 + z.val)| := by
  obtain ⟨z,hz,hm⟩ := hh.ord i
  have hk' := hk _ (hi hz)
  have hc := QPRLT1.resBox_subset_box e hk'
  have hu : QPRLT1.maskL e w z.val = true := by
    by_contra hn
    simp [transverse,LR.omegaOfMask,hn] at hm
    norm_num at hm
  simp [QPRLT1.maskL,hk'] at hu
  refine ⟨z,hz,?_⟩
  rw [zero_add,QUPreLine.transverse_ofBox_mem e x hc]
  exact QUJetPref.hard_of_prod h hc hk' hu

variable {R : QUO2aRun.Prov L} {cn : QUO2aRun.TabMode}
local notation "Y₀" => I1WRun.WSt.Y (QUO2aRun.runR F₀ p₀ γ L e (Prod.fst r) R cn x j)

theorem hard_raw (F : QPRun.RuleFam) (p : I1FRun.Params) (w : QPT1Price.RowKey)
    (R : QUO2aRun.Prov L) (cn : QUO2aRun.TabMode)
    (hp : (F.Pr γ (QPRLT1.ofBox e x)).Valid) (j : ℕ) :
    PX.SH.HardInv 1 (LR.omegaOfMask (QPRLT1.maskL e w)) 0 (QUO2aRun.runR F p γ L e w R cn x j).Y := by
  let T : QUNv.TwoRun L := { QARoster.pair F p γ L e w x x with R := R, cn := cn }
  have h0 : T.Y0 = FC.fstartY (F.Pr γ (QPRLT1.ofBox e x)) (F.n γ) (QPRLT1.maskL e w) (QPRLT1.ofBox e x) 0 L
      (F.plus L) := rfl
  have hh : PX.SH.HardInv 1 (LR.omegaOfMask (QPRLT1.maskL e w)) 0 T.Y0 := by
    rw [h0]
    exact mark_start _ _ _ _
  exact QAGauge.hard_run (T := T) hp hh j

theorem shifted_start_eq {F : QPRun.RuleFam} {p : I1FRun.Params} :
    (shifted F p γ L e n r x y).Y0 =
      FC.fstartY (F.Pr γ (QPRLT1.ofBox e x)) (F.n γ) (QPRLT1.maskL e r.1) (QPRLT1.ofBox e x) 0 L (F.plus L) := rfl

omit [QRPC.Adm Crec] in
theorem local_rq (hγ : (F₀).InRange γ) (hx : x ∈ D₀) (hj : j < J₀)
    (i : (Y₀).st.ord.idx)
    (hi : (Y₀).st.part.phys ((Y₀).st.ord.entry i).book ⊆ V₀ j) :
    QPConstEx.τT P.densityBound ≤ ((F₀).Pr γ (QPRLT1.ofBox e x)).rq L (Y₀).st.part
      ((Y₀).st.ord.entry i).book (Y₀).st.k := by
  have hP : ((F₀).Pr γ (QPRLT1.ofBox e x)).Valid := PX.SH.withRq_valid (F₀).bp
    (QXFinal.legal_X P.densityBound hγ).valid
  have hd := hard_raw F₀ p₀ r.1 R cn hP j
  have hk (z : Fin L) (hz : z ∈ V₀ j) : (z.val : ℤ) ∈ QPT1Def.resBox e := by
    rw [Local.window_step hj] at hz
    exact QULd.inner_mem hz
  obtain ⟨z,hz,ht⟩ := book_floor (QPRLK.Dr''_sub F₀ p₀ γ L e n r hx.1) hk hd i hi
  exact PX.RT.rqW_ge_of_hard (bp := (F₀).bp) (P := (F₀).P γ)
    (QPConstEx.τT_pos P.densityBound).le hz ht

omit [QRPC.Adm Crec] in
theorem local_win (hγ : (F₀).InRange γ) (hx : x ∈ D₀) (hj : j < J₀)
    (i : (Y₀).st.ord.idx) (hi : (Y₀).st.part.phys (Weak.base (Y₀).st i) ⊆ V₀ j) :
    0 < Weak.win ((F₀).Pr γ (QPRLT1.ofBox e x)) (Y₀).st i :=
  mul_pos ((QPConstEx.τT_pos P.densityBound).trans_le (local_rq (R := R) (cn := cn) hγ hx hj i
    (((Y₀).st.part.phys_mono (PX.SH.book_subset_base (Y₀).st i)).trans hi)))
    (Real.rpow_pos_of_pos (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).1 _)

theorem disjoint_reg {F : QPRun.RuleFam} {p : I1FRun.Params} {w : QPT1Price.RowKey}
    (h : QRS5P.RowReg F p γ L e w x) (hj : j < QPT1Price.jOf F.par e) :
    I1TCover.RegDisj (QUO2aRun.runR F p γ L e w R cn x j).F := by
  have hf : (QUO2aRun.runR F p γ L e w R cn x j).F = I1Geom.fReg F.par (QPRLT1.decH w.1) j :=
    (QRS5P.provMR h R cn j hj.le).F
  rw [hf]
  exact (h.hck j hj).regDisj

omit [QRPC.Adm Crec] in
theorem start_major (hγ : (F₀).InRange γ) (hx : x ∈ D₀) :
    QAGauge.Major (Z₀ 0) (TG).Y0 (TG).W.P.Γ := by
  rw [shifted_start_eq]
  exact QAGauge.geo_major_start (L := L) (ω := QPRLT1.ofBox e x) (μ := QPRLT1.maskL e r.1) hγ
    (fun i _ => QAPair.tr_one (QPRLK.Dr''_sub F₀ p₀ γ L e n r hx.1) i) _

omit [QRPC.Adm Crec] in
theorem start_nn : QAGauge.NonnegWeights (TG).Y0 := by
  rw [shifted_start_eq]
  exact QAGauge.NonnegWeights.start ((F₀).Pr γ (QPRLT1.ofBox e x)) ((F₀).n γ) (QPRLT1.maskL e r.1) (QPRLT1.ofBox e x) 0 ((F₀).plus L)

theorem crowd_here (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) (hy : y ∈ D₀) (hj : j < J₀) :
    QADual.CrowdHere (TG).par (TG).W.P ((TG).rA j) (V₀ j) := by
  intro ho a hc hv
  let T := TG
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  have hR := QRS5P.rowReg hL (hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) hx.1
  have ok := shifted_ok hγ hr hx hy
  have hg := QAGauge.wRunR_grades T.par T.W T.R T.cn T.ω T.o T.Y0 T.F0 T.H hR.valid
    (QAGauge.start_grades (F := F₀) (γ := γ) hL T.ω (QPRLT1.maskL e r.1) T.ω 0 ((F₀).plus L)) J₀
    (fun i hi => (ok.okA i hi).selFin) j hj.le
  have hw := QAGauge.NonnegWeights.run (T := T) (start_nn (r := r) (x := x) (y := y) (n := n) (L := L) (Crec := Crec) (P := P) (γ := γ) (e := e)) hR.valid j
  have hd := disjoint_reg (R := T.R) (cn := T.cn) hR hj
  obtain ⟨hu,hm⟩ := QAGauge.small_geo hγ
  have hl : ε₀ ≤ QPConstEx.δT := (QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)).2.le.trans (QPConstEx.εb_le_δT _)
  refine completed_here T.par rfl hR.valid hu hl hg ho hw (ok.okA j hj).book
    (QRLE.units_disj _ _ hd) ?_ (fun i hi => hm.trans (local_rq (R := T.R) (cn := T.cn) hγ hx hj i hi)) a hc hv
  intro v hm'
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm'
  exact QFEcSplit.gateAll_rA T QFEcSplit.fpT_gate j z.iv

end Prices
end QAProtected
