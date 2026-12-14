import imbrie.QAAlignedAccess
import imbrie.QAEncoderDirectOK
import imbrie.QAGaugeGateRead
import imbrie.QAGaugeGateReserve
import imbrie.QAGaugeWindowGrades
import imbrie.QAGaugeWindowHard
import imbrie.QAPairInterval
import imbrie.QAShellRun

/-! # Window floors and variation for arbitrary row providers -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX
namespace QAAligned

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ} {L : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "T₀" => QXFinal3.T3g Crec P QUConst.qStar
local notation "ε₀" => QPConstEx.epsOf γ

variable {e : CD.Key}
omit [QRPC.Adm Crec] in
theorem geo_rq (hγ : (F₀).InRange γ)
    {T : QPT2Cat.T2Par} {c : QPT2Cat.T2Class} {x : QPT2Cat.crd (QPT2Cat.QuC e) → ℝ}
    (hx : x ∈ QPGateL.domRGap T F₀ γ L e c)
    (r : QPT2Cat.KRow) (cn : QUO2aRun.TabMode) (R : QUO2aRun.Prov L) (j : ℕ) :
    let ρ := QPFRow.rowII T F₀ γ L e c r
    let Y := (QPFRow.runG ρ R cn x j).Y
    ∀ i, ((F₀).n γ).τ0 ≤ (QPFRow.W ρ x).P.rq L Y.st.part (Y.st.ord.entry i).book Y.st.k := by
  intro ρ Y i
  have ht : ((F₀).n γ).τ0 ≤ 1 := QPConstEx.τT_le_one P.densityBound
  have hw := QAPair.geo_mask ht (QPGateL.domRGap_sub T F₀ γ L e c hx)
  have hP : (QPFRow.W ρ x).P.Valid := PX.SH.withRq_valid (F₀).bp
    (QXFinal.legal_X P.densityBound hγ).valid
  have hh : PX.SH.HardInv ((F₀).n γ).τ0 (ρ.emb x) 0 (QPFRow.start ρ x) :=
    QAGauge.hard_mask_start (QPFRow.W ρ x).P ((F₀).n γ) (μ := ρ.mask) (ω := ρ.emb x) (o := 0)
      (fun i => (hw _ (by positivity : (0:ℤ) ≤ 0 + (i.val:ℤ))).2) ((F₀).plus L)
  have hd : PX.SH.HardInv ((F₀).n γ).τ0 (ρ.emb x) 0 Y :=
    QAGauge.hard_run (T := {pair ρ x x with R := R, cn := cn}) hP hh j
  exact (PX.RT.window_pos_of_hard (bp := (F₀).bp) (P := (F₀).P γ)
    (QPConstEx.τT_pos P.densityBound) hP.ε_pos hd.ord i).1

theorem gate_read (hγ : (F₀).InRange γ) (cut : QPBXTCStop.CutFam F₀ γ)
    (hs : QFT2sStepF.CollarStripPtS Crec P QUConst.qStar (T₀).fp γ) :
    QAGauge.Box.Kept F₀ γ cut fun L e _ c => ∀ r ∈ c.rows,
      let ρ := QPFRow.rowII T₀ F₀ γ L e c r
      let D := QAGauge.Box.dom T₀ F₀ γ L e c
      ∀ x ∈ D, ∀ y ∈ D, ∀ k < ρ.clock, QAGauge.Triangle.GateRead (pair ρ x y) e k := by
  intro L ω j i t hcap u hu hne keep hlt r hr ρ D x hx y hy k hk
  let pv := fun _ : PX.FH.BirthRec => true
  let e := QPT2Cover.key F₀ γ ω L j i
  let c := QPBXTCCert.recC F₀ γ L ω j i pv keep u
  have hR : ∀ z, QFInrRegDef.RowRegII ρ z ρ.clock := fun z =>
    baseReg <| QFInrRegII.regRecII_F3g P QUConst.qStar hγ L ω j i t hcap pv keep u (fun _ => 0) r z ρ.clock
      (Nat.le_succ_of_le (hlt r hr).le)
  let R := QPFRow.ownG ρ x
  let cn : QUO2aRun.TabMode := fun _ _ => false
  have ha := (both_access hγ cut hs L ω j i t hcap u hu hne keep hlt r hr x hx y hy k hk).1
  have ok := QAAligned.ok (hR x) (hR y)
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g,hA⟩ := QPBX.adm_rHY hL hcap.1 L j
  have hh : c.hist = FH.Hist.restrict (QPT2Code.QIv e)
      (FC.rHY (F₀).bp ((F₀).P γ) (F₀).par ((F₀).n γ) ω 0 ((F₀).plus L) ((F₀).D L) j) :=
    QUBxRowsRef.recSt_hist F₀ γ L ω j i _
  have hM := QRS5P.runMR_of_reg (par := ρ.par') (W := QPFRow.W ρ x) (R := R) (cn := cn)
    (ω := ρ.emb x) (o := 0) (ρ.F.D ρ.L) (hR x).valid (hR x).start (hR x).hs (hR x).hA ρ.clock
      (hR x).hfd (hR x).hck
  have hg := QAGauge.wRunR_grades ρ.par' (QPFRow.W ρ x) R cn (ρ.emb x) 0 (QPFRow.start ρ x)
    I1Geom.reg0 ρ.hist (hR x).valid
    (QAGauge.start_grades (F := F₀) (γ := γ) hL (ρ.emb x) ρ.mask (ρ.emb x) 0 ((F₀).plus L)) ρ.clock
    (fun i hi => (ok.okA i hi).selFin)
  have hm := hM k hk.le
  obtain ⟨hε,he⟩ := QPConstEx.eps_of_inRange (QPConstEx.inRange_of_c hγ)
  refine ⟨(hR x).valid,rfl,he.le.trans (QPConstEx.εb_le_δT _),?_,?_,ha.zone _,
    hm.roster,hm.pcoh,?_,?_,hg k hk.le,?_⟩
  · have hu : ε₀ ≤ 1 := (he.le.trans (QPConstEx.εb_le_half _)).trans (by norm_num)
    have h0 := Real.rpow_le_rpow_of_exponent_ge hε hu (by norm_num : (1:ℝ)/2 ≤ 1)
    rw [Real.rpow_one] at h0
    have h1 := QAGauge.Triangle.small_charge hε (he.le.trans (QPConstEx.εb_le_ePre _))
    have hr := geo_rq (T := T₀) (x := x) (e := e) (c := c) (L := L) hγ hx.1 r cn R k
    exact QAGauge.Triangle.rq_floor (P := (QPFRow.W ρ x).P) (Y := (QPFRow.runG ρ R cn x k).Y)
      (h0.trans ((le_mul_of_one_le_left (hε.le.trans h0) (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 8) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 651)))).trans h1)) hr
  · exact ha.diam
  · refine (congrArg (PP.WFReg QPConstEx.parT k) hm.F).mpr ?_
    change PP.WFReg QPConstEx.parT k (I1Geom.fReg QPConstEx.parT c.hist k)
    rw [hh]
    exact QUSw.wfReg_restrict (I1HistAdm.adm_of_FH hA).1 (QPT2Code.QIv e) k
  · exact QAShell.run_bound ρ.par' (QPFRow.W ρ x) R cn (ρ.emb x) 0 (QPFRow.start ρ x) I1Geom.reg0 ρ.hist (hR x).valid
      (QAShell.start_bound (F := F₀) (γ := γ) hL (ρ.emb x) ρ.mask (ρ.emb x) 0 ((F₀).plus L)) k
      (fun m h => hM m (h.trans hk.le)) (fun m h => (hR x).hfd m (h.trans hk.le))
      (fun m h => hg m (h.trans hk).le) k le_rfl
  · refine le_trans ?_ (congrArg ((QPFRow.W ρ x).P.ashell) hm.k).symm.le
    change QPConstEx.ashT k ≤ (QPConstEx.PT ε₀).ashell (k+1)
    rw [QPConstEx.PT_ashell]
    have h0 : QPConstEx.ashT k ≤ QPConstEx.aT k := by
      rw [← QPConstEx.PT_ashell ε₀]
      exact Params.ashell_le_a (hR x).valid k
    exact h0.trans (Nat.cast_le (α := ℝ) |>.mp (by
      linarith only [QPConstEx.ashT_ge (k+1),(QPConstEx.aT_ratio k).1,Nat.cast_nonneg (α := ℝ) (QPConstEx.aT k)]))

end QAAligned
