import imbrie.QPS6eRunZ
import imbrie.QPS6eIvF3
import imbrie.QULtDiam
import imbrie.I1JPass
import imbrie.QPRun
import imbrie.QPConstExFam
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QPT1Def
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QCIso
import imbrie.QLRun

/-! # QRD3gUp · generic siblings at `F3g Crec` of upstream F3-specific helpers (shared, `QR_D3G_log.md`) -/

set_option autoImplicit false
noncomputable section

/-! ## Generic siblings at F3g Crec -/

set_option linter.unusedSectionVars false

open scoped Classical
namespace QPS6eRun
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.FH I1JPass PX.LR QPRun
open QPConstEx QXFinal3 QPT1Def QPT2Cat QPT2Cover QPT2Code QPRLT2
open ImbrieModel.QPT2Moment (sample)
variable {L : ℕ}
section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
/-- Generic sibling at `F3g Crec` of `allDiam_complCF`. -/
theorem allDiam_complCFg (par' : I1FRun.Params) {fl : ℕ → GState L → GState L} (hfl : ZeroFilter fl)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (QPS6eIv.runF par' (WT (F3g Crec P q) par' γ ω') ((F3g Crec P q).D L) ω' 0
        (FC.fstartY ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).n γ) μ ω' 0 L ((F3g Crec P q).plus L))
        I1Geom.reg0 (FH.Hist.restrict Q H) fl k).Y := by
  obtain ⟨e'⟩ := (sameRoster_runF (par := par') (W := WT (F3g Crec P q) par' γ ω') (D := (F3g Crec P q).D L)
    (ω := ω') (o := 0) (Y0 := FC.fstartY ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).n γ) μ ω' 0 L ((F3g Crec P q).plus L))
    (F0 := I1Geom.reg0) (H := FH.Hist.restrict Q H) (fl := fl) hfl rfl (QULt.restrict_sorted hA Q)
    (PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) ω' 0 hL.valid)
    (QULh.minv_start hL ω' μ ω' 0 ((F3g Crec P q).plus L)).pendGF k).1
  exact QULk.allDiam_of_rIso e' (QULt.allDiam_formalCg P q hL hA Q ω' μ k)

/-- Generic sibling at `F3g Crec` of `diamC_F3F`. -/
theorem diamC_F3Fg (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {fl : ℕ → GState L → GState L}
    (hfl : ZeroFilter fl) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist fl k).Y := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have h := allDiam_complCFg P q (L := L) (T3g Crec P q).fp hfl hL hA (QIv (key (F3g Crec P q) γ ω L j i))
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) k
  rw [← he] at h
  exact h

/-- Generic sibling at `F3g Crec` of `diamC_F3F_zeroBad`. -/
theorem diamC_F3F_zeroBadg (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).Y :=
  diamC_F3Fg P q hγ hf hc (zeroFilter_zeroBad _ _) k

/-- Generic sibling at `F3g Crec` of `diamC_F3F_frunF`. -/
theorem diamC_F3F_frunFg (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (QPGhE.frunF (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i) c (QPGhE.zeroClsF (T3g Crec P q) (F3g Crec P q) γ)
        (sample (crd (QuC (key (F3g Crec P q) γ ω L j i))) ω) k).Y := by
  rw [QPS6eIv.frunF_eq_R2F rfl]
  exact diamC_F3F_zeroBadg P q hγ hf hc k

/-- Generic sibling at `F3g Crec` of `diamC_F3F_id`. -/
theorem diamC_F3F_idg {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {c : T2Class} (k : ℕ) :
    QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (fun _ => id) k =
      frun (T3g Crec P q) (F3g Crec P q) γ L (Qu (key (F3g Crec P q) γ ω L j i)) c
        (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) k := by
  unfold QPS6eIv.R2F QPS6eIv.runF frun FC.wRunPC
  rw [QPFRowRing.wRunF_id, QUO2aRun.wRunR_own]

end F3

end QPS6eRun

/-! ## Generic siblings at F3g Crec -/

open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QCIso QPT2Cat QPT2Cover QPT2Code QPRLT2 QLRun
  QPConstEx QXFinal3
namespace QPS6eBr
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par)
/-- Generic sibling at `F3g Crec` of `isoMid_formal_F3`. -/
theorem isoMid_formal_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j e c) (k : ℕ) :
    IsoAt (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P
        (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k))
        (I1OpRun.birthsAt (QULg.HF (F3g Crec P q) γ L ω j) k) ∧
      (∀ b ∈ QPGhE.tstCls c k, b ∈ I1OpRun.birthsAt (QULg.HF (F3g Crec P q) γ L ω j) k) ∧
      (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P.b = (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P.b :=
  isoMid_formal (QXFinal.legal_X P.densityBound hγ) QPCI.Iso.iso_const_T
    (T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)) (τT_pos P.densityBound) hu hc k

/-- Generic sibling at `F3g Crec` of `locEq_zeroBad_real_F3`. -/
theorem locEq_zeroBad_real_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j e c) (k : ℕ) {K : Finset (Fin L)} {Z' : GState L}
    (hloc : LocEq K (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k))
      Z') :
    LocEq K (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k))
      (QPFRowRing.zeroBad (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P (QPGhE.tstCls c k) Z') :=
  locEq_zeroBad_real (QXFinal.legal_X P.densityBound hγ) QPCI.Iso.iso_const_T
    (T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)) (τT_pos P.densityBound) hu hc k hloc

/-- Generic sibling at `F3g Crec` of `runsR_F3`. -/
theorem runsR_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp)
    (hl : QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hrq : QULt.RqT2B (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    QULb.T2RunsR (T3g Crec P q) (F3g Crec P q) γ
      (QULt.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB)
      (QULt.KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := τT_pos P.densityBound
  have h := (QULt.t2RunsNC_ofg P q hγ hcp hl hrq).toBg P q hγ
  have hN : QULn.T2RunsN (T3g Crec P q) (F3g Crec P q) γ
      (QULt.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB)
      (QULt.KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB) := by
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
  have h0 := QULn.noCap0_F3g (Crec := Crec) P q γ
  have hLR : QULg.T2RunsLR (T3g Crec P q) (F3g Crec P q) γ
      (QULt.KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB)
      (QULt.KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB) :=
    ⟨fun L ω j i t hf => hN.cls L ω j i t (QULn.one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hN.closF L ω j i t (QULn.one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hN.iv L ω j i t (QULn.one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hN.mid L ω j i t (QULn.one_le_of_noCap0 h0 hf) hf,
      fun L ω j i t hf => hN.margin L ω j i t (QULn.one_le_of_noCap0 h0 hf) hf⟩
  exact (hLR.toT2RunsGR hL hϑ hτ rfl).toT2RunsR hL

/-- Generic sibling at `F3g Crec` of `agreeIso_F3`. -/
theorem agreeIso_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp)
    (hl : QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hrq : QULt.RqT2B (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (X : ActualBX (F3g Crec P q) γ) :
    QPGhE.AgreeIsoStmt (T3g Crec P q) X (QULt.KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB) :=
  agreeIso_of_runsR (QXFinal.legal_X P.densityBound hγ) QPCI.Iso.iso_const_T
    (T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)) (τT_pos P.densityBound) X (runsR_F3g P q hγ hcp hl hrq)

end QPS6eBr

