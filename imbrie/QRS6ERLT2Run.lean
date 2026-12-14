import imbrie.QRS6ERLT2
import imbrie.QPS6eIvF3
import imbrie.QPS6eRunD
import imbrie.QULtBox
import imbrie.QULnMeet
import imbrie.QULgRep
import imbrie.QPRLV2Row
import imbrie.QPRLVGate
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QPConstExFam
import imbrie.QPConstExGeom
import imbrie.QXFinal3

/-! # QRS6ERLT2Run · `RLT2HypF` at `F3` from the filtered two-run induction (`QPS6eIv.t2RunsF_of`)

Log: `QR_S6E_log.md`. Port of route C's chain `t2RunsNC_of` -> `T2RunsNB` -> `T2LocN` -> `t2_rl_N`
(`QULtBox.t2LocN_of_B`, `QULn.t2_rl_N`) to the filtered class run.

Where route C reads the class run's completed state `wRunC` (= `frun`), the filtered chain reads:

* values (iv): `LocEq (KT2 k) (fullRun k).Y (frunF k).Y` = full side (`QULb.locCR` on the full `CRunR`, below)
  + Dan's `iv` + `locF` of `t2RunsF_of`;
* atom supports on `frunF`: `PassC.val.asup` of the filtered clock `C2F` (`QPLR.PassC` is the same structure as at
  `CClockGR`), closure from the diameters `QPS6eRun.diamC_F3F_frunF` (`617 a_{k+1}`) + `QULd.win_inner`;
* gates (`BirthLoc` at the births): `midCR` of the full run, `midF` of `t2RunsF_of`, and the assignment at the
  FILTERED state from `C2F.rest.st.asg` (the statement `AsgStR` at `zS`).

**`PX.WellFormed` is not used on the filtered run** (it does not survive the filter, `QPS6eRun.replay_obstruction`);
it is read only on the FULL run (`QULg.wf_full`), as in route C (`QULg.rowRest_of`).

Residual Props (named, not new hypotheses of `F3`'s range): `QPS6eIv.ClsStepF` (the filtered D3) and
`QULt.RqT2B` (Dan's windows, unchanged), plus the numerical bounds `617 <= cp <= 4000`, `r0 <= 481` of route C. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2RL QPT2Cover QPRLT2
open I1RLDefs QLRun QPConstEx QXFinal3
open QULt (KT2 KmT2)
open ImbrieModel.QPT2Moment (sample)

namespace QRS6E

section Full
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **The full run as a `CRunR`** (the first component of `QULb.TwoRunsGR.toTwoRunsR` at the actual history):
box families `Kf ⊇ Kmf ⊇ Kf (·+1)`, `AllClos` of the full states, one margin per clock. -/
theorem cRunR_full (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {ω : Disorder}
    (hu : AJGood.UnitBox ω) (L j : ℕ) {Kf Kmf : ℕ → Finset (Fin L)} (hmK : ∀ k, Kmf k ⊆ Kf k)
    (hKm1 : ∀ k, Kf (k + 1) ⊆ Kmf k)
    (hcl : ∀ k < j + 1, QLShell.AllClos (Kmf k) (Kf k) (QULg.RF T F γ L ω j k).Y)
    (hm : ∀ k < j + 1, QUGSep.Margin (Kf (k + 1)) (Kmf k) (QUGSep.gk F.par k)) :
    QULb.CRunR T.fp (wpar T F γ ω) (F.D L) ω 0 (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j)
      Kf Kmf (j + 1) := by
  obtain ⟨g, hA⟩ := QPBX.adm_rHY h hu L j
  have hG := (I1HistAdm.adm_of_FH hA).1
  have hl := QUGSep.sepList_of_adm hG
  have hAB : ∀ x ∈ QULg.HF F γ L ω j, x.C.Sub x.B ∧ x.B.Sub x.S :=
    fun x hx => ⟨(hA.recs x hx).CB, (hA.recs x hx).BS⟩
  have hlen : ∀ β ∈ QULg.HF F γ L ω j, β.S.len ≤ QUGSep.gk (wpar T F γ ω).par β.k :=
    fun β hβ => (hA.recs β hβ).glen
  have hcr := QULg.cRunCGR_full h hϑ hτ hfp hu L j hmK hKm1 hcl
  exact QULb.CRunR.ofC rfl hG.1 hAB
    (hcr.toCRunCR hl hG.1 (fun β hβ => (hAB β hβ).2) (fun k _ => QUGSep.cells_disjoint_adm hG (k + 1))
      (fun β hβ _ => hlen β hβ) hm)

end Full

section Row

/-- **The kept-row difference of a filtered state**: the row value of two `LocEq` states with window closure on
both agree (`QPRLV2Row.row_loc_of`'s last step, state level). -/
theorem eref_row_eq {L : ℕ} {K : Finset (Fin L)} {Y Y' : GState L} (h : LocEq K Y Y') (r : KRow)
    (hw : QPRLV2Row.WinClos K (QPRLV2Row.winSites L r.I) Y)
    (hw' : QPRLV2Row.WinClos K (QPRLV2Row.winSites L r.I) Y') :
    Weak.eref Y'.st (lab r.z r.I Y'.st.plus) - Weak.eref Y'.st (lab r.z' r.I Y'.st.plus) =
      Weak.eref Y.st (lab r.z r.I Y.st.plus) - Weak.eref Y.st (lab r.z' r.I Y.st.plus) := by
  obtain ⟨e, hv⟩ := h
  exact QPRLV2Row.eref_diff ⟨e, hv⟩ hw hw' (fun i hi => QPRLV2Row.lab_off _ _ i hi)
    (fun i hi => QPRLV2Row.lab_off _ _ i hi) (fun i hi => QPRLV2Row.lab_plus _ i (e.plus i hi))
    (fun i hi => QPRLV2Row.lab_plus _ i (e.plus i hi))

end Row

section Gap
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **`GapOK` at an arbitrary class-side state `Z'` of the right clock from the spectra equality** (the body of
`QPRLVGate.tests_loc_of`, with the class state `wPassC (frun k)` replaced by `Z'`; only the clock of `Z'` enters,
`hk1`, so `Z'` may be the FILTERED state). -/
theorem gapOK_of_lam (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {c : T2Class} (hloc : LocData F γ L ω j (key F γ ω L j i) c) {k : ℕ}
    {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ I1OpRun.birthsAt c.hist k)
    (hbox : locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆
      Qu (key F γ ω L j i))
    (Z' : GState L) (hk1 : Z'.st.k = k + 1)
    (hlam : I1WRun.lam (birthOp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P Z' q.1 q.2.1)
        (clip L q.2.1) (clip L q.2.2) =
      I1WRun.lam (birthOp (wpar T F γ ω).P
        (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω j k)) q.1 q.2.1)
        (clip L q.2.1) (clip L q.2.2)) :
    I1WAgree.GapOK (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (ext (QuC (key F γ ω L j i)) ω) 0 Z' q := by
  set Q := Qu (key F γ ω L j i) with hQ
  set S := QuC (key F γ ω L j i) with hS
  have hQS : Q ⊆ S := Qu_subset_QuC _
  have hu : AJGood.UnitBox ω := hf.1
  have hY := h.hypY hu
  have hε : 0 < (F.P γ).ε := h.valid.ε_pos
  have hNR : ∀ i' < j, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.xA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
    fun i' _ k' => FC.legal_not_isLongY_of h F.bp ω hu (F.plus L) (F.D L) i' k'
  have hq' : q ∈ I1OpRun.birthsAt (FC.hA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k := by
    rw [hloc.1] at hq
    obtain ⟨β, hβ, hk, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
    exact I1TAdm.mem_birthsAt.2 ⟨β, (List.mem_filter.1 hβ).1, hk, rfl⟩
  have hgap : I1WAgree.GapOK (wpar T F γ ω) ω 0
      (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω j k)) q :=
    QPT1Cover.gapOK_hA F.bp (F.plus L) (F.D L) θ0 Kc hY h.small_θ h.compat j T.ϑ hϑ hτ hε T.fp hNR
      k q hq'
  obtain ⟨x, hx, hxh⟩ := QPRLVGate.hard_hA F.bp (F.plus L) (F.D L) θ0 Kc hY h.small_θ h.compat j T.ϑ hϑ hτ
    hε T.fp hNR k q hq'
  have hk1f : (FC.wPassC T.fp (wpar T F γ (ext S ω)) (frun T F γ L Q c (ext S ω) k)).st.k = k + 1 :=
    QPRLVGate.clock_frun T F γ L Q c (ext S ω) k
  have hk2 : (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω j k)).st.k = k + 1 :=
    QPRLVGate.clock_fullRun T F γ L ω j k
  have hbox' : (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2).sites ⊆ Q := by
    have : locBox T F γ L S Q c ω k q = (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2).sites := by
      unfold locBox
      rw [hk1f]
      rfl
    rw [← this]
    exact hbox
  have hx' : x ∈ (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2).sites := by
    have e : (FC.wPassC T.fp (I1MRule.rW F.bp (F.P γ) F.par ω 0 T.ϑ)
        (FC.wRunPC T.fp (I1MRule.rW F.bp (F.P γ) F.par ω 0 T.ϑ) (F.D L) (F.n γ)
          (SB.mask (F.n γ) ω) ω 0 (F.plus L)
          (FC.hA F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k)).st.k = k + 1 := hk2
    rw [e] at hx
    exact hx
  have hrad := QPRLVGate.tau_le_rad_ext (hbox'.trans hQS) hτ.le hx' hxh
  have hrle := QPRLVGate.rad_ext_le (Q := S) ω (hbox'.trans hQS)
  have hg1 : I1WRun.gB (wpar T F γ (ext S ω)) (ext S ω) 0 L Z'.st.k q.2.2 =
      rad (ext S ω) (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) / 2 := by
    rw [hk1]; rfl
  have hg2 : I1WRun.gB (wpar T F γ ω) ω 0 L
        (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω j k)).st.k q.2.2 =
      rad ω (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) / 2 := by
    rw [hk2]; rfl
  have hp : 0 < (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) := Real.rpow_pos_of_pos hε _
  refine QPRLVGate.gapOK_transfer hgap ?_ ?_ hlam
  · rw [hg1]
    have : 0 < rad (ext S ω) (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2) :=
      lt_of_lt_of_le hτ hrad
    positivity
  · rw [hg1, hg2]
    have := mul_le_mul_of_nonneg_right hrle hp.le
    linarith

end Gap

/-! ## At `F3` -/

section F3
variable (P : DisorderLaw) (q : Par)

/-- The filtered class state at clock `k` has PX clock `k + 1`. -/
theorem zS_clock {γ : ℝ} (L : ℕ) (ω : Disorder) (e : CD.Key) (c : T2Class) (k : ℕ) :
    (QPS6eIv.Z2F (T3 P q) (F3 P q) γ L (ext (QuC e) ω) (maskFn (Qu e) c) c.hist
      (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω e c) k).st.k = k + 1 := by
  have hkf := (QPS6eRun.zeroFilter_zeroBad (L := L) (wpar (T3 P q) (F3 P q) γ (ext (QuC e) ω)).P
    (fun k => QPGhE.tstCls c k)).clock
  show (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω e c k (FC.wPassC (T3 P q).fp
    (wpar (T3 P q) (F3 P q) γ (ext (QuC e) ω)) (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC e) ω)
      (maskFn (Qu e) c) c.hist (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω e c) k))).st.k = k + 1
  rw [hkf k]
  show (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC e) ω) (maskFn (Qu e) c) c.hist
    (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω e c) k).Y.st.k = k + 1
  rw [QPS6eIv.runF_clock (hkf := hkf) (j := k) ..]
  show 1 + k = k + 1
  omega

/-- **The shell data of the filtered chain at `F3`** (at a capped shell of step `≥ 1`, a class with the actual
local data): values (iv) between the full completed state and the filtered completed class state on `KT2`;
the pass relation between the full completed pass and the filtered state `zS` on `KmT2`; the filtered clocks;
the full run as a `CRunR`. All from `QPS6eIv.t2RunsF_of` and the full-run clocks of route C. -/
theorem shell_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp)
    (hl : QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp) (hrq : QULt.RqT2B (T3 P q) (F3 P q) γ r0 cp)
    (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3 P q) γ ω L j).aIdx) (hj : 1 ≤ j) (hf : CapFail (F3 P q) γ L ω j i t)
    (c : T2Class) (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) :
    (∀ k ≤ j + 1, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k)
      (fullRun (T3 P q) (F3 P q) γ L ω j k).Y
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k).Y) ∧
    (∀ k < j + 1, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k)
      (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω) (fullRun (T3 P q) (F3 P q) γ L ω j k))
      (QPS6eIv.Z2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k)) ∧
    (∀ k < j + 1, QPS6eIv.C2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
      (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k) ∧
    QULb.CRunR (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω) ((F3 P q).D L) ω 0
      (QULg.Y0F (T3 P q) (F3 P q) γ L ω) I1Geom.reg0 (QULg.HF (F3 P q) γ L ω j)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) (j + 1) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  obtain ⟨hiv, hmid, hC2F, hlocF, hmidF⟩ :=
    QPS6eIv.t2RunsF_of P q hγ hcp hl hrq L ω j i t hj hf c hc
  have hclF : ∀ k < j + 1, QLShell.AllClos
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (QULg.RF (T3 P q) (F3 P q) γ L ω j k).Y := by
    intro k _
    have hd := QULt.diamF_F3 P q hγ hf k
    have hm : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
    exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
      QULk.pass _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))
  have hcr := cRunR_full (T := T3 P q) (F := F3 P q) (γ := γ) hL hϑ hτ rfl hf.1 L j
    (Kf := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
    (Kmf := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
    (fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k) (fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k) hclF
    (fun k _ => QULk.margin _ _ _ _ L _ j k)
  refine ⟨fun k hk => ?_, fun k hk => ?_, hC2F, hcr⟩
  · exact QPLR.locEq_trans (QULb.locCR _ _ _ _ _ _ _ _ hcr k hk)
      (QPLR.locEq_trans (hiv k hk) (hlocF k hk).symm)
  · exact QPLR.locEq_trans (QULb.midCR _ _ _ _ _ _ _ _ hcr k hk) (hmidF k hk)

/-- **`RLT2HypF` at `F3`** from the filtered class step `ClsStepF` and Dan's windows `RqT2B` (the numerical
bounds `617 ≤ c_p ≤ 4000`, `r0 ≤ 481` of route C's `QULt.t2LocN_of_B`). Port of route C's chain; nothing about
`PX.WellFormed` of the filtered run is used. -/
theorem rlT2HypF_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hl : QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp)
    (hrq : QULt.RqT2B (T3 P q) (F3 P q) γ r0 cp) : RLT2HypF (T3 P q) (F3 P q) γ := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hB : ∀ k, QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB k ≤
      (F3 P q).bp.Kcmp * ((F3 P q).P γ).a (k + 1) + (reach (F3 P q).bp ((F3 P q).P γ) (k + 1) +
        (F3 P q).bp.Cinv * ((F3 P q).P γ).a (k + 1) + 3) :=
    QULq.hB_F3B P.densityBound (epsOf γ) hcp' hr0
  refine ⟨fun L ω j i t hf c hc r hr => ?_, fun L ω j i t hf c hc k qb hq hbox => ?_⟩
  · have hj : 1 ≤ j := QULn.one_le_of_noCap0 (QULn.noCap0_F3 P q γ) hf
    obtain ⟨hA, -, hC, -⟩ := shell_F3 P q hγ hcp hl hrq L ω j i t hj hf c hc
    have hrt : r.t ≤ j + 1 := hr.1.trans (Nat.le_succ j)
    have hrt' : r.t < j + 1 := Nat.lt_succ_of_le hr.1
    have e := QPS6eIv.frunF_eq_R2F (T := T3 P q) (F := F3 P q) (γ := γ) rfl L ω
      (key (F3 P q) γ ω L j i) c r.t
    have hasup : ∀ a, MFI.SupportedOn
        (aSupp (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) r.t).Y a)
        ((QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) r.t).Y.st.atom a).op :=
      fun a => QLPass.supp_mono ((hC r.t hrt').pass.val.asup a) Finset.subset_union_left
    have hwF : QPRLV2Row.WinClos
        (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c r.t)
        (QPRLV2Row.winSites L r.I) (fullRun (T3 P q) (F3 P q) γ L ω j r.t).Y :=
      ⟨fun a => (QUT1Ref.atomSupp_of_wellFormed
          (QULg.wf_full (T := T3 P q) hL hϑ hτ hf.1 L j r.t hr.1) a).mono Finset.subset_union_left,
        fun a ha => QULd.win_inner hr (QULt.diamF_F3 P q hγ hf r.t)
          (QULt.hWB_F3 P.densityBound (epsOf γ) hcp' hr0 j r.t hj hr.1) ha⟩
    have hwC : QPRLV2Row.WinClos
        (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c r.t)
        (QPRLV2Row.winSites L r.I)
        (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) r.t).Y :=
      ⟨hasup, fun a ha => QULd.win_inner hr (QPS6eRun.diamC_F3F_zeroBad P q hγ hf hc r.t)
          (QULt.hWB_F3 P.densityBound (epsOf γ) hcp' hr0 j r.t hj hr.1) ha⟩
    show Weak.eref (QPGhE.frunF (T3 P q) (F3 P q) γ L (key (F3 P q) γ ω L j i) c
        (QPGhE.zeroClsF (T3 P q) (F3 P q) γ) (sample (crd (QuC (key (F3 P q) γ ω L j i))) ω) r.t).Y.st
        (lab r.z r.I (QPGhE.frunF (T3 P q) (F3 P q) γ L (key (F3 P q) γ ω L j i) c
          (QPGhE.zeroClsF (T3 P q) (F3 P q) γ) (sample (crd (QuC (key (F3 P q) γ ω L j i))) ω) r.t).Y.st.plus) -
      Weak.eref (QPGhE.frunF (T3 P q) (F3 P q) γ L (key (F3 P q) γ ω L j i) c
        (QPGhE.zeroClsF (T3 P q) (F3 P q) γ) (sample (crd (QuC (key (F3 P q) γ ω L j i))) ω) r.t).Y.st
        (lab r.z' r.I (QPGhE.frunF (T3 P q) (F3 P q) γ L (key (F3 P q) γ ω L j i) c
          (QPGhE.zeroClsF (T3 P q) (F3 P q) γ) (sample (crd (QuC (key (F3 P q) γ ω L j i))) ω) r.t).Y.st.plus) =
      fullRow (T3 P q) (F3 P q) γ L ω j r
    rw [e]
    exact eref_row_eq (hA r.t hrt) r hwF hwC
  · have hj : 1 ≤ j := QULn.one_le_of_noCap0 (QULn.noCap0_F3 P q γ) hf
    obtain ⟨-, hM, hC, hcr⟩ := shell_F3 P q hγ hcp hl hrq L ω j i t hj hf c hc
    have hk : k < j + 1 := Nat.lt_succ_of_lt (QULg.clock_lt hc hq)
    have hmeet := QULn.meet_F3 P q hγ L ω j i t hf c hc k qb hq
    have hguard := QULt.guard_of (T := T3 P q) (F := F3 P q) (γ := γ) (r0 := r0) (p := QULd.pF cp)
      (gd := QULq.gdB) (j := j) hB hbox
    have asgR := QULb.asgIn_of_clockR (hcr.clock k hk) (QPLR.trips_full hc hq) hmeet hguard
    have asgF := QPRLV2.AsgIn.mono ((hC k hk).rest.st.asg qb hq hmeet hguard) hguard
    have hBL := QPLR.birthLoc_chain (hM k hk) (LocEq.refl _ _) (LocEq.refl _ _) asgR asgF
    have hlam := QPGLoc.lam_eq_of_birthLoc (by rfl) hBL (clip L qb.2.1) (clip L qb.2.2)
    have ez := QPS6eIv.zF_eq_Z2F (T := T3 P q) (F := F3 P q) (γ := γ) rfl L ω
      (key (F3 P q) γ ω L j i) c k
    rw [ez]
    exact gapOK_of_lam hL hϑ hτ hf hc hq hbox _ (zS_clock P q L ω (key (F3 P q) γ ω L j i) c k) hlam

end F3

end QRS6E
