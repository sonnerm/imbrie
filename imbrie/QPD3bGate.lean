import imbrie.QPD3Asm
import imbrie.QURLGate
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPRLT2
import imbrie.QXFinal3
import imbrie.I1JPass
import imbrie.QLRun
import imbrie.QPT1Def
import imbrie.QULtBox

/-! # QPD3bGate · the residual `HbBF` (`hb'`) of `QPD3.clsStepF_of_D3` is a theorem at `F3` (roadmap D3)

Log: `QP_D3B_log.md`. Port of `QULp.gate_one_loc` / `QULp.miss_loc` to the filtered class run of Type II.

`hb'`: at clock `k' < k`, a birth `b` of the class history that absorbs no NONZERO bad record (at the
unfiltered pass state `wPassC (R2F k')`) and whose gate there is `≠ 1` lies off `KgT2 k`.

* box of `b` (`boxS … (k'+1) S`) inside `Qu e`: the gate at `wPassC (R2F k')` equals the gate at the
  filtered state `zS k' = Z2F k'` (`QPS6eLgR.birthGate_zeroBad'`: every bad record `b` absorbs is already
  zero); the guard lies in `KmT2 k'` (`QUFinPKB.hSm_B`, QULq's `hB_F3B`); the birth matrix at `Z2F k'` is the
  full run's (`QPLR.birthLoc_chain`: the full run's completed = formal pass, `QULg.midC_full`; `midF k'`; the
  assignments inside `KmT2 k'` from `GuardSepR.asg` of `C2F k'` at the FILTERED state and `AsgSt.asg` of the
  full clock); the full run passes `GapOK` at every birth (`QPT1Cover.gapOK_hA`); the class threshold is at
  most the full one and positive (`gapOK_cls`: the bond left of `Qu e` is `0` or `ω`'s, a hard site of the
  box lies in `Qu e`; this is where Type II's one-site shift of `rad`, `QULt.rad_wC`, would have entered: it
  is not needed, the inequality suffices). So the gate is one: contradiction.
* box leaving `Qu e`: the birth misses `KgT2 k` by QULq's gate margin `gateMargin_F3B` (as `miss_loc`).

Results: **`gapOK_cls`** (generic: class birth test from equal spectra at any state of clock `k + 1`),
**`gate_one_cls`**, **`miss_cls`**, **`hbBF_F3`** (`HbBF` at `F3`, `c_p ≤ 4000`, `r0 ≤ 481`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QPD3

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1WRun PX.FC
open QPRun QPT2Cat QPT2RL QPT2Cover QPRLT2 QXFinal3
open I1JPass PX.LR QLRun QPT1Def
open QULt (KT2 KmT2 KgT2)

variable {L : ℕ}

/-! ## 1. The class birth test from equal spectra -/

section Test
variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- **The class birth test at any state of clock `k + 1`** whose birth matrix at `q` has the full run's
spectra: a birth of the class history (actual local data) whose box lies in `Qu e` passes `GapOK` at the class
sample `ext (QuC e) ω` (QURLGate's `tests_loc_of` at any state: the class threshold is at most the full one,
and positive by the hard site of the box). -/
theorem gapOK_cls {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) {ω : Disorder} (hu : AJGood.UnitBox ω)
    {j : ℕ} {e : CD.Key} {c : T2Class} (hc : LocData F γ L ω j e c) {k : ℕ}
    {q : PP.Iv × PP.Iv × PP.Iv} (hq : q ∈ I1OpRun.birthsAt c.hist k)
    (hbox : (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2).sites ⊆ Qu e)
    {Z : GState L} (hZk : Z.st.k = k + 1)
    (hlam : I1WRun.lam (birthOp (wpar T F γ (ext (QuC e) ω)).P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) =
      I1WRun.lam (birthOp (wpar T F γ ω).P (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω j k))
        q.1 q.2.1) (clip L q.2.1) (clip L q.2.2)) :
    I1WAgree.GapOK (wpar T F γ (ext (QuC e) ω)) (ext (QuC e) ω) 0 Z q := by
  have hQS : Qu e ⊆ QuC e := Qu_subset_QuC _
  obtain ⟨β, hβ, hβk, hqβ⟩ := QURLGate.mem_full_of_loc hc hq
  have hqF : q ∈ I1OpRun.birthsAt (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k :=
    I1TAdm.mem_birthsAt.2 ⟨β, hβ, hβk, hqβ⟩
  have hNR : ∀ i' < j, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.rXY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
    fun i' hi' => FC.noRefRun_of h F.bp ω hu (F.plus L) (F.D L) j i' hi'
  have hG : I1WAgree.GapOK (wpar T F γ ω) ω 0
      (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω j k)) q :=
    QPT1Cover.gapOK_hA F.bp (F.plus L) (F.D L) θ0 K (h.hypY hu) h.small_θ h.compat j T.ϑ hϑ hτ
      h.valid.ε_pos T.fp hNR k q hqF
  have hAdm := PX.GF.admC_rule F.bp (F.plus L) (F.D L) θ0 K (h.hypY hu) h.small_θ h.compat j T.ϑ
    hϑ hτ h.valid.ε_pos T.fp hNR
  have hhard := (hAdm.recs β hβ).hard
  have hc2 : (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω j k)).st.k = k + 1 := by
    have := QPRLBox.clock_wRunC T.fp (wpar T F γ ω) (F.D L) ω 0
      (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L))
      I1Geom.reg0 (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k
    have h1 : (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L
      (F.plus L)).st.k = 1 := rfl
    show (fullRun T F γ L ω j k).Y.st.k = k + 1
    unfold fullRun FC.wRunPC
    omega
  set Qb := I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2 with hQb
  have hbe := blockEq_ext (QuC e) ω
  have hrad : Birth.Records.radius Qb (ext (QuC e) ω) ≤ Birth.Records.radius Qb ω := by
    refine QURLGate.radius_le (fun x hx => ?_) (fun k' _ => ?_)
    · obtain ⟨e1, e2, -⟩ := hbe x (hQS (hbox hx))
      exact ⟨e1.symm, e2.symm⟩
    · by_cases hk' : k' ∈ QuC e
      · rw [(hbe k' hk').2.2]
      · have e0 : bond (ext (QuC e) ω) k' = 0 := by
          rw [ext_apply]
          simp only [bond, hk', ↓reduceIte]
        rw [e0]
        nlinarith [sq_nonneg (bond ω k')]
  have hpos_rad : 0 < Birth.Records.radius Qb (ext (QuC e) ω) := by
    have hh : ∃ x ∈ Qb.sites, F.bp.τ0 ≤ |transverse ω x| := by
      have e1 : (1 : ℕ) + β.k = k + 1 := by omega
      have h2 := hhard
      simp only [FH.hardRule, decide_eq_true_eq, e1] at h2
      have hq22 : q.2.2 = β.S := by rw [hqβ]
      rw [hQb, hq22]
      exact h2
    obtain ⟨x, hx, hxτ⟩ := hh
    refine QURLGate.radius_pos hx ?_
    rw [← (hbe x (hQS (hbox hx))).2.1]
    intro h0
    rw [h0, abs_zero] at hxτ
    linarith
  have hε := h.valid.ε_pos
  have hεp : 0 < (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) := Real.rpow_pos_of_pos hε _
  refine QURLGate.gapOK_transfer hG hlam ?_ ?_
  · rw [hZk]
    show 0 < RP.rad (ext (QuC e) ω) Qb * (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) / 2
    unfold RP.rad
    positivity
  · rw [hZk, hc2]
    show RP.rad (ext (QuC e) ω) Qb * (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) / 2 ≤
      RP.rad ω Qb * (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) / 2
    unfold RP.rad
    have := mul_le_mul_of_nonneg_right hrad hεp.le
    linarith

end Test

/-! ## 2. `hb'` at `F3` -/

section F3
variable (P : DisorderLaw) (q : Par)

/-- `KgT2` is decreasing. -/
theorem KgT2_anti {cp r0 : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class} {a b : ℕ} (h : a ≤ b) :
    KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c b ⊆
      KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c a := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact (QULk.KgT_succ_sub _ _ _ _ L e j _).trans ih

/-- **The class gate is one at a birth with box in `Qu e`** that absorbs no nonzero bad record, at the
unfiltered pass state `wPassC (R2F k')` of the filtered class run, from the full clock `k'`, the filtered class
clock `k'` and `midF k'` (port of `QULp.gate_one_loc`). -/
theorem gate_one_cls {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {k' : ℕ} (hk' : k' ≤ j)
    (hfull : QUGSep.CClockG (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω) ((F3 P q).D L) ω 0
      (QULg.Y0F (T3 P q) (F3 P q) γ L ω) (QULg.HF (F3 P q) γ L ω j)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k')
    (hlc : QPS6eIv.C2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
      (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k')
    (hmF : LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k'))
      (QPS6eIv.Z2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k'))
    {b : PP.Iv × PP.Iv × PP.Iv} (hb : b ∈ birthsAt c.hist k') (hB : (clip L b.2.1).Nonempty)
    (hbox : (I1WRun.boxS (F3 P q).bp ((F3 P q).Pr γ ω) 0 L (k' + 1) b.2.2).sites ⊆
      Qu (key (F3 P q) γ ω L j i))
    (hno : ∀ p, AsgPend (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
          (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
            (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
            (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')) b.1 p →
      QPFRowPend.Bad (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
          (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
            (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
            (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')) (QPGhE.tstCls c k') p →
      ((FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
          (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
            (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
            (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')).st.pend.entry p).op = 0) :
    (birthGate (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
        (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
        (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
          (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
            (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
            (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')) b).1 = 1 := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hu : AJGood.UnitBox ω := hf.1
  have e0 := QPS6eLgR.birthGate_zeroBad' (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
    (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 (QPGhE.tstCls c k') _ b hno
  rw [← e0]
  refine I1WAgree.birthGate_one hϑ ?_
  -- the guard lies in `KmT2 k'`
  have hS : clip L b.2.2 ⊆
      KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k' :=
    QUFinP.hSm_B P q γ hcp' hr0 L (key (F3 P q) γ ω L j i) j ω k' b.2.2 hbox
  -- the birth is a birth of the actual history
  obtain ⟨β, hβ, hβk, hbβ⟩ := QURLGate.mem_full_of_loc hc hb
  have hbF : b ∈ birthsAt (QULg.HF (F3 P q) γ L ω j) k' := I1TAdm.mem_birthsAt.2 ⟨β, hβ, hβk, hbβ⟩
  -- the same birth matrix as the full run
  have hBL := QPLR.birthLoc_chain (QULg.midC_full (T := T3 P q) hL hϑ hτ hu L j k' hk' _) hmF
    (LocEq.refl _ _)
    (QPRLV2.AsgIn.mono (hfull.rest.st.asg b hbF hB) hS)
    (QPRLV2.AsgIn.mono (hlc.rest.st.asg b hb hB hS) hS)
  have hlam := QPGLoc.lam_eq_of_birthLoc (P := (wpar (T3 P q) (F3 P q) γ ω).P)
    (P' := (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P) rfl hBL
    (clip L b.2.1) (clip L b.2.2)
  -- the clock of the filtered state
  have hZk : (QPS6eIv.Z2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
      (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k').st.k = k' + 1 := by
    have h := QPS6eIv.runF_clock (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
      ((F3 P q).D L) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P ((F3 P q).n γ)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L ((F3 P q).plus L))
      I1Geom.reg0 c.hist (fl := QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (fun _ _ => rfl) k'
    show (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
      (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k').Y.st.k = k' + 1
    rw [h]
    show 1 + k' = k' + 1
    omega
  exact gapOK_cls hL hϑ hτ hu hc hb hbox hZk hlam

/-- **A birth whose box leaves `Qu e` misses `KgT2 k`** (`k' < k`), by QULq's gate margin at `gdB` (as the
second case of `QULp.miss_loc`). -/
theorem miss_cls {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {k k' : ℕ} (hk' : k' < k)
    {b : PP.Iv × PP.Iv × PP.Iv} (hb : b ∈ birthsAt c.hist k')
    (hbox : ¬ (I1WRun.boxS (F3 P q).bp ((F3 P q).Pr γ ω) 0 L (k' + 1) b.2.2).sites ⊆
      Qu (key (F3 P q) γ ω L j i)) :
    Disjoint (RS.clip L b.2.1)
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hu : AJGood.UnitBox ω := hf.1
  obtain ⟨β, hβ, hβk, rfl⟩ := QURLGate.mem_full_of_loc hc hb
  have hadm := (QULg.admC_full (T := T3 P q) hL hϑ hτ hu L j).recs β hβ
  have hBS : β.B.Sub β.S := hadm.BS
  have hlen : β.S.len ≤ QUGSep.gk (F3 P q).par β.k := hadm.glen
  have hanti := KgT2_anti P q (L := L) (cp := cp) (r0 := r0) (ω := ω) (j := j) (e := key (F3 P q) γ ω L j i)
    (c := c) (show k' + 1 ≤ k by omega)
  have hgm := QULq.gateMargin_F3B P q γ r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) L (key (F3 P q) γ ω L j i) j
  rw [Finset.disjoint_left]
  intro x hxB hxK
  apply hbox
  have hxS : x ∈ RS.clip L β.S := RS.clip_mono hBS hxB
  show (boxOf 0 L β.S (QULfGate.boxRad (F3 P q) γ k')).sites ⊆ QPT1Def.resBox (key (F3 P q) γ ω L j i)
  refine QULfGate.box_sub hxS fun y hy0 hy1 hyx => ?_
  refine hgm k' x (hanti hxK) y hy0 hy1 (le_trans hyx ?_)
  have h1 : β.S.hi - β.S.lo + 1 ≤ (QUGSep.gk (F3 P q).par β.k : ℤ) := QUGSep.len_le hlen
  rw [hβk] at h1
  omega

/-- **`HbBF` (`hb'`) holds at `F3`** (`c_p ≤ 4000`, `r0 ≤ 481`): the residual 3 of `clsStepF_of_D3` is a
theorem. -/
theorem hbBF_F3 {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    HbBF (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t _ hf c hc k hk hfull hlc _ _ _ hmF k' hk' b hb hno hne
  by_cases hB : (clip L b.2.1).Nonempty
  · by_cases hbox : (I1WRun.boxS (F3 P q).bp ((F3 P q).Pr γ ω) 0 L (k' + 1) b.2.2).sites ⊆
        Qu (key (F3 P q) γ ω L j i)
    · exact absurd (gate_one_cls P q hγ hcp' hr0 hf hc (by omega) (hfull k' (by omega)) (hlc k' hk')
        (hmF k' hk') hb hB hbox hno) hne
    · exact miss_cls P q hγ hf hc hk' hb hbox
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    rw [hB]
    exact Finset.disjoint_empty_left _

end F3

end QPD3

/-! ## Generic siblings at F3g Crec -/

set_option linter.unusedSectionVars false

open scoped BigOperators Classical
open Finset
namespace QPD3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpRun I1WRun PX.FC
open QPRun QPT2Cat QPT2RL QPT2Cover QPRLT2 QXFinal3
open I1JPass PX.LR QLRun QPT1Def
open QULt (KT2 KmT2 KgT2)
variable {L : ℕ}
section Test
variable {T : T2Par} {F : RuleFam} {γ : ℝ}
end Test
section F3
variable (P : DisorderLaw) (q : Par)
/-- Generic sibling at `F3g Crec` of `KgT2_anti`. -/
theorem KgT2_antig {cp r0 : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class} {a b : ℕ} (h : a ≤ b) :
    KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c b ⊆
      KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c a := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact (QULk.KgT_succ_sub _ _ _ _ L e j _).trans ih

/-- Generic sibling at `F3g Crec` of `gate_one_cls`. -/
theorem gate_one_clsg {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k' : ℕ} (hk' : k' ≤ j)
    (hfull : QUGSep.CClockG (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω) ((F3g Crec P q).D L) ω 0
      (QULg.Y0F (T3g Crec P q) (F3g Crec P q) γ L ω) (QULg.HF (F3g Crec P q) γ L ω j)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hlc : QPS6eIv.C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
      (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hmF : LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k'))
      (QPS6eIv.Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k'))
    {b : PP.Iv × PP.Iv × PP.Iv} (hb : b ∈ birthsAt c.hist k') (hB : (clip L b.2.1).Nonempty)
    (hbox : (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) 0 L (k' + 1) b.2.2).sites ⊆
      Qu (key (F3g Crec P q) γ ω L j i))
    (hno : ∀ p, AsgPend (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
          (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
            (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
            (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')) b.1 p →
      QPFRowPend.Bad (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
          (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
            (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
            (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')) (QPGhE.tstCls c k') p →
      ((FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
          (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
            (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
            (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')).st.pend.entry p).op = 0) :
    (birthGate (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
        (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
        (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
          (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
            (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
            (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')) b).1 = 1 := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hu : AJGood.UnitBox ω := hf.1
  have e0 := QPS6eLgR.birthGate_zeroBad' (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 (QPGhE.tstCls c k') _ b hno
  rw [← e0]
  refine I1WAgree.birthGate_one hϑ ?_
  -- the guard lies in `KmT2 k'`
  have hS : clip L b.2.2 ⊆
      KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k' :=
    QUFinP.hSm_Bg P q γ hcp' hr0 L (key (F3g Crec P q) γ ω L j i) j ω k' b.2.2 hbox
  -- the birth is a birth of the actual history
  obtain ⟨β, hβ, hβk, hbβ⟩ := QURLGate.mem_full_of_loc hc hb
  have hbF : b ∈ birthsAt (QULg.HF (F3g Crec P q) γ L ω j) k' := I1TAdm.mem_birthsAt.2 ⟨β, hβ, hβk, hbβ⟩
  -- the same birth matrix as the full run
  have hBL := QPLR.birthLoc_chain (QULg.midC_full (T := T3g Crec P q) hL hϑ hτ hu L j k' hk' _) hmF
    (LocEq.refl _ _)
    (QPRLV2.AsgIn.mono (hfull.rest.st.asg b hbF hB) hS)
    (QPRLV2.AsgIn.mono (hlc.rest.st.asg b hb hB hS) hS)
  have hlam := QPGLoc.lam_eq_of_birthLoc (P := (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P)
    (P' := (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P) rfl hBL
    (clip L b.2.1) (clip L b.2.2)
  -- the clock of the filtered state
  have hZk : (QPS6eIv.Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
      (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k').st.k = k' + 1 := by
    have h := QPS6eIv.runF_clock (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 c.hist (fl := QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (fun _ _ => rfl) k'
    show (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
      (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k').Y.st.k = k' + 1
    rw [h]
    show 1 + k' = k' + 1
    omega
  exact gapOK_cls hL hϑ hτ hu hc hb hbox hZk hlam

/-- Generic sibling at `F3g Crec` of `miss_cls`. -/
theorem miss_clsg {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k k' : ℕ} (hk' : k' < k)
    {b : PP.Iv × PP.Iv × PP.Iv} (hb : b ∈ birthsAt c.hist k')
    (hbox : ¬ (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) 0 L (k' + 1) b.2.2).sites ⊆
      Qu (key (F3g Crec P q) γ ω L j i)) :
    Disjoint (RS.clip L b.2.1)
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hu : AJGood.UnitBox ω := hf.1
  obtain ⟨β, hβ, hβk, rfl⟩ := QURLGate.mem_full_of_loc hc hb
  have hadm := (QULg.admC_full (T := T3g Crec P q) hL hϑ hτ hu L j).recs β hβ
  have hBS : β.B.Sub β.S := hadm.BS
  have hlen : β.S.len ≤ QUGSep.gk (F3g Crec P q).par β.k := hadm.glen
  have hanti := KgT2_antig (Crec := Crec) P q (L := L) (cp := cp) (r0 := r0) (ω := ω) (j := j) (e := key (F3g Crec P q) γ ω L j i)
    (c := c) (show k' + 1 ≤ k by omega)
  have hgm := QULq.gateMargin_F3Bg (Crec := Crec) P q γ r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) L (key (F3g Crec P q) γ ω L j i) j
  rw [Finset.disjoint_left]
  intro x hxB hxK
  apply hbox
  have hxS : x ∈ RS.clip L β.S := RS.clip_mono hBS hxB
  show (boxOf 0 L β.S (QULfGate.boxRad (F3g Crec P q) γ k')).sites ⊆ QPT1Def.resBox (key (F3g Crec P q) γ ω L j i)
  refine QULfGate.box_sub hxS fun y hy0 hy1 hyx => ?_
  refine hgm k' x (hanti hxK) y hy0 hy1 (le_trans hyx ?_)
  have h1 : β.S.hi - β.S.lo + 1 ≤ (QUGSep.gk (F3g Crec P q).par β.k : ℤ) := QUGSep.len_le hlen
  rw [hβk] at h1
  omega

/-- Generic sibling at `F3g Crec` of `hbBF_F3`. -/
theorem hbBF_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    HbBF (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t _ hf c hc k hk hfull hlc _ _ _ hmF k' hk' b hb hno hne
  by_cases hB : (clip L b.2.1).Nonempty
  · by_cases hbox : (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) 0 L (k' + 1) b.2.2).sites ⊆
        Qu (key (F3g Crec P q) γ ω L j i)
    · exact absurd (gate_one_clsg P q hγ hcp' hr0 hf hc (by omega) (hfull k' (by omega)) (hlc k' hk')
        (hmF k' hk') hb hB hbox hno) hne
    · exact miss_clsg P q hγ hf hc hk' hb hbox
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    rw [hB]
    exact Finset.disjoint_empty_left _

end F3

end QPD3

