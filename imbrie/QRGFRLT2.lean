import imbrie.QRS6ERLT2Run
import imbrie.QRD3gUp
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QPConstExFam
import imbrie.QPRLT2
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2RL
import imbrie.QULtBox
import imbrie.QXFinal3

/-! # QRGFRLT2 · `RLT2HypF` at `F3g Crec` (port of `QRS6ERLT2Run`'s `F3` section) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open scoped Classical
open ImbrieModel PX PX.RS PX.RP QPT2Cat QPT2RL QPT2Cover QPRLT2
open I1RLDefs QLRun QPConstEx QXFinal3
open QULt (KT2 KmT2)
open ImbrieModel.QPT2Moment (sample)

namespace QRGF

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par)

/-- The filtered class state at clock `k` has PX clock `k + 1`. -/
theorem zS_clockg {γ : ℝ} (L : ℕ) (ω : Disorder) (e : CD.Key) (c : T2Class) (k : ℕ) :
    (QPS6eIv.Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) (maskFn (Qu e) c) c.hist
      (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω e c) k).st.k = k + 1 := by
  have hkf := (QPS6eRun.zeroFilter_zeroBad (L := L) (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC e) ω)).P
    (fun k => QPGhE.tstCls c k)).clock
  show (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω e c k (FC.wPassC (T3g Crec P q).fp
    (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC e) ω)) (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω)
      (maskFn (Qu e) c) c.hist (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω e c) k))).st.k = k + 1
  rw [hkf k]
  show (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC e) ω) (maskFn (Qu e) c) c.hist
    (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω e c) k).Y.st.k = k + 1
  rw [QPS6eIv.runF_clock (hkf := hkf) (j := k) ..]
  show 1 + k = k + 1
  omega

/-- **The shell data of the filtered chain at `F3`** (at a capped shell of step `≥ 1`, a class with the actual
local data): values (iv) between the full completed state and the filtered completed class state on `KT2`;
the pass relation between the full completed pass and the filtered state `zS` on `KmT2`; the filtered clocks;
the full run as a `CRunR`. All from `QPS6eIv.t2RunsF_of` and the full-run clocks of route C. -/
theorem shell_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp)
    (hl : QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hrq : QULt.RqT2B (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx) (hj : 1 ≤ j) (hf : CapFail (F3g Crec P q) γ L ω j i t)
    (c : T2Class) (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) :
    (∀ k ≤ j + 1, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k)
      (fullRun (T3g Crec P q) (F3g Crec P q) γ L ω j k).Y
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).Y) ∧
    (∀ k < j + 1, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k)
      (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω) (fullRun (T3g Crec P q) (F3g Crec P q) γ L ω j k))
      (QPS6eIv.Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k)) ∧
    (∀ k < j + 1, QPS6eIv.C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
      (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k) ∧
    QULb.CRunR (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω) ((F3g Crec P q).D L) ω 0
      (QULg.Y0F (T3g Crec P q) (F3g Crec P q) γ L ω) I1Geom.reg0 (QULg.HF (F3g Crec P q) γ L ω j)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) (j + 1) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  obtain ⟨hiv, hmid, hC2F, hlocF, hmidF⟩ :=
    QPS6eIv.t2RunsF_ofg P q hγ hcp hl hrq L ω j i t hj hf c hc
  have hclF : ∀ k < j + 1, QLShell.AllClos
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (QULg.RF (T3g Crec P q) (F3g Crec P q) γ L ω j k).Y := by
    intro k _
    have hd := QULt.diamF_F3g P q hγ hf k
    have hm : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
    exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
      QULk.pass _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))
  have hcr := QRS6E.cRunR_full (T := T3g Crec P q) (F := F3g Crec P q) (γ := γ) hL hϑ hτ rfl hf.1 L j
    (Kf := KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
    (Kmf := KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
    (fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k) (fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k) hclF
    (fun k _ => QULk.margin _ _ _ _ L _ j k)
  refine ⟨fun k hk => ?_, fun k hk => ?_, hC2F, hcr⟩
  · exact QPLR.locEq_trans (QULb.locCR _ _ _ _ _ _ _ _ hcr k hk)
      (QPLR.locEq_trans (hiv k hk) (hlocF k hk).symm)
  · exact QPLR.locEq_trans (QULb.midCR _ _ _ _ _ _ _ _ hcr k hk) (hmidF k hk)

/-- **`RLT2HypF` at `F3`** from the filtered class step `ClsStepF` and Dan's windows `RqT2B` (the numerical
bounds `617 ≤ c_p ≤ 4000`, `r0 ≤ 481` of route C's `QULt.t2LocN_of_B`). Port of route C's chain; nothing about
`PX.WellFormed` of the filtered run is used. -/
theorem rlT2HypF_F3g {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hl : QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hrq : QULt.RqT2B (T3g Crec P q) (F3g Crec P q) γ r0 cp) : QRS6E.RLT2HypF (T3g Crec P q) (F3g Crec P q) γ := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hB : ∀ k, QULk.dKm r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB k ≤
      (F3g Crec P q).bp.Kcmp * ((F3g Crec P q).P γ).a (k + 1) + (reach (F3g Crec P q).bp ((F3g Crec P q).P γ) (k + 1) +
        (F3g Crec P q).bp.Cinv * ((F3g Crec P q).P γ).a (k + 1) + 3) :=
    QULq.hB_F3B P.densityBound (epsOf γ) hcp' hr0
  refine ⟨fun L ω j i t hf c hc r hr => ?_, fun L ω j i t hf c hc k qb hq hbox => ?_⟩
  · have hj : 1 ≤ j := QULn.one_le_of_noCap0 (QULn.noCap0_F3g P q γ) hf
    obtain ⟨hA, -, hC, -⟩ := shell_F3g P q hγ hcp hl hrq L ω j i t hj hf c hc
    have hrt : r.t ≤ j + 1 := hr.1.trans (Nat.le_succ j)
    have hrt' : r.t < j + 1 := Nat.lt_succ_of_le hr.1
    have e := QPS6eIv.frunF_eq_R2F (T := T3g Crec P q) (F := F3g Crec P q) (γ := γ) rfl L ω
      (key (F3g Crec P q) γ ω L j i) c r.t
    have hasup : ∀ a, MFI.SupportedOn
        (aSupp (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) r.t).Y a)
        ((QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) r.t).Y.st.atom a).op :=
      fun a => QLPass.supp_mono ((hC r.t hrt').pass.val.asup a) Finset.subset_union_left
    have hwF : QPRLV2Row.WinClos
        (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c r.t)
        (QPRLV2Row.winSites L r.I) (fullRun (T3g Crec P q) (F3g Crec P q) γ L ω j r.t).Y :=
      ⟨fun a => (QUT1Ref.atomSupp_of_wellFormed
          (QULg.wf_full (T := T3g Crec P q) hL hϑ hτ hf.1 L j r.t hr.1) a).mono Finset.subset_union_left,
        fun a ha => QULd.win_inner hr (QULt.diamF_F3g P q hγ hf r.t)
          (QULt.hWB_F3 P.densityBound (epsOf γ) hcp' hr0 j r.t hj hr.1) ha⟩
    have hwC : QPRLV2Row.WinClos
        (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c r.t)
        (QPRLV2Row.winSites L r.I)
        (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) r.t).Y :=
      ⟨hasup, fun a ha => QULd.win_inner hr (QPS6eRun.diamC_F3F_zeroBadg P q hγ hf hc r.t)
          (QULt.hWB_F3 P.densityBound (epsOf γ) hcp' hr0 j r.t hj hr.1) ha⟩
    show Weak.eref (QPGhE.frunF (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i) c
        (QPGhE.zeroClsF (T3g Crec P q) (F3g Crec P q) γ) (sample (crd (QuC (key (F3g Crec P q) γ ω L j i))) ω) r.t).Y.st
        (lab r.z r.I (QPGhE.frunF (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i) c
          (QPGhE.zeroClsF (T3g Crec P q) (F3g Crec P q) γ) (sample (crd (QuC (key (F3g Crec P q) γ ω L j i))) ω) r.t).Y.st.plus) -
      Weak.eref (QPGhE.frunF (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i) c
        (QPGhE.zeroClsF (T3g Crec P q) (F3g Crec P q) γ) (sample (crd (QuC (key (F3g Crec P q) γ ω L j i))) ω) r.t).Y.st
        (lab r.z' r.I (QPGhE.frunF (T3g Crec P q) (F3g Crec P q) γ L (key (F3g Crec P q) γ ω L j i) c
          (QPGhE.zeroClsF (T3g Crec P q) (F3g Crec P q) γ) (sample (crd (QuC (key (F3g Crec P q) γ ω L j i))) ω) r.t).Y.st.plus) =
      fullRow (T3g Crec P q) (F3g Crec P q) γ L ω j r
    rw [e]
    exact QRS6E.eref_row_eq (hA r.t hrt) r hwF hwC
  · have hj : 1 ≤ j := QULn.one_le_of_noCap0 (QULn.noCap0_F3g P q γ) hf
    obtain ⟨-, hM, hC, hcr⟩ := shell_F3g P q hγ hcp hl hrq L ω j i t hj hf c hc
    have hk : k < j + 1 := Nat.lt_succ_of_lt (QULg.clock_lt hc hq)
    have hmeet := QULn.meet_F3g P q hγ L ω j i t hf c hc k qb hq
    have hguard := QULt.guard_of (T := T3g Crec P q) (F := F3g Crec P q) (γ := γ) (r0 := r0) (p := QULd.pF cp)
      (gd := QULq.gdB) (j := j) hB hbox
    have asgR := QULb.asgIn_of_clockR (hcr.clock k hk) (QPLR.trips_full hc hq) hmeet hguard
    have asgF := QPRLV2.AsgIn.mono ((hC k hk).rest.st.asg qb hq hmeet hguard) hguard
    have hBL := QPLR.birthLoc_chain (hM k hk) (LocEq.refl _ _) (LocEq.refl _ _) asgR asgF
    have hlam := QPGLoc.lam_eq_of_birthLoc (by rfl) hBL (clip L qb.2.1) (clip L qb.2.2)
    have ez := QPS6eIv.zF_eq_Z2F (T := T3g Crec P q) (F := F3g Crec P q) (γ := γ) rfl L ω
      (key (F3g Crec P q) γ ω L j i) c k
    rw [ez]
    exact QRS6E.gapOK_of_lam hL hϑ hτ hf hc hq hbox _ (zS_clockg P q L ω (key (F3g Crec P q) γ ω L j i) c k) hlam

end F3g

end QRGF
