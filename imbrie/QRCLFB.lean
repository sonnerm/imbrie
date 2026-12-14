import imbrie.QRCLF
import imbrie.I1OpRun
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPS6eIvT2
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QRD3B
import imbrie.QRD3R
import imbrie.QXFinal3

/-! # QRCLFB · the class collar at the IDENTITY filter (`ClsStepB`, the top's `t2s`) from the class strip alone

Round of 2026-12-09, items W2/W3 follow-up. Log: `QR_CLF_log.md`.

`QRCLP.clsFarPos_of'g` (fed by `QRCLF.clsFlipZCg/ZFg`) gives `QRCov.ClsFarPos` = `ClsFarPosG … flCf`, the GHOST
filter's collar, which serves `ClsStepF` (`QRCLP.clsStepF_far'g`). The top's `t2s` field
reads the collar of the UNFILTERED class run (`ClsFarPosG … flId`, removed from `QRD3B` with its route, now in the
attic). This file replays `QRCLPCls`'s restructured induction at the identity filter, on `QRD3B`'s leaves:

* `diagZC_res` (diagonality of the completed class pass state along any skeleton zero-filter, from `ClockLocNDS`
  below `k`: `QRCLP.clsDiagZC_lowg`'s proof, generic);
* `ClsEdgeReadsLowB` (class EdgeReads at `flId`, given `QRD3B.OpInAt` below `k`), **`clsEdgeReadsLowB_F3g`**
  (proved: diagonality + `QRCLF.clsFlipZCG_of` at `flId` + `clsFlipZFG_of`);
* `CollarInLB`, `collarInLB_of_far`, `opIn_locLBg` (`QRD3B`'s former `opIn_loc` with the widened collar input),
  `clsStepB_RLBg`;
* **`clsStepB_stripg`**: `QULt.ClsStepB … γ 0 4000` from `QRD3B.ClsStripG … 0 4000 flId` alone;
  **`t2s_stripg`**: the top's `t2s` field from the class strip at the identity filter alone.

The `F3` siblings (`clsEdgeReadsLowB_F3`, `opIn_locLB`, `clsStepB_RLB`, `clsStepB_strip`, `t2s_strip`,
`t2s_cellCover`, `clsFarPos_of_cellCover`) were removed as unused (now in the attic). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCLF

open ImbrieModel PX PX.PW PX.RS QPRun I1OpRun QXFinal3 QPT2Cat QPT2Cover QPRLT2 PX.FC
open QPS6eIv (R2F)
open QRD3B (OpInAt ZoneAt Ctx LGate LAsg LStepC LGSC ZCg flId ClsStripG)
open QRD3R (AtCls AsgK LStepF LGSF)

/-! ## 1. Diagonality along any skeleton zero-filter (generic) -/

section Gen
variable (T : T2Par) (F : RuleFam) (γ : ℝ) {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist} {L : ℕ}

/-- **Every atom of the completed class pass state is diagonal** along a restriction of an admissible history,
any skeleton zero-filter, from `ClockLocNDS` at the clocks below `k` (`QRCLP.clsDiagZC_lowg`'s proof). -/
theorem diagZC_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FH.FPar.ofReg F.par) g hard FH.CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict Q H) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (hϑ : T.fp.ϑ = (wpar T F γ ω').ϑ) (k : ℕ)
    (hnd : ∀ m < k, QPS6eLgR.ClockLocNDS T.fp (wpar T F γ ω') (R2F T F γ L ω' μ' H' fl m) (birthsAt H' m)) :
    ∀ a : (wPassC T.fp (wpar T F γ ω') (R2F T F γ L ω' μ' H' fl k)).st.aIdx,
      ((wPassC T.fp (wpar T F γ ω') (R2F T F γ L ω' μ' H' fl k)).st.atom a).op.IsDiag := by
  subst hH'
  have hreg : I1TStep.ClockH (R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k).F
      (birthsAt (FH.Hist.restrict Q H) k) := by
    rw [QPD3.F_runF T F γ L ω' μ' Q (H := H) hfl k]
    exact QPD3.reg_res T F γ L ω' μ' Q hA k
  have hV := PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid
  have hg : ∀ Pc ∈ (R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y.st.part.cell c' :=
    QPS6eLgR.gcell_runF hfl rfl (QULt.restrict_sorted hA _) hV
      (QULh.minv_start hL _ _ _ 0 (F.plus L)).pendGF k (QPD3.gcell_res T F γ L _ _ _ hA k)
  have hε : 0 ≤ (wpar T F γ ω').P.ε := hV.ε_pos.le
  exact QRCLP.diag_pass_runF_low hfl hϑ hε
    (QUSup.startS_fstartY_any _ (F.n γ) μ' _ 0 L (F.plus L))
    (fun c => ⟨c, Partition.single_cell c⟩) rfl (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) k hnd hreg hg

end Gen

/-! ## 2. The restated class leaf at the identity filter, and the widened collar input -/

/-- **Class EdgeReads at the identity filter, given `QRD3B.OpInAt` below `k`** (`QRCLP.ClsEdgeReadsLow` with
`ZC` replaced by `ZCg … flId` and `QRD3R.OpInAt` by `QRD3B.OpInAt`). -/
def ClsEdgeReadsLowB (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt T F γ L ω j i c m) →
      (∀ a : (ZCg T F γ flId L ω j i c k).st.aIdx, ¬ ((ZCg T F γ flId L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn (QRCov.freeDec (ZCg T F γ flId L ω j i c k) (key F γ ω L j i))ᶜ
          ((ZCg T F γ flId L ω j i c k).st.atom a).op) ∧
      (∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn (QRCov.freeDec (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i))ᶜ
          ((QRCov.ZF T F γ L ω j i c k).st.atom a).op)

/-- **The collar input at clock `k` (identity filter), given the zone at `k` AND `opIn` below `k`.** Weaker than
`QRD3B`'s former `CollarIn` (now in the attic). -/
def CollarInLB (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  AtCls F γ fun L ω j i c k =>
    (∀ m < k, OpInAt T F γ L ω j i c m) → ZoneAt T F γ r0 cp L ω j i c k → OpInAt T F γ L ω j i c k

/-- `CollarInLB` from the clock-0 clause and, at clocks `≥ 1`, the restated class EdgeReads and the class strip at
the identity filter (`QRCLP.collarInL_of_far`; `QRD3B`'s former `collarIn_of_far`, now in the attic). -/
theorem collarInLB_of_far {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} (h0 : QRColP.ClsCollar0 T F γ r0 cp)
    (he : ClsEdgeReadsLowB T F γ) (hs : ClsStripG T F γ r0 cp flId) : CollarInLB T F γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hlow hz
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact ⟨QRD3.opInS_of_zone_collar hz.1.1 hz.1.2 (h0 L ω j i t hj hf c hc).1,
      QRD3.opInZ_of_zone_collar hz.2.1 hz.2.2 (h0 L ω j i t hj hf c hc).2⟩
  · obtain ⟨e1, e2⟩ := he L ω j i t hj hf c hc k hk hk1 hlow
    obtain ⟨s1, s2⟩ := hs L ω j i t hj hf c hc k hk hk1
    refine ⟨QRD3.opInS_of_zone_collar hz.1.1 hz.1.2 fun τ hτ a ha hnt => ?_,
      QRD3.opInZ_of_zone_collar hz.2.1 hz.2.2 fun τ hτ a ha hnt => ?_⟩
    · have f1 := QRCov.supp_of_compl ((e1 a hnt).mono Finset.subset_union_right) (s1 τ hτ a ha hnt)
      exact QRCov.supp_of_compl (QUZi.opIn_zone_out hz.1.1 hz.1.2 τ a ha) f1
    · have f2 := QRCov.supp_of_compl ((e2 a hnt).mono Finset.subset_union_right) (s2 τ hτ a ha hnt)
      exact QRCov.supp_of_compl (QUZi.opIn_zone_out hz.2.1 hz.2.2 τ a ha) f2

/-! ## 3. At `F3g Crec` -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **`ClsEdgeReadsLowB` at `F3g Crec`** (proved). -/
theorem clsEdgeReadsLowB_F3g (hγ : (F3g Crec P q).InRange γ) :
    ClsEdgeReadsLowB (T3g Crec P q) (F3g Crec P q) γ := by
  intro L ω j i t _ hf c hc k _ _ hop
  have hL := QUDRFin.legal_F3g P q hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hdC := diagZC_res (T3g Crec P q) (F3g Crec P q) γ hL hA _ _ _ hc.1 QPS6eRun.zeroFilter_id rfl k
    (fun m hm => QPD3.clockLocNDS_R2Fg (Crec := Crec) P q hγ hf hc QPS6eRun.zeroFilter_id m (hop m hm).1)
  have hdF := QRCLP.diag_formal_resg (Crec := Crec) P q hL hA _ _ _ hc.1 k (fun m hm => (hop m hm).2)
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · refine QRCL.supp_compl_of_sites fun z hz => ?_
    exact QRCL.supp_off_of_diag (hdC a)
      ((clsFlipZCG_of (T3g Crec P q) (F3g Crec P q) γ hL (fl := flId) (fun _ _ _ _ => QPS6eRun.zeroFilter_id)
        L ω j i t hf c hc k z hz).atom a)
  · refine QRCL.supp_compl_of_sites fun z hz => ?_
    exact QRCL.supp_off_of_diag (hdF a)
      ((clsFlipZFG_of (T3g Crec P q) (F3g Crec P q) γ hL L ω j i t hf c hc k z hz).atom a)

/-- Sibling at `F3g Crec` of `opIn_locLB`. -/
theorem opIn_locLBg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hG : LGate (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hA : LAsg (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hSC : LStepC (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hSF : LStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hGC : LGSC (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hGF : LGSF (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hcol : CollarInLB (T3g Crec P q) (F3g Crec P q) γ r0 cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hx : Ctx (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k) :
    ∀ n ≤ k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c n := by
  have hzone : ∀ n ≤ k, (∀ m < n, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m) →
      ZoneAt (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c n := by
    intro n hn hop
    have hasg : ∀ m < n + 1, AsgK (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c m := fun m hm =>
      hA L ω j i t hj hf c hc m (by omega) (hx.mono (by omega)) (fun m' hm' => (hop m' (by omega)).2)
    exact QRD3B.zone_locg P q hγ hf hc n
      (fun m hm => QRD3B.clockZF_locg P q hγ hcp hj hf hc (by omega)
        (hG L ω j i t hj hf c hc m (by omega) (hx.mono (by omega)))
        (hSC L ω j i t hj hf c hc m (by omega) (hasg m hm)))
      (fun m hm => QRD3B.clockF_locg P q hγ hcp hj hf hc (by omega)
        (hSF L ω j i t hj hf c hc m (by omega) (hasg m hm)))
      (fun m hm => hGC L ω j i t hj hf c hc m (by omega) (hasg m hm))
      (fun m hm => hGF L ω j i t hj hf c hc m (by omega) (hasg m hm))
  have key : ∀ n, n ≤ k + 1 → ∀ m < n, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m := by
    intro n
    induction n with
    | zero => intro _ m hm; omega
    | succ n ih =>
      intro hn m hm
      rcases Nat.lt_or_ge m n with h | h
      · exact ih (by omega) m h
      · obtain rfl : m = n := by omega
        exact hcol L ω j i t hj hf c hc m (by omega) (ih (by omega)) (hzone m (by omega) (ih (by omega)))
  exact fun n hn => key (k + 1) le_rfl n (by omega)

/-- Sibling at `F3g Crec` of `clsStepB_RLB`. -/
theorem clsStepB_RLBg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hcol : CollarInLB (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull hlc hiv hmid
  have hx := QRD3B.ctx_of_Bg P q hγ hf hc hk hfull hlc hiv hmid
  exact (QPS6eIv.c2F_id_iff (T3g Crec P q) (F3g Crec P q) γ L _ _ _ _ _ k).1
    (QRD3B.step_locg P q hγ (by omega) hcp' hr0 hj hf hc hk hx
      (opIn_locLBg P q hγ hcp (QRD3B.lGateg P q hγ hcp' hr0) (QRD3B.lAsgg P q hγ (by omega) hcp' hr0)
        (QRD3B.lStepCg P q hγ r0 cp) (QRD3R.lStepFg P q hγ r0 cp) (QRD3B.lGSCg P q hγ r0 cp)
        (QRD3R.lGSFg P q hγ r0 cp) hcol hj hf hc hk hx))

/-- **ROOT: `QULt.ClsStepB … γ 0 4000` at `F3g Crec` from the class strip of the unfiltered run alone.** -/
theorem clsStepB_stripg (hγ : (F3g Crec P q).InRange γ)
    (hs : ClsStripG (T3g Crec P q) (F3g Crec P q) γ 0 4000 flId) :
    QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  clsStepB_RLBg P q hγ (by norm_num) le_rfl (by norm_num)
    (collarInLB_of_far (QRCC0.clsCollar0_F3g P q hγ 0 4000) (clsEdgeReadsLowB_F3g P q hγ) hs)

/-- **The top field `t2s` at `F3g Crec`** (`∀ γ ∈ range, ClsStepB … γ 0 4000`) from the class strip at the
identity filter alone. -/
theorem t2s_stripg (hs : ∀ γ, (F3g Crec P q).InRange γ → ClsStripG (T3g Crec P q) (F3g Crec P q) γ 0 4000 flId) :
    ∀ γ, (F3g Crec P q).InRange γ → QULt.ClsStepB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  fun γ hγ => clsStepB_stripg P q hγ (hs γ hγ)

end F3g

end QRCLF
