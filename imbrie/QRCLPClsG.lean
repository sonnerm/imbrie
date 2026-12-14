import imbrie.QRCLPCls
import imbrie.QRCL
import imbrie.QRCLPClsD
import imbrie.QXFinal3
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.I1OpRun
import imbrie.QULtIv
import imbrie.QPS6eIvT2
import imbrie.QRCovFar
import imbrie.QRD3R
import imbrie.QRD3RLeaf

/-! # QRCLPClsG · generic `g` siblings at `F3g Crec` of the collar class files (item W4)

Siblings of the F3-specific declarations that were in `QRCLPCls.lean` (now removed) and `QRCLPClsD.lean` (`F3 P q` -> `F3g Crec P q`,
`T3 P q` -> `T3g Crec P q`, F3 lemmas -> their `g` versions); name = original + `g`. Statements generic in
`T F` (`ClsEdgeReadsLow`, `CollarInL`, `ClsFlipZC/ZF`, ...) need none. Log: `QR_CL_log.md`, section W4.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCLP

open ImbrieModel PX PX.RS PX.FH I1OpRun QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2
open QULt (Z2)
open QPS6eIv (R2F flC)
open QRCov (ZC ZF)
open QRD3R (OpInAt ZoneAt Ctx AsgK LGate LAsg LStepC LStepF LGSC LGSF)

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par) {γ : ℝ}


/-- **`QRD3R.opIn_locg` with the widened collar input** (the strong induction on the clock hands its own
hypothesis, `opIn` below `m`, to the collar input at `m`). -/
theorem opIn_locLg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hG : LGate (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hA : LAsg (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hSC : LStepC (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hSF : LStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hGC : LGSC (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hGF : LGSF (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hcol : CollarInL (T3g Crec P q) (F3g Crec P q) γ r0 cp) {L : ℕ} {ω : Disorder} {j : ℕ}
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
    exact QRD3R.zone_locg P q hγ hf hc n
      (fun m hm => QRD3R.clockZF_locg P q hγ hcp hj hf hc (by omega)
        (hG L ω j i t hj hf c hc m (by omega) (hx.mono (by omega)))
        (hSC L ω j i t hj hf c hc m (by omega) (hasg m hm)))
      (fun m hm => QRD3R.clockF_locg P q hγ hcp hj hf hc (by omega)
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

/-- **`ClsStepF` at `F3` from the widened collar input** (`QRD3R.clsStepF_Rg` with `opIn_locLg`; the D3 leaves are
QRD3RLeaf's theorems). -/
theorem clsStepF_RLg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hcol : CollarInL (T3g Crec P q) (F3g Crec P q) γ r0 cp) : QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF
  have hx : Ctx (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k := ⟨hfull, hlc, hiv, hmid, hloc, hmF⟩
  exact QRD3R.step_locg P q hγ (by omega) hcp' hr0 hj hf hc hk hx
    (opIn_locLg P q hγ hcp (QRD3R.lGateg P q hγ hcp' hr0) (QRD3R.lAsgg P q hγ (by omega) hcp' hr0)
      (QRD3R.lStepCg P q hγ r0 cp) (QRD3R.lStepFg P q hγ r0 cp) (QRD3R.lGSCg P q hγ r0 cp)
      (QRD3R.lGSFg P q hγ r0 cp) hcol hj hf hc hk hx)

/-- **The class `opIn` at every clock `≤ j`**, from the widened collar input. -/
theorem opInAt_allg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hcol : CollarInL (T3g Crec P q) (F3g Crec P q) γ r0 cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1) :
    ∀ n ≤ k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c n :=
  opIn_locLg P q hγ hcp (QRD3R.lGateg P q hγ hcp' hr0) (QRD3R.lAsgg P q hγ (by omega) hcp' hr0)
    (QRD3R.lStepCg P q hγ r0 cp) (QRD3R.lStepFg P q hγ r0 cp) (QRD3R.lGSCg P q hγ r0 cp)
    (QRD3R.lGSFg P q hγ r0 cp) hcol hj hf hc hk
    (QRD3R.ctx_allg P q hγ (by omega) hcp' hr0 (clsStepF_RLg P q hγ hcp hcp' hr0 hcol) hj hf hc hk)

/-! ## 3. The roots -/

/-- **`QRCov.ClsFarPos` at `r0 = 0`, `c_p = 4000`** from the restated class EdgeReads and the class strip. No
`ClsZone`, no circular input: `opIn` below each clock comes from D3's class induction. -/
theorem clsFarPos_of'g (hγ : (F3g Crec P q).InRange γ) (he : ClsEdgeReadsLow (T3g Crec P q) (F3g Crec P q) γ)
    (hs : QRCL.ClsStrip (T3g Crec P q) (F3g Crec P q) γ 0 4000) : QRCov.ClsFarPos (T3g Crec P q) (F3g Crec P q) γ 0 4000 := by
  have hcol := collarInL_of_far (QRCC0.clsCollar0_F3g P q hγ 0 4000) he hs
  intro L ω j i t hj hf c hc k hk hk1
  have hop := opInAt_allg P q hγ (by norm_num) le_rfl (by norm_num) hcol hj hf hc hk
  obtain ⟨e1, e2⟩ := he L ω j i t hj hf c hc k hk hk1 (fun m hm => hop m hm.le)
  obtain ⟨s1, s2⟩ := hs L ω j i t hj hf c hc k hk hk1
  refine ⟨fun τ hτ a ha hnt => ?_, fun τ hτ a ha hnt => ?_⟩
  · exact QRCov.supp_of_compl ((e1 a hnt).mono Finset.subset_union_right) (s1 τ hτ a ha hnt)
  · exact QRCov.supp_of_compl ((e2 a hnt).mono Finset.subset_union_right) (s2 τ hτ a ha hnt)

/-- **D3's `ClsStepF` at `r0 = 0`, `c_p = 4000`** from the restated class EdgeReads and the class strip. -/
theorem clsStepF_far'g (hγ : (F3g Crec P q).InRange γ) (he : ClsEdgeReadsLow (T3g Crec P q) (F3g Crec P q) γ)
    (hs : QRCL.ClsStrip (T3g Crec P q) (F3g Crec P q) γ 0 4000) : QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  QRD3R.clsStepF_farg P q hγ (clsFarPos_of'g P q hγ he hs)

/-! ## Diagonality of the class states -/

variable {L : ℕ}


/-- **(Item 12'a) Every atom of the completed class state `ZC k` is diagonal**, from the class `opIn` (completed
filtered part) at the clocks below `k`. Any clock `k`. -/
theorem clsDiagZC_lowg (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ)
    (hop : ∀ m < k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m) :
    ∀ a : (ZC (T3g Crec P q) (F3g Crec P q) γ L ω j i c k).st.aIdx,
      ((ZC (T3g Crec P q) (F3g Crec P q) γ L ω j i c k).st.atom a).op.IsDiag := by
  have hL := QUDRFin.legal_F3g P q hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hfl : QPS6eRun.ZeroFilter (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) :=
    QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)
  have hnd : ∀ m < k, QPS6eLgR.ClockLocNDS (T3g Crec P q).fp
      (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
        c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) m) (birthsAt c.hist m) :=
    fun m hm => QPD3.clockLocNDS_R2Fg (Crec := Crec) P q hγ hf hc hfl m (hop m hm).1
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have hreg : I1TStep.ClockH
      (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
        c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).F (birthsAt c.hist k) := by
    rw [he, QPD3.F_runF (T3g Crec P q) (F3g Crec P q) γ L _ _ _ hfl k]
    exact QPD3.reg_res (T3g Crec P q) (F3g Crec P q) γ L _ _ _ hA k
  have hV := PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 hL.valid
  have hg : ∀ Pc ∈ (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c', clip L Pc.guard ⊆ (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).Y.st.part.cell c' := by
    rw [he]
    exact QPS6eLgR.gcell_runF hfl rfl (QULt.restrict_sorted hA _) hV
      (QULh.minv_start hL _ _ _ 0 ((F3g Crec P q).plus L)).pendGF k
      (QPD3.gcell_res (T3g Crec P q) (F3g Crec P q) γ L _ _ _ hA k)
  have hε : 0 ≤ (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P.ε := hV.ε_pos.le
  exact diag_pass_runF_low hfl rfl hε
    (QUSup.startS_fstartY_any _ ((F3g Crec P q).n γ) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) _ 0 L ((F3g Crec P q).plus L))
    (fun c => ⟨c, Partition.single_cell c⟩) rfl (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) k hnd hreg hg

/-- Every atom of the class formal pass state along a restriction is diagonal, from the formal `opIn` below `k`
(`QPD3.outF_res`'s route: `QUGCdOut.suppF_run_o` at `k`, then `QULe.suppF_gpassF`). -/
theorem diag_formal_resg {Cc θ0 β' : ℝ} {Kc : Count.Consts} {g : ℕ → PP.Iv → PP.Iv}
    {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict Q H) (k : ℕ)
    (hopF : ∀ j' < k, QPD3.OpInZ (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' H' j')) (birthsAt H' j')) :
    ∀ a : (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' H' k)).st.aIdx,
      ((I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' H' k)).st.atom a).op.IsDiag := by
  subst hH'
  intro a
  have h := (QUGCdOut.suppF_run_o (par := (T3g Crec P q).fp) (W := wpar (T3g Crec P q) (F3g Crec P q) γ ω') (D := (F3g Crec P q).D L)
    (ω := ω') (o := 0) (F0 := I1Geom.reg0) rfl (QULt.restrict_sorted hA Q)
    (QUSup.startS_fstartY_any (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P ((F3g Crec P q).n γ) μ' ω' 0 L ((F3g Crec P q).plus L))
    (QUGCdReg2.pcoh_start _ _ _ _ _ _) rfl k
    (fun j' _ => ⟨QPD3.reg_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hA j',
      QPD3.cellsC_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hA j'⟩)
    (fun j' hj' => QPD3.formalLoc_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hL (QUSur.hCA_F3g (Crec := Crec) P q γ) hA j'
      (hopF j' hj')) k le_rfl).1
  exact (QULe.suppF_gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P h).s.diag a

/-- **(Item 12'a, formal half) Every atom of the formal class state `ZF k` is diagonal**, from the class formal
`opIn` at the clocks below `k`. Any clock `k`. -/
theorem clsDiagZF_lowg (hγ : (F3g Crec P q).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ)
    (hop : ∀ m < k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m) :
    ∀ a : (ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c k).st.aIdx,
      ((ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c k).st.atom a).op.IsDiag := by
  have hL := QUDRFin.legal_F3g P q hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hopF : ∀ m < k, QPD3.OpInZ (I1JPass.gpassF
      (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
        c.hist m)) (birthsAt c.hist m) := fun m hm => (hop m hm).2
  exact diag_formal_resg P q hL hA _ _ _ hc.1 k hopF


/-- **`ClsEdgeReadsLow` at `F3` from the two class flip leaves** (diagonality is `clsDiagZC_lowg` /
`clsDiagZF_lowg`; a diagonal flip-invariant operator acts trivially at the site, `QRCL.supp_off_of_diag`). -/
theorem clsEdgeReadsLow_of_flipg (hγ : (F3g Crec P q).InRange γ) (hC : ClsFlipZC (T3g Crec P q) (F3g Crec P q) γ)
    (hF : ClsFlipZF (T3g Crec P q) (F3g Crec P q) γ) : ClsEdgeReadsLow (T3g Crec P q) (F3g Crec P q) γ := by
  intro L ω j i t hj hf c hc k hk hk1 hop
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · refine QRCL.supp_compl_of_sites fun z hz => ?_
    exact QRCL.supp_off_of_diag (clsDiagZC_lowg P q hγ hf hc k hop a)
      ((hC L ω j i t hj hf c hc k hk hk1 hop z hz).atom a)
  · refine QRCL.supp_compl_of_sites fun z hz => ?_
    exact QRCL.supp_off_of_diag (clsDiagZF_lowg P q hγ hf hc k hop a)
      ((hF L ω j i t hj hf c hc k hk hk1 hop z hz).atom a)


end F3g

end QRCLP
