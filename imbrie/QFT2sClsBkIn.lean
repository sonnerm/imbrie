import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QFT2sClsBk
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPS6eIvT2
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QRCLFB
import imbrie.QRCLPClsG
import imbrie.QRD3B
import imbrie.QRD3R
import imbrie.QULtBox
import imbrie.QULtIv
import imbrie.QXFinal3

/-! # QFT2sClsBkIn · `ClsInBookB` at `F3g Crec` from `OpInAt` below `k` (Part 2 of the class booking-level strip)

Log: `QF_T2S_t2s-r2-clsbk.md`. New file; nothing existing is edited.

The support invariant `I1MPass.SInv` of the completed class pass state `ZCg … flId … k` and of the formal class pass
state `QRCov.ZF … k` follows from `∀ m < k, OpInAt … m` by the lemmas the consumer already uses for diagonality
(`QRCLP.diag_pass_runF_low`'s proof, `QRCLF.diagZC_res`, `QRCLP.diag_formal_resg`); the `pos` and `bare` clauses of
`SInv` give "non-table atoms act inside their physical bookings".
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QFT2sClsBkIn

open ImbrieModel PX PX.PW PX.RS PX.FH I1RPRun I1JPass QPRun I1OpRun
  I1WRun QXFinal3 QPT2Cat QPT2Cover QPRLT2 PX.FC I1OpStep
open QULt (Z2 KT2 KmT2 KgT2)
open QPS6eIv (R2F Z2F C2F)
open QRD3B (OpInAt ZoneAt Ctx LGate LAsg LStepC LGSC ZCg flId ClsStripG)
open QRD3R (AtCls AsgK LStepF LGSF)

variable {L : ℕ}

/-- **`SInv` gives "non-table atoms act inside their physical bookings"** (`pos` and `bare` clauses). -/
theorem inBook_of_sinv {X : State L} (hs : I1MPass.SInv X) (j : X.aIdx) (hnt : ¬ (X.atom j).IsTable) :
    MFI.SupportedOn (X.part.phys (X.atom j).book) (X.atom j).op := by
  rcases hk : (X.atom j).kind with src | ⟨p, x, α, I0⟩ | ⟨K, ρ⟩
  · exact (hs.bare j src hk).1.mono (hs.bare j src hk).2
  · exact (hs.pos j ⟨p, x, α, I0, hk⟩).1
  · exact absurd ⟨K, ρ, hk⟩ hnt

section Gen
variable {par : I1FRun.Params} {W : WPar} {D : Diag L} {ω : Disorder} {o : ℤ} {Y0 : GState L}
  {F0 : PP.Reg} {H : I1Hist.Hist} {fl : ℕ → GState L → GState L}

/-- **`SInv` of the pass state of clock `k` of a filtered run**, from `ClockLocNDS` at the clocks below `k` and the
two register clauses at `k` (the proof of `QRCLP.diag_pass_runF_low`, ending at `SInv` instead of `diag`). -/
theorem sinv_pass_runF_low (hfl : QPS6eRun.ZeroFilter fl) (hϑ : par.ϑ = W.ϑ) (hε : 0 ≤ W.P.ε)
    (h0 : GF.StartS Y0) (hsingle : ∀ c, ∃ i, Y0.st.part.cell c = {i}) (hc0 : (cc F0).cores = [])
    (hB0 : I1VFrame.FBf Y0.st (cc F0)) (k : ℕ)
    (hc : ∀ j < k, QPS6eLgR.ClockLocNDS par W (QPS6eIv.runF par W D ω o Y0 F0 H fl j) (birthsAt H j))
    (hreg : I1TStep.ClockH (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F (birthsAt H k))
    (hg : ∀ Pc ∈ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F.cores, (clip L Pc.iv).Nonempty →
      ∃ c, clip L Pc.guard ⊆ (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.part.cell c) :
    I1MPass.SInv (wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)).st := by
  obtain ⟨hR, -, hI, hB⟩ := QPS6eLgR.h1_runF_nd hfl hϑ hε h0 hsingle hc0 hB0 k hc k le_rfl
  have hd := PX.DT.diagAll_of par hI.frame hreg.regDisj hI.ord hB (fun k => hR.s.diag k) hR.herm hI.tabLoc
    hI.gap
  have hπ := PX.GF.SP2.primOK_TC par W.P _ hR.s.passSupp hR.FA hR.herm hR.x2 hg hreg.K3
    (PX.DT.gd_diag_of_diagAll hd)
  exact PX.GF.SP2.sinv_cpassC W.P _ _ _ hπ hR.s

end Gen

section ZC
variable (T : T2Par) (F : RuleFam) (γ : ℝ) {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-- **`SInv` of the completed class pass state along a restriction of an admissible history**, any skeleton
zero-filter, from `ClockLocNDS` at the clocks below `k` (the proof of `QRCLF.diagZC_res`). -/
theorem sinvZC_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FH.FPar.ofReg F.par) g hard FH.CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict Q H) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (hϑ : T.fp.ϑ = (wpar T F γ ω').ϑ) (k : ℕ)
    (hnd : ∀ m < k, QPS6eLgR.ClockLocNDS T.fp (wpar T F γ ω') (R2F T F γ L ω' μ' H' fl m) (birthsAt H' m)) :
    I1MPass.SInv (wPassC T.fp (wpar T F γ ω') (R2F T F γ L ω' μ' H' fl k)).st := by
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
  exact sinv_pass_runF_low hfl hϑ hε
    (QUSup.startS_fstartY_any _ (F.n γ) μ' _ 0 L (F.plus L))
    (fun c => ⟨c, Partition.single_cell c⟩) rfl (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) k hnd hreg hg

end ZC

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **First conjunct of `ClsInBookB` at `F3g Crec`** (the filtered completed class state at the identity filter):
`SInv` from `OpInAt` (completed part) below `k`, then the `pos`/`bare` clauses. -/
theorem clsInBookB_ZC (hγ : (F3g Crec P q).InRange γ) {r0 cp : ℕ} :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx),
      1 ≤ j → CapFail (F3g Crec P q) γ L ω j i t → ∀ c : T2Class,
      LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m) →
      ZoneAt (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k →
      ∀ a : (ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k).st.aIdx,
        ¬ ((ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn
          ((ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k).st.part.phys
            ((ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k).st.atom a).book)
          ((ZCg (T3g Crec P q) (F3g Crec P q) γ flId L ω j i c k).st.atom a).op := by
  intro L ω j i t _ hf c hc k _ _ hop _ a hnt
  have hL := QUDRFin.legal_F3g P q hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hs := sinvZC_res (T3g Crec P q) (F3g Crec P q) γ hL hA _ _ _ hc.1 (fl := fun _ => id)
    QPS6eRun.zeroFilter_id rfl k
    (fun m hm => QPD3.clockLocNDS_R2Fg (Crec := Crec) P q hγ hf hc QPS6eRun.zeroFilter_id m (hop m hm).1)
  exact inBook_of_sinv hs a hnt

/-- **`SInv` of the class formal pass state `ZF … k`** from the formal `opIn` below `k` (the proof of
`QRCLP.diag_formal_resg`, ending at `.s` instead of `.s.diag`). -/
theorem sinvZF_resg {Cc θ0 β' : ℝ} {Kc : Count.Consts} {g : ℕ → PP.Iv → PP.Iv}
    {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict Q H) (k : ℕ)
    (hopF : ∀ j' < k, QPD3.OpInZ (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' H' j')) (birthsAt H' j')) :
    I1MPass.SInv (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' H' k)).st := by
  subst hH'
  have h := (QUGCdOut.suppF_run_o (par := (T3g Crec P q).fp) (W := wpar (T3g Crec P q) (F3g Crec P q) γ ω') (D := (F3g Crec P q).D L)
    (ω := ω') (o := 0) (F0 := I1Geom.reg0) rfl (QULt.restrict_sorted hA Q)
    (QUSup.startS_fstartY_any (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P ((F3g Crec P q).n γ) μ' ω' 0 L ((F3g Crec P q).plus L))
    (QUGCdReg2.pcoh_start _ _ _ _ _ _) rfl k
    (fun j' _ => ⟨QPD3.reg_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hA j',
      QPD3.cellsC_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hA j'⟩)
    (fun j' hj' => QPD3.formalLoc_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hL (QUSur.hCA_F3g (Crec := Crec) P q γ) hA j'
      (hopF j' hj')) k le_rfl).1
  exact (QULe.suppF_gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P h).s

/-- **Second conjunct of `ClsInBookB` at `F3g Crec`** (the formal class state). -/
theorem clsInBookB_ZF (hγ : (F3g Crec P q).InRange γ) {r0 cp : ℕ} :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx),
      1 ≤ j → CapFail (F3g Crec P q) γ L ω j i t → ∀ c : T2Class,
      LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → (∀ m < k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m) →
      ZoneAt (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k →
      ∀ a : (QRCov.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c k).st.aIdx,
        ¬ ((QRCov.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn
          ((QRCov.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c k).st.part.phys
            ((QRCov.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c k).st.atom a).book)
          ((QRCov.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j i c k).st.atom a).op := by
  intro L ω j i t _ hf c hc k _ _ hop _ a hnt
  have hL := QUDRFin.legal_F3g P q hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  exact inBook_of_sinv (sinvZF_resg P q hL hA _ _ _ hc.1 k fun m hm => (hop m hm).2) a hnt

/-- **`ClsInBookB` at `F3g Crec`** (both class states), for every `γ` in range. -/
theorem clsInBookB_F3g (hγ : (F3g Crec P q).InRange γ) :
    QFT2sClsBk.ClsInBookB (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  fun L ω j i t hj hf c hc k hk hk1 hop hz =>
    ⟨clsInBookB_ZC P q hγ L ω j i t hj hf c hc k hk hk1 hop hz,
      clsInBookB_ZF P q hγ L ω j i t hj hf c hc k hk hk1 hop hz⟩

end F3g

end QFT2sClsBkIn
