import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QLRun
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPS6eIvF3
import imbrie.QPS6eIvT2
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRD3R
import imbrie.QULtBox
import imbrie.QULtIv
import imbrie.QUZp2Pass
import imbrie.QXFinal3

/-! # QRD3RLeaf · the leaves of `QRD3R` at `F3`

Log `imbrie/QR_D3R_log.md`. Proved here: the transfer leaves `LGSF`, `LStepF`, `LGSC`, `LStepC` (from `AsgMR` of
the class formal pass state; roster identities, register and cell clauses of the restriction, Hermiticity,
`BareF`, (G4) `QPD3.g4Z_res`), `LAsg`, `LGate` and `ClsStepF` (far form) at `F3g Crec` (`lGSFg`, ..., `clsStepF_farg`).
The `F3` (non-`g`) versions and the `ClsRest`/`ClsZone`/`pos` variants were removed as unused (restructure 2026-12-12). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRD3R

open ImbrieModel PX PX.RS PX.FH QPRun QLRun I1OpRun I1WRun QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2 QUZ
  PX.FC I1OpStep
open QULt (Z2 KT2 KmT2 KgT2)
open QPS6eIv (R2F Z2F C2F flC)

variable {L : ℕ}

/-! ## 1. Generic facts of the class formal run -/

section Gen
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-- **Hermiticity along the class formal run**, before and after each pass (port of `QUZi.herm_fZL`). -/
theorem herm_Z2 (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder)
    (μ' : ℤ → Bool) (k : ℕ) :
    I1WHerm.HermSt (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) k).st ∧
      I1WHerm.HermSt (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) k)).st := by
  induction k with
  | zero =>
    have h0 := QUSup.startS_fstartY_any (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)
    exact ⟨h0.herm, QUZi.herm_gpassF _ h0.herm⟩
  | succ k ih =>
    have h1 : I1WHerm.HermSt (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) (k + 1)).st := by
      show I1WHerm.HermSt (QPLR.fZ (wpar T F γ ω') (F.D L)
        (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L))
        I1Geom.reg0 (FH.Hist.restrict Q H) (k + 1)).st
      rw [QULe.fZ_succ_st (par := T.fp) (ω := ω') (o := 0) rfl (QULt.restrict_sorted hA Q) k]
      exact I1WHerm.herm_out _ ih.2
    exact ⟨h1, QUZi.herm_gpassF _ h1⟩

end Gen

/-! ## 2. The transfer leaves at `F3g Crec` -/

section F3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
variable (P : DisorderLaw) (q : Par) {γ : ℝ}
/-- Generic sibling at `F3g Crec` of `lGSF`. -/
theorem lGSFg (hγ : (F3g Crec P q).InRange γ) (r0 cp : ℕ) : LGSF (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t _ hf c hc k _ h
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hR := QPD3.reg_res (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hA k
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (QPBX.Hact (F3g Crec P q) γ L ω j) := hc.1
  rw [← he] at hR
  exact QUSv.GuardSepZ.of_asgMR h hR

/-- Generic sibling at `F3g Crec` of `lGSC`. -/
theorem lGSCg (hγ : (F3g Crec P q).InRange γ) (r0 cp : ℕ) : LGSC (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t _ hf c hc k _ h
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hfl : QPS6eRun.ZeroFilter (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) :=
    QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)
  have hR := QPD3.reg_res (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hA k
  obtain ⟨e1⟩ := (QULt.sameRoster2 (T := T3g Crec P q) (F := F3g Crec P q) hL hA (QIv (key (F3g Crec P q) γ ω L j i)) (L := L)
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) k).2
  obtain ⟨e2⟩ := QPD3.eP_runF (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hL hA hfl k
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (QPBX.Hact (F3g Crec P q) γ L ω j) := hc.1
  rw [← he] at hR e1 e2
  exact QUSv.GuardSepZ.of_asgMR (h.rIso (e2.trans e1).symm) hR

/-- Generic sibling at `F3g Crec` of `lStepF`. -/
theorem lStepFg (hγ : (F3g Crec P q).InRange γ) (r0 cp : ℕ) : LStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk h
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hGS := lGSFg P q hγ r0 cp L ω j i t hj hf c hc k hk h
  have hC := QPD3.reg_res (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hA k
  have hcl := QPD3.cellsC_res (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hA k
  have hH := (herm_Z2 (T := T3g Crec P q) (F := F3g Crec P q) (γ := γ) (L := L) hA (QIv (key (F3g Crec P q) γ ω L j i))
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) k).2
  have hb := bareF_gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
    (QRD3P.bareF_Z2g P q (γ := γ) (L := L) hA (QIv (key (F3g Crec P q) γ ω L j i))
      (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) k)
  have hg4 := QPD3.g4Z_res (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hL hA k
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (QPBX.Hact (F3g Crec P q) γ L ω j) := hc.1
  rw [← he] at hC hcl hH hb hg4
  exact QUZi.stepZ_of hC hcl hGS hH hb (fun τ _ q' hq' => hg4 _ (List.get_mem _ _) τ.2 q' hq')

/-- Generic sibling at `F3g Crec` of `lStepC`. -/
theorem lStepCg (hγ : (F3g Crec P q).InRange γ) (r0 cp : ℕ) : LStepC (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk h
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hfl : QPS6eRun.ZeroFilter (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) :=
    QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)
  have hC := QPD3.reg_res (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hA k
  have hcl := QPD3.cellsC_res (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hA k
  obtain ⟨eY⟩ := QPD3.eY_runF (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hL hA hfl k
  have hF := QPD3.F_runF (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) (H := QPBX.Hact (F3g Crec P q) γ L ω j) hfl k
  have hkk := (I1QRel.RIso.k_eq eY).symm
  obtain ⟨e1⟩ := (QULt.sameRoster2 (T := T3g Crec P q) (F := F3g Crec P q) hL hA (QIv (key (F3g Crec P q) γ ω L j i)) (L := L)
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) k).2
  obtain ⟨e2⟩ := QPD3.eP_runF (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hL hA hfl k
  obtain ⟨e3⟩ := hfl.sameRoster k (wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
    (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
      (FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i)) (QPBX.Hact (F3g Crec P q) γ L ω j))
      (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k))
  have eZ := e3.trans (e2.trans e1)
  have hg4 := QPD3.g4Z_res (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hL hA k
  have hHB := QRD3P.hermSt_runF (par := (T3g Crec P q).fp)
    (W := wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)) (D := (F3g Crec P q).D L)
    (ω := ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (o := 0) (F0 := I1Geom.reg0)
    (H := FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i)) (QPBX.Hact (F3g Crec P q) γ L ω j)) hfl
    (QUSup.startS_fstartY_any (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
      ((F3g Crec P q).n γ) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L
      ((F3g Crec P q).plus L)).herm k
  have hBB := QRD3P.bareF_cls (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (H := FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (QPBX.Hact (F3g Crec P q) γ L ω j)) hfl k
  obtain ⟨A, hAz, hzE⟩ := QRD3P.zS_eq (par := (T3g Crec P q).fp)
    (W := wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)) (D := (F3g Crec P q).D L)
    (ω := ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (o := 0)
    (Y0 := FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
    (F0 := I1Geom.reg0) (H := FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i)) (QPBX.Hact (F3g Crec P q) γ L ω j)) hfl k
  have hH : I1WHerm.HermSt (QPS6eIv.zS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 (FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i)) (QPBX.Hact (F3g Crec P q) γ L ω j))
      (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).st := by
    rw [hzE]
    exact QPS6eLgR.herm_setPend hAz hHB.2
  have hB : BareF (QPS6eIv.zS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 (FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i)) (QPBX.Hact (F3g Crec P q) γ L ω j))
      (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).st := by
    rw [hzE]
    exact fun j src hk => hBB.2 j src hk
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (QPBX.Hact (F3g Crec P q) γ L ω j) := hc.1
  rw [← hF] at hC hcl
  rw [← hkk] at hcl
  rw [← he] at hC hcl hH hB eZ hg4
  refine QUZi.stepZ_of hC hcl (QUSv.GuardSepZ.of_asgMR (h.rIso eZ.symm) hC) hH hB ?_
  intro τ _ q' hq'
  have h1 := (QULe.asgPend_rIso eZ rfl (tC τ) q').2 hq'
  have h2 := hg4 _ (List.get_mem _ _) τ.2 _ h1
  rw [(I1RLDefs.rPendBook eZ q').2] at h2
  exact h2

/-- Generic sibling at `F3g Crec` of `lAsg`. -/
theorem lAsgg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    LAsg (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hx hopF
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (QPBX.Hact (F3g Crec P q) γ L ω j) := hc.1
  have hS0 := QUSup.startS_fstartY_any (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
    ((F3g Crec P q).n γ) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L
    ((F3g Crec P q).plus L)
  rw [he] at hopF
  have hF := (QUGCdOut.suppF_run_o (par := (T3g Crec P q).fp)
    (W := wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
    (D := (F3g Crec P q).D L) (ω := ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (o := 0) (F0 := I1Geom.reg0)
    (H := FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i)) (QPBX.Hact (F3g Crec P q) γ L ω j)) rfl
    (QULt.restrict_sorted hA _) hS0 (QUGCdReg2.pcoh_start _ _ _ _ _ _) rfl k
    (fun j' _ => ⟨QPD3.reg_res (T3g Crec P q) (F3g Crec P q) γ L _ _ _ hA j', QPD3.cellsC_res (T3g Crec P q) (F3g Crec P q) γ L _ _ _ hA j'⟩)
    (fun j' hj' => QPD3.formalLoc_res (T3g Crec P q) (F3g Crec P q) γ L _ _ _ hL (QUSur.hCA_F3g P q γ) hA j' (hopF j' hj'))
    k le_rfl).1
  have hasC := QUDRSupp.atomSupp_of hF.s hF.ts
  rw [← he] at hasC
  have hag := QPD3.agree_resg P q hγ hcp' hr0 hf.1 c hc.1 hkj (hx.1 k hk).pass.val.asup' hasC (hx.2.2.1 k le_rfl)
  have iF := QULt.interF2 (T := T3g Crec P q) hL hA (QIv (key (F3g Crec P q) γ ω L j i)) (L := L)
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) k
  have hR := QPD3.reachAtom_resg P q hγ (r0 := r0) hcp hf.1 c (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) hc.1 k
  have ha0 := QULt.a0_cls hA (QIv (key (F3g Crec P q) γ ω L j i)) k
  have hg4 := QPD3.g4Z_res (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hL hA k
  rw [← he] at iF ha0 hg4
  exact QULr.asgMR_of_agreeA hag iF hR ha0 hg4
    (fun b hb hB => QULt.asgM_fullF hL hϑ hτ rfl hf.1 L j k hkj b
      (QULt.trips_sub (by rw [← he]; exact hb)) hB)

/-- Generic sibling at `F3g Crec` of `gate_one_clsZ`. -/
theorem gate_one_clsZg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k' : ℕ} (hk' : k' ≤ j)
    (hfull : QUGSep.CClockG (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω) ((F3g Crec P q).D L) ω 0
      (QULg.Y0F (T3g Crec P q) (F3g Crec P q) γ L ω) (QULg.HF (F3g Crec P q) γ L ω j)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hlc : C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
      (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hmF : LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k'))
      (Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k'))
    {b : PP.Iv × PP.Iv × PP.Iv} (hb : b ∈ birthsAt c.hist k') (hB : (clip L b.2.1).Nonempty)
    (hbox : (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) 0 L (k' + 1) b.2.2).sites ⊆
      Qu (key (F3g Crec P q) γ ω L j i)) :
    (birthGate (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
        (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
        (Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
          (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k') b).1 = 1 := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hu : AJGood.UnitBox ω := hf.1
  refine I1WAgree.birthGate_one hϑ ?_
  have hS : clip L b.2.2 ⊆
      KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k' :=
    QUFinP.hSm_Bg P q γ hcp' hr0 L (key (F3g Crec P q) γ ω L j i) j ω k' b.2.2 hbox
  obtain ⟨β, hβ, hβk, hbβ⟩ := QURLGate.mem_full_of_loc hc hb
  have hbF : b ∈ birthsAt (QULg.HF (F3g Crec P q) γ L ω j) k' := I1TAdm.mem_birthsAt.2 ⟨β, hβ, hβk, hbβ⟩
  have hBL := QPLR.birthLoc_chain (QULg.midC_full (T := T3g Crec P q) hL hϑ hτ hu L j k' hk' _) hmF
    (LocEq.refl _ _)
    (QPRLV2.AsgIn.mono (hfull.rest.st.asg b hbF hB) hS)
    (QPRLV2.AsgIn.mono (hlc.rest.st.asg b hb hB hS) hS)
  have hlam := QPGLoc.lam_eq_of_birthLoc (P := (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P)
    (P' := (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P) rfl hBL
    (clip L b.2.1) (clip L b.2.2)
  have hZk : (Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
      (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k').st.k = k' + 1 := by
    have h := QPS6eIv.runF_clock (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 c.hist (fl := flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (fun _ _ => rfl) k'
    show (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
      (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k').Y.st.k = k' + 1
    rw [h]
    show 1 + k' = k' + 1
    omega
  exact QPD3.gapOK_cls hL hϑ hτ hu hc hb hbox hZk hlam

/-- Generic sibling at `F3g Crec` of `lGate`. -/
theorem lGateg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    LGate (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hx
  refine QUZ.gateOne_of_miss (Kg := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
    (key (F3g Crec P q) γ ω L j i) c k) ?_ (QULk.KmT_sub_KgT _ _ _ _ L _ j k)
  refine QPS6eLg.miss_of_genF _ _ _ _ _ _ _ _ _ k _ ?_
  intro k' hk' b hb hne
  by_cases hB : (clip L b.2.1).Nonempty
  · by_cases hbox : (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) 0 L (k' + 1) b.2.2).sites ⊆
        Qu (key (F3g Crec P q) γ ω L j i)
    · exact absurd (gate_one_clsZg P q hγ hcp' hr0 hf hc (by omega) (hx.1 k' (by omega)) (hx.2.1 k' hk')
        (hx.2.2.2.2.2 k' hk') hb hB hbox) hne
    · exact QPD3.miss_clsg P q hγ hf hc hk' hb hbox
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    rw [hB]
    exact Finset.disjoint_empty_left _



/-- Generic sibling at `F3g Crec` of `clsStepF_of_collarIn`. -/
theorem clsStepF_of_collarIng (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (hcol : CollarIn (T3g Crec P q) (F3g Crec P q) γ r0 cp) : QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp :=
  clsStepF_Rg P q hγ hcp hcp' hr0 (lGateg P q hγ hcp' hr0) (lAsgg P q hγ (by omega) hcp' hr0) (lStepCg P q hγ r0 cp)
    (lStepFg P q hγ r0 cp) (lGSCg P q hγ r0 cp) (lGSFg P q hγ r0 cp) hcol

/-- Generic sibling at `F3g Crec` of `clsStepF_far`. -/
theorem clsStepF_farg (hγ : (F3g Crec P q).InRange γ) (hfar : QRCov.ClsFarPos (T3g Crec P q) (F3g Crec P q) γ 0 4000) :
    QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ 0 4000 :=
  clsStepF_of_collarIng P q hγ (by norm_num) le_rfl (by norm_num)
    (collarIn_of_far (QRCC0.clsCollar0_F3g P q hγ 0 4000) hfar)

end F3

end QRD3R

