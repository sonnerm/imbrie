import imbrie.QULrDiam
import imbrie.QPD3Pass
import imbrie.I1OpRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.I1JPass
import imbrie.QULtIv
import imbrie.QULtBox

/-! # QPD3bOut · the fields `reach`, `outF`, `outC` of `ClsInAF` along a restriction (roadmap D3)

Log: `QP_D3B_log.md`.

* **`allDiam_postR`**: every atom of the class FORMAL state after the pass of clock `k` has diameter
  `≤ 762 a_{k+1}` at `F3`, any sample, any mask, along a restriction of an admissible history (port of
  `QULr.allDiam_postL`: LR's `MInv` after the pass, QULk's `KindInv`, the cells of the restricted register,
  `QULt.minv_runC`, `kind_runC`, `cells_cls`, `cellLen_cls`); **`reachAtom_res`**: the reach of atoms of `Km`
  in `Kg` at QULk's families, gate depth `gdB`, every `c_p ≥ 762` (as `QULr.reachAtom_B`). The constant
  `762` is tight for this route (`QULr.post_num`), so the field needs `c_p ≥ 762`, not `617`.
* **`outF_res`**: `SuppOut` of the class formal state after the pass of clock `k` (every box) from the formal
  `opIn` at the clocks `< k` (`QUGCdOut.outF_of` with `formalLoc_res`; port of `QUSur.outF_of_opIn`).
* **`outC_res`**: `SuppOut` of the FILTERED state `zS k` (every box, every skeleton zero-filter) from the
  completed `opIn` of the filtered run at the clocks `≤ k` (`clockLocNDS_res`, QPS6eLgR's `clockLocS_runF`
  for `diag`, the support facts after the pass `SP2.sinv_cpassC`, `tabSupp_cpassC`, then the filter:
  `QPS6eLgR.sinv_setPend`; port of `QUSur.outC_of_opIn` / `QUGCdOut.outC_of`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPD3

open MBL ImbrieModel PX PX.PW PX.FH I1OpRun QPT2Cat QPT2Code QPConstEx QXFinal3 I1JPass
open QULt (Z2 KmT2 KgT2)

variable {L : ℕ}

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-! ## 1. Post-pass diameters and the reach of atoms -/

/-- **Every atom of the formal state AFTER the pass of clock `k`, along a restriction of an admissible
history, has diameter at most `762 a_{k+1}`** (`F3`, any sample, any mask; port of `QULr.allDiam_postL`). -/
theorem allDiam_postR (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (k : ℕ) :
    QLPass.AllDiam (762 * aT (k + 1))
      (gpassF ((F3 P q).Pr γ ω') (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0
        ((F3 P q).plus L) (FH.Hist.restrict Q H) k)) := by
  have hp := QULk.lrParHyp_F3 P q γ hL ω'
  obtain ⟨hM, hpart, hkk⟩ := QULt.minv_runC hL hA Q ω' μ L k
  have hV : ((F3 P q).Pr γ ω').Valid := PX.SJ.withRq_valid (F3 P q).bp ((F3 P q).P γ) ω' 0 hL.valid
  have hM' : LR.MInv ((F3 P q).Pr γ ω') (((F3 P q).Pr γ ω').a
      (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0 ((F3 P q).plus L)
        (FH.Hist.restrict Q H) k).st.k)
      (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0 ((F3 P q).plus L)
        (FH.Hist.restrict Q H) k) := by
    rw [hkk]
    exact hM
  have hG := (LR.minv_gpassF' hV hM').1
  have hK : QULk.KindInv (max 1 ((FPar.ofReg (F3 P q).par).gl ((FPar.ofReg (F3 P q).par).a k)))
      (gpassF ((F3 P q).Pr γ ω') (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0
        ((F3 P q).plus L) (FH.Hist.restrict Q H) k)) :=
    QULk.kindInv_cpass _ _ _ (QULt.kind_runC hp hL hA Q μ k)
  have hcell : ∀ c, ((gpassF ((F3 P q).Pr γ ω') (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par
      ((F3 P q).n γ) μ ω' 0 ((F3 P q).plus L) (FH.Hist.restrict Q H) k)).st.part.cell c).card ≤
      max 1 ((FPar.ofReg (F3 P q).par).gl ((FPar.ofReg (F3 P q).par).a k)) := by
    show ∀ c, ((LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0
      ((F3 P q).plus L) (FH.Hist.restrict Q H) k).st.part.cell c).card ≤ _
    rw [hpart]
    exact QULp.cellCard_reg _ (QULt.cells_cls hA Q k) (QULt.cellLen_cls hA hp.amono Q k)
  have hb : ((F3 P q).Pr γ ω').b (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0
      ((F3 P q).plus L) (FH.Hist.restrict Q H) k).st.k = aT (k + 2) := by
    rw [hkk]
    show aT (1 + k + 1) = aT (k + 2)
    rw [show 1 + k + 1 = k + 2 by omega]
  have hceil : ⌈((F3 P q).Pr γ ω').Cph * ((((F3 P q).Pr γ ω').b
      (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0 ((F3 P q).plus L)
        (FH.Hist.restrict Q H) k).st.k : ℕ) : ℝ)⌉₊ = 183 * aT (k + 2) := by
    rw [hb]
    show ⌈(183 : ℝ) * ((aT (k + 2) : ℕ) : ℝ)⌉₊ = 183 * aT (k + 2)
    rw [show (183 : ℝ) * ((aT (k + 2) : ℕ) : ℝ) = ((183 * aT (k + 2) : ℕ) : ℝ) by push_cast; ring]
    exact Nat.ceil_natCast _
  have hC : 1 ≤ ⌈((F3 P q).Pr γ ω').Cph * ((((F3 P q).Pr γ ω').b
      (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0 ((F3 P q).plus L)
        (FH.Hist.restrict Q H) k).st.k : ℕ) : ℝ)⌉₊ := by
    rw [hceil]
    have := aT_pos (k + 2)
    omega
  have h1 := QULk.allDiam_of hG hK hcell le_rfl hC
  refine QULk.allDiam_mono h1 ?_
  rw [hceil, QULr.gl_F3 P q k]
  exact QULr.post_num k

/-- **The reach of ATOMS of `KmT2 k` in `KgT2 k` on the class formal state after the pass** (any sample and
mask, the class history a restriction of the actual one), every `c_p ≥ 762` (as `QULr.reachAtom_B`). -/
theorem reachAtom_res (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) {ω : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} (c : T2Class) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict (QIv e) (QULg.HF (F3 P q) γ L ω j)) (k : ℕ) :
    QULr.ReachAtom (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c k)
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c k)
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω').P (Z2 (T3 P q) (F3 P q) γ L ω' μ' H' k)) := by
  subst hH'
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  exact QULr.ReachAtom.of_diam (QULk.reachMargin r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L e j k)
    (QULk.allDiam_mono (allDiam_postR P q hL hA (QIv e) ω' μ' k) (Nat.mul_le_mul_right _ hcp))

/-! ## 2. The outer supports -/

/-- **`SuppOut` of the class formal state after the pass of clock `k`** (every box), from the formal `opIn` at
the clocks `< k` (port of `QUSur.outF_of_opIn` to a restriction). -/
theorem outF_res (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    (k : ℕ)
    (hopF : ∀ j' < k, OpInZ (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω').P
      (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) j')) (birthsAt (FH.Hist.restrict Q H) j'))
    (V : Finset (Fin L)) :
    QULh.SuppOut V (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω').P
      (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k)) :=
  QUGCdOut.outF_of (par := (T3 P q).fp) (W := wpar (T3 P q) (F3 P q) γ ω') (D := (F3 P q).D L) (ω := ω')
    (o := 0) (F0 := I1Geom.reg0) rfl (QULt.restrict_sorted hA Q)
    (QUSup.startS_fstartY_any (wpar (T3 P q) (F3 P q) γ ω').P ((F3 P q).n γ) μ' ω' 0 L ((F3 P q).plus L))
    (QUGCdReg2.pcoh_start _ _ _ _ _ _) rfl
    (fun j' _ => ⟨reg_res (T3 P q) (F3 P q) γ L ω' μ' Q hA j', cellsC_res (T3 P q) (F3 P q) γ L ω' μ' Q hA j'⟩)
    (fun j' hj' => formalLoc_res (T3 P q) (F3 P q) γ L ω' μ' Q hL (QUSur.hCA_F3 P q γ) hA j' (hopF j' hj')) V

/-- **`SuppOut` of the FILTERED state `zS k`** (every box, every skeleton zero-filter), from the completed
`opIn` of the filtered run at the clocks `≤ k` (port of `QUSur.outC_of_opIn` to the filtered class run). -/
theorem outC_res (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ)
    (hop : ∀ j' ≤ k, OpInS (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl j') (birthsAt (FH.Hist.restrict Q H) j'))
    (V : Finset (Fin L)) :
    QULh.SuppOut V (QPS6eIv.Z2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k) := by
  have hnd : ∀ j' < k + 1, QPS6eLgR.ClockLocNDS (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl j')
      (birthsAt (FH.Hist.restrict Q H) j') := fun j' hj' =>
    clockLocNDS_res (T3 P q) (F3 P q) γ L ω' μ' Q hL (QUSur.hCA_F3 P q γ) hA hfl j' (hop j' (by omega))
  have hε : 0 ≤ (wpar (T3 P q) (F3 P q) γ ω').P.ε :=
    (PX.SJ.withRq_valid (F3 P q).bp ((F3 P q).P γ) ω' 0 hL.valid).ε_pos.le
  have hS0 := QUSup.startS_fstartY_any (wpar (T3 P q) (F3 P q) γ ω').P ((F3 P q).n γ) μ' ω' 0 L ((F3 P q).plus L)
  obtain ⟨hR, hT, -, -⟩ := QPS6eLgR.h1_runF_nd hfl rfl hε hS0 (fun c => ⟨c, Partition.single_cell c⟩) rfl
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) (k + 1) hnd k (by omega)
  have hcl := QPS6eLgR.clockLocS_runF hfl rfl hε hS0 (fun c => ⟨c, Partition.single_cell c⟩) rfl
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) (k + 1) hnd k (by omega)
  have hπ := PX.GF.SP2.primOK_TC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω').P _ hR.s.passSupp hR.FA hR.herm hR.x2
    hcl.gcell hcl.reg.K3 hcl.diag
  have hZs0 : I1MPass.SInv (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k)).st := PX.GF.SP2.sinv_cpassC (wpar (T3 P q) (F3 P q) γ ω').P _ _ _ hπ hR.s
  have hZts0 : QUDRSupp.TabSupp (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k)).st :=
    QUDRSupp.tabSupp_cpassC _ _ _ _ hT
  obtain ⟨A, hA', he⟩ := hfl k (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω')
    (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k))
  show QULh.SuppOut V (fl k (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω')
    (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k)))
  rw [he]
  exact QUGCdOut.suppOut_of (QPS6eLgR.sinv_setPend hA' hZs0) hZts0 V

end F3

end QPD3

/-! ## Generic siblings at F3g Crec -/

open scoped Classical
namespace QPD3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.FH I1OpRun QPT2Cat QPT2Code QPConstEx QXFinal3 I1JPass
open QULt (Z2 KmT2 KgT2)
variable {L : ℕ}
section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
/-- Generic sibling at `F3g Crec` of `allDiam_postR`. -/
theorem allDiam_postRg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (k : ℕ) :
    QLPass.AllDiam (762 * aT (k + 1))
      (gpassF ((F3g Crec P q).Pr γ ω') (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0
        ((F3g Crec P q).plus L) (FH.Hist.restrict Q H) k)) := by
  have hp := QULk.lrParHyp_F3g P q γ hL ω'
  obtain ⟨hM, hpart, hkk⟩ := QULt.minv_runC hL hA Q ω' μ L k
  have hV : ((F3g Crec P q).Pr γ ω').Valid := PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) ω' 0 hL.valid
  have hM' : LR.MInv ((F3g Crec P q).Pr γ ω') (((F3g Crec P q).Pr γ ω').a
      (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0 ((F3g Crec P q).plus L)
        (FH.Hist.restrict Q H) k).st.k)
      (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0 ((F3g Crec P q).plus L)
        (FH.Hist.restrict Q H) k) := by
    rw [hkk]
    exact hM
  have hG := (LR.minv_gpassF' hV hM').1
  have hK : QULk.KindInv (max 1 ((FPar.ofReg (F3g Crec P q).par).gl ((FPar.ofReg (F3g Crec P q).par).a k)))
      (gpassF ((F3g Crec P q).Pr γ ω') (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0
        ((F3g Crec P q).plus L) (FH.Hist.restrict Q H) k)) :=
    QULk.kindInv_cpass _ _ _ (QULt.kind_runC hp hL hA Q μ k)
  have hcell : ∀ c, ((gpassF ((F3g Crec P q).Pr γ ω') (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par
      ((F3g Crec P q).n γ) μ ω' 0 ((F3g Crec P q).plus L) (FH.Hist.restrict Q H) k)).st.part.cell c).card ≤
      max 1 ((FPar.ofReg (F3g Crec P q).par).gl ((FPar.ofReg (F3g Crec P q).par).a k)) := by
    show ∀ c, ((LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0
      ((F3g Crec P q).plus L) (FH.Hist.restrict Q H) k).st.part.cell c).card ≤ _
    rw [hpart]
    exact QULp.cellCard_reg _ (QULt.cells_cls hA Q k) (QULt.cellLen_cls hA hp.amono Q k)
  have hb : ((F3g Crec P q).Pr γ ω').b (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0
      ((F3g Crec P q).plus L) (FH.Hist.restrict Q H) k).st.k = aT (k + 2) := by
    rw [hkk]
    show aT (1 + k + 1) = aT (k + 2)
    rw [show 1 + k + 1 = k + 2 by omega]
  have hceil : ⌈((F3g Crec P q).Pr γ ω').Cph * ((((F3g Crec P q).Pr γ ω').b
      (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0 ((F3g Crec P q).plus L)
        (FH.Hist.restrict Q H) k).st.k : ℕ) : ℝ)⌉₊ = 183 * aT (k + 2) := by
    rw [hb]
    show ⌈(183 : ℝ) * ((aT (k + 2) : ℕ) : ℝ)⌉₊ = 183 * aT (k + 2)
    rw [show (183 : ℝ) * ((aT (k + 2) : ℕ) : ℝ) = ((183 * aT (k + 2) : ℕ) : ℝ) by push_cast; ring]
    exact Nat.ceil_natCast _
  have hC : 1 ≤ ⌈((F3g Crec P q).Pr γ ω').Cph * ((((F3g Crec P q).Pr γ ω').b
      (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0 ((F3g Crec P q).plus L)
        (FH.Hist.restrict Q H) k).st.k : ℕ) : ℝ)⌉₊ := by
    rw [hceil]
    have := aT_pos (k + 2)
    omega
  have h1 := QULk.allDiam_of hG hK hcell le_rfl hC
  refine QULk.allDiam_mono h1 ?_
  rw [hceil, QULr.gl_F3g P q k]
  exact QULr.post_num k

/-- Generic sibling at `F3g Crec` of `reachAtom_res`. -/
theorem reachAtom_resg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) {ω : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {e : CD.Key} (c : T2Class) (ω' : Disorder) (μ' : ℤ → Bool)
    {H' : FH.Hist} (hH' : H' = FH.Hist.restrict (QIv e) (QULg.HF (F3g Crec P q) γ L ω j)) (k : ℕ) :
    QULr.ReachAtom (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c k)
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c k)
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' H' k)) := by
  subst hH'
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  exact QULr.ReachAtom.of_diam (QULk.reachMargin r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L e j k)
    (QULk.allDiam_mono (allDiam_postRg P q hL hA (QIv e) ω' μ' k) (Nat.mul_le_mul_right _ hcp))



/-- Generic sibling at `F3g Crec` of `outF_res`. -/
theorem outF_resg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    (k : ℕ)
    (hopF : ∀ j' < k, OpInZ (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) j')) (birthsAt (FH.Hist.restrict Q H) j'))
    (V : Finset (Fin L)) :
    QULh.SuppOut V (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k)) :=
  QUGCdOut.outF_of (par := (T3g Crec P q).fp) (W := wpar (T3g Crec P q) (F3g Crec P q) γ ω') (D := (F3g Crec P q).D L) (ω := ω')
    (o := 0) (F0 := I1Geom.reg0) rfl (QULt.restrict_sorted hA Q)
    (QUSup.startS_fstartY_any (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P ((F3g Crec P q).n γ) μ' ω' 0 L ((F3g Crec P q).plus L))
    (QUGCdReg2.pcoh_start _ _ _ _ _ _) rfl
    (fun j' _ => ⟨reg_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hA j', cellsC_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hA j'⟩)
    (fun j' hj' => formalLoc_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hL (QUSur.hCA_F3g P q γ) hA j' (hopF j' hj')) V

/-- Generic sibling at `F3g Crec` of `outC_res`. -/
theorem outC_resg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ)
    (hop : ∀ j' ≤ k, OpInS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl j') (birthsAt (FH.Hist.restrict Q H) j'))
    (V : Finset (Fin L)) :
    QULh.SuppOut V (QPS6eIv.Z2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k) := by
  have hnd : ∀ j' < k + 1, QPS6eLgR.ClockLocNDS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl j')
      (birthsAt (FH.Hist.restrict Q H) j') := fun j' hj' =>
    clockLocNDS_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hL (QUSur.hCA_F3g P q γ) hA hfl j' (hop j' (by omega))
  have hε : 0 ≤ (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P.ε :=
    (PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) ω' 0 hL.valid).ε_pos.le
  have hS0 := QUSup.startS_fstartY_any (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P ((F3g Crec P q).n γ) μ' ω' 0 L ((F3g Crec P q).plus L)
  obtain ⟨hR, hT, -, -⟩ := QPS6eLgR.h1_runF_nd hfl rfl hε hS0 (fun c => ⟨c, Partition.single_cell c⟩) rfl
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) (k + 1) hnd k (by omega)
  have hcl := QPS6eLgR.clockLocS_runF hfl rfl hε hS0 (fun c => ⟨c, Partition.single_cell c⟩) rfl
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) (k + 1) hnd k (by omega)
  have hπ := PX.GF.SP2.primOK_TC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P _ hR.s.passSupp hR.FA hR.herm hR.x2
    hcl.gcell hcl.reg.K3 hcl.diag
  have hZs0 : I1MPass.SInv (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k)).st := PX.GF.SP2.sinv_cpassC (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P _ _ _ hπ hR.s
  have hZts0 : QUDRSupp.TabSupp (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k)).st :=
    QUDRSupp.tabSupp_cpassC _ _ _ _ hT
  obtain ⟨A, hA', he⟩ := hfl k (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω')
    (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k))
  show QULh.SuppOut V (fl k (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω')
    (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k)))
  rw [he]
  exact QUGCdOut.suppOut_of (QPS6eLgR.sinv_setPend hA' hZs0) hZts0 V

end F3

end QPD3

