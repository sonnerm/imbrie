import imbrie.QPS6eRunZ
import imbrie.QPS6eIvF3
import imbrie.QULtDiam
import imbrie.QPRun
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QPT1Def
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2

/-! # QPS6eRunD · the diameters of the filtered class run at `F3`

Port 4 of the four run-level invariants (log `QP_S6ERUN_log.md`).

`QULt.diamC_F3`: every atom of the class run has diameter `≤ 617 a_{k+1}`. Its proof reads the class run only
through the roster identity with the FORMAL run (`QULe.sameRoster_run`, then `QULk.allDiam_of_rIso`), and the
diameter of the formal run (`QULt.allDiam_formalC`). Atoms are not touched by a skeleton zero-filter, and the
roster identity is ported (`QPS6eRun.sameRoster_runF`), so the bound carries over verbatim; it is an upper
bound on supports, which zeroing can only shrink, and here it does not even read them.

* **`allDiam_complCF`**: port of `QULt.allDiam_complC`, for `QPS6eIv.R2F` at any skeleton zero-filter;
* **`diamC_F3F`**: port of `QULt.diamC_F3`, for `QPS6eIv.R2F` at any skeleton zero-filter;
* **`diamC_F3F_zeroBad`**: at the ghost filter `flC` of option (e);
* **`diamC_F3F_frunF`**: for `QPGhE.frunF … zeroClsF` at the class sample (`T.ϑ = T.fp.ϑ`, `rfl` at `T3`);
* `diamC_F3F_id`: non-vacuity: at the identity filter it IS `QULt.diamC_F3` (`wRunF_id`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QPS6eRun

open MBL ImbrieModel PX PX.PW PX.FH PX.LR QPRun
open QPConstEx QXFinal3 QPT1Def QPT2Cat QPT2Cover QPT2Code QPRLT2
open ImbrieModel.QPT2Moment (sample)

variable {L : ℕ}

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-- **Port of `QULt.allDiam_complC`**: every atom of the FILTERED completed run along a restriction of an
admissible history has diameter at most `617 a_{k+1}`, at `F3`, any sample, any mask, every clock, any
skeleton zero-filter. -/
theorem allDiam_complCF (par' : I1FRun.Params) {fl : ℕ → GState L → GState L} (hfl : ZeroFilter fl)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (QPS6eIv.runF par' (WT (F3 P q) par' γ ω') ((F3 P q).D L) ω' 0
        (FC.fstartY ((F3 P q).Pr γ ω') ((F3 P q).n γ) μ ω' 0 L ((F3 P q).plus L))
        I1Geom.reg0 (FH.Hist.restrict Q H) fl k).Y := by
  obtain ⟨e'⟩ := (sameRoster_runF (par := par') (W := WT (F3 P q) par' γ ω') (D := (F3 P q).D L)
    (ω := ω') (o := 0) (Y0 := FC.fstartY ((F3 P q).Pr γ ω') ((F3 P q).n γ) μ ω' 0 L ((F3 P q).plus L))
    (F0 := I1Geom.reg0) (H := FH.Hist.restrict Q H) (fl := fl) hfl rfl (QULt.restrict_sorted hA Q)
    (PX.SJ.withRq_valid (F3 P q).bp ((F3 P q).P γ) ω' 0 hL.valid)
    (QULh.minv_start hL ω' μ ω' 0 ((F3 P q).plus L)).pendGF k).1
  exact QULk.allDiam_of_rIso e' (QULt.allDiam_formalC P q hL hA Q ω' μ k)

/-- **Port of `QULt.diamC_F3`**: every atom of the filtered class run of a capped shell has diameter
`≤ 617 a_{k+1}`, every clock, every class with the actual local data, any skeleton zero-filter `fl` (the
class run `QPS6eIv.R2F` at the class sample, mask and history). -/
theorem diamC_F3F (hγ : (F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {fl : ℕ → GState L → GState L}
    (hfl : ZeroFilter fl) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist fl k).Y := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have h := allDiam_complCF P q (L := L) (T3 P q).fp hfl hL hA (QIv (key (F3 P q) γ ω L j i))
    (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c) k
  rw [← he] at h
  exact h

/-- **At the ghost filter `flC` of option (e)**. -/
theorem diamC_F3F_zeroBad (hγ : (F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k).Y :=
  diamC_F3F P q hγ hf hc (zeroFilter_zeroBad _ _) k

/-- **For `QPGhE.frunF … zeroClsF` at the class sample** (the run the ghost route (e)(B) uses). -/
theorem diamC_F3F_frunF (hγ : (F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (QPGhE.frunF (T3 P q) (F3 P q) γ L (key (F3 P q) γ ω L j i) c (QPGhE.zeroClsF (T3 P q) (F3 P q) γ)
        (sample (crd (QuC (key (F3 P q) γ ω L j i))) ω) k).Y := by
  rw [QPS6eIv.frunF_eq_R2F rfl]
  exact diamC_F3F_zeroBad P q hγ hf hc k

/-- **Non-vacuity**: at the identity filter the port is `QULt.diamC_F3` (the filtered run is Dan's copy,
`QPFRowRing.wRunF_id`, and the copy at its own provider is `wRunC`, `QUO2aRun.wRunR_own`). -/
theorem diamC_F3F_id {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {c : T2Class} (k : ℕ) :
    QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist (fun _ => id) k =
      frun (T3 P q) (F3 P q) γ L (Qu (key (F3 P q) γ ω L j i)) c
        (ext (QuC (key (F3 P q) γ ω L j i)) ω) k := by
  unfold QPS6eIv.R2F QPS6eIv.runF frun FC.wRunPC
  rw [QPFRowRing.wRunF_id, QUO2aRun.wRunR_own]

end F3

end QPS6eRun
