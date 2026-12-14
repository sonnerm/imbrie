import imbrie.I1RLDefs
import imbrie.I1JPass
import imbrie.QPRun
import imbrie.QLRun
import imbrie.I1OpRun
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QULtBox
import imbrie.QULtIv
import imbrie.QRD3gUp
import imbrie.QPS6eLgRGate
import imbrie.QPS6eRunD

/-! # QPS6eLgRF3 · Lemma G (`ClsStepF.pass.lg`) at the filtered class run at `F3`, assembled (roadmap S6e)

Tasks 2 (at the class), 3 and the assembly (log `QP_S6ELGR_log.md`). At `F3`, QULk's families `KT2`, `KgT2`,
`KmT2` at gate depth `gdB`, every capped shell, every class with the actual local data, the ghost filter `flC`:

* **`allClos_R2F`** (Task 3): `AllClos (KmT2 k) (KgT2 k)` at the filtered class state, any skeleton zero-filter,
  `617 ≤ c_p`: from the ported diameters `QPS6eRun.diamC_F3F` and QULk's reach margin (as `QULp.passL`).
* `facts_complCF`, **`facts_R2F`**: `Book` of the filtered class state, `PSuppBase` and nonempty origins at its
  UNFILTERED pass state: from LR's `MInv` along the class formal run (`QULt.minv_runC`, `LR.minv_gpassF'`) through
  the roster identity (`QPS6eRun.sameRoster_runF`): no hypothesis.
* `hist_cls`: the class births have `B ⊆ S`, `|S| ≤ gk` (`FH.Adm`).
* `realIso_cls`: `RealIso` at the unfiltered class pass state on `KmT2 k'`, from Dan's `mid`, the pass of the
  filtered class clock and `locF` (all inputs of `ClsStepF`), and the real run's isolation
  (`QPS6eBr.isoAt_formal_full`).
* **`lg_C2F_R`**: `(C2F … flC … k).pass.lg` (the field `ClsStepF` asks), with gate box `KgT2`, from:
  `ClockLocS` of the filtered class run at the clocks `≤ k` (QUGCd's per-clock clauses, as QULp's `LocSupp`),
  the gates of births absorbing NO nonzero bad record read at the unfiltered pass state (`hb'`), and the
  `ClsStepF` inputs `C2F`, `locF`, `mid` below `k`. `hz'` and `AllClos` are discharged. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QPS6eLgR

open MBL ImbrieModel PX PX.PW PX.FH I1RLDefs PX.LR QPRun QLRun I1OpRun
open QPConstEx QXFinal3 QPT1Def QPT2Cat QPT2Cover QPT2Code QPRLT2
open QULt (Z2 KT2 KmT2 KgT2)

variable {L : ℕ}

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-- **`Book` of the filtered state, `PSuppBase` and nonempty origins at its unfiltered pass state**, along a
restriction of an admissible history at `F3`, any sample and mask, any skeleton zero-filter: from LR's `MInv` of
the formal run through the roster identity. -/
theorem facts_complCF (par' : I1FRun.Params) {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (k : ℕ) :
    I1RPShell.Book (QPS6eIv.runF par' (WT (F3 P q) par' γ ω') ((F3 P q).D L) ω' 0
        (FC.fstartY ((F3 P q).Pr γ ω') ((F3 P q).n γ) μ ω' 0 L ((F3 P q).plus L))
        I1Geom.reg0 (FH.Hist.restrict Q H) fl k).Y ∧
      PSuppBase (FC.wPassC par' (WT (F3 P q) par' γ ω') (QPS6eIv.runF par' (WT (F3 P q) par' γ ω')
        ((F3 P q).D L) ω' 0 (FC.fstartY ((F3 P q).Pr γ ω') ((F3 P q).n γ) μ ω' 0 L ((F3 P q).plus L))
        I1Geom.reg0 (FH.Hist.restrict Q H) fl k)) ∧
      ∀ r, ((FC.wPassC par' (WT (F3 P q) par' γ ω') (QPS6eIv.runF par' (WT (F3 P q) par' γ ω')
        ((F3 P q).D L) ω' 0 (FC.fstartY ((F3 P q).Pr γ ω') ((F3 P q).n γ) μ ω' 0 L ((F3 P q).plus L))
        I1Geom.reg0 (FH.Hist.restrict Q H) fl k)).ori r).I.Nonempty := by
  have hR := QPS6eRun.sameRoster_runF (par := par') (W := WT (F3 P q) par' γ ω') (D := (F3 P q).D L)
    (ω := ω') (o := 0) (Y0 := FC.fstartY ((F3 P q).Pr γ ω') ((F3 P q).n γ) μ ω' 0 L ((F3 P q).plus L))
    (F0 := I1Geom.reg0) (H := FH.Hist.restrict Q H) (fl := fl) hfl rfl (QULt.restrict_sorted hA Q)
    (PX.SJ.withRq_valid (F3 P q).bp ((F3 P q).P γ) ω' 0 hL.valid)
    (QULh.minv_start hL ω' μ ω' 0 ((F3 P q).plus L)).pendGF k
  obtain ⟨e1⟩ := hR.1
  obtain ⟨e2⟩ := hR.2
  obtain ⟨hM, -, hk⟩ := QULt.minv_runC hL hA Q ω' μ L k
  have hM' : LR.MInv ((F3 P q).Pr γ ω') (((F3 P q).Pr γ ω').a
      (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0 ((F3 P q).plus L)
        (FH.Hist.restrict Q H) k).st.k)
      (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0 ((F3 P q).plus L)
        (FH.Hist.restrict Q H) k) := by
    rw [hk]
    exact hM
  have hMp := (LR.minv_gpassF' (PX.SJ.withRq_valid (F3 P q).bp ((F3 P q).P γ) ω' 0 hL.valid) hM').1
  refine ⟨QULp.book_of_rIso e1 hM.book, pSuppBase_of_rIso e2 (pSuppBase_of_minv _ hMp), fun r => ?_⟩
  have h : ((I1JPass.gpassF (WT (F3 P q) par' γ ω').P (QPLR.fZ (WT (F3 P q) par' γ ω') ((F3 P q).D L)
      (FC.fstartY ((F3 P q).Pr γ ω') ((F3 P q).n γ) μ ω' 0 L ((F3 P q).plus L)) I1Geom.reg0
      (FH.Hist.restrict Q H) k)).ori (e2.ep r)).I.Nonempty := (hMp.p2.ival (e2.ep r)).2
  rw [rOri e2 r] at h
  exact h

/-- **The same at the filtered class run** `QPS6eIv.R2F` (actual local data, any skeleton zero-filter). -/
theorem facts_R2F (hγ : (F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    I1RPShell.Book (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist fl k).Y ∧
      PSuppBase (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
        (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist fl k)) ∧
      ∀ r, ((FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
        (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist fl k)).ori r).I.Nonempty := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have h := facts_complCF P q (L := L) (T3 P q).fp hfl hL hA (QIv (key (F3 P q) γ ω L j i))
    (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c) k
  rw [← he] at h
  exact h

/-- **The class births of every clock have `B ⊆ S` and `|S| ≤ gk`** (`FH.Adm` of the full history, of which
the class history is a restriction). -/
theorem hist_cls (hγ : (F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k' : ℕ) :
    ∀ b ∈ birthsAt c.hist k', b.2.1.Sub b.2.2 ∧ b.2.2.len ≤ QUGSep.gk (F3 P q).par k' := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  intro b hb
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hb
  rw [he] at hβ
  have hβ' := (List.mem_filter.mp hβ).1
  have hr := hA.recs β hβ'
  refine ⟨hr.BS, ?_⟩
  have h := hr.glen
  rw [hβk] at h
  exact h

/-- **Task 3: `AllClos (KmT2 k) (KgT2 k)` at the filtered class state**, any skeleton zero-filter,
`617 ≤ c_p`: the diameters `617 a_{k+1}` (`QPS6eRun.diamC_F3F`) inside QULk's reach margin. -/
theorem allClos_R2F (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    QLShell.AllClos (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist fl k).Y := by
  have hd := QPS6eRun.diamC_F3F P q hγ hf hc hfl k
  have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
  exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
    QULk.reachMargin _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))

/-- `KT2` is decreasing. -/
theorem KT2_anti {cp r0 : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class} {a b : ℕ} (h : a ≤ b) :
    KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c b ⊆
      KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j e c a := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    exact ((QULk.KT_succ_sub_KmT _ _ _ _ L e j _).trans (QULk.KmT_sub_KT _ _ _ _ L e j _)).trans ih

/-- **`RealIso` at the unfiltered pass state of the filtered class run on `KmT2 k'`**, from Dan's `mid` at `k'`,
the pass of the filtered class clock at `k'` and `locF` at `k'` (inputs of `ClsStepF`), and the isolation of the
real formal pass state (`QPS6eBr.isoAt_formal_full`). -/
theorem realIso_cls (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k' : ℕ)
    (hpass : QPS6eIv.C2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k')
    (hloc : LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k').Y
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k'))
    (hmid : LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k'))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k'))) :
    RealIso (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
      (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
        (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k'))
      (QPGhE.tstCls c k')
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k') := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hp := QPLR.passLoc (QULk.KmT_sub_KT _ _ _ _ L _ j k') hpass.pass hloc
  have h := QPLR.locEq_trans hmid hp.symm
  exact realIso_of_locEq h (QPS6eBr.isoAt_formal_full hL QPCI.Iso.iso_const_T hϑ hτ hf.1 L j k')
    (QPS6eBr.tstCls_sub_HF hc k') (QPS6eBr.b_wpar _ _ _ _ _)

end F3

end QPS6eLgR

/-! ## Generic siblings at F3g Crec -/

set_option linter.unusedSectionVars false

open scoped BigOperators Classical
namespace QPS6eLgR
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.FH I1RLDefs PX.LR QPRun QLRun I1OpRun
open QPConstEx QXFinal3 QPT1Def QPT2Cat QPT2Cover QPT2Code QPRLT2
open QULt (Z2 KT2 KmT2 KgT2)
variable {L : ℕ}
section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
/-- Generic sibling at `F3g Crec` of `facts_complCF`. -/
theorem facts_complCFg (par' : I1FRun.Params) {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (k : ℕ) :
    I1RPShell.Book (QPS6eIv.runF par' (WT (F3g Crec P q) par' γ ω') ((F3g Crec P q).D L) ω' 0
        (FC.fstartY ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).n γ) μ ω' 0 L ((F3g Crec P q).plus L))
        I1Geom.reg0 (FH.Hist.restrict Q H) fl k).Y ∧
      PSuppBase (FC.wPassC par' (WT (F3g Crec P q) par' γ ω') (QPS6eIv.runF par' (WT (F3g Crec P q) par' γ ω')
        ((F3g Crec P q).D L) ω' 0 (FC.fstartY ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).n γ) μ ω' 0 L ((F3g Crec P q).plus L))
        I1Geom.reg0 (FH.Hist.restrict Q H) fl k)) ∧
      ∀ r, ((FC.wPassC par' (WT (F3g Crec P q) par' γ ω') (QPS6eIv.runF par' (WT (F3g Crec P q) par' γ ω')
        ((F3g Crec P q).D L) ω' 0 (FC.fstartY ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).n γ) μ ω' 0 L ((F3g Crec P q).plus L))
        I1Geom.reg0 (FH.Hist.restrict Q H) fl k)).ori r).I.Nonempty := by
  have hR := QPS6eRun.sameRoster_runF (par := par') (W := WT (F3g Crec P q) par' γ ω') (D := (F3g Crec P q).D L)
    (ω := ω') (o := 0) (Y0 := FC.fstartY ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).n γ) μ ω' 0 L ((F3g Crec P q).plus L))
    (F0 := I1Geom.reg0) (H := FH.Hist.restrict Q H) (fl := fl) hfl rfl (QULt.restrict_sorted hA Q)
    (PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) ω' 0 hL.valid)
    (QULh.minv_start hL ω' μ ω' 0 ((F3g Crec P q).plus L)).pendGF k
  obtain ⟨e1⟩ := hR.1
  obtain ⟨e2⟩ := hR.2
  obtain ⟨hM, -, hk⟩ := QULt.minv_runC hL hA Q ω' μ L k
  have hM' : LR.MInv ((F3g Crec P q).Pr γ ω') (((F3g Crec P q).Pr γ ω').a
      (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0 ((F3g Crec P q).plus L)
        (FH.Hist.restrict Q H) k).st.k)
      (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0 ((F3g Crec P q).plus L)
        (FH.Hist.restrict Q H) k) := by
    rw [hk]
    exact hM
  have hMp := (LR.minv_gpassF' (PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) ω' 0 hL.valid) hM').1
  refine ⟨QULp.book_of_rIso e1 hM.book, pSuppBase_of_rIso e2 (pSuppBase_of_minv _ hMp), fun r => ?_⟩
  have h : ((I1JPass.gpassF (WT (F3g Crec P q) par' γ ω').P (QPLR.fZ (WT (F3g Crec P q) par' γ ω') ((F3g Crec P q).D L)
      (FC.fstartY ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).n γ) μ ω' 0 L ((F3g Crec P q).plus L)) I1Geom.reg0
      (FH.Hist.restrict Q H) k)).ori (e2.ep r)).I.Nonempty := (hMp.p2.ival (e2.ep r)).2
  rw [rOri e2 r] at h
  exact h

/-- Generic sibling at `F3g Crec` of `facts_R2F`. -/
theorem facts_R2Fg (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    I1RPShell.Book (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist fl k).Y ∧
      PSuppBase (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
        (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist fl k)) ∧
      ∀ r, ((FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
        (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist fl k)).ori r).I.Nonempty := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have h := facts_complCFg P q (L := L) (T3g Crec P q).fp hfl hL hA (QIv (key (F3g Crec P q) γ ω L j i))
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) k
  rw [← he] at h
  exact h

/-- Generic sibling at `F3g Crec` of `hist_cls`. -/
theorem hist_clsg (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k' : ℕ) :
    ∀ b ∈ birthsAt c.hist k', b.2.1.Sub b.2.2 ∧ b.2.2.len ≤ QUGSep.gk (F3g Crec P q).par k' := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  intro b hb
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.mp hb
  rw [he] at hβ
  have hβ' := (List.mem_filter.mp hβ).1
  have hr := hA.recs β hβ'
  refine ⟨hr.BS, ?_⟩
  have h := hr.glen
  rw [hβk] at h
  exact h

/-- Generic sibling at `F3g Crec` of `allClos_R2F`. -/
theorem allClos_R2Fg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    QLShell.AllClos (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist fl k).Y := by
  have hd := QPS6eRun.diamC_F3Fg P q hγ hf hc hfl k
  have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
  exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
    QULk.reachMargin _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))

/-- Generic sibling at `F3g Crec` of `KT2_anti`. -/
theorem KT2_antig {cp r0 : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class} {a b : ℕ} (h : a ≤ b) :
    KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c b ⊆
      KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j e c a := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    exact ((QULk.KT_succ_sub_KmT _ _ _ _ L e j _).trans (QULk.KmT_sub_KT _ _ _ _ L e j _)).trans ih

/-- Generic sibling at `F3g Crec` of `realIso_cls`. -/
theorem realIso_clsg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k' : ℕ)
    (hpass : QPS6eIv.C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hloc : LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k').Y
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k'))
    (hmid : LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k'))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k'))) :
    RealIso (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
      (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
        (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
          (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k'))
      (QPGhE.tstCls c k')
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k') := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hp := QPLR.passLoc (QULk.KmT_sub_KT _ _ _ _ L _ j k') hpass.pass hloc
  have h := QPLR.locEq_trans hmid hp.symm
  exact realIso_of_locEq h (QPS6eBr.isoAt_formal_full hL QPCI.Iso.iso_const_T hϑ hτ hf.1 L j k')
    (QPS6eBr.tstCls_sub_HF hc k') (QPS6eBr.b_wpar _ _ _ _ _)

end F3

end QPS6eLgR

