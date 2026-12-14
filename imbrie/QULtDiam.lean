import imbrie.QULtBox
import imbrie.QULpDiam
import imbrie.I1JPass
import imbrie.QPRun
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QPT1Def
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2

/-! # QULtDiam · the diameters of both Type II runs, and the residual without them (worker QULt)

Round of 2026-12-07 22:25 (extra worker); log `QU_LT_log.md`.

The fields `diamF`, `diamC` of `QULt.T2RunsNB` (every atom of the full run, resp. the class run, at clock `k`
has diameter `≤ 617 a_{k+1}` at `F3`) are PROVED here, from `LegalRunHyp` and the capped shell alone:

* the full run's history `rHY … j` is admissible (`QPBX.adm_rHY`), so QULk's `allDiam_runT_of_adm` applies
  (`diamF_F3`);
* the class run's history is the restriction `rHY … j |_{QIv e}` of an admissible history (`LocData`). It is
  not admissible for the class run (QULg R1), but QULp's route for the Type I local run reads the history only
  through (i) pairwise disjoint stored cells of its register (`cells_cls`: QUGSep's `cells_pairwise_up`, a
  restriction is upward closed), (ii) the partitions coarsening clock by clock (`refines_cls`, QULh's
  `refines_of_cells`), (iii) LR's `MInv` along the formal run at ANY sample and mask (`minv_runC`, QULh's
  `minv_run_of`), (iv) QULk's `KindInv` through the strong step (`kind_runC`; new cores of `≤ ⌊G a_k⌋`
  sites, a per-record fact: `newCore_cls`), (v) cells of `≤ ⌊G a_t⌋` sites (`cellLen_cls`: every stored cell
  is the guard of a record of the admissible history). Hence `allDiam_formalC`, `allDiam_complC` for the
  restricted run of ANY admissible history at ANY sample and mask (the generic restatement of QULp's
  `allDiam_formalL`/`allDiam_complL`), and `diamC_F3`;
* `T2RunsNC` (the residual of `T2LocN` at QULk's families, gate depth `gdB`: `cls`, `iv1`, `mid` only),
  **`t2LocN_of_C`**, **`t2_rl_F3C`**. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QULt

open MBL ImbrieModel PX PX.PW PX.FH I1JPass PX.LR QPRun
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## 1. The restriction of an admissible history -/

section Restrict
variable {par : PP.RegParams} {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

theorem restrict_sorted (hA : FH.Adm (FPar.ofReg par) g hard CC.empty H) (Q : PP.Iv) :
    (FH.Hist.restrict Q H).Pairwise (fun β β' => β.k ≤ β'.k) :=
  (I1HistAdm.adm_of_FH hA).1.1.filter _

theorem restrict_sep (hA : FH.Adm (FPar.ofReg par) g hard CC.empty H) (Q : PP.Iv) :
    QUGSep.SepList (FH.Hist.restrict Q H) :=
  (QUGSep.sepList_of_adm (I1HistAdm.adm_of_FH hA).1).filter _

theorem mem_of_restrict {Q : PP.Iv} {β : BirthRec} (h : β ∈ FH.Hist.restrict Q H) : β ∈ H :=
  List.mem_of_mem_filter h

/-- **The register of a restriction of an admissible history has pairwise disjoint stored cells** at every
clock (`QUGSep.cells_pairwise_up`). -/
theorem cells_cls (hA : FH.Adm (FPar.ofReg par) g hard CC.empty H) (Q : PP.Iv) (t : ℕ) :
    (fRegFrom (FPar.ofReg par).a CC.empty (FH.Hist.restrict Q H) t).cells.Pairwise
      (fun c c' => ¬ c.Meets c') :=
  QUGSep.cells_pairwise_up (I1HistAdm.adm_of_FH hA).1 (restrict_sorted hA Q) (restrict_sep hA Q)
    (fun _ h => mem_of_restrict h) (fun r hr r' hr' => QUGSep.restrict_up Q H r hr r' hr' t)

/-- **Its partitions coarsen clock by clock** (QULh's `refines_of_cells`). -/
theorem refines_cls (hA : FH.Adm (FPar.ofReg par) g hard CC.empty H) (Q : PP.Iv) (t : ℕ) :
    (oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty (FH.Hist.restrict Q H) t)).Refines
      (oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty (FH.Hist.restrict Q H) (t + 1))) :=
  QULh.refines_of_cells _ (restrict_sorted hA Q) t (cells_cls hA Q t) (cells_cls hA Q (t + 1))

/-- **Its stored cells at clock `t` have at most `⌊G a_t⌋` sites**: each is the guard of a record of a clock
`< t` of the admissible history ((A5)). -/
theorem cellLen_cls (hA : FH.Adm (FPar.ofReg par) g hard CC.empty H)
    (hamono : Monotone (FPar.ofReg par).a) (Q : PP.Iv) (t : ℕ) :
    ∀ d ∈ (fRegFrom (FPar.ofReg par).a CC.empty (FH.Hist.restrict Q H) t).cells,
      d.len ≤ (FPar.ofReg par).gl ((FPar.ofReg par).a t) := by
  intro d hd
  unfold fRegFrom Hist.before at hd
  rw [QUGSep.mem_cells_sorted _ ((restrict_sorted hA Q).filter _) ((restrict_sep hA Q).filter _)] at hd
  obtain ⟨β, hβ, rfl, -⟩ := hd
  have hβ' := List.mem_filter.1 hβ
  have hβk : β.k < t := by simpa using hβ'.2
  have hβH : β ∈ H := mem_of_restrict hβ'.1
  exact (hA.recs β hβH).glen.trans (gl_ofReg_mono par (hamono hβk.le))

/-- **The new core of a birth of the restriction has at most `⌊G a_k⌋` sites.** -/
theorem newCore_cls (hA : FH.Adm (FPar.ofReg par) g hard CC.empty H) (Q : PP.Iv) {k : ℕ}
    (τ : OTIdx (L := L) ((FH.Hist.restrict Q H).trips k)) :
    (RS.clip L (oB τ)).card ≤ (FPar.ofReg par).gl ((FPar.ofReg par).a k) := by
  obtain ⟨β, hβ, hk, he⟩ := QULk.trip_mem τ
  have hB : oB τ = β.B := by
    unfold oB
    rw [he]
    rfl
  have hβH : β ∈ H := mem_of_restrict hβ
  have hBS : β.B.Sub β.S := (hA.recs β hβH).BS
  rw [hB]
  calc (RS.clip L β.B).card ≤ β.B.len := QULk.card_clip_le _
    _ ≤ β.S.len := QULk.len_le_of_sub hBS
    _ ≤ (FPar.ofReg par).gl ((FPar.ofReg par).a β.k) := (hA.recs β hβH).glen
    _ = (FPar.ofReg par).gl ((FPar.ofReg par).a k) := by rw [hk]

end Restrict

/-! ## 2. The formal run along the restriction, at any sample and mask -/

section Run
variable {F : RuleFam} {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-- **LR's metadata invariant along the formal run of a restriction of an admissible history**, at any
sample `ω'` and mask `μ`, every clock (QULh's `minv_run_of`; no admissibility of the restriction). -/
theorem minv_runC (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (L : ℕ) (k : ℕ) :
    LR.MInv (F.Pr γ ω') ((F.Pr γ ω').a (1 + k))
        (LR.fRun (F.Pr γ ω') (F.D L) F.par (F.n γ) μ ω' 0 (F.plus L) (FH.Hist.restrict Q H) k) ∧
      (LR.fRun (F.Pr γ ω') (F.D L) F.par (F.n γ) μ ω' 0 (F.plus L) (FH.Hist.restrict Q H) k).st.part =
        oPart (L := L) (fRegFrom (FPar.ofReg F.par).a CC.empty (FH.Hist.restrict Q H) k) ∧
      (LR.fRun (F.Pr γ ω') (F.D L) F.par (F.n γ) μ ω' 0 (F.plus L) (FH.Hist.restrict Q H) k).st.k =
        1 + k :=
  QULh.minv_run_of (F.D L) F.par (F.n γ) μ ω' 0 (F.plus L) (FH.Hist.restrict Q H)
    (PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid) (QULh.minv_start hL ω' μ ω' 0 (F.plus L))
    (T := k) (fun t _ => refines_cls hA Q t) k le_rfl

/-- **QULk's `KindInv` along the formal run of a restriction** (the strong step keeps it at every birth,
admissible for the run or not). -/
theorem kind_runC {s : I1XScript.Sch} {ω' : Disorder}
    (hp : LRParHyp (F.Pr γ ω') F.par (F.n γ) Cc θ0 β' Kc s)
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (Q : PP.Iv) (μ : ℤ → Bool) :
    ∀ k, QULk.KindInv (max 1 ((FPar.ofReg F.par).gl ((FPar.ofReg F.par).a k)))
      (LR.fRun (F.Pr γ ω') (F.D L) F.par (F.n γ) μ ω' 0 (F.plus L) (FH.Hist.restrict Q H) k)
  | 0 => QULk.kindInv_fstartY _ _ _ _ _ _ _
  | k + 1 => by
    have ih := kind_runC hp hL hA Q μ k
    obtain ⟨-, hpart, -⟩ := minv_runC hL hA Q ω' μ L k
    have hco : (gpassF (F.Pr γ ω') (LR.fRun (F.Pr γ ω') (F.D L) F.par (F.n γ) μ ω' 0 (F.plus L)
        (FH.Hist.restrict Q H) k)).st.part.Refines
        (oPart (L := L) (fRegFrom (FPar.ofReg F.par).a CC.empty (FH.Hist.restrict Q H) (k + 1))) := by
      show (LR.fRun (F.Pr γ ω') (F.D L) F.par (F.n γ) μ ω' 0 (F.plus L)
        (FH.Hist.restrict Q H) k).st.part.Refines _
      rw [hpart]
      exact refines_cls hA Q k
    have hgl : (FPar.ofReg F.par).gl ((FPar.ofReg F.par).a k) ≤
        (FPar.ofReg F.par).gl ((FPar.ofReg F.par).a (k + 1)) :=
      gl_ofReg_mono F.par (hp.amono (Nat.le_succ k))
    exact QULk.kindInv_opData _ (F.D L) _ _ _ _ hco (QULk.kindInv_cpass _ _ _ ih) (max_le_max le_rfl hgl)
      (fun τ => (newCore_cls hA Q τ).trans (hgl.trans (le_max_right _ _)))

end Run

/-! ## 3. At `F3`: the diameters of the restricted runs, and of both Type II runs -/

section F3
open QPConstEx QXFinal3 QPRun QPT1Def QPT2Cat QPT2RL QPT2Cover QPT2Code QPRLT2
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-- **Every atom of the formal run along a restriction of an admissible history has diameter at most
`617 a_{k+1}`**, at `F3`, any sample, any mask, every clock (QULp's `allDiam_formalL`, generic). -/
theorem allDiam_formalC
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0 ((F3 P q).plus L)
        (FH.Hist.restrict Q H) k) := by
  have hp := QULk.lrParHyp_F3 P q γ hL ω'
  obtain ⟨hM, hpart, -⟩ := minv_runC hL hA Q ω' μ L k
  have hcell : ∀ c, ((LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0
      ((F3 P q).plus L) (FH.Hist.restrict Q H) k).st.part.cell c).card ≤
      max 1 ((FPar.ofReg (F3 P q).par).gl ((FPar.ofReg (F3 P q).par).a k)) := by
    rw [hpart]
    exact QULp.cellCard_reg _ (cells_cls hA Q k) (cellLen_cls hA hp.amono Q k)
  have h1 : QLPass.AllDiam (QULk.sT.c * QULk.sT.a k)
      (LR.fRun ((F3 P q).Pr γ ω') ((F3 P q).D L) (F3 P q).par ((F3 P q).n γ) μ ω' 0 ((F3 P q).plus L)
        (FH.Hist.restrict Q H) k) :=
    QULk.allDiam_mono (QULk.allDiam_of hM (kind_runC hp hL hA Q μ k) hcell le_rfl
      (QULk.cph_F3 P q γ ω' k)) (boxConst_aux hp k)
  exact h1

/-- **The same for the completed run** (QULe's roster identity: no admissibility). -/
theorem allDiam_complC (par' : I1FRun.Params)
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1)) (runT (F3 P q) par' γ L ω' μ (FH.Hist.restrict Q H) k).Y := by
  obtain ⟨e'⟩ := (QULe.sameRoster_run (par := par') (W := WT (F3 P q) par' γ ω') (D := (F3 P q).D L)
    (ω := ω') (o := 0) (Y0 := FC.fstartY ((F3 P q).Pr γ ω') ((F3 P q).n γ) μ ω' 0 L ((F3 P q).plus L))
    (F0 := I1Geom.reg0) (H := FH.Hist.restrict Q H) rfl (restrict_sorted hA Q)
    (PX.SJ.withRq_valid (F3 P q).bp ((F3 P q).P γ) ω' 0 hL.valid)
    (QULh.minv_start hL ω' μ ω' 0 ((F3 P q).plus L)).pendGF k).1
  exact QULk.allDiam_of_rIso e' (allDiam_formalC P q hL hA Q ω' μ k)

/-- **`diamF`: every atom of the full run of a capped shell has diameter `≤ 617 a_{k+1}`**, every clock
(the actual history is admissible, `QPBX.adm_rHY`; QULk's `allDiam_runT_of_adm`). -/
theorem diamF_F3 (hγ : (F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1)) (fullRun (T3 P q) (F3 P q) γ L ω j k).Y := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  exact QULk.allDiam_runT_of_adm P q (par' := (T3 P q).fp) hL ω (SB.mask ((F3 P q).n γ) ω) hA
    (I1HistAdm.adm_of_FH hA).1.1 k

/-- **`diamC`: every atom of the class run of a capped shell has diameter `≤ 617 a_{k+1}`**, every clock,
every class with the actual local data (the class history is the restriction of the admissible actual
history to `QIv e`). -/
theorem diamC_F3 (hγ : (F3 P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (frun (T3 P q) (F3 P q) γ L (Qu (key (F3 P q) γ ω L j i)) c
        (ext (QuC (key (F3 P q) γ ω L j i)) ω) k).Y := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have h := allDiam_complC P q (L := L) (T3 P q).fp hL hA (QIv (key (F3 P q) γ ω L j i))
    (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c) k
  rw [← he] at h
  exact h

/-- **The residual of `QULn.T2LocN` at QULk's families with gate depth `gdB`, diameters discharged**:
the class run's clocks (`cls`), RLV's (iv) at the clocks `1 ≤ k ≤ j + 1` (`iv1`), the mid-pass relation
(`mid`); steps `j ≥ 1`. -/
structure T2RunsNC (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop where
  cls : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QULb.CClockGR T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
          (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
            (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
          c.hist
          (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
          (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k
  iv1 : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k, 1 ≤ k → k ≤ j + 1 →
        QLRun.LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
          (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k)
          (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
            (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
              (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
            I1Geom.reg0 c.hist k)
  mid : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), 1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class,
      LocData F γ L ω j (key F γ ω L j i) c → ∀ k < j + 1,
        QLRun.LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
          (I1JPass.gpassF (wpar T F γ ω).P
            (QPLR.fZ (wpar T F γ ω) (F.D L) (QULg.Y0F T F γ L ω) I1Geom.reg0 (QULg.HF F γ L ω j) k))
          (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
            (QPLR.fZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k))

/-- `T2RunsNC` gives `T2RunsNB` at `F3` (the diameters are theorems). -/
theorem T2RunsNC.toB {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (h : T2RunsNC (T3 P q) (F3 P q) γ r0 cp) : T2RunsNB (T3 P q) (F3 P q) γ r0 cp :=
  ⟨h.cls, fun _ _ _ _ _ _ hf _ _ k _ => diamF_F3 P q hγ hf k,
    fun _ _ _ _ _ _ hf _ hc k _ => diamC_F3 P q hγ hf hc k, h.iv1, h.mid⟩

/-- **`QULn.T2LocN` at `F3` from `T2RunsNC`** (`617 ≤ c_p ≤ 4000`, `r0 ≤ 481`). -/
theorem t2LocN_of_C {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (h : T2RunsNC (T3 P q) (F3 P q) γ r0 cp) : QULn.T2LocN (T3 P q) (F3 P q) γ :=
  t2LocN_of_B P q hγ hcp hcp' hr0 (h.toB P q hγ)

/-- **The field `QXFinal3.Remaining3.t2_rl` from `T2RunsNC`** on the range. -/
theorem t2_rl_F3C {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (h : ∀ γ, (F3 P q).InRange γ → T2RunsNC (T3 P q) (F3 P q) γ r0 cp) :
    ∀ γ, (F3 P q).InRange γ → QPRLT2.RLT2Hyp (T3 P q) (F3 P q) γ :=
  fun γ hγ => QULn.t2_rl_N P q γ hγ (t2LocN_of_C P q hγ hcp hcp' hr0 (h γ hγ))

end F3

end QULt

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULt
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.FH I1JPass PX.LR QPRun
open Birth.Stage (Numerics)
variable {L : ℕ}
open QPConstEx QXFinal3 QPRun QPT1Def QPT2Cat QPT2RL QPT2Cover QPT2Code QPRLT2
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

theorem allDiam_formalCg
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0 ((F3g Crec P q).plus L)
        (FH.Hist.restrict Q H) k) := by
  have hp := QULk.lrParHyp_F3g P q γ hL ω'
  obtain ⟨hM, hpart, -⟩ := minv_runC hL hA Q ω' μ L k
  have hcell : ∀ c, ((LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0
      ((F3g Crec P q).plus L) (FH.Hist.restrict Q H) k).st.part.cell c).card ≤
      max 1 ((FPar.ofReg (F3g Crec P q).par).gl ((FPar.ofReg (F3g Crec P q).par).a k)) := by
    rw [hpart]
    exact QULp.cellCard_reg _ (cells_cls hA Q k) (cellLen_cls hA hp.amono Q k)
  have h1 : QLPass.AllDiam (QULk.sT.c * QULk.sT.a k)
      (LR.fRun ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).D L) (F3g Crec P q).par ((F3g Crec P q).n γ) μ ω' 0 ((F3g Crec P q).plus L)
        (FH.Hist.restrict Q H) k) :=
    QULk.allDiam_mono (QULk.allDiam_of hM (kind_runC hp hL hA Q μ k) hcell le_rfl
      (QULk.cph_F3g (Crec := Crec) P q γ ω' k)) (boxConst_aux hp k)
  exact h1

theorem allDiam_complCg (par' : I1FRun.Params)
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ : ℤ → Bool)
    (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1)) (runT (F3g Crec P q) par' γ L ω' μ (FH.Hist.restrict Q H) k).Y := by
  obtain ⟨e'⟩ := (QULe.sameRoster_run (par := par') (W := WT (F3g Crec P q) par' γ ω') (D := (F3g Crec P q).D L)
    (ω := ω') (o := 0) (Y0 := FC.fstartY ((F3g Crec P q).Pr γ ω') ((F3g Crec P q).n γ) μ ω' 0 L ((F3g Crec P q).plus L))
    (F0 := I1Geom.reg0) (H := FH.Hist.restrict Q H) rfl (restrict_sorted hA Q)
    (PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) ω' 0 hL.valid)
    (QULh.minv_start hL ω' μ ω' 0 ((F3g Crec P q).plus L)).pendGF k).1
  exact QULk.allDiam_of_rIso e' (allDiam_formalCg P q hL hA Q ω' μ k)

theorem diamF_F3g (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1)) (fullRun (T3g Crec P q) (F3g Crec P q) γ L ω j k).Y := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  exact QULk.allDiam_runT_of_admg P q (par' := (T3g Crec P q).fp) hL ω (SB.mask ((F3g Crec P q).n γ) ω) hA
    (I1HistAdm.adm_of_FH hA).1.1 k

theorem diamC_F3g (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1))
      (frun (T3g Crec P q) (F3g Crec P q) γ L (Qu (key (F3g Crec P q) γ ω L j i)) c
        (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) k).Y := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have h := allDiam_complCg P q (L := L) (T3g Crec P q).fp hL hA (QIv (key (F3g Crec P q) γ ω L j i))
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) k
  rw [← he] at h
  exact h

theorem T2RunsNC.toBg {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ}
    (h : T2RunsNC (T3g Crec P q) (F3g Crec P q) γ r0 cp) : T2RunsNB (T3g Crec P q) (F3g Crec P q) γ r0 cp :=
  ⟨h.cls, fun _ _ _ _ _ _ hf _ _ k _ => diamF_F3g P q hγ hf k,
    fun _ _ _ _ _ _ hf _ hc k _ => diamC_F3g P q hγ hf hc k, h.iv1, h.mid⟩

theorem t2LocN_of_Cg {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000)
    (hr0 : r0 ≤ 481) (h : T2RunsNC (T3g Crec P q) (F3g Crec P q) γ r0 cp) : QULn.T2LocN (T3g Crec P q) (F3g Crec P q) γ :=
  t2LocN_of_Bg P q hγ hcp hcp' hr0 (h.toBg P q hγ)

theorem t2_rl_F3Cg {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (h : ∀ γ, (F3g Crec P q).InRange γ → T2RunsNC (T3g Crec P q) (F3g Crec P q) γ r0 cp) :
    ∀ γ, (F3g Crec P q).InRange γ → QPRLT2.RLT2Hyp (T3g Crec P q) (F3g Crec P q) γ :=
  fun γ hγ => (QULn.t2_rl_Ng (Crec := Crec)) P q γ hγ (t2LocN_of_Cg P q hγ hcp hcp' hr0 (h γ hγ))

end QULt
