import imbrie.QPD3Lg
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1RLDefs
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QLRun
import imbrie.QULtIv
import imbrie.QULtBox

/-! # QPD3Pass · the PASS of the filtered class clock (`C2F.pass`): `nearC`, `nearF`, `val` (roadmap D3)

Log: `QP_D3_log.md`. Ladder step 2.

The fields of `QPLR.PassC` other than `lg`, at the filtered class run along a restriction of an admissible
history (any sample, mask, skeleton zero-filter), at `F3`:

* `nearC` (`QULfVal.nearOK_of`): graded finiteness of the ordinary ledger and `BB` (roster data: LR's `MInv`
  of the formal run through the renaming, `gf_rIso`, `QULp.bb_of_rIso`), `Book` (`facts_complCF`), the reach
  `AllClos (Km) (K)` (the diameters `QPS6eRun.diamC_F3F` inside the reach margin);
* `nearF`: the formal run only (`MInv.nearInv`, positive diameters `QULt.allDiam_formalC`);
* `val` (`QULfVal.valSt_of`): ordinary supports (`QPS6eLgR.osup_runF`), completed atom supports
  (`QUDRSupp.atomSupp_of` from `QPS6eLgR.h1_runF_nd`, which reads `ClockLocNDS` at the clocks `< k`, i.e. the
  completed `opIn` there, `QPD3Ros`), formal atom supports (`QUGCdOut.suppF_run_o`, which reads QUGCd's
  `FormalLoc` at the clocks `< k`: **`formalLoc_res`**, the port of `QUSur.formalLoc_of_opIn` to a
  restriction, from the formal `opIn` alone), the reach on both sides, and `rq` from equal partitions.

Results: `OpInZ`, `gf_rIso`, **`formalLoc_res`**, **`passF_res`** (every field of `PassC` but `lg`, with `lg`
as hypothesis), **`passF_C2F`** (the field `pass` of `C2F … flC … k` at `F3`, QULk's families at `gdB`, from
the completed `opIn` at the clocks `≤ k`, the formal `opIn` at the clocks `< k`, `hb'` and the `ClsStepF`
inputs below `k`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QPD3

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpStep I1OpRun I1WRun PX.FC I1RLDefs
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QPConstEx QXFinal3
open PX.LR QLRun
open QULt (Z2 KT2 KmT2 KgT2)

variable {L : ℕ}

/-- **The clause `opIn` at a state after the pass** (`FormalLoc.opIn` verbatim at `Z`). -/
def OpInZ (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) : Prop :=
  ∀ (τ : TIx L bs) (i : Z.st.aIdx), AsgAtom Z (tB τ) i → ¬ (Z.st.atom i).IsTable →
    MFI.SupportedOn (clip L (I1VCompose.tS τ)) (Z.st.atom i).op

/-- **Graded finiteness of the ordinary ledger is carried by a renaming.** -/
theorem gf_rIso {Y Y' : GState L} (e : I1QRel.RIso Y Y') (h : Y'.st.GradedFinite) : Y.st.GradedFinite := by
  intro p
  refine ((h p).preimage e.eo.injective.injOn).subset ?_
  intro i hi
  show (Y'.st.ord.entry (e.eo i)).grade = p
  rw [(I1QRel.RIso.ord_meta e i).1]
  exact hi

section Res
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
variable (T F γ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)

/-- **QUGCd's `FormalLoc` of the class formal run** at every clock (any sample, mask) from the formal `opIn`
alone: the roster clauses through the renaming completed ↔ formal after the pass (port of
`QUSur.formalLoc_of_opIn`). -/
theorem formalLoc_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hCA : (F.P γ).Cph * F.par.qp + 2 * F.par.G ≤ F.par.A)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ)
    (hop : OpInZ (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) t))
      (birthsAt (FH.Hist.restrict Q H) t)) :
    QUGCdOut.FormalLoc T.fp (wpar T F γ ω') (F.D L) ω' 0
      (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 (FH.Hist.restrict Q H) t := by
  obtain ⟨e'⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω' μ' t).2
  refine ⟨cb_res hA Q t, fun q' => ?_, hop, fun τ τ' i' ha ha' hnt => ?_, fun τ q' hq => ?_, fun τ => ?_⟩
  · obtain ⟨q, rfl⟩ := e'.ep.surjective q'
    have h := orig_res T F γ L ω' μ' Q hL hA t q
    rw [← rOri e' q] at h
    exact h
  · obtain ⟨i, rfl⟩ := e'.ea.surjective i'
    exact one_res T F γ L ω' μ' Q hL hCA hA t τ τ' i ((QULe.asgAtom_rIso e' _ i).1 ha)
      ((QULe.asgAtom_rIso e' _ i).1 ha') (fun h => hnt ((QULe.isTable_rIso e' i).2 h))
  · obtain ⟨q, rfl⟩ := e'.ep.surjective q'
    have h := g4_res T F γ L ω' μ' Q hL hA t τ q ((QULe.asgPend_rIso e' rfl _ q).1 hq)
    rw [(rPendBook e' q).2]
    exact h
  · exact pendFin_of_pendGF (QULe.pendGF_of_rIso e'.symm (pendGF_res T F γ L ω' μ' Q hL hA t)) _

/-- The renaming filtered completed class run → class formal run, before the pass. -/
theorem eZ_runF (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) {fl : ℕ → GState L → GState L}
    (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) :
    I1QRel.SameRoster (QPS6eIv.R2F T F γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y
      (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) k) :=
  (QPS6eRun.sameRoster_runF (par := T.fp) (W := wpar T F γ ω') (D := F.D L) (ω := ω') (o := 0)
    (Y0 := FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) (F0 := I1Geom.reg0)
    (H := FH.Hist.restrict Q H) hfl rfl (QULt.restrict_sorted hA Q)
    (PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid) (QULh.minv_start hL ω' μ' ω' 0 (F.plus L)).pendGF k).1

end Res

/-! ## The pass at `F3` -/

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}

/-- **Every field of the filtered class pass but `lg`**, along a restriction at `F3` (any sample, mask,
skeleton zero-filter, any boxes `Km`, `Kg ⊆ K` with the reach margin `617 a_{k+1}` from `Km` into `Kg`):
from the completed `opIn` at the clocks `< k` and the formal `opIn` at the clocks `< k`; `lg` is passed
through. -/
theorem passF_res (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3 P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) {K Kg Km : Finset (Fin L)}
    (hgK : Kg ⊆ K)
    (hreach : ∀ x ∈ Km, ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) → x.val ≤ y.val + 617 * aT (k + 1) →
      y ∈ Kg)
    (hop : ∀ j' < k, OpInS (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl j') (birthsAt (FH.Hist.restrict Q H) j'))
    (hopF : ∀ j' < k, OpInZ (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω').P
      (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) j')) (birthsAt (FH.Hist.restrict Q H) j'))
    (hlg : LocEq Km (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω')
        (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω').P
        (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y)) :
    QPLR.PassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω') K Km
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k)
      (Z2 (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) k) := by
  have hP := PX.SJ.withRq_valid (F3 P q).bp ((F3 P q).P γ) ω' 0 hL.valid
  have h0 := QULh.minv_start hL ω' μ' ω' 0 ((F3 P q).plus L)
  -- the renaming filtered completed ↔ formal, before the pass
  obtain ⟨e1⟩ := eZ_runF (T3 P q) (F3 P q) γ L ω' μ' Q hL hA hfl k
  -- the formal run's metadata and diameters
  obtain ⟨hM, -, -⟩ := QULt.minv_runC hL hA Q ω' μ' L k
  have hdF := QULt.allDiam_formalC (L := L) P q hL hA Q ω' μ' k
  have hreachK : ∀ x ∈ Km, ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) →
      x.val ≤ y.val + 617 * aT (k + 1) → y ∈ K := fun x hx y h1 h2 => hgK (hreach x hx y h1 h2)
  -- the completed side: diameters, `Book`, supports
  have hdC := QPS6eRun.allDiam_complCF P q (T3 P q).fp hfl hL hA Q ω' μ' k
  have hcl : QLShell.AllClos Km K
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y :=
    QLPass.allClos_of_diam hdC hreachK
  have hbook := (QPS6eLgR.facts_complCF P q (L := L) (T3 P q).fp hfl hL hA Q ω' μ' k).1
  have hnd : ∀ j' < k, QPS6eLgR.ClockLocNDS (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L ω' μ' (FH.Hist.restrict Q H) fl j')
      (birthsAt (FH.Hist.restrict Q H) j') := fun j' hj' =>
    clockLocNDS_res (T3 P q) (F3 P q) γ L ω' μ' Q hL (QUSur.hCA_F3 P q γ) hA hfl j' (hop j' hj')
  have hε : 0 ≤ (wpar (T3 P q) (F3 P q) γ ω').P.ε := (PX.SJ.withRq_valid (F3 P q).bp ((F3 P q).P γ) ω' 0 hL.valid).ε_pos.le
  have hS0 := QUSup.startS_fstartY_any (wpar (T3 P q) (F3 P q) γ ω').P ((F3 P q).n γ) μ' ω' 0 L ((F3 P q).plus L)
  obtain ⟨hR, hT, -, -⟩ := QPS6eLgR.h1_runF_nd hfl rfl hε hS0 (fun c => ⟨c, Partition.single_cell c⟩) rfl
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) k hnd k le_rfl
  have hasup := QUDRSupp.atomSupp_of hR.s hT
  -- the formal side's atom supports
  have hF := (QUGCdOut.suppF_run_o (par := (T3 P q).fp) (W := wpar (T3 P q) (F3 P q) γ ω')
    (D := (F3 P q).D L) (ω := ω') (o := 0) (F0 := I1Geom.reg0) (H := FH.Hist.restrict Q H) rfl
    (QULt.restrict_sorted hA Q) hS0 (QUGCdReg2.pcoh_start _ _ _ _ _ _) rfl k
    (fun j' _ => ⟨reg_res (T3 P q) (F3 P q) γ L ω' μ' Q hA j', cellsC_res (T3 P q) (F3 P q) γ L ω' μ' Q hA j'⟩)
    (fun j' hj' => formalLoc_res (T3 P q) (F3 P q) γ L ω' μ' Q hL (QUSur.hCA_F3 P q γ) hA j' (hopF j' hj'))
    k le_rfl).1
  have hasupF := QUDRSupp.atomSupp_of hF.s hF.ts
  refine ⟨hlg, QULfVal.nearOK_of (gf_rIso e1 hM.gf) hbook (QULp.bb_of_rIso e1 hM.bb) hcl,
    I1RPRun.NearOK.of hM.nearInv (I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hdF) hreachK),
    QULfVal.valSt_of ⟨fun i => ((hR.s.ord i).1), hasup, hcl, QULfVal.rq_of_part _ (I1QRel.RIso.part_eq e1).symm⟩
      hasupF (QLPass.allClos_of_diam hdF hreachK)⟩

/-- **The field `pass` of the filtered class clock `C2F … flC … k` at `F3`** (QULk's families at gate depth
`gdB`, `617 ≤ c_p`), at every capped shell and every class with the actual local data, from: the completed
`opIn` of the filtered class run at the clocks `≤ k`, the formal `opIn` of the class formal run at the clocks
`< k`, `hb'`, and the `ClsStepF` inputs below `k` (`C2F`, `locF`, `mid`). -/
theorem passF_C2F (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (k : ℕ)
    (hop : ∀ j' ≤ k, OpInS (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) j') (birthsAt c.hist j'))
    (hopF : ∀ j' < k, OpInZ (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist j')) (birthsAt c.hist j'))
    (hb' : ∀ k' < k, ∀ b ∈ birthsAt c.hist k',
      (∀ p, AsgPend (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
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
              (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')).st.pend.entry p).op = 0) →
      (birthGate (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
          (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
          (FC.wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k')) b).1 ≠ 1 →
        Disjoint (RS.clip L b.2.1)
          (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k))
    (hpass : ∀ k' < k, QPS6eIv.C2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k')
    (hloc : ∀ k' < k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k')
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k').Y
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k'))
    (hmid : ∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k'))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k'))) :
    QPLR.PassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (QPS6eIv.R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k)
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hlg := lg_C2F_D3 P q hγ hcp hf hc k hop hb' hpass hloc hmid
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
  have hreach : ∀ x ∈ KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k,
      ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) → x.val ≤ y.val + 617 * aT (k + 1) →
      y ∈ KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k :=
    fun x hx y h1 h2 => QULk.reachMargin _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega))
  have hop' := fun j' (hj' : j' < k) => hop j' hj'.le
  rw [he] at hop' hopF hlg ⊢
  exact passF_res P q hL hA _ _ _ (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) k
    (QULk.KgT_sub_KT _ _ _ _ L _ j k) hreach hop' hopF hlg

end F3

end QPD3

/-! ## Generic siblings at F3g Crec -/

open scoped BigOperators Classical
open Finset
namespace QPD3
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpStep I1OpRun I1WRun PX.FC I1RLDefs
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QPConstEx QXFinal3
open PX.LR QLRun
open QULt (Z2 KT2 KmT2 KgT2)
variable {L : ℕ}
section Res
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
variable (T F γ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)
end Res
section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
/-- Generic sibling at `F3g Crec` of `passF_res`. -/
theorem passF_resg (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg (F3g Crec P q).par) g hard CC.empty H) (Q : PP.Iv) (ω' : Disorder) (μ' : ℤ → Bool)
    {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl) (k : ℕ) {K Kg Km : Finset (Fin L)}
    (hgK : Kg ⊆ K)
    (hreach : ∀ x ∈ Km, ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) → x.val ≤ y.val + 617 * aT (k + 1) →
      y ∈ Kg)
    (hop : ∀ j' < k, OpInS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl j') (birthsAt (FH.Hist.restrict Q H) j'))
    (hopF : ∀ j' < k, OpInZ (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) j')) (birthsAt (FH.Hist.restrict Q H) j'))
    (hlg : LocEq Km (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω')
        (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P
        (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y)) :
    QPLR.PassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω') K Km
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k)
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) k) := by
  have hP := PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) ω' 0 hL.valid
  have h0 := QULh.minv_start hL ω' μ' ω' 0 ((F3g Crec P q).plus L)
  -- the renaming filtered completed ↔ formal, before the pass
  obtain ⟨e1⟩ := eZ_runF (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hL hA hfl k
  -- the formal run's metadata and diameters
  obtain ⟨hM, -, -⟩ := QULt.minv_runC hL hA Q ω' μ' L k
  have hdF := QULt.allDiam_formalCg (L := L) P q hL hA Q ω' μ' k
  have hreachK : ∀ x ∈ Km, ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) →
      x.val ≤ y.val + 617 * aT (k + 1) → y ∈ K := fun x hx y h1 h2 => hgK (hreach x hx y h1 h2)
  -- the completed side: diameters, `Book`, supports
  have hdC := QPS6eRun.allDiam_complCFg P q (T3g Crec P q).fp hfl hL hA Q ω' μ' k
  have hcl : QLShell.AllClos Km K
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl k).Y :=
    QLPass.allClos_of_diam hdC hreachK
  have hbook := (QPS6eLgR.facts_complCFg P q (L := L) (T3g Crec P q).fp hfl hL hA Q ω' μ' k).1
  have hnd : ∀ j' < k, QPS6eLgR.ClockLocNDS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L ω' μ' (FH.Hist.restrict Q H) fl j')
      (birthsAt (FH.Hist.restrict Q H) j') := fun j' hj' =>
    clockLocNDS_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hL (QUSur.hCA_F3g P q γ) hA hfl j' (hop j' hj')
  have hε : 0 ≤ (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P.ε := (PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) ω' 0 hL.valid).ε_pos.le
  have hS0 := QUSup.startS_fstartY_any (wpar (T3g Crec P q) (F3g Crec P q) γ ω').P ((F3g Crec P q).n γ) μ' ω' 0 L ((F3g Crec P q).plus L)
  obtain ⟨hR, hT, -, -⟩ := QPS6eLgR.h1_runF_nd hfl rfl hε hS0 (fun c => ⟨c, Partition.single_cell c⟩) rfl
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) k hnd k le_rfl
  have hasup := QUDRSupp.atomSupp_of hR.s hT
  -- the formal side's atom supports
  have hF := (QUGCdOut.suppF_run_o (par := (T3g Crec P q).fp) (W := wpar (T3g Crec P q) (F3g Crec P q) γ ω')
    (D := (F3g Crec P q).D L) (ω := ω') (o := 0) (F0 := I1Geom.reg0) (H := FH.Hist.restrict Q H) rfl
    (QULt.restrict_sorted hA Q) hS0 (QUGCdReg2.pcoh_start _ _ _ _ _ _) rfl k
    (fun j' _ => ⟨reg_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hA j', cellsC_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hA j'⟩)
    (fun j' hj' => formalLoc_res (T3g Crec P q) (F3g Crec P q) γ L ω' μ' Q hL (QUSur.hCA_F3g P q γ) hA j' (hopF j' hj'))
    k le_rfl).1
  have hasupF := QUDRSupp.atomSupp_of hF.s hF.ts
  refine ⟨hlg, QULfVal.nearOK_of (gf_rIso e1 hM.gf) hbook (QULp.bb_of_rIso e1 hM.bb) hcl,
    I1RPRun.NearOK.of hM.nearInv (I1RPRun.posClos_of_diam (QULk.posDiam_of_allDiam hdF) hreachK),
    QULfVal.valSt_of ⟨fun i => ((hR.s.ord i).1), hasup, hcl, QULfVal.rq_of_part _ (I1QRel.RIso.part_eq e1).symm⟩
      hasupF (QLPass.allClos_of_diam hdF hreachK)⟩

/-- Generic sibling at `F3g Crec` of `passF_C2F`. -/
theorem passF_C2Fg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (k : ℕ)
    (hop : ∀ j' ≤ k, OpInS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) j') (birthsAt c.hist j'))
    (hopF : ∀ j' < k, OpInZ (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist j')) (birthsAt c.hist j'))
    (hb' : ∀ k' < k, ∀ b ∈ birthsAt c.hist k',
      (∀ p, AsgPend (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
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
              (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')).st.pend.entry p).op = 0) →
      (birthGate (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
          (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
          (FC.wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
            (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
              (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
              (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k')) b).1 ≠ 1 →
        Disjoint (RS.clip L b.2.1)
          (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k))
    (hpass : ∀ k' < k, QPS6eIv.C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hloc : ∀ k' < k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k')
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k').Y
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k'))
    (hmid : ∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k'))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k'))) :
    QPLR.PassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (QPS6eIv.R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (QPS6eIv.flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k)
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hlg := lg_C2F_D3g P q hγ hcp hf hc k hop hb' hpass hloc hmid
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
  have hreach : ∀ x ∈ KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k,
      ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) → x.val ≤ y.val + 617 * aT (k + 1) →
      y ∈ KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k :=
    fun x hx y h1 h2 => QULk.reachMargin _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega))
  have hop' := fun j' (hj' : j' < k) => hop j' hj'.le
  rw [he] at hop' hopF hlg ⊢
  exact passF_resg P q hL hA _ _ _ (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) k
    (QULk.KgT_sub_KT _ _ _ _ L _ j k) hreach hop' hopF hlg

end F3

end QPD3

