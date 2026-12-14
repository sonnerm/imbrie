import imbrie.QPD3Res
import imbrie.QPS6eRunZ
import imbrie.QPS6eIvT2
import imbrie.QULrAsg
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.I1RLDefs
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.I1JPass
import imbrie.QLRun
import imbrie.QULtIv

/-! # QPD3Cls · (G4) on the class formal state, the filtered class clock from its post-pass inputs, and
`ClsStepF` assembled (roadmap D3)

Log: `QP_D3_log.md`. Ladder steps 4 and 5.

* **`g4Z_res`**: (G4) on the class FORMAL state after the pass (the field `g4` of `QUFinQ.ClsInA`), every clock,
  any sample and mask, no hypothesis beyond `LegalRunHyp` and admissibility of the full history (GF's `RunM`
  along the restriction, `QPD3Res.runM_res`, and `QUSur.g4_of_runM`, carried to the formal state by the
  renaming). This closes the (G4) item of D3 for the filtered AND the unfiltered class run (`g4_clsInA`).
* `ClsInAF`: the post-pass inputs of the filtered class clock: `QUFinQ.ClsInA` without `g4` (proved) and with
  `outC` read at the FILTERED pass state `zS k`; `agree`, `reach`, `outF` are formal-side and verbatim
  `ClsInA`'s.
* **`cClockGF_clsA`**: the filtered class clock `C2F` at `k` from its pass at `k`, the agreement of the
  filtered pass state with the class formal pass state on `Km k`, and `ClsInAF` (port of
  `QUFinQ.cClockGR_clsA`; the filtered state's metadata assignment through `QPS6eRun.sameRoster_zS`).
* At `F3`: `OpInCls`, `OpInFCls` (the operator clauses, completed filtered and formal), `HbBF` (`hb'`),
  `ClsInBAF` (`ClsInAF` under `ClsStepF`'s inputs, the pass at `k`, `mid` and `midF` at `k`);
  **`clsStepF_of_D3`**: `ClsStepF` from these four. Inside: the pass (`passF_C2F`), `mid k`
  (`QULi.midStep` with the windows `QULt.rqT2B_F3`), `midF k` (`QPS6eBr.locEq_zeroBad_real_F3`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QPD3

open MBL ImbrieModel PX PX.PW PX.RS PX.RP PX.FH I1OpStep I1OpRun I1WRun PX.FC I1RLDefs
open QPRun QPT2Cat
open I1JPass PX.LR QLRun
open QULt (Z2)

variable {L : ℕ}

/-! ## 1. (G4) on the class formal state -/

section Res
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}
  {g : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
variable (T F γ) (L : ℕ) (ω' : Disorder) (μ' : ℤ → Bool) (Q : PP.Iv)

/-- **(G4) on the class formal state after the pass** (the field `g4` of `QUFinQ.ClsInA`), every clock, any
sample and mask. -/
theorem g4Z_res (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hA : FH.Adm (FPar.ofReg F.par) g hard CC.empty H) (t : ℕ) :
    ∀ c ∈ (FH.Hist.restrict Q H).trips t, (clip L c.2.1).Nonempty → ∀ q,
      AsgPend (wpar T F γ ω').P (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) t))
        c.1 q →
      (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) t)).st.part.phys
        ((I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q H) t)).st.pend.entry q).base ⊆
          clip L c.2.1 := by
  intro c hc hB q hq
  obtain ⟨β, hβ, hk, rfl⟩ := QUGSep.mem_trips hc
  have hb : (β.C, β.B, β.S) ∈ birthsAt (FH.Hist.restrict Q H) t := I1TAdm.mem_birthsAt.2 ⟨β, hβ, hk, rfl⟩
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hb
  have hB' : (clip L ((birthsAt (FH.Hist.restrict Q H) t).get n).2.1).Nonempty := by
    rw [hn]
    exact hB
  let τ : TIx L (birthsAt (FH.Hist.restrict Q H) t) := ⟨n, hB'⟩
  have hC : tC τ = β.C := by
    show ((birthsAt (FH.Hist.restrict Q H) t).get n).1 = β.C
    rw [hn]
  have hBτ : tB τ = β.B := by
    show ((birthsAt (FH.Hist.restrict Q H) t).get n).2.1 = β.B
    rw [hn]
  obtain ⟨e'⟩ := (QULt.sameRoster2 (T := T) hL hA Q (L := L) ω' μ' t).2
  obtain ⟨q0, rfl⟩ := e'.ep.surjective q
  have hq' : AsgPend (wpar T F γ ω').P (PC T F γ L ω' μ' (FH.Hist.restrict Q H) t) (tC τ) q0 := by
    rw [hC]
    exact (QULe.asgPend_rIso e' rfl _ q0).1 hq
  have h := g4_res T F γ L ω' μ' Q hL hA t τ q0 hq'
  rw [hBτ] at h
  rw [(rPendBook e' q0).2]
  exact h

end Res

/-! ## 2. The filtered class clock from its post-pass inputs -/

/-- **The post-pass inputs of the filtered class clock `k`**: `QUFinQ.ClsInA` without `g4` (a theorem,
`g4Z_res`) and with the completed outer supports read at the filtered pass state `zS k`. -/
structure ClsInAF (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (ω' : Disorder)
    (μ' : ℤ → Bool) (H' : FH.Hist) (fl : ℕ → GState L → GState L) (Km A : ℕ → Finset (Fin L)) (k : ℕ) :
    Prop where
  agree : LocEq (A k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
    (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
  reach : QULr.ReachAtom (Km k) (A k) (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
  outF : QULh.SuppOut (A k) (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
  outC : QULh.SuppOut (Km k) (QPS6eIv.Z2F T F γ L ω' μ' H' fl k)

section Clock
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **The filtered class clock at `k`** from its pass at `k`, the agreement of the filtered pass state `zS k`
with the class formal pass state on `Km k`, and `ClsInAF` (the port of `QUFinQ.cClockGR_clsA`). -/
theorem cClockGF_clsA (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {Q : PP.Iv} {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict Q (QULg.HF F γ L ω j)) {K Km A : ℕ → Finset (Fin L)} {k : ℕ}
    (hk : k < j + 1) {fl : ℕ → GState L → GState L} (hfl : QPS6eRun.ZeroFilter fl)
    (hpass : QPLR.PassC T.fp (wpar T F γ ω') (K k) (Km k) (QPS6eIv.R2F T F γ L ω' μ' H' fl k)
      (Z2 T F γ L ω' μ' H' k))
    (hm : LocEq (Km k) (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
      (QPS6eIv.Z2F T F γ L ω' μ' H' fl k))
    (h : ClsInAF T F γ L ω j ω' μ' H' fl Km A k) : QPS6eIv.C2F T F γ L ω' μ' H' fl K Km k := by
  subst hH'
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  have iF := QULt.interF2 (T := T) hL hA Q (L := L) ω' μ' k
  obtain ⟨eZ⟩ := QPS6eRun.sameRoster_zS (par := T.fp) (W := wpar T F γ ω') (D := F.D L) (ω := ω') (o := 0)
    (Y0 := FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) (F0 := I1Geom.reg0)
    (H := FH.Hist.restrict Q (QULg.HF F γ L ω j)) hfl rfl (QULt.restrict_sorted hA Q)
    (PX.SJ.withRq_valid F.bp (F.P γ) ω' 0 hL.valid) (QULh.minv_start hL ω' μ' ω' 0 (F.plus L)).pendGF k
  have iC : I1RLRun.InterOK (QPS6eIv.Z2F T F γ L ω' μ' (FH.Hist.restrict Q (QULg.HF F γ L ω j)) fl k) :=
    QULe.interOK_rIso eZ.symm iF
  have hMF : QULh.AsgMR (wpar T F γ ω').P
      (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q (QULg.HF F γ L ω j)) k))
      ((FH.Hist.restrict Q (QULg.HF F γ L ω j)).trips k) (Km k) :=
    QULr.asgMR_of_agreeA h.agree iF h.reach (QULt.a0_cls hA Q k)
      (g4Z_res T F γ L ω' μ' Q hL hA k)
      (fun c hc hB => QULt.asgM_fullF hL hϑ hτ hfp hu L j k hkj c (QULt.trips_sub hc) hB)
  have hMC := hMF.rIso eZ.symm
  have hsw := QULt.sinv_fullF (T := T) hL hϑ hτ hu L j k
  have hapw := (QULg.stepRest_full (T := T) hL hϑ hτ hfp hu L j k hkj).st'
  have aopF := QULh.aop_of_locEq h.agree hapw.aop h.outF.atom
  have psupF := QULh.psup_of_locEq h.agree iF.1 (fun q => (hsw.pend q).1) h.outF.base
  have osupF := QULh.osup_of_locEq h.agree (fun i => (hsw.ord i).1) h.outF.ord
  have aopC := QULh.aop_of_locEq hm aopF h.outC.atom
  have psupC := QULh.psup_of_locEq hm iC.1 psupF h.outC.base
  have osupC := QULh.osup_of_locEq hm osupF h.outC.ord
  exact ⟨hpass, iC, iF, ⟨osupC, psupC, hMC.toAsgStR aopC (QULh.pop_of_psup psupC),
    hMF.toAsgStR aopF (QULh.pop_of_psup psupF)⟩⟩

end Clock

end QPD3
