import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QLRun
import imbrie.QPConstExFam
import imbrie.QPConstExT2
import imbrie.QXFinal3
import imbrie.QULtRest
import imbrie.QULrMech

/-! # QUFinQIn · Type II: the post-pass inputs of the class clock with the reach of ATOMS only

Round of 2026-12-08 00:25, worker `QUCore`, block C2 (`UP_BRIEF2.md`). Log: `QU_FINQ_log.md`.

QULt's `ClsIn` (the post-pass inputs of the class clock, `QULtRest`) has the field
`reach : QULh.Reach (Km k) (A k) (gpassF … (Z2 … k))`: the reach of the atoms AND of the pending records of the
class formal state after the pass. It is the Type II twin of the field QULr showed false for pending records.

* **`not_clsIn_of_chain`** (truth check): the pending half is false the same way. The class formal state
  after the pass is `I1JPass.cpass P Y (IsLongF P Y.st)`; QULr's `not_reach_of_chain` applies verbatim: a
  retained chain of accepted shells on a selected record whose base meets `Km k` and one of whose shells leaves
  `A k` refutes `ClsIn` at that clock (any boxes: no margin helps).
* `ClsInA`: `ClsIn` with `reach : QULr.ReachAtom` (atoms only) and the field `g4` ((G4) on the class formal
  state after the pass: the base of a pending record ASSIGNED to a birth of the class history lies in the
  block of that birth). `clsInA_of_clsIn`: QULt's `ClsIn` and (G4) give `ClsInA` (the restatement asks less
  about the reach).
* **`cClockGR_clsA`**: QULt's `cClockGR_cls` from `ClsInA` (QULr's `asgMR_of_agreeA` in place of
  `QULh.asgMR_of_agree`; everything else verbatim).
* At `F3`, `A = Kg`: `ClsInBA`, **`clsRestB_of_inA`** (`ClsRestB` from the atoms-only inputs), and
  **`clsStepB_of_inA`** (the class STEP from the class pass and the atoms-only inputs).

(G4) for the class run is NOT proved here. For Type I it is `QULr.g4F_loc` (through `QUSur.g4_of_runM`: GF's
metadata invariant `GF.RunM` of the local run, disjoint stored cells, the collar clause of (A1)); the class
run is the same kind of object (the restriction of the admissible actual history, at the class sample), and
`QUSur.g4_of_runM` is already generic in the run; what is missing is `GF.RunM` along a restriction at any
sample and mask (QULt's log §6: the generic port of QUSur's `runM_loc`). The reach of ATOMS is not proved
either: its Type I twin is `QULr.reachAtom_B` (post-pass diameters `762 a_{k+1}`, `QULrDiam.allDiam_postL`);
QULt proved the pre-pass diameters along a restriction (`allDiam_formalC`), the post-pass bound is a port.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUFinQ

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FH
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QLRun QULt

/-! ## 1. The pending half of `ClsIn.reach` is false at a retained chain -/

section Chain
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ} {ω' : Disorder}
  {μ' : ℤ → Bool} {H' : FH.Hist} {Km A : ℕ → Finset (Fin L)} {k : ℕ}

/-- **QULt's `ClsIn` fails at a clock where the class formal state has a retained chain of accepted shells
from `Km k` to the outside of `A k`** (QULr's `not_reach_of_chain` on the class formal state; any boxes). -/
theorem not_clsIn_of_chain
    {i0 : (Z2 T F γ L ω' μ' H' k).st.ord.idx}
    (hi0 : i0 ∈ Weak.sel (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k).st) {m : ℕ} (hm : 1 ≤ m)
    (w : Fin m → I1JPass.AccIx (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k).st
      (I1JPass.IsLongF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k).st))
    (hret : I1JPass.RetK (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k).st
      (I1JPass.IsLongF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k).st)
      (Weak.base (Z2 T F γ L ω' μ' H' k).st i0) w)
    {x : Fin L} (hx : x ∈ (Z2 T F γ L ω' μ' H' k).st.part.phys
      (Weak.base (Z2 T F γ L ω' μ' H' k).st i0)) (hxV : x ∈ Km k) {t : Fin m} {y : Fin L}
    (hy : y ∈ (Z2 T F γ L ω' μ' H' k).st.part.phys
      (Weak.tBook (Z2 T F γ L ω' μ' H' k).st (w t).1.1 (w t).1.2)) (hyA : y ∉ A k) :
    ¬ ClsIn T F γ L ω j ω' μ' H' Km A k := fun h =>
  QULr.not_reach_of_chain (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)
    (I1JPass.IsLongF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k).st) hi0 hm w hret hx hxV hy hyA h.reach

end Chain

/-! ## 2. The atoms-only inputs and the class clock -/

/-- **The post-pass inputs of the class clock `k` with the reach of ATOMS only** (QULt's `ClsIn` with
`reach : QULr.ReachAtom` and (G4) on the class formal state as the field `g4`). -/
structure ClsInA (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (ω' : Disorder)
    (μ' : ℤ → Bool) (H' : FH.Hist) (Km A : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  agree : LocEq (A k) (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k))
    (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
  /-- the reach of the ATOMS of `Km k` in `A k` on the class formal state after the pass -/
  reach : QULr.ReachAtom (Km k) (A k) (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
  /-- (G4) on the class formal state after the pass: the base of a pending record assigned to a birth of
  the class history (block meeting the volume) lies in the block of that birth -/
  g4 : ∀ c ∈ H'.trips k, (clip L c.2.1).Nonempty → ∀ q,
    AsgPend (wpar T F γ ω').P (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)) c.1 q →
      (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)).st.part.phys
        ((I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)).st.pend.entry q).base ⊆
          clip L c.2.1
  outF : QULh.SuppOut (A k) (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k))
  outC : QULh.SuppOut (Km k) (FC.wPassC T.fp (wpar T F γ ω') (FC.wRunC T.fp (wpar T F γ ω') (F.D L) ω' 0
    (FC.fstartY (wpar T F γ ω').P (F.n γ) μ' ω' 0 L (F.plus L)) I1Geom.reg0 H' k))

/-- QULt's `ClsIn` and (G4) give `ClsInA` (the restatement only weakens the reach). -/
theorem clsInA_of_clsIn {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {ω' : Disorder} {μ' : ℤ → Bool} {H' : FH.Hist} {Km A : ℕ → Finset (Fin L)} {k : ℕ}
    (h : ClsIn T F γ L ω j ω' μ' H' Km A k)
    (hg4 : ∀ c ∈ H'.trips k, (clip L c.2.1).Nonempty → ∀ q,
      AsgPend (wpar T F γ ω').P (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)) c.1 q →
        (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)).st.part.phys
          ((I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' H' k)).st.pend.entry q).base ⊆
            clip L c.2.1) :
    ClsInA T F γ L ω j ω' μ' H' Km A k :=
  ⟨h.agree, QULr.reachAtom_of_reach h.reach, hg4, h.outF, h.outC⟩

section Rest
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {Kc : Count.Consts}

/-- **The class clock at `k` from its clocks below `k`, its pass at `k` and the atoms-only post-pass
inputs** (QULt's `cClockGR_cls` with `QULr.asgMR_of_agreeA`: the pending records assigned to a birth lie in
its block by (G4), so only the reach of atoms is read). -/
theorem cClockGR_clsA (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hfp : T.fp.ϑ = T.ϑ) {L : ℕ} {ω ω' : Disorder}
    (hu : AJGood.UnitBox ω) {j : ℕ} {Q : PP.Iv} {μ' : ℤ → Bool} {H' : FH.Hist}
    (hH' : H' = FH.Hist.restrict Q (QULg.HF F γ L ω j)) {K Km A : ℕ → Finset (Fin L)}
    (hmK : ∀ k, Km k ⊆ K k) (hKm1 : ∀ k, K (k + 1) ⊆ Km k)
    (hm : ∀ k < j + 1, QUGSep.Margin (K (k + 1)) (Km k) (QUGSep.gk F.par k)) {k : ℕ} (hk : k < j + 1)
    (hbelow : ∀ k' < k, C2 T F γ L ω' μ' H' K Km k') (hpass : Pass2 T F γ L ω' μ' H' K Km k)
    (h : ClsInA T F γ L ω j ω' μ' H' Km A k) : C2 T F γ L ω' μ' H' K Km k := by
  subst hH'
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hu L j
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  have iF := interF2 (T := T) hL hA Q (L := L) ω' μ' k
  have iC := interC2 (T := T) hL hA Q (L := L) ω' μ' k
  obtain ⟨e'⟩ := (sameRoster2 (T := T) hL hA Q (L := L) ω' μ' k).2
  have hMF : QULh.AsgMR (wpar T F γ ω').P
      (I1JPass.gpassF (wpar T F γ ω').P (Z2 T F γ L ω' μ' (FH.Hist.restrict Q (QULg.HF F γ L ω j)) k))
      ((FH.Hist.restrict Q (QULg.HF F γ L ω j)).trips k) (Km k) :=
    QULr.asgMR_of_agreeA h.agree iF h.reach (a0_cls hA Q k) h.g4
      (fun c hc hB => asgM_fullF hL hϑ hτ hfp hu L j k hkj c (trips_sub hc) hB)
  have hMC := hMF.rIso e'.symm
  have hsw := sinv_fullF (T := T) hL hϑ hτ hu L j k
  have hapw := (QULg.stepRest_full (T := T) hL hϑ hτ hfp hu L j k hkj).st'
  have aopF := QULh.aop_of_locEq h.agree hapw.aop h.outF.atom
  have psupF := QULh.psup_of_locEq h.agree iF.1 (fun q => (hsw.pend q).1) h.outF.base
  have osupF := QULh.osup_of_locEq h.agree (fun i => (hsw.ord i).1) h.outF.ord
  have hm' := LocEq.symm (midC_cls hA Q hmK hKm1 hm hk hbelow hpass)
  have aopC := QULh.aop_of_locEq hm' aopF h.outC.atom
  have psupC := QULh.psup_of_locEq hm' iC.1 psupF h.outC.base
  have osupC := QULh.osup_of_locEq hm' osupF h.outC.ord
  exact ⟨hpass, iC, iF, ⟨osupC, psupC, hMC.toAsgStR aopC (QULh.pop_of_psup psupC),
    hMF.toAsgStR aopF (QULh.pop_of_psup psupF)⟩⟩

end Rest

/-! ## 3. At `F3`, `A = Kg` -/

section F3
open QPConstEx QXFinal3

/-- **The atoms-only post-pass inputs of the class clocks at QULk's families, gate depth `gdB`, agreement
box `A = Kg`**: QULt's `ClsInB` with `ClsInA` in place of `ClsIn` (same premises). -/
def ClsInBA (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1,
      (∀ k' < j + 1, QUGSep.CClockG T.fp (wpar T F γ ω) (F.D L) ω 0 (QULg.Y0F T F γ L ω)
        (QULg.HF F γ L ω j)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      (∀ k' < k, C2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      Pass2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k →
      (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (QULg.ZF T F γ L ω j k')
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) →
      (∀ k' ≤ k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
          (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k'))) →
      ClsInA T F γ L ω j (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KgT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k

/-- **`ClsRestB` from the atoms-only post-pass inputs** (`cClockGR_clsA` at QULk's families). -/
theorem clsRestB_of_inA (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (h : ClsInBA (T3 P q) (F3 P q) γ r0 cp) : ClsRestB (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull hlc hpass hiv hmid
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  exact cClockGR_clsA hL hϑ hτ rfl hf.1 (Q := QIv (key (F3 P q) γ ω L j i)) hc.1
    (fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k) (fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k)
    (fun k _ => QULk.margin _ _ _ _ L _ j k) hk hlc hpass
    (h L ω j i t hj hf c hc k hk hfull hlc hpass hiv hmid)

/-- **The class STEP from the class pass and the atoms-only post-pass inputs** (`617 ≤ c_p ≤ 4000`,
`r0 ≤ 481`). -/
theorem clsStepB_of_inA (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (hp : ClsPassB (T3 P q) (F3 P q) γ r0 cp)
    (hi : ClsInBA (T3 P q) (F3 P q) γ r0 cp) : ClsStepB (T3 P q) (F3 P q) γ r0 cp :=
  clsStepB_of_split P q hγ hcp hcp' hr0 hp (clsRestB_of_inA P q hγ hi)

/-- **The class STEP from QULt's own split** (the class pass and `ClsInB`, with the full reach): kept for
the comparison; `ClsInB` is conditionally false (`not_clsIn_of_chain`). -/
theorem clsStepB_of_in (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ}
    (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) (hp : ClsPassB (T3 P q) (F3 P q) γ r0 cp)
    (hi : ClsInB (T3 P q) (F3 P q) γ r0 cp) : ClsStepB (T3 P q) (F3 P q) γ r0 cp :=
  clsStepB_of_split P q hγ hcp hcp' hr0 hp (clsRestB_of_in P q hγ hi)

end F3

end QUFinQ
