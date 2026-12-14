import imbrie.QPS6eIvT2
import imbrie.QPS6eBrF3
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QLRun
import imbrie.QPFRowRing
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QULtIv
import imbrie.QULtBox
import imbrie.QPT2Moment

/-! # QPS6eIvF3 · the filtered `ivmid2` at `F3`, QULk's families with gate depth `gdB`

Log: `QP_S6EIV_log.md`.

* `flC` (the ghost filter of option (e) at the class sample: `zeroBad` at the class's pivots `QPGhE.tstCls`),
  `frunF_eq_R2F`, `zF_eq_Z2F` (the run `QPGhE.frunF … zeroClsF` at the class sample IS `R2F` at `flC`);
* **`ClsStepF`**: the class step for the filtered class run (the twin of `QULt.ClsStepB`: conclusion `C2F` at
  `flC`, inputs as `ClsStepB`'s plus `locF ≤ k` and `midF < k`);
* **`t2RunsF_of`**: from `ClsStepF` and Dan's windows `QULt.RqT2B` (unchanged: they read the formal runs only),
  at every capped shell of step `≥ 1` and every class with the actual local data: Dan's `iv`, `mid`, the filtered
  class clocks, `locF`, `midF` (the real-side filter step is `QPS6eBr.locEq_zeroBad_real_F3`, unconditional);
* non-vacuity: **`clsStepF_of_fix`**: `ClsStepB` gives `ClsStepF` at every class where the filter fixes the
  pass states of the unfiltered class run (e.g. under `QPGhE.IsoClsStmt`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.FH
open QPRun QPT2Cat QPT2Cover QPT2Code QPRLT2 QLRun QPFRowRing QPConstEx QXFinal3
open QULt (Z2 C2 KT2 KmT2)
open ImbrieModel.QPT2Moment (sample)

namespace QPS6eIv

/-! ## 1. The filtered class run of option (e) at the class sample -/

/-- **The ghost filter of option (e) at the class sample** (`QPGhE.zeroCls` at `sample … ω`). -/
abbrev flC (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (e : CD.Key) (c : T2Class) :
    ℕ → GState L → GState L :=
  fun k => zeroBad (wpar T F γ (ext (QuC e) ω)).P (QPGhE.tstCls c k)

/-- **`QPGhE.frunF` at the class sample is `R2F` at `flC`.** -/
theorem frunF_eq_R2F {T : T2Par} {F : RuleFam} {γ : ℝ} (hϑ : T.ϑ = T.fp.ϑ) (L : ℕ) (ω : Disorder)
    (e : CD.Key) (c : T2Class) (k : ℕ) :
    QPGhE.frunF T F γ L e c (QPGhE.zeroClsF T F γ) (sample (crd (QuC e)) ω) k =
      R2F T F γ L (ext (QuC e) ω) (maskFn (Qu e) c) c.hist (flC T F γ L ω e c) k := by
  unfold QPGhE.frunF
  rw [show (QPGhE.Wc T F γ e (sample (crd (QuC e)) ω)) = wpar T F γ (ext (QuC e) ω) from
    (QPGateL.wpar_eq hϑ _).symm]
  rfl

/-- **`QPGhE.zF` at the class sample is `Z2F` at `flC`.** -/
theorem zF_eq_Z2F {T : T2Par} {F : RuleFam} {γ : ℝ} (hϑ : T.ϑ = T.fp.ϑ) (L : ℕ) (ω : Disorder)
    (e : CD.Key) (c : T2Class) (k : ℕ) :
    QPGhE.zF T F γ L e c (QPGhE.zeroClsF T F γ) (sample (crd (QuC e)) ω) k =
      Z2F T F γ L (ext (QuC e) ω) (maskFn (Qu e) c) c.hist (flC T F γ L ω e c) k := by
  unfold QPGhE.zF
  rw [frunF_eq_R2F hϑ]
  show zeroBad (QPGhE.Wc T F γ e (sample (crd (QuC e)) ω)).P (QPGhE.tstCls c k) _ = _
  rw [show (QPGhE.Wc T F γ e (sample (crd (QuC e)) ω)) = wpar T F γ (ext (QuC e) ω) from
    (QPGateL.wpar_eq hϑ _).symm]

/-! ## 2. The class step for the filtered run -/

section F3

/-- **The class STEP for the filtered class run at QULk's families, gate depth `gdB`** (the twin of
`QULt.ClsStepB`): at every capped shell of step `j ≥ 1` and every class with the actual local data, the filtered
class clock at `k ≤ j` from the full run's clocks, the filtered class clocks below `k`, `iv` at the clocks `≤ k`,
`mid` below `k`, and (new inputs, both derivable from the others) `locF` at the clocks `≤ k`, `midF` below `k`. -/
def ClsStepF (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1,
      (∀ k' < j + 1, QUGSep.CClockG T.fp (wpar T F γ ω) (F.D L) ω 0 (QULg.Y0F T F γ L ω)
        (QULg.HF F γ L ω j)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      (∀ k' < k, C2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (flC T F γ L ω (key F γ ω L j i) c)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') →
      (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (QULg.ZF T F γ L ω j k')
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) →
      (∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
          (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k'))) →
      (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (flC T F γ L ω (key F γ ω L j i) c) k').Y
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) →
      (∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
        (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
        (Z2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (flC T F γ L ω (key F γ ω L j i) c) k')) →
      C2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (flC T F γ L ω (key F γ ω L j i) c)
        (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
        (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k

variable (P : DisorderLaw) (q : Par)

/-- **The filtered two-run induction at `F3`** (`617 ≤ c_p`): from the class step for the filtered run and
Dan's windows, at every capped shell of step `j ≥ 1` and every class with the actual local data: `iv`, `mid`
(formal runs, Dan's), the filtered class clocks, `locF` (filtered completed class run ↔ class formal run on
`KT2`), `midF` (filtered class state ↔ real formal pass on `KmT2`). -/
theorem t2RunsF_of {γ : ℝ} (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp)
    (hl : ClsStepF (T3 P q) (F3 P q) γ r0 cp) (hrq : QULt.RqT2B (T3 P q) (F3 P q) γ r0 cp)
    (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3 P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3 P q) γ ω L j).aIdx) (hj : 1 ≤ j) (hf : CapFail (F3 P q) γ L ω j i t) (c : T2Class)
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) :
    (∀ k ≤ j + 1, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k)
      (QULg.ZF (T3 P q) (F3 P q) γ L ω j k)
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k)) ∧
    (∀ k < j + 1, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k)
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k))) ∧
    (∀ k < j + 1, C2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k) ∧
    (∀ k ≤ j + 1, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k)
      (R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k).Y
      (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k)) ∧
    (∀ k < j + 1, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j
        (key (F3 P q) γ ω L j i) c k)
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k))
      (Z2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist
        (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k)) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hclF : ∀ k < j + 1, QLShell.AllClos
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (QULg.RF (T3 P q) (F3 P q) γ L ω j k).Y := by
    intro k _
    have hd := QULt.diamF_F3 P q hγ hf k
    have hm : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
    exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
      QULk.pass _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))
  have hfull : ∀ k' < j + 1, QUGSep.CClockG (T3 P q).fp (wpar (T3 P q) (F3 P q) γ ω) ((F3 P q).D L) ω 0
      (QULg.Y0F (T3 P q) (F3 P q) γ L ω) (QULg.HF (F3 P q) γ L ω j)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k' :=
    fun k' hk' => QULg.cClockG_full hL hϑ hτ rfl hf.1 L j k' (Nat.lt_succ_iff.1 hk') (hclF k' hk')
  exact ivmid2F hL hϑ hτ rfl hf.1 (Q := QIv (key (F3 P q) γ ω L j i)) hc.1
    (tst := fun k => QPGhE.tstCls c k)
    (fun k => QULt.KmT2_sub_clip _ _ _ _ L ω j _ c k)
    (fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k) (fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k)
    (fun k _ => QULk.margin _ _ _ _ L _ j k) hclF
    (fun k _ Z' hZ => QPS6eBr.locEq_zeroBad_real_F3 P q hγ hf.1 hc k hZ)
    (fun k hk hlc hiv hmid hloc hmF => hl L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF)
    (hrq L ω j i t hj hf c hc)
    (QULcH0.iv0_T2 hc (QULn.pos_L i) (fun x hx => QULk.KT_mem _ _ _ _ L _ j hx))

/-! ## 3. Non-vacuity: where the filter fixes the class run, Dan's `ClsStepB` gives `ClsStepF` -/

/-- **`ClsStepB` gives `ClsStepF` at every class where the ghost filter fixes the pass states of the unfiltered
class run** (for instance under `QPGhE.IsoClsStmt`, route (A)). So `ClsStepF` is satisfiable wherever route C's
class step and `IsoCls` are; it is not a vacuous hypothesis. -/
theorem clsStepF_of_fix {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} (hB : QULt.ClsStepB T F γ r0 cp)
    (hfix : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
      1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c → ∀ k,
        flC T F γ L ω (key F γ ω L j i) c k
          (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
            (FC.wRunC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (ext (QuC (key F γ ω L j i)) ω) 0
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k)) =
          FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
            (FC.wRunC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
              (ext (QuC (key F γ ω L j i)) ω) 0
              (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
                (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L))
              I1Geom.reg0 c.hist k)) :
    ClsStepF T F γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull hlc hiv hmid _ _
  have hiff := fun k' => cClockGF_iff_of_fix T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L)
    (ext (QuC (key F γ ω L j i)) ω) 0
    (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ)
      (maskFn (Qu (key F γ ω L j i)) c) (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L)) c.hist
    (hfix L ω j i t hj hf c hc)
    (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
    (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k'
  exact (hiff k).2 (hB L ω j i t hj hf c hc k hk hfull (fun k' hk' => (hiff k').1 (hlc k' hk')) hiv hmid)

end F3

end QPS6eIv

/-! ## Generic siblings at F3g Crec -/

namespace QPS6eIv

section QRD3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par)

/-- **The filtered two-run induction at `F3g Crec`** (`617 ≤ c_p`): from the class step for the filtered run and
Dan's windows, at every capped shell of step `j ≥ 1` and every class with the actual local data: `iv`, `mid`
(formal runs, Dan's), the filtered class clocks, `locF` (filtered completed class run ↔ class formal run on
`KT2`), `midF` (filtered class state ↔ real formal pass on `KmT2`). -/
theorem t2RunsF_ofg {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp)
    (hl : ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hrq : QULt.RqT2B (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx) (hj : 1 ≤ j) (hf : CapFail (F3g Crec P q) γ L ω j i t) (c : T2Class)
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) :
    (∀ k ≤ j + 1, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k)
      (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k)
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k)) ∧
    (∀ k < j + 1, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k)
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k))) ∧
    (∀ k < j + 1, C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k) ∧
    (∀ k ≤ j + 1, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k)
      (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).Y
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k)) ∧
    (∀ k < j + 1, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k)
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k))
      (Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k)) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := (QPConstEx.T2ofg_ϑ_one Crec) P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hclF : ∀ k < j + 1, QLShell.AllClos
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (QULg.RF (T3g Crec P q) (F3g Crec P q) γ L ω j k).Y := by
    intro k _
    have hd := QULt.diamF_F3g P q hγ hf k
    have hm : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
    exact QLPass.allClos_of_diam hd (fun x hx y h1 h2 =>
      QULk.pass _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega)))
  have hfull : ∀ k' < j + 1, QUGSep.CClockG (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω) ((F3g Crec P q).D L) ω 0
      (QULg.Y0F (T3g Crec P q) (F3g Crec P q) γ L ω) (QULg.HF (F3g Crec P q) γ L ω j)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k' :=
    fun k' hk' => QULg.cClockG_full hL hϑ hτ rfl hf.1 L j k' (Nat.lt_succ_iff.1 hk') (hclF k' hk')
  exact ivmid2F hL hϑ hτ rfl hf.1 (Q := QIv (key (F3g Crec P q) γ ω L j i)) hc.1
    (tst := fun k => QPGhE.tstCls c k)
    (fun k => QULt.KmT2_sub_clip _ _ _ _ L ω j _ c k)
    (fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k) (fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k)
    (fun k _ => QULk.margin _ _ _ _ L _ j k) hclF
    (fun k _ Z' hZ => QPS6eBr.locEq_zeroBad_real hL QPCI.Iso.iso_const_T hϑ hτ hf.1 hc k hZ)
    (fun k hk hlc hiv hmid hloc hmF => hl L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF)
    (hrq L ω j i t hj hf c hc)
    (QULcH0.iv0_T2 hc (QULn.pos_L i) (fun x hx => QULk.KT_mem _ _ _ _ L _ j hx))

end QRD3g

end QPS6eIv
