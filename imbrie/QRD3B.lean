import imbrie.QRD3R
import imbrie.I1JPass
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.QLRun
import imbrie.QPConstExGeom
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPS6eIvT2
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QULtBox
import imbrie.QUZsStep
import imbrie.QXFinal3

/-! # QRD3B · `QULt.ClsStepB` (the UNFILTERED class step, top field `t2s`): step context and leaves at `F3g Crec`

Log `imbrie/QR_D3B_log.md`.

`QULt.ClsStepB` is `QPS6eIv.ClsStepF` at the identity filter: `QPS6eIv.c2F_id_iff` (`C2F … (fun _ => id) = C2`),
the identity is a `ZeroFilter` (`QPS6eRun.zeroFilter_id`), and every ingredient of `QRD3R` except four F3 wrappers
(`QRD3P.clsPass_of_cp`, `QPD3.passF_C2F`/`hbBF_F3`, `QPS6eBr.locEq_zeroBad_real_F3`, the collar statements) is
generic in the filter. This file replays `QRD3R` at `fl = fun _ => id`, at `F3g Crec`:

* `Ctx` (here: the identity-filter context) is derived from `ClsStepB`'s own hypotheses (`ctx_of_Bg`: `loc` from
  `QPS6eIv.locF` at the identity filter, `midF` = `mid` + the pass relation);
* the leaf Props `LGate`, `LAsg`, `LStepC`, `LGSC` and their proofs (`lGateg`, `lAsgg`, `lStepCg`, `lGSCg`), the zone
  bundle `ZoneAt` (`zone_locg` from `clockZF_locg`/`clockF_locg`) and the `opIn` pair `OpInAt`;
* the pass of clock `k` (`passBg`) from `QPS6eLg.lg_C2F` (gate read at the run's own state, `gateMissg`), `StInv`
  (`QPS6eLgR.stInv_runF_nd`), `AllClos` (`QPS6eLgR.allClos_R2Fg`) and the generic `QPD3.passF_resg`; the clock
  `C2F k` (`step_locg`).

The class strip `ClsStripG` is given for an ARBITRARY filter family (`ZCg`): at `flCf` it is the collar agent's
`QRCL.ClsStrip` word for word, at `flId` it is what `ClsStepB` needs. `ClsStepB` from the class strip alone is
`QRCLF.clsStepB_stripg` (`QRCLFB`).

The declarations are `QRD3R`'s, replayed with `flC` replaced by `fun _ => id`; their docstrings are `QRD3R`'s
("filtered" there reads "identity-filtered", i.e. the unfiltered class run `frun`). The `F3` versions and the
collar-input route (`CollarIn`, `ClsFarPosG`, `ClsEdgeReadsG`, `clsStepB_far(g)`, `t2s_far(g)`) were removed as
unused (now in the attic). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRD3B

open ImbrieModel PX PX.PW PX.RS I1JPass QPRun QLRun I1OpRun I1WRun QPConstEx QXFinal3 QPT2Cat QPT2Cover
  QPT2Code QPRLT2 QUZ PX.FC I1OpStep
open QULt (Z2 KT2 KmT2 KgT2)
open QPS6eIv (R2F Z2F C2F)
open QRD3R (AtCls AsgK)

/-! ## 1. The step context and the leaf Props -/

/-- **The class step context at clock `k`**: exactly the hypotheses of `QPS6eIv.ClsStepF` at `k` (the full
run's clocks, the filtered class clocks below `k`, `iv` at `≤ k`, `mid` below `k`, `locF` at `≤ k`, `midF`
below `k`). -/
def Ctx (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (c : T2Class) (k : ℕ) : Prop :=
  (∀ k' < j + 1, QUGSep.CClockG T.fp (wpar T F γ ω) (F.D L) ω 0 (QULg.Y0F T F γ L ω)
      (QULg.HF F γ L ω j)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') ∧
    (∀ k' < k, C2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
      (fun _ => id)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c) k') ∧
    (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
      (QULg.ZF T F γ L ω j k')
      (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) ∧
    (∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
      (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
      (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k'))) ∧
    (∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
      (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (fun _ => id) k').Y
      (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) ∧
    (∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
      (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
      (Z2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (fun _ => id) k'))

/-- The context restricts to earlier clocks. -/
theorem Ctx.mono {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {c : T2Class} {k k' : ℕ} (h : Ctx T F γ r0 cp L ω j i c k) (hk : k' ≤ k) :
    Ctx T F γ r0 cp L ω j i c k' :=
  ⟨h.1, fun a ha => h.2.1 a (by omega), fun a ha => h.2.2.1 a (by omega),
    fun a ha => h.2.2.2.1 a (by omega), fun a ha => h.2.2.2.2.1 a (by omega),
    fun a ha => h.2.2.2.2.2 a (by omega)⟩

/-- **A per-clock property of the class run inside the step context**, asked at every capped shell, class with
the actual local data, and clock `k ≤ j`. -/
def InCtx (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ)
    (Φ : ∀ (L : ℕ) (ω : Disorder) (j : ℕ), (St F γ ω L j).ord.idx → T2Class → ℕ → Prop) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, Ctx T F γ r0 cp L ω j i c k → Φ L ω j i c k

/-- **Leaf `LGate`** (`ClsGate` in step context): gate one at the records booked in `Km k` on the filtered class
run, from the context (the cores of `runF k` are births of clocks `< k`: `QPS6eLg.miss_of_genF`; box in `Qu e`:
the gate at `zS k'` is one, as `QPD3.gate_one_cls` after its first rewrite; box leaving `Qu e`:
`QPD3.miss_cls`). -/
def LGate (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  InCtx T F γ r0 cp fun L ω j i c k =>
    GateOne (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
      (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (fun _ => id) k)

/-- **Leaf `LAsg`**: QULh's metadata assignment `AsgMR` at `Km k` of the class formal pass state, from the
context and the formal `opIn` below `k` (`QPD3.agree_res` with the formal atom supports of `Z2 k` from the
formal `opIn` below `k`, as in `QPD3.passF_res`; then `QULr.asgMR_of_agreeA` as in `QPD3.cClockGF_clsA`). -/
def LAsg (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  InCtx T F γ r0 cp fun L ω j i c k =>
    (∀ j' < k, QPD3.OpInZ (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist j'))
      (birthsAt c.hist j')) →
    QULh.AsgMR (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
      (birthsAt c.hist k) (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)

/-- **Leaf `LStepC`** (`ClsStepC`'s body from `AsgMR`, no context): `StepZ` at the filtered state `zS k`. -/
def LStepC (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  AtCls F γ fun L ω j i c k => AsgK T F γ r0 cp L ω j i c k →
    StepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (cfg (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).par
        (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (fun _ => id) k).Y.st.k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
      (Z2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (fun _ => id) k)
      (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (fun _ => id) k).F (birthsAt c.hist k)

/-- **Leaf `LGSC`** (`ClsGSC`'s body from `AsgMR`, no context): `GuardSepZ` at `Km k` of the completed filtered
pass state. -/
def LGSC (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  AtCls F γ fun L ω j i c k => AsgK T F γ r0 cp L ω j i c k →
    QUSv.GuardSepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (fun _ => id) k)) (birthsAt c.hist k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)

/-! ## 2. The zone bundle and `opIn` inside the step context -/

/-- The body of `QRD3.ClsZone` at one shell, class and clock. -/
def ZoneAt (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (c : T2Class) (k : ℕ) : Prop :=
  (QUSv.ZInv (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
      (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (fun _ => id) k)).st ∧
    QUSv.GuardSepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (fun _ => id) k)) (birthsAt c.hist k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)) ∧
  (QUSv.ZInv (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
      (gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k)).st ∧
    QUSv.GuardSepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
      (birthsAt c.hist k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k))

/-- The `opIn` pair (completed filtered, formal) at one shell, class and clock. -/
def OpInAt (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (c : T2Class) (k : ℕ) : Prop :=
  QPD3.OpInS T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
      (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (fun _ => id) k) (birthsAt c.hist k) ∧
    QPD3.OpInZ (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
      (birthsAt c.hist k)

/-! ### The class strip for an arbitrary filter family

`fl L ω e c` is the filter of the class run of key `e`, class `c`. At `flCf` (the ghost filter `flC`) `ZCg` and
`ClsStripG` are `QRCov.ZC` and the collar agent's `QRCL.ClsStrip` word for word; at `flId` they are the statements
for the unfiltered class run of `ClsStepB`. The formal half does not depend on `fl`. -/

/-- A filter family: one filter per class sample. -/
abbrev FlFam : Type 1 := ∀ (L : ℕ), Disorder → CD.Key → T2Class → ℕ → GState L → GState L

/-- The ghost filter family of option (e). -/
abbrev flCf (T : T2Par) (F : RuleFam) (γ : ℝ) : FlFam := fun L ω e c => QPS6eIv.flC T F γ L ω e c

/-- The identity filter family (the unfiltered class run). -/
abbrev flId : FlFam := fun L _ _ _ _ => (id : GState L → GState L)

/-- The completed class state after the pass of clock `k`, filter family `fl`. -/
abbrev ZCg (T : T2Par) (F : RuleFam) (γ : ℝ) (fl : FlFam) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (c : T2Class) (k : ℕ) : GState L :=
  wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
    (QPS6eIv.R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
      (fl L ω (key F γ ω L j i) c) k)

/-- **The class strip, filter family `fl`** (the collar agent's `QRCL.ClsStrip` with `ZC` replaced by
`ZCg … fl`). -/
def ClsStripG (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (fl : FlFam) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k →
      (∀ τ : TIx L (birthsAt c.hist k), ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (ZCg T F γ fl L ω j i c k).st.aIdx, AsgAtom (ZCg T F γ fl L ω j i c k) (tB τ) a →
        ¬ ((ZCg T F γ fl L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZCg T F γ fl L ω j i c k) (key F γ ω L j i))
          ((ZCg T F γ fl L ω j i c k).st.atom a).op) ∧
      (∀ τ : TIx L (birthsAt c.hist k), ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
        ∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, AsgAtom (QRCov.ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((clip L (I1VCompose.tS τ) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i))
          ((QRCov.ZF T F γ L ω j i c k).st.atom a).op)

/-! ## Generic siblings at F3g Crec -/

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}
/-- Generic sibling at `F3g Crec` of `clockZF_loc`. -/
theorem clockZF_locg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (_hj : 1 ≤ j)
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (_hk : k < j + 1)
    (hg : GateOne (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
        c.hist (fun _ => id) k))
    (hs : StepZ (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
      (cfg (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).par
        (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
          c.hist (fun _ => id) k).Y.st.k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
          c.hist (fun _ => id) k)
      (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
          c.hist (fun _ => id) k).F (birthsAt c.hist k)) :
    QUZi.ClockZF (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)) ((F3g Crec P q).D L)
      (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 c.hist (fun _ => id)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have hfl : QPS6eRun.ZeroFilter (L := L) (fun _ => (id : GState L → GState L)) :=
    QPS6eRun.zeroFilter_id
  have hL0 : 0 < L := ((St (F3g Crec P q) γ ω L j).ord.entry i).anchor.pos
  have hf' := QUZi.famZ_F3g (Crec := Crec) P q QULq.gdB hcp L (key (F3g Crec P q) γ ω L j i) j (r0 := r0)
    (Dr := fun k => 348 * aT (k + 1)) (fun _ => le_rfl)
  have hn := QRD3.next_clsg P q hγ (cp := cp) (r0 := r0) hf hc k
  rw [he] at hg hs hn ⊢
  exact ⟨QRD3P.passMeta_clsg P q hL hA _ _ _ hfl hL0 k _, (QRD3P.bareF_cls _ _ _ _ _ _ hfl k).1,
    QRD3P.passZ_clsg P q hL hA _ _ _ hfl hf' k, hg, hs, hn⟩

/-- Generic sibling at `F3g Crec` of `clockF_loc`. -/
theorem clockF_locg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hs : StepZ (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
      (cfg (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).par
        (wRunC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)) ((F3g Crec P q).D L)
          (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
          (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
            (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
          I1Geom.reg0 c.hist k).Y.st.k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
          c.hist k))
      (wRunC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)) ((F3g Crec P q).D L)
          (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
          (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
            (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
          I1Geom.reg0 c.hist k).F (birthsAt c.hist k)) :
    QUZi.ClockF (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)) ((F3g Crec P q).D L)
      (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 c.hist
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have hL0 : 0 < L := ((St (F3g Crec P q) γ ω L j).ord.entry i).anchor.pos
  have hp := QRD3P.clsPass_of_cpg P q hγ (r0 := r0) hcp L ω j i t hj hf c hc k hk
  have hn := QRD3.next_clsg P q hγ (cp := cp) (r0 := r0) hf hc k
  rw [he] at hp hs hn ⊢
  exact ⟨QRD3P.formalMeta_Z2g P q hL hA _ _ _ hL0 k _, hp.2, hs, hn⟩

end F3



section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}
/-- Generic sibling at `F3g Crec` of `zone_loc`. -/
theorem zone_locg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (n : ℕ)
    (hZ : ∀ m < n + 1, QUZi.ClockZF (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 c.hist (fun _ => id)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) m)
    (hF : ∀ m < n + 1, QUZi.ClockF (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 c.hist
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) m)
    (hC : ∀ m < n + 1, QUSv.GuardSepZ (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
      (wPassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
        (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
          c.hist (fun _ => id) m)) (birthsAt c.hist m)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c m))
    (hG : ∀ m < n + 1, QUSv.GuardSepZ (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
      (gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
          c.hist m)) (birthsAt c.hist m)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c m)) :
    ZoneAt (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c n := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have hs : c.hist.Pairwise (fun β β' => β.k ≤ β'.k) := by
    rw [he]
    exact QULt.restrict_sorted hA _
  have hS0 := QUSup.startS_fstartY_any (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
    ((F3g Crec P q).n γ) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L
    ((F3g Crec P q).plus L)
  exact QRD3.zone_of_clocks (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
    ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
    c.hist (fun _ => id) rfl
    (QPS6eRun.zeroFilter_id) hS0 (fun c => ⟨_, Partition.single_cell c⟩) rfl hs
    _ _ (n + 1) hZ hF hC hG n (Nat.lt_succ_self n)

end F3



section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- Generic sibling at `F3g Crec` of `lGSC`. -/
theorem lGSCg (hγ : (F3g Crec P q).InRange γ) (r0 cp : ℕ) : LGSC (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t _ hf c hc k _ h
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hfl : QPS6eRun.ZeroFilter (L := L) (fun _ => (id : GState L → GState L)) :=
    QPS6eRun.zeroFilter_id
  have hR := QPD3.reg_res (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hA k
  obtain ⟨e1⟩ := (QULt.sameRoster2 (T := T3g Crec P q) hL hA (QIv (key (F3g Crec P q) γ ω L j i)) (L := L)
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) k).2
  obtain ⟨e2⟩ := QPD3.eP_runF (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (QIv (key (F3g Crec P q) γ ω L j i)) hL hA hfl k
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (QPBX.Hact (F3g Crec P q) γ L ω j) := hc.1
  rw [← he] at hR e1 e2
  exact QUSv.GuardSepZ.of_asgMR (h.rIso (e2.trans e1).symm) hR

/-- Generic sibling at `F3g Crec` of `lStepC`. -/
theorem lStepCg (hγ : (F3g Crec P q).InRange γ) (r0 cp : ℕ) : LStepC (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk h
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hfl : QPS6eRun.ZeroFilter (L := L) (fun _ => (id : GState L → GState L)) :=
    QPS6eRun.zeroFilter_id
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
      (fun _ => id) k))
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
      (fun _ => id) k).st := by
    rw [hzE]
    exact QPS6eLgR.herm_setPend hAz hHB.2
  have hB : BareF (QPS6eIv.zS (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 (FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i)) (QPBX.Hact (F3g Crec P q) γ L ω j))
      (fun _ => id) k).st := by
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
      (fun _ => id)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hmF : LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k'))
      (Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
        (fun _ => id) k'))
    {b : PP.Iv × PP.Iv × PP.Iv} (hb : b ∈ birthsAt c.hist k') (hB : (clip L b.2.1).Nonempty)
    (hbox : (I1WRun.boxS (F3g Crec P q).bp ((F3g Crec P q).Pr γ ω) 0 L (k' + 1) b.2.2).sites ⊆
      Qu (key (F3g Crec P q) γ ω L j i)) :
    (birthGate (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
        (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
        (Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
          (fun _ => id) k') b).1 = 1 := by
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
      (fun _ => id) k').st.k = k' + 1 := by
    have h := QPS6eIv.runF_clock (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 c.hist (fl := fun _ => id)
      (fun _ _ => rfl) k'
    show (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
      (fun _ => id) k').Y.st.k = k' + 1
    rw [h]
    show 1 + k' = k' + 1
    omega
  exact QPD3.gapOK_cls hL hϑ hτ hu hc hb hbox hZk hlam

/-- Generic sibling at `F3g Crec` of `gateMiss`. -/
theorem gateMissg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hx : Ctx (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k) :
    ∀ k' < k, ∀ b ∈ birthsAt c.hist k',
      (birthGate (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
        (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
        (Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (fun _ => id) k') b).1 ≠ 1 →
      Disjoint (clip L b.2.1)
        (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k) := by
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

/-- Generic sibling at `F3g Crec` of `lGate`. -/
theorem lGateg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481) :
    LGate (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hx
  refine QUZ.gateOne_of_miss (Kg := KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
    (key (F3g Crec P q) γ ω L j i) c k) ?_ (QULk.KmT_sub_KgT _ _ _ _ L _ j k)
  exact QPS6eLg.miss_of_genF _ _ _ _ _ _ _ _ _ k _ (gateMissg P q hγ hcp' hr0 hf hc hk hx)

end F3



section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- Generic sibling at `F3g Crec` of `passB`. -/
theorem passBg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hx : Ctx (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k)
    (hop : ∀ n ≤ k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c n) :
    QPLR.PassC (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (fun _ => id) k)
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k) := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have hfl : QPS6eRun.ZeroFilter (L := L) (fun _ => id) := QPS6eRun.zeroFilter_id
  have hcl := fun j' (hj' : j' ≤ k) => QPD3.clockLocNDS_R2Fg P q hγ hf hc hfl j' (hop j' hj').1
  have hst := QPS6eLgR.stInv_runF_nd hfl rfl
    (PX.SJ.withRq_valid (F3g Crec P q).bp ((F3g Crec P q).P γ) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 hL.valid).ε_pos.le
    (QUSup.startS_fstartY_any _ _ _ _ _ _ _) (fun c => ⟨c, Partition.single_cell c⟩) rfl
    (I1VAlong.FBf_of_gates_one _ _ fun _ => rfl) k (fun j' hj' => hcl j' hj'.le) (hcl k le_rfl).reg
    (hcl k le_rfl).gcell (QPS6eLgR.facts_R2Fg P q hγ hf hc hfl k).1
  have hlg := QPS6eLg.lg_C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
    (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (fun _ => id)
    (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
    (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k
    (QULk.KmT_sub_KgT _ _ _ _ L _ j k) hst (gateMissg P q hγ hcp' hr0 hf hc hk hx)
    (QPS6eLgR.allClos_R2Fg P q hγ hcp hf hc hfl k)
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have hp : 617 * aT (k + 1) ≤ QULd.pF cp k := Nat.mul_le_mul_right _ hcp
  have hreach : ∀ x ∈ KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k,
      ∀ y : Fin L, y.val ≤ x.val + 617 * aT (k + 1) → x.val ≤ y.val + 617 * aT (k + 1) →
      y ∈ KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k :=
    fun x hx y h1 h2 => QULk.reachMargin _ _ _ _ L _ j k x hx y (h1.trans (by omega)) (h2.trans (by omega))
  have hop' := fun j' (hj' : j' < k) => (hop j' hj'.le).1
  have hopF := fun j' (hj' : j' < k) => (hop j' hj'.le).2
  rw [he] at hop' hopF hlg ⊢
  exact QPD3.passF_resg P q hL hA _ _ _ hfl k (QULk.KgT_sub_KT _ _ _ _ L _ j k) hreach hop' hopF hlg

/-- Generic sibling at `F3g Crec` of `step_loc`. -/
theorem step_locg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hx : Ctx (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k)
    (hop : ∀ n ≤ k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c n) :
    C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
      c.hist (fun _ => id)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k := by
  -- the pass at `k`
  have hpass := passBg P q hγ (by omega) hcp' hr0 hf hc hk hx hop
  obtain ⟨hfull, hlc, hiv, hmid, hloc, hmF⟩ := hx
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  -- `mid` at `k`
  have hrq := QULt.rqT2B_F3g P q hγ (by omega) hcp' hr0 L ω j i t hj hf c hc k hk
  have hmK := QULk.KmT_sub_KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L (key (F3g Crec P q) γ ω L j i) j k
  have midk : LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k)) :=
    QULi.midStep (QULi.sameMeta_Pr (F3g Crec P q) γ ω _) hmK (hfull k hk).pass.nearF hpass.nearF
      ⟨QULi.sameVal_Pr (F3g Crec P q) γ ω _, QULt.osupF hL hϑ hτ hf.1 L j k hkj, (hfull k hk).pass.val.asup',
        hpass.val.asup', (hfull k hk).pass.val.clos', hpass.val.clos', hrq⟩ (hiv k le_rfl)
  -- `midF` at `k`
  have h1 := QPLR.locEq_trans midk (QLRun.LocEq.symm (QPLR.passLoc hmK hpass (hloc k le_rfl)))
  -- `midF` at `k` is `h1` itself (the identity filter)
  have hm := QPLR.locEq_trans (QLRun.LocEq.symm midk) h1
  -- `ClsInAF` at `k` (`QPD3.clsInBAF_F3g`'s proof)
  have hin : QPD3.ClsInAF (T3g Crec P q) (F3g Crec P q) γ L ω j (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (fun _ => id)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k :=
    ⟨QPD3.agree_resg P q hγ hcp' hr0 hf.1 c hc.1 hkj (hfull k hk).pass.val.asup' hpass.val.asup' (hiv k le_rfl),
      QPD3.reachAtom_resg P q hγ hcp hf.1 c _ _ hc.1 k,
      QPD3.outF_eqg P q hL hA _ _ _ hc.1 k (fun j' hj' => (hop j' (by omega)).2) _,
      QPD3.outC_eqg P q hL hA _ _ _ hc.1 (QPS6eRun.zeroFilter_id) k
        (fun j' hj' => (hop j' hj').1) _⟩
  exact QPD3.cClockGF_clsA hL hϑ hτ rfl hf.1 hc.1 hk (QPS6eRun.zeroFilter_id)
    hpass hm hin




/-- Generic sibling at `F3g Crec` of `loc_of_B`. -/
theorem loc_of_Bg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (_hk : k < j + 1)
    (hlc : ∀ k' < k, C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (fun _ => id)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k') :
    ∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k')
      (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (fun _ => id) k').Y
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k') := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have hsep : QUGSep.SepList c.hist := by rw [he]; exact QULt.restrict_sep hA _
  have hs : c.hist.Pairwise (fun β β' => β.k ≤ β'.k) := by rw [he]; exact QULt.restrict_sorted hA _
  have hBS : ∀ β ∈ c.hist, β.B.Sub β.S := by
    rw [he]; exact fun β hβ => (hA.recs β (QULt.mem_of_restrict hβ)).BS
  have hCB : ∀ β ∈ c.hist, β.C.Sub β.B ∧ β.B.Sub β.S := by
    rw [he]
    exact fun β hβ => ⟨(hA.recs β (QULt.mem_of_restrict hβ)).CB, (hA.recs β (QULt.mem_of_restrict hβ)).BS⟩
  have hlen : ∀ k', ∀ β ∈ c.hist, β.k = k' → β.S.len ≤ QUGSep.gk (F3g Crec P q).par β.k := by
    rw [he]; exact fun _ β hβ _ => (hA.recs β (QULt.mem_of_restrict hβ)).glen
  have hd : ∀ k', (FH.fRegFrom (FH.FPar.ofReg (F3g Crec P q).par).a FH.CC.empty c.hist (k' + 1)).cells.Pairwise
      (fun c c' => ¬ c.Meets c') := by
    rw [he]; exact fun k' => QULt.cells_cls hA _ (k' + 1)
  have hk0 : (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L
      ((F3g Crec P q).plus L)).st.k = 1 := rfl
  exact QPS6eIv.locF (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)) ((F3g Crec P q).D L)
    (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
    (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
    I1Geom.reg0 c.hist (fun _ _ => rfl) hk0 hs hCB
    (fun k => QULk.KmT_sub_KT _ _ _ _ L _ j k) (fun k => QULk.KT_succ_sub_KmT _ _ _ _ L _ j k)
    (fun k' hk' => (hlc k' hk').pass) (fun k' hk' => (hlc k' hk').interC) (fun k' hk' => (hlc k' hk').interF)
    (fun k' hk' => (hlc k' hk').toStepSt2R hsep hs hBS (hd k') (fun β hβ h => hlen k' β hβ h)
      (QULk.margin _ _ _ _ L _ j k'))
    (fun k' _ => LocEq.refl _ _)

/-- Generic sibling at `F3g Crec` of `ctx_of_B`. -/
theorem ctx_of_Bg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hfull : ∀ k' < j + 1, QUGSep.CClockG (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ ω) ((F3g Crec P q).D L) ω 0
      (QULg.Y0F (T3g Crec P q) (F3g Crec P q) γ L ω) (QULg.HF (F3g Crec P q) γ L ω j)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hlc : ∀ k' < k, QULt.C2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k')
    (hiv : ∀ k' ≤ k, LocEq (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k')
      (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k')
      (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k'))
    (hmid : ∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j
        (key (F3g Crec P q) γ ω L j i) c k')
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ ω).P (QULg.ZF (T3g Crec P q) (F3g Crec P q) γ L ω j k'))
      (I1JPass.gpassF (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
        (Z2 (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist k'))) :
    Ctx (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k := by
  have hlcF : ∀ k' < k, C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (fun _ => id)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k' :=
    fun k' hk' => (QPS6eIv.c2F_id_iff (T3g Crec P q) (F3g Crec P q) γ L _ _ _ _ _ k').2 (hlc k' hk')
  have hloc := loc_of_Bg P q hγ hf hc hk hlcF
  refine ⟨hfull, hlcF, hiv, hmid, hloc, fun k' hk' => ?_⟩
  exact QPLR.locEq_trans (hmid k' hk') (QLRun.LocEq.symm (QPLR.passLoc
    (QULk.KmT_sub_KT r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L (key (F3g Crec P q) γ ω L j i) j k')
    (hlcF k' hk').pass (hloc k' hk'.le)))

end F3

end QRD3B

