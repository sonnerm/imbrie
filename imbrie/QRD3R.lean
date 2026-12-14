import imbrie.I1JPass
import imbrie.I1OpRun
import imbrie.QLRun
import imbrie.QPConstExGeom
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPS6eIvF3
import imbrie.QPS6eIvT2
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Code
import imbrie.QPT2Cover
import imbrie.QRCC0
import imbrie.QRCovFar
import imbrie.QRD3PZone
import imbrie.QULtBox
import imbrie.QULtIv
import imbrie.QUZp2Pass
import imbrie.QUZsStep
import imbrie.QXFinal3

/-! # QRD3R · D3 (`QRD3P.ClsRest`) from the class STEP context: the "class `ivmidZ`" is `ivmid2F` itself

Log `imbrie/QR_D3R_log.md`, work order `imbrie/QR_D3R_workorder.md`.

`ClsRest` (and `ClsZone`) are GLOBAL per-clock statements about the filtered class run. Every component at clock
`k` reads data of the run at the clocks `≤ k` that exist in Lean only inside the class induction (`C2F` below
`k`, `iv`, `mid`, `loc`, `midF`). That induction already exists: `QPS6eIv.ivmid2F` (used by `t2RunsF_of`) runs it
with `ClsStepF` as its step. So the "class `ivmidZ`" of the roadmap is not needed: inside the STEP at `k` the
step's own hypotheses (`Ctx`, below) supply all of it, and

* `opIn_loc`: the completed and formal `opIn` at every clock `≤ k`, inside the step context, from the leaf
  Props (strong induction on the clock; `QRD3.zone_of_clocks` at `N = k' + 1`; the collar clause);
* `step_loc`: `C2F k` inside the step context (`QPD3.clsStepF_of_D3`'s proof with the global `opIn` replaced by
  `opIn_loc`);
* **`clsStepF_R`**: `ClsStepF` at `F3` from the leaves and `CollarIn` (no `ClsZone`, no `ClsRest`);
* **`clsStepF_far_4000`**: the same with the collar clause from `ClsCollar0` (proved) and the FAR form
  `QRCov.ClsFarPos` at clocks `≥ 1` (whose consumer `clsCollarPos_of_far` needed the global `ClsZone`; here
  the zone is the local one, so there is no circle);
* **`clsRest_R`**, **`clsZone_R`**: the global `ClsRest` / `ClsZone` as typed, from the leaves and `ClsStepF`
  (through `t2RunsF_of`).

Leaf Props (all in step-context form, frozen; see the work order): `LGate`, `LAsg`, `LStepC`, `LStepF`, `LGSC`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRD3R

open ImbrieModel PX PX.RS PX.FC I1JPass I1OpRun QPRun QLRun QPConstEx QXFinal3
  QPT2Cat QPT2Cover QPT2Code QPRLT2 QUZ
open QULt (Z2 KT2 KmT2 KgT2)
open QPS6eIv (R2F Z2F C2F flC)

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
      (flC T F γ L ω (key F γ ω L j i) c)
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
        (flC T F γ L ω (key F γ ω L j i) c) k').Y
      (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k')) ∧
    (∀ k' < k, LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k')
      (I1JPass.gpassF (wpar T F γ ω).P (QULg.ZF T F γ L ω j k'))
      (Z2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
        (flC T F γ L ω (key F γ ω L j i) c) k'))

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
        (flC T F γ L ω (key F γ ω L j i) c) k)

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

/-- The `AsgMR` premise of the three transfer leaves (class formal pass state at `Km k`). -/
abbrev AsgK (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (c : T2Class) (k : ℕ) : Prop :=
  QULh.AsgMR (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
    (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
    (birthsAt c.hist k) (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)

/-- **A per-clock property of the class run** at every capped shell, class with the actual local data and clock
`k ≤ j` (no context). -/
def AtCls (F : RuleFam) (γ : ℝ)
    (Φ : ∀ (L : ℕ) (ω : Disorder) (j : ℕ), (St F γ ω L j).ord.idx → T2Class → ℕ → Prop) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, Φ L ω j i c k

/-- **Leaf `LStepC`** (`ClsStepC`'s body from `AsgMR`, no context): `StepZ` at the filtered state `zS k`. -/
def LStepC (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  AtCls F γ fun L ω j i c k => AsgK T F γ r0 cp L ω j i c k →
    StepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (cfg (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).par
        (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (flC T F γ L ω (key F γ ω L j i) c) k).Y.st.k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
      (Z2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (flC T F γ L ω (key F γ ω L j i) c) k)
      (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (flC T F γ L ω (key F γ ω L j i) c) k).F (birthsAt c.hist k)

/-- **Leaf `LStepF`** (`ClsStepFm`'s body from `AsgMR`, no context): `StepZ` at the class formal pass state. -/
def LStepF (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  AtCls F γ fun L ω j i c k => AsgK T F γ r0 cp L ω j i c k →
    StepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (cfg (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).par
        (wRunC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L) (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ) (maskFn (Qu (key F γ ω L j i)) c)
            (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L)) I1Geom.reg0 c.hist k).Y.st.k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
      (gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
      (wRunC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)) (F.D L) (ext (QuC (key F γ ω L j i)) ω) 0
          (FC.fstartY (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (F.n γ) (maskFn (Qu (key F γ ω L j i)) c)
            (ext (QuC (key F γ ω L j i)) ω) 0 L (F.plus L)) I1Geom.reg0 c.hist k).F (birthsAt c.hist k)

/-- **Leaf `LGSC`** (`ClsGSC`'s body from `AsgMR`, no context): `GuardSepZ` at `Km k` of the completed filtered
pass state. -/
def LGSC (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  AtCls F γ fun L ω j i c k => AsgK T F γ r0 cp L ω j i c k →
    QUSv.GuardSepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (flC T F γ L ω (key F γ ω L j i) c) k)) (birthsAt c.hist k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)

/-- **Leaf `LGSF`** (`ClsGSF`'s body from `AsgMR`, no context): `GuardSepZ` at `Km k` of the class formal pass
state (`QUSv.GuardSepZ.of_asgMR` with the class register clause `QPD3.reg_res`). -/
def LGSF (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  AtCls F γ fun L ω j i c k => AsgK T F γ r0 cp L ω j i c k →
    QUSv.GuardSepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
      (birthsAt c.hist k) (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)

/-! ## 2. The per-clock zone hypotheses inside the step context -/

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **`ClockZF` of the filtered class run at clock `k`** from its gate and step (the pass zone at `833 ≤ c_p`,
`pm`, `bare`, `next` are `QRD3P`'s / `QRD3`'s). -/
theorem clockZF_loc (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hg : GateOne (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c)
        c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k))
    (hs : StepZ (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
      (cfg (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).par
        (R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c)
          c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k).Y.st.k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (Z2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c)
          c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k)
      (R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c)
          c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) k).F (birthsAt c.hist k)) :
    QUZi.ClockZF (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)) ((F3 P q).D L)
      (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P ((F3 P q).n γ)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L ((F3 P q).plus L))
      I1Geom.reg0 c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have hfl : QPS6eRun.ZeroFilter (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) :=
    QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)
  have hL0 : 0 < L := ((St (F3 P q) γ ω L j).ord.entry i).anchor.pos
  have hp := QRD3P.clsPass_of_cp P q hγ (r0 := r0) hcp L ω j i t hj hf c hc k hk
  have hn := QRD3.next_cls P q hγ (cp := cp) (r0 := r0) hf hc k
  rw [he] at hp hg hs hn ⊢
  exact ⟨QRD3P.passMeta_cls P q hL hA _ _ _ hfl hL0 k _, (QRD3P.bareF_cls _ _ _ _ _ _ hfl k).1, hp.1, hg, hs, hn⟩

/-- **`ClockF` of the class formal run at clock `k`** from its step. -/
theorem clockF_loc (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hs : StepZ (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
      (cfg (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).par
        (wRunC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)) ((F3 P q).D L)
          (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
          (FC.fstartY (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P ((F3 P q).n γ)
            (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L ((F3 P q).plus L))
          I1Geom.reg0 c.hist k).Y.st.k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c)
          c.hist k))
      (wRunC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)) ((F3 P q).D L)
          (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
          (FC.fstartY (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P ((F3 P q).n γ)
            (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L ((F3 P q).plus L))
          I1Geom.reg0 c.hist k).F (birthsAt c.hist k)) :
    QUZi.ClockF (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)) ((F3 P q).D L)
      (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P ((F3 P q).n γ)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L ((F3 P q).plus L))
      I1Geom.reg0 c.hist
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have hL0 : 0 < L := ((St (F3 P q) γ ω L j).ord.entry i).anchor.pos
  have hp := QRD3P.clsPass_of_cp P q hγ (r0 := r0) hcp L ω j i t hj hf c hc k hk
  have hn := QRD3.next_cls P q hγ (cp := cp) (r0 := r0) hf hc k
  rw [he] at hp hs hn ⊢
  exact ⟨QRD3P.formalMeta_Z2 P q hL hA _ _ _ hL0 k _, hp.2, hs, hn⟩

end F3

/-! ## 3. The zone bundle and `opIn` inside the step context -/

/-- The body of `QRD3.ClsZone` at one shell, class and clock. -/
def ZoneAt (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (c : T2Class) (k : ℕ) : Prop :=
  (QUSv.ZInv (KmT2 r0 (QULd.pF cp) (QUGSep.gk F.par) QULq.gdB L ω j (key F γ ω L j i) c k)
      (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (flC T F γ L ω (key F γ ω L j i) c) k)).st ∧
    QUSv.GuardSepZ (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
        (R2F T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist
          (flC T F γ L ω (key F γ ω L j i) c) k)) (birthsAt c.hist k)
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
        (flC T F γ L ω (key F γ ω L j i) c) k) (birthsAt c.hist k) ∧
    QPD3.OpInZ (I1JPass.gpassF (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
      (Z2 T F γ L (ext (QuC (key F γ ω L j i)) ω) (maskFn (Qu (key F γ ω L j i)) c) c.hist k))
      (birthsAt c.hist k)

/-- **The collar clause at one clock, given the zone bundle there** (the input shape of both collar routes:
`QRD3.ClsCollar` ignores the zone, the far form `QRCov.ClsFarPos` intersects with it). -/
def CollarIn (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) : Prop :=
  AtCls F γ fun L ω j i c k => ZoneAt T F γ r0 cp L ω j i c k → OpInAt T F γ L ω j i c k

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- `CollarIn` from the collar clause at clock `0` (proved, `QRCC0.clsCollar0_F3`) and the far form at the clocks
`≥ 1` (`QRCov.ClsFarPos`), with the LOCAL zone (no global `ClsZone`). -/
theorem collarIn_of_far {T : T2Par} {F : RuleFam} {γ : ℝ} {r0 cp : ℕ} (h0 : QRColP.ClsCollar0 T F γ r0 cp)
    (hfar : QRCov.ClsFarPos T F γ r0 cp) : CollarIn T F γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hz
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact ⟨QRD3.opInS_of_zone_collar hz.1.1 hz.1.2 (h0 L ω j i t hj hf c hc).1,
      QRD3.opInZ_of_zone_collar hz.2.1 hz.2.2 (h0 L ω j i t hj hf c hc).2⟩
  · obtain ⟨f1, f2⟩ := hfar L ω j i t hj hf c hc k hk hk1
    refine ⟨QRD3.opInS_of_zone_collar hz.1.1 hz.1.2 fun τ hτ a ha hnt => ?_,
      QRD3.opInZ_of_zone_collar hz.2.1 hz.2.2 fun τ hτ a ha hnt => ?_⟩
    · exact QRCov.supp_of_compl (QUZi.opIn_zone_out hz.1.1 hz.1.2 τ a ha) (f1 τ hτ a ha hnt)
    · exact QRCov.supp_of_compl (QUZi.opIn_zone_out hz.2.1 hz.2.2 τ a ha) (f2 τ hτ a ha hnt)

/-- **The zone bundle at clock `n`** from the per-clock hypotheses at the clocks `≤ n` (`QRD3.zone_of_clocks`
at `N = n + 1`). -/
theorem zone_loc (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx}
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) (n : ℕ)
    (hZ : ∀ m < n + 1, QUZi.ClockZF (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
      ((F3 P q).D L) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P ((F3 P q).n γ)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L ((F3 P q).plus L))
      I1Geom.reg0 c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) m)
    (hF : ∀ m < n + 1, QUZi.ClockF (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
      ((F3 P q).D L) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P ((F3 P q).n γ)
        (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L ((F3 P q).plus L))
      I1Geom.reg0 c.hist
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) m)
    (hC : ∀ m < n + 1, QUSv.GuardSepZ (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
      (wPassC (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
        (R2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c)
          c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) m)) (birthsAt c.hist m)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c m))
    (hG : ∀ m < n + 1, QUSv.GuardSepZ (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
      (gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c)
          c.hist m)) (birthsAt c.hist m)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c m)) :
    ZoneAt (T3 P q) (F3 P q) γ r0 cp L ω j i c n := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3 P q) γ ω L j i))
      (FC.rHY (F3 P q).bp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) ω 0 ((F3 P q).plus L)
        ((F3 P q).D L) j) := hc.1
  have hs : c.hist.Pairwise (fun β β' => β.k ≤ β'.k) := by
    rw [he]
    exact QULt.restrict_sorted hA _
  have hS0 := QUSup.startS_fstartY_any (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
    ((F3 P q).n γ) (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L
    ((F3 P q).plus L)
  exact QRD3.zone_of_clocks (T3 P q).fp (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω))
    ((F3 P q).D L) (ext (QuC (key (F3 P q) γ ω L j i)) ω)
    (FC.fstartY (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P ((F3 P q).n γ)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) (ext (QuC (key (F3 P q) γ ω L j i)) ω) 0 L ((F3 P q).plus L))
    c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c) rfl
    (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) hS0 (fun c => ⟨_, Partition.single_cell c⟩) rfl hs
    _ _ (n + 1) hZ hF hC hG n (Nat.lt_succ_self n)

/-- **`opIn` (completed filtered and formal) at every clock `≤ k`, inside the step context at `k`**, from the
leaves and the collar input (strong induction on the clock: `LAsg` at `m` reads the formal `opIn` below `m`). -/
theorem opIn_loc (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hG : LGate (T3 P q) (F3 P q) γ r0 cp) (hA : LAsg (T3 P q) (F3 P q) γ r0 cp)
    (hSC : LStepC (T3 P q) (F3 P q) γ r0 cp) (hSF : LStepF (T3 P q) (F3 P q) γ r0 cp)
    (hGC : LGSC (T3 P q) (F3 P q) γ r0 cp) (hGF : LGSF (T3 P q) (F3 P q) γ r0 cp)
    (hcol : CollarIn (T3 P q) (F3 P q) γ r0 cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hx : Ctx (T3 P q) (F3 P q) γ r0 cp L ω j i c k) :
    ∀ n ≤ k, OpInAt (T3 P q) (F3 P q) γ L ω j i c n := by
  -- the zone at `n ≤ k` from the formal `opIn` below `n`
  have hzone : ∀ n ≤ k, (∀ m < n, OpInAt (T3 P q) (F3 P q) γ L ω j i c m) →
      ZoneAt (T3 P q) (F3 P q) γ r0 cp L ω j i c n := by
    intro n hn hop
    have hasg : ∀ m < n + 1, AsgK (T3 P q) (F3 P q) γ r0 cp L ω j i c m := fun m hm =>
      hA L ω j i t hj hf c hc m (by omega) (hx.mono (by omega)) (fun m' hm' => (hop m' (by omega)).2)
    exact zone_loc P q hγ hf hc n
      (fun m hm => clockZF_loc P q hγ hcp hj hf hc (by omega)
        (hG L ω j i t hj hf c hc m (by omega) (hx.mono (by omega)))
        (hSC L ω j i t hj hf c hc m (by omega) (hasg m hm)))
      (fun m hm => clockF_loc P q hγ hcp hj hf hc (by omega) (hSF L ω j i t hj hf c hc m (by omega) (hasg m hm)))
      (fun m hm => hGC L ω j i t hj hf c hc m (by omega) (hasg m hm))
      (fun m hm => hGF L ω j i t hj hf c hc m (by omega) (hasg m hm))
  have key : ∀ n, n ≤ k + 1 → ∀ m < n, OpInAt (T3 P q) (F3 P q) γ L ω j i c m := by
    intro n
    induction n with
    | zero => intro _ m hm; omega
    | succ n ih =>
      intro hn m hm
      rcases Nat.lt_or_ge m n with h | h
      · exact ih (by omega) m h
      · obtain rfl : m = n := by omega
        exact hcol L ω j i t hj hf c hc m (by omega) (hzone m (by omega) (ih (by omega)))
  exact fun n hn => key (k + 1) le_rfl n (by omega)

end F3

/-! ## 4. The class step from the leaves, and `ClsStepF` -/

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **`C2F k` inside the step context from `opIn` at the clocks `≤ k`** (`QPD3.clsStepF_of_D3` with
`QPD3.clsInBAF_F3` inlined, the global `OpInCls`/`OpInFCls` replaced by their values at the clocks `≤ k`;
`hb'` is `QPD3.hbBF_F3`). -/
theorem step_loc (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hx : Ctx (T3 P q) (F3 P q) γ r0 cp L ω j i c k)
    (hop : ∀ n ≤ k, OpInAt (T3 P q) (F3 P q) γ L ω j i c n) :
    C2F (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω) (maskFn (Qu (key (F3 P q) γ ω L j i)) c)
      c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k := by
  obtain ⟨hfull, hlc, hiv, hmid, hloc, hmF⟩ := hx
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2of_ϑ_one P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  -- the pass at `k`
  have hpass := QPD3.passF_C2F P q hγ (by omega) hf hc k (fun j' hj' => (hop j' hj').1)
    (fun j' hj' => (hop j' (by omega)).2)
    (QPD3.hbBF_F3 P q hγ hcp' hr0 L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF) hlc
    (fun k' hk' => hloc k' hk'.le) hmid
  -- `mid` at `k`
  have hrq := QULt.rqT2B_F3 P q hγ (by omega) hcp' hr0 L ω j i t hj hf c hc k hk
  have hmK := QULk.KmT_sub_KT r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L (key (F3 P q) γ ω L j i) j k
  have midk : LocEq (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c k)
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ ω).P (QULg.ZF (T3 P q) (F3 P q) γ L ω j k))
      (I1JPass.gpassF (wpar (T3 P q) (F3 P q) γ (ext (QuC (key (F3 P q) γ ω L j i)) ω)).P
        (Z2 (T3 P q) (F3 P q) γ L (ext (QuC (key (F3 P q) γ ω L j i)) ω)
          (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist k)) :=
    QULi.midStep (QULi.sameMeta_Pr (F3 P q) γ ω _) hmK (hfull k hk).pass.nearF hpass.nearF
      ⟨QULi.sameVal_Pr (F3 P q) γ ω _, QULt.osupF hL hϑ hτ hf.1 L j k hkj, (hfull k hk).pass.val.asup',
        hpass.val.asup', (hfull k hk).pass.val.clos', hpass.val.clos', hrq⟩ (hiv k le_rfl)
  -- `midF` at `k`
  have h1 := QPLR.locEq_trans midk (QLRun.LocEq.symm (QPLR.passLoc hmK hpass (hloc k le_rfl)))
  have midFk := QPS6eBr.locEq_zeroBad_real_F3 P q hγ (ω' := ext (QuC (key (F3 P q) γ ω L j i)) ω) hf.1 hc k h1
  have hm := QPLR.locEq_trans (QLRun.LocEq.symm midk) midFk
  -- `ClsInAF` at `k` (`QPD3.clsInBAF_F3`'s proof)
  have hin : QPD3.ClsInAF (T3 P q) (F3 P q) γ L ω j (ext (QuC (key (F3 P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3 P q) γ ω L j i)) c) c.hist (flC (T3 P q) (F3 P q) γ L ω (key (F3 P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c)
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3 P q).par) QULq.gdB L ω j (key (F3 P q) γ ω L j i) c) k :=
    ⟨QPD3.agree_res P q hγ hcp' hr0 hf.1 c hc.1 hkj (hfull k hk).pass.val.asup' hpass.val.asup' (hiv k le_rfl),
      QPD3.reachAtom_res P q hγ hcp hf.1 c _ _ hc.1 k,
      QPD3.outF_eq P q hL hA _ _ _ hc.1 k (fun j' hj' => (hop j' (by omega)).2) _,
      QPD3.outC_eq P q hL hA _ _ _ hc.1 (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) k
        (fun j' hj' => (hop j' hj').1) _⟩
  exact QPD3.cClockGF_clsA hL hϑ hτ rfl hf.1 hc.1 hk (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k))
    hpass hm hin

/-- **`ClsStepF` at `F3` from the leaves and the collar input** (`833 ≤ c_p ≤ 4000`, `r0 ≤ 481`). No `ClsZone`,
no `ClsRest`, no `OpInCls`: the step's own context replaces the class `ivmidZ`. -/
theorem clsStepF_R (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hG : LGate (T3 P q) (F3 P q) γ r0 cp) (hA : LAsg (T3 P q) (F3 P q) γ r0 cp)
    (hSC : LStepC (T3 P q) (F3 P q) γ r0 cp) (hSF : LStepF (T3 P q) (F3 P q) γ r0 cp)
    (hGC : LGSC (T3 P q) (F3 P q) γ r0 cp) (hGF : LGSF (T3 P q) (F3 P q) γ r0 cp)
    (hcol : CollarIn (T3 P q) (F3 P q) γ r0 cp) : QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF
  have hx : Ctx (T3 P q) (F3 P q) γ r0 cp L ω j i c k := ⟨hfull, hlc, hiv, hmid, hloc, hmF⟩
  exact step_loc P q hγ (by omega) hcp' hr0 hj hf hc hk hx
    (opIn_loc P q hγ hcp hG hA hSC hSF hGC hGF hcol hj hf hc hk hx)

end F3

/-! ## 5. The global `ClsRest` and `ClsZone` as typed -/

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- **The step context holds at every clock `k ≤ j`** once `ClsStepF` holds (`QPS6eIv.t2RunsF_of` and the full
run's clocks `QULg.cClockG_full`, as in `t2RunsF_of`'s proof). -/
theorem ctx_all (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hl : QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ r0 cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3 P q) γ ω L j).ord.idx} {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1) :
    Ctx (T3 P q) (F3 P q) γ r0 cp L ω j i c k := by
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
  obtain ⟨hiv, hmid, hlc, hloc, hmF⟩ := QPS6eIv.t2RunsF_of P q hγ hcp hl
    (QULt.rqT2B_F3 P q hγ (by omega) hcp' hr0) L ω j i t hj hf c hc
  exact ⟨hfull, fun k' hk' => hlc k' (by omega), fun k' hk' => hiv k' (by omega),
    fun k' hk' => hmid k' (by omega), fun k' hk' => hloc k' (by omega), fun k' hk' => hmF k' (by omega)⟩

/-- **`QRD3P.ClsRest` at `F3` as typed** (`833 ≤ c_p ≤ 4000`, `r0 ≤ 481`), from the leaves and the collar
input (through `clsStepF_R` and `ctx_all`). -/
theorem clsRest_R (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hG : LGate (T3 P q) (F3 P q) γ r0 cp) (hA : LAsg (T3 P q) (F3 P q) γ r0 cp)
    (hSC : LStepC (T3 P q) (F3 P q) γ r0 cp) (hSF : LStepF (T3 P q) (F3 P q) γ r0 cp)
    (hGC : LGSC (T3 P q) (F3 P q) γ r0 cp) (hGF : LGSF (T3 P q) (F3 P q) γ r0 cp)
    (hcol : CollarIn (T3 P q) (F3 P q) γ r0 cp) : QRD3P.ClsRest (T3 P q) (F3 P q) γ r0 cp := by
  have hl := clsStepF_R P q hγ hcp hcp' hr0 hG hA hSC hSF hGC hGF hcol
  have hx := fun {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St (F3 P q) γ ω L j).ord.idx}
    {t : ShellIx (St (F3 P q) γ ω L j).aIdx} (hj : 1 ≤ j) (hf : CapFail (F3 P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1) =>
    ctx_all P q hγ (by omega) hcp' hr0 hl hj hf hc hk
  have hasg : AtCls (F3 P q) γ (AsgK (T3 P q) (F3 P q) γ r0 cp) := by
    intro L ω j i t hj hf c hc k hk
    have hop := opIn_loc P q hγ hcp hG hA hSC hSF hGC hGF hcol hj hf hc hk (hx hj hf hc hk)
    exact hA L ω j i t hj hf c hc k hk (hx hj hf hc hk) (fun m hm => (hop m hm.le).2)
  refine ⟨fun L ω j i t hj hf c hc k hk => hG L ω j i t hj hf c hc k hk (hx hj hf hc hk),
    fun L ω j i t hj hf c hc k hk => hSC L ω j i t hj hf c hc k hk (hasg L ω j i t hj hf c hc k hk),
    fun L ω j i t hj hf c hc k hk => hSF L ω j i t hj hf c hc k hk (hasg L ω j i t hj hf c hc k hk),
    fun L ω j i t hj hf c hc k hk => hGC L ω j i t hj hf c hc k hk (hasg L ω j i t hj hf c hc k hk),
    fun L ω j i t hj hf c hc k hk => hGF L ω j i t hj hf c hc k hk (hasg L ω j i t hj hf c hc k hk)⟩

/-- **`QRD3.ClsZone` at `F3` as typed**, from the leaves and the collar input (`QRD3P.clsZone_of_rest`). -/
theorem clsZone_R (hγ : (F3 P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hG : LGate (T3 P q) (F3 P q) γ r0 cp) (hA : LAsg (T3 P q) (F3 P q) γ r0 cp)
    (hSC : LStepC (T3 P q) (F3 P q) γ r0 cp) (hSF : LStepF (T3 P q) (F3 P q) γ r0 cp)
    (hGC : LGSC (T3 P q) (F3 P q) γ r0 cp) (hGF : LGSF (T3 P q) (F3 P q) γ r0 cp)
    (hcol : CollarIn (T3 P q) (F3 P q) γ r0 cp) : QRD3.ClsZone (T3 P q) (F3 P q) γ r0 cp :=
  QRD3P.clsZone_of_rest P q hγ (fun h => absurd h (by omega))
    (clsRest_R P q hγ hcp hcp' hr0 hG hA hSC hSF hGC hGF hcol)

/-- **`ClsStepF` at the top's constants `r0 = 0`, `c_p = 4000`** with the collar from `ClsCollar0` (proved) and
the far form at clocks `≥ 1`. -/
theorem clsStepF_far_4000 (hγ : (F3 P q).InRange γ)
    (hG : LGate (T3 P q) (F3 P q) γ 0 4000) (hA : LAsg (T3 P q) (F3 P q) γ 0 4000)
    (hSC : LStepC (T3 P q) (F3 P q) γ 0 4000) (hSF : LStepF (T3 P q) (F3 P q) γ 0 4000)
    (hGC : LGSC (T3 P q) (F3 P q) γ 0 4000) (hGF : LGSF (T3 P q) (F3 P q) γ 0 4000)
    (hfar : QRCov.ClsFarPos (T3 P q) (F3 P q) γ 0 4000) : QPS6eIv.ClsStepF (T3 P q) (F3 P q) γ 0 4000 :=
  clsStepF_R P q hγ (by norm_num) le_rfl (by norm_num) hG hA hSC hSF hGC hGF
    (collarIn_of_far (QRCC0.clsCollar0_F3 P q hγ 0 4000) hfar)

end F3

/-! ## Generic siblings at F3g Crec -/

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}
/-- Generic sibling at `F3g Crec` of `clockZF_loc`. -/
theorem clockZF_locg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hg : GateOne (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
        c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k))
    (hs : StepZ (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P
      (cfg (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).par
        (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
          c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).Y.st.k)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c k)
      (Z2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
          c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k)
      (R2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
          c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) k).F (birthsAt c.hist k)) :
    QUZi.ClockZF (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)) ((F3g Crec P q).D L)
      (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  have he : c.hist = FH.Hist.restrict (QIv (key (F3g Crec P q) γ ω L j i))
      (FC.rHY (F3g Crec P q).bp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) ω 0 ((F3g Crec P q).plus L)
        ((F3g Crec P q).D L) j) := hc.1
  have hfl : QPS6eRun.ZeroFilter (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) :=
    QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)
  have hL0 : 0 < L := ((St (F3g Crec P q) γ ω L j).ord.entry i).anchor.pos
  have hp := QRD3P.clsPass_of_cpg P q hγ (r0 := r0) hcp L ω j i t hj hf c hc k hk
  have hn := QRD3.next_clsg P q hγ (cp := cp) (r0 := r0) hf hc k
  rw [he] at hp hg hs hn ⊢
  exact ⟨QRD3P.passMeta_clsg P q hL hA _ _ _ hfl hL0 k _, (QRD3P.bareF_cls _ _ _ _ _ _ hfl k).1, hp.1, hg, hs, hn⟩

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
set_option linter.unusedSectionVars false in
/-- Generic sibling at `F3g Crec` of `zone_loc`. -/
theorem zone_locg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) (n : ℕ)
    (hZ : ∀ m < n + 1, QUZi.ClockZF (T3g Crec P q).fp (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω))
      ((F3g Crec P q).D L) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0
      (FC.fstartY (wpar (T3g Crec P q) (F3g Crec P q) γ (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)).P ((F3g Crec P q).n γ)
        (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) 0 L ((F3g Crec P q).plus L))
      I1Geom.reg0 c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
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
          c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) m)) (birthsAt c.hist m)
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
    c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c) rfl
    (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) hS0 (fun c => ⟨_, Partition.single_cell c⟩) rfl hs
    _ _ (n + 1) hZ hF hC hG n (Nat.lt_succ_self n)

/-- Generic sibling at `F3g Crec` of `opIn_loc`. -/
theorem opIn_locg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp)
    (hG : LGate (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hA : LAsg (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hSC : LStepC (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hSF : LStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hGC : LGSC (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hGF : LGSF (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hcol : CollarIn (T3g Crec P q) (F3g Crec P q) γ r0 cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hx : Ctx (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k) :
    ∀ n ≤ k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c n := by
  -- the zone at `n ≤ k` from the formal `opIn` below `n`
  have hzone : ∀ n ≤ k, (∀ m < n, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m) →
      ZoneAt (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c n := by
    intro n hn hop
    have hasg : ∀ m < n + 1, AsgK (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c m := fun m hm =>
      hA L ω j i t hj hf c hc m (by omega) (hx.mono (by omega)) (fun m' hm' => (hop m' (by omega)).2)
    exact zone_locg P q hγ hf hc n
      (fun m hm => clockZF_locg P q hγ hcp hj hf hc (by omega)
        (hG L ω j i t hj hf c hc m (by omega) (hx.mono (by omega)))
        (hSC L ω j i t hj hf c hc m (by omega) (hasg m hm)))
      (fun m hm => clockF_locg P q hγ hcp hj hf hc (by omega) (hSF L ω j i t hj hf c hc m (by omega) (hasg m hm)))
      (fun m hm => hGC L ω j i t hj hf c hc m (by omega) (hasg m hm))
      (fun m hm => hGF L ω j i t hj hf c hc m (by omega) (hasg m hm))
  have key : ∀ n, n ≤ k + 1 → ∀ m < n, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c m := by
    intro n
    induction n with
    | zero => intro _ m hm; omega
    | succ n ih =>
      intro hn m hm
      rcases Nat.lt_or_ge m n with h | h
      · exact ih (by omega) m h
      · obtain rfl : m = n := by omega
        exact hcol L ω j i t hj hf c hc m (by omega) (hzone m (by omega) (ih (by omega)))
  exact fun n hn => key (k + 1) le_rfl n (by omega)

end F3



section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- Generic sibling at `F3g Crec` of `step_loc`. -/
theorem step_locg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 762 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1)
    (hx : Ctx (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k)
    (hop : ∀ n ≤ k, OpInAt (T3g Crec P q) (F3g Crec P q) γ L ω j i c n) :
    C2F (T3g Crec P q) (F3g Crec P q) γ L (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c)
      c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k := by
  obtain ⟨hfull, hlc, hiv, hmid, hloc, hmF⟩ := hx
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
  have hτ := QPConstEx.τT_pos P.densityBound
  have hkj : k ≤ j := Nat.lt_succ_iff.1 hk
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hf.1 L j
  -- the pass at `k`
  have hpass := QPD3.passF_C2Fg P q hγ (by omega) hf hc k (fun j' hj' => (hop j' hj').1)
    (fun j' hj' => (hop j' (by omega)).2)
    (QPD3.hbBF_F3g P q hγ hcp' hr0 L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF) hlc
    (fun k' hk' => hloc k' hk'.le) hmid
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
  have midFk := QPS6eBr.locEq_zeroBad_real_F3g P q hγ (ω' := ext (QuC (key (F3g Crec P q) γ ω L j i)) ω) hf.1 hc k h1
  have hm := QPLR.locEq_trans (QLRun.LocEq.symm midk) midFk
  -- `ClsInAF` at `k` (`QPD3.clsInBAF_F3g`'s proof)
  have hin : QPD3.ClsInAF (T3g Crec P q) (F3g Crec P q) γ L ω j (ext (QuC (key (F3g Crec P q) γ ω L j i)) ω)
      (maskFn (Qu (key (F3g Crec P q) γ ω L j i)) c) c.hist (flC (T3g Crec P q) (F3g Crec P q) γ L ω (key (F3g Crec P q) γ ω L j i) c)
      (KmT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c)
      (KgT2 r0 (QULd.pF cp) (QUGSep.gk (F3g Crec P q).par) QULq.gdB L ω j (key (F3g Crec P q) γ ω L j i) c) k :=
    ⟨QPD3.agree_resg P q hγ hcp' hr0 hf.1 c hc.1 hkj (hfull k hk).pass.val.asup' hpass.val.asup' (hiv k le_rfl),
      QPD3.reachAtom_resg P q hγ hcp hf.1 c _ _ hc.1 k,
      QPD3.outF_eqg P q hL hA _ _ _ hc.1 k (fun j' hj' => (hop j' (by omega)).2) _,
      QPD3.outC_eqg P q hL hA _ _ _ hc.1 (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k)) k
        (fun j' hj' => (hop j' hj').1) _⟩
  exact QPD3.cClockGF_clsA hL hϑ hτ rfl hf.1 hc.1 hk (QPS6eRun.zeroFilter_zeroBad _ (fun k => QPGhE.tstCls c k))
    hpass hm hin

/-- Generic sibling at `F3g Crec` of `clsStepF_R`. -/
theorem clsStepF_Rg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 833 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hG : LGate (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hA : LAsg (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hSC : LStepC (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hSF : LStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hGC : LGSC (T3g Crec P q) (F3g Crec P q) γ r0 cp) (hGF : LGSF (T3g Crec P q) (F3g Crec P q) γ r0 cp)
    (hcol : CollarIn (T3g Crec P q) (F3g Crec P q) γ r0 cp) : QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp := by
  intro L ω j i t hj hf c hc k hk hfull hlc hiv hmid hloc hmF
  have hx : Ctx (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k := ⟨hfull, hlc, hiv, hmid, hloc, hmF⟩
  exact step_locg P q hγ (by omega) hcp' hr0 hj hf hc hk hx
    (opIn_locg P q hγ hcp hG hA hSC hSF hGC hGF hcol hj hf hc hk hx)

end F3



section F3
variable (P : DisorderLaw) (q : Par) {γ : ℝ}

/-- Generic sibling at `F3g Crec` of `ctx_all`. -/
theorem ctx_allg (hγ : (F3g Crec P q).InRange γ) {cp r0 : ℕ} (hcp : 617 ≤ cp) (hcp' : cp ≤ 4000) (hr0 : r0 ≤ 481)
    (hl : QPS6eIv.ClsStepF (T3g Crec P q) (F3g Crec P q) γ r0 cp) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx} (hj : 1 ≤ j)
    (hf : CapFail (F3g Crec P q) γ L ω j i t) {c : T2Class}
    (hc : LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c) {k : ℕ} (hk : k < j + 1) :
    Ctx (T3g Crec P q) (F3g Crec P q) γ r0 cp L ω j i c k := by
  have hL := QXFinal.legal_X P.densityBound hγ
  have hϑ := QPConstEx.T2ofg_ϑ_one Crec P.densityBound q.par1 (EencOf q)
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
  obtain ⟨hiv, hmid, hlc, hloc, hmF⟩ := QPS6eIv.t2RunsF_ofg P q hγ hcp hl
    (QULt.rqT2B_F3g P q hγ (by omega) hcp' hr0) L ω j i t hj hf c hc
  exact ⟨hfull, fun k' hk' => hlc k' (by omega), fun k' hk' => hiv k' (by omega),
    fun k' hk' => hmid k' (by omega), fun k' hk' => hloc k' (by omega), fun k' hk' => hmF k' (by omega)⟩

end F3

end QRD3R

