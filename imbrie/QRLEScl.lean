import imbrie.QRGLScl
import imbrie.QPGhERun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.QRM11L
import imbrie.QUO2aRun
import imbrie.QPFRowRing

/-! # QRLEScl · the eighth `RunScl` statement: the filter of option (e) commutes with the scaling

Log: `imbrie/QR_LE_log.md` §5. New file; no existing file edited. Advisor answer 11, D-H2.

`QRGLScl.runScl_of_ops` proves M11L's `RunScl` on the UNFILTERED class run from seven per-operation statements. On
the filtered run of option (e) (`QPGhE.frunF zeroClsF`) one clock is: pass, the filter `zeroBad` at the class's
tested births, the step, the gates. The filter is the one new operation:

* **`SclFiltStmt` (FROZEN)**: `zeroBad` at parameters differing at most in `rq` carries `SclRel t` (it reads only
  metadata, which a renaming carries, and replaces an operator by `0 = t • 0`).
* `PendOriFStmt` (FROZEN): the side condition of `SclG` on the filtered run (the invariant of `PendOriStmt`;
  `zeroBad` keeps every origin).
* `runDF`, `zDF` (the filtered class run at a disorder),
  `RunSclF`, and the PROVED assembly **`runSclF_of_ops`**: `RunSclF` from `SclOps`, the two statements above and a
  scale-invariant rule.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QPT2Cat

namespace QRLE
open QRM11L QRGLScl QUO2aRun QPFRowRing

/-! ## 1. The statements -/

section Stmts

/-- **FILT (FROZEN; the eighth `RunScl` statement).** The ghost filter `zeroBad` (`QPFRowPend.Bad`: grade, base,
origin interval, liveness, clock) at parameters differing at most in the window factor carries the scale relation. -/
def SclFiltStmt : Prop :=
  ∀ (L : ℕ) (P P' : PX.Params) (t : ℝ), 0 < t → { P' with rq := P.rq } = P →
    ∀ (bs : List Trip) (Y Y' : GState L), SclRel t Y Y' → SclRel t (zeroBad P bs Y) (zeroBad P' bs Y')

variable (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)

/-- **The filtered class run at a disorder** (own provider, run tables, the ghost filter at the class's tested
births `QPGhE.tstCls`). -/
def runDF (ω : Disorder) (k : ℕ) : I1WRun.WSt L :=
  wRunF T.fp (WT F T.fp γ ω) (ownProv (WT F T.fp γ ω).P (F.D L)) (fun _ _ => false) ω 0
    (fun j => zeroBad (WT F T.fp γ ω).P (QPGhE.tstCls c j)) (startD T F γ L e c ω) I1Geom.reg0 c.hist k

/-- The filtered state the births of clock `k` act on. -/
def zDF (ω : Disorder) (k : ℕ) : GState L :=
  zeroBad (WT F T.fp γ ω).P (QPGhE.tstCls c k) (FC.wPassC T.fp (WT F T.fp γ ω) (runDF T F γ L e c ω k))

/-- **PEND-ORI on the filtered run (FROZEN).** Nonzero pending records of the filtered states have nonempty origin
intervals (any mask, any history). -/
def PendOriFStmt : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) (k : ℕ) (q),
    ((zDF T F γ L e c ω k).st.pend.entry q).op ≠ 0 → ((zDF T F γ L e c ω k).ori q).I.Nonempty

/-- **`RunScl` on the filtered run.** -/
def RunSclF : Prop :=
  ∀ (ω : Disorder) (t : ℝ), 0 < t → ∀ k, SclG t (zDF T F γ L e c ω k) (zDF T F γ L e c (smulD t ω) k)

end Stmts

/-! ## 2. The assembly (proved) -/

section Asm
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {bs' : ℕ → List Trip}

/-- The filtered state of a clock, scaled (PRIM, PASS, FILT). -/
theorem sclRel_zDF_of (hPr : SclPrimStmt F T.fp γ) (hPa : SclPassStmt) (hF : SclFiltStmt) {L : ℕ}
    (bs : List Trip) (ω : Disorder) {t : ℝ} (ht : 0 < t) {x x' : I1WRun.WSt L} (h : SclInv t x x') :
    SclRel t (zeroBad (WT F T.fp γ ω).P bs (FC.wPassC T.fp (WT F T.fp γ ω) x))
      (zeroBad (WT F T.fp γ (smulD t ω)).P bs (FC.wPassC T.fp (WT F T.fp γ (smulD t ω)) x')) :=
  hF L _ _ t ht (pr_rq (F := F) (γ := γ) _ _) bs _ _ (sclRel_pass hPr hPa ω ht h)

/-- One clock of the filtered run keeps the invariant (PRIM, PASS, FILT, STEP, GATE). -/
theorem sclInv_stepF (h : SclOps T F γ) (hF : SclFiltStmt) {L : ℕ} (hD : DScale (F.D L)) (ω : Disorder)
    {t : ℝ} (ht : 0 < t) (k : ℕ) (bs : List Trip) {x x' : I1WRun.WSt L} (hx : SclInv t x x') :
    SclInv t
      (wStepF T.fp (WT F T.fp γ ω) (ownProv (WT F T.fp γ ω).P (F.D L)) (fun _ _ => false) ω 0
        (fun j => zeroBad (WT F T.fp γ ω).P (bs' j)) k bs x)
      (wStepF T.fp (WT F T.fp γ (smulD t ω)) (ownProv (WT F T.fp γ (smulD t ω)).P (F.D L)) (fun _ _ => false)
        (smulD t ω) 0 (fun j => zeroBad (WT F T.fp γ (smulD t ω)).P (bs' j)) k bs x') := by
  have hZ := sclRel_zDF_of h.prim h.pass hF (bs' k) ω ht hx
  obtain ⟨⟨e0, -⟩, hFr, hg⟩ := hx
  have hk : x'.Y.st.k = x.Y.st.k := e0.k_eq
  unfold wStepF
  simp only [ownProv]
  rw [opStepT_own, opStepT_own, hk, hFr]
  exact ⟨h.step L _ _ (F.D L) t ht (pr_rq _ _) hD _ _ hZ _ _ _, rfl, h.gate L ω t ht _ _ hZ _ _ hg _⟩

theorem runDF_succ (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) (k : ℕ) :
    runDF T F γ L e c ω (k + 1) =
      wStepF T.fp (WT F T.fp γ ω) (ownProv (WT F T.fp γ ω).P (F.D L)) (fun _ _ => false) ω 0
        (fun j => zeroBad (WT F T.fp γ ω).P (QPGhE.tstCls c j)) k (I1OpRun.birthsAt c.hist k)
        (runDF T F γ L e c ω k) := rfl

/-- **The invariant along the filtered run.** -/
theorem sclInv_runDF (h : SclOps T F γ) (hF : SclFiltStmt) {L : ℕ} (hD : DScale (F.D L)) (e : CD.Key)
    (c : T2Class) (ω : Disorder) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    SclInv t (runDF T F γ L e c ω k) (runDF T F γ L e c (smulD t ω) k) := by
  induction k with
  | zero =>
    refine ⟨sclRel_strip (h.start L _ ω t ht), rfl, fun C => ?_⟩
    show ((1 : ℝ), (0 : ℝ)) = ((1 : ℝ), t * 0)
    rw [mul_zero]
  | succ k ih =>
    rw [runDF_succ, runDF_succ]
    exact sclInv_stepF (bs' := QPGhE.tstCls c) h hF hD ω ht k _ ih

/-- **The eighth statement closes `RunScl` on the filtered run** (with `PendOriFStmt` and a scale-invariant rule). -/
theorem runSclF_of_ops (h : SclOps T F γ) (hF : SclFiltStmt) (hO : PendOriFStmt T F γ)
    (hD : ∀ L, DScale (F.D L)) : ∀ L e c, RunSclF T F γ L e c := by
  intro L e c ω t ht k
  exact h.gOfRel L t ht _ _
    (sclRel_zDF_of h.prim h.pass hF (QPGhE.tstCls c k) ω ht (sclInv_runDF h hF (hD L) e c ω ht k))
    (hO L e c ω k)

end Asm

end QRLE
