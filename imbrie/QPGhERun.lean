import imbrie.QPGhEEv
import imbrie.QPFRowRing
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPFRow
import imbrie.QPFRowII
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QCIso
import imbrie.QPFRowPend
import imbrie.QPT1Def
import imbrie.QPCyl

/-! # QPGhERun · the filtered run at a generic row with a skeleton filter; the Type II class run of option (e)

Round 2 of 2026-12-08, task 1 of `QA_ROADMAP.md` §4. Log: `QP_GHE_log.md`.

**§1 Skeleton filters.** `zeroSel S Z` zeroes the operators of the pending records selected by `S`; `SkelSel S`:
the selection reads no operator (it is invariant under `setPend`). `zeroBad` is `zeroSel` of `Bad` (`rfl`), and
`Bad` is skeleton (`skelSel_bad`). `zeroSel_of_zero`: a filter that selects only zero records is the identity
(`QPFRowRing.zeroBad_of_isoAt` is the instance).

**§2 The filtered run at a generic row** (state everything new for `wRunF` with a general filter so that it
survives either ghost decision): `runFG ρ fl R cn y` (`QPFRowRing.wRunF` at the row), the state the births act on
`zFG`, the value `FeFG`/`valF`, the frames along the filtered run `framesFG`, `PhiFG`, `piFG`. Ports of Dan's
`wRunR` lemmas: `wRunF_congr` (`QUO2aRun.wRunR_congr`), **`wRunF_freeze`** (P3a (ii), `wRunR_freeze`),
`FeFG_freeze`, **`phi_piFG`** (`QPFRow.phi_piG`); instances `runFG_id` (identity filter = Dan's copy) and
`runIsoG_eq` (`QPFRowRing.runIsoG` = `runFG` at `isoFl`). The route statements on the filtered run:
`GaugeFGR`, `SensFGR`, `EndFGR`, `FrozenFGR` (pair-set forms of `QPFRowRad`), with `*_id` at the identity filter.

**§3 The Type II class run of option (e).** The tested set of the filter is FIXED here: the births of the class's
pivots `c.piv` at each clock (`tstCls`), the same for every kept row of the class (`tstAt_rowII`: `rfl`).
`zeroCls` (= `QPFRowRing.isoFl` at every row of the class, `isoFl_rowII`), the filtered class run `frunF Φ`
for any class filter `Φ`, the semantics `semF Φ` (rows `valF`, domain `domF`: unit, mask, gates of `frunF`, and
`GapOK` at the filtered state). **`frunF_eq_of_fix`**: where the filter fixes the pass states of the class run,
`frunF = frun`; then `semF` has the rows and the domain of route C (`rowF_eq_of_fix`, `domF_iff_of_fix`), and
**`coverOblS_semF_of_fix`**: route C's obligation passes to `semF Φ`. The frozen statement `FixClsStmt` (the
filter fixes the class run at every class sample of a record) and its isolation form `IsoClsStmt`
(`fixCls_of_iso`).
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2aRun QUO2a QPFRow I1OpRun I1WRun
open QPT2Cat QPT2Cover QPT2Code QCIso QPFRowPend QPFRowRing
open QPT1Def QPCyl
open ImbrieModel.QPT2Moment (sample)

namespace QPGhE

variable {L : ℕ}

/-! ## 1. Skeleton filters -/

section Skel

/-- **Zero the pending records selected by `S`**, keep every other operator and all metadata. -/
def zeroSel (S : (Z : GState L) → Z.st.pend.idx → Prop) (Z : GState L) : GState L :=
  setPend Z fun q => if S Z q then 0 else (Z.st.pend.entry q).op

/-- **A skeleton selection**: it reads no operator of a pending record. -/
def SkelSel (S : (Z : GState L) → Z.st.pend.idx → Prop) : Prop :=
  ∀ (Z : GState L) (A : Z.st.pend.idx → Op L) (q : Z.st.pend.idx), S (setPend Z A) q ↔ S Z q

theorem zeroBad_eq_zeroSel (P : PX.Params) (bs : List Trip) (Z : GState L) :
    zeroBad P bs Z = zeroSel (fun Z q => Bad P Z bs q) Z := rfl

/-- `Bad` is skeleton data. -/
theorem skelSel_bad (P : PX.Params) (bs : List Trip) : SkelSel (L := L) fun Z q => Bad P Z bs q :=
  fun _ A q => bad_setPend_iff P A bs q

/-- **A filter that selects only zero records is the identity.** -/
theorem zeroSel_of_zero {S : (Z : GState L) → Z.st.pend.idx → Prop} {Z : GState L}
    (h : ∀ q, S Z q → (Z.st.pend.entry q).op = 0) : zeroSel S Z = Z := by
  have hf : (fun q => if S Z q then (0 : Op L) else (Z.st.pend.entry q).op) =
      fun q => (Z.st.pend.entry q).op := by
    funext q
    by_cases hq : S Z q
    · simp only [hq, ↓reduceIte]
      exact (h q hq).symm
    · simp only [hq, ↓reduceIte]
  unfold zeroSel
  rw [hf]
  rfl

/-- After the filter every selected record is zero (for a skeleton selection). -/
theorem zeroSel_zero {S : (Z : GState L) → Z.st.pend.idx → Prop} (hS : SkelSel S) (Z : GState L)
    (q : Z.st.pend.idx) (hq : S (zeroSel S Z) q) : ((zeroSel S Z).st.pend.entry q).op = 0 := by
  have hq' : S Z q := (hS Z _ q).1 hq
  show (if S Z q then (0 : Op L) else (Z.st.pend.entry q).op) = 0
  simp only [hq', ↓reduceIte]

/-- The filter is idempotent (for a skeleton selection). -/
theorem zeroSel_idem {S : (Z : GState L) → Z.st.pend.idx → Prop} (hS : SkelSel S) (Z : GState L) :
    zeroSel S (zeroSel S Z) = zeroSel S Z :=
  zeroSel_of_zero (zeroSel_zero hS Z)

end Skel

/-! ## 2. Dan's copy with a filter: congruence and freezing (ports of `wRunR_congr`, `wRunR_freeze`) -/

section Port
variable (par : I1FRun.Params) (W : WPar)

theorem wStepF_congr {R1 R2 : Prov L} {cn1 cn2 : TabMode} (ω : Disorder) (o : ℤ)
    (fl : ℕ → GState L → GState L) (j : ℕ) (bs : List Trip) (x : WSt L)
    (hR : ∀ q ∈ bs, R1 j q (fl j (FC.wPassC par W x)) = R2 j q (fl j (FC.wPassC par W x)))
    (hc : ∀ q ∈ bs, cn1 j q = cn2 j q) :
    wStepF par W R1 cn1 ω o fl j bs x = wStepF par W R2 cn2 ω o fl j bs x := by
  have ht : (fun i => R1 j (bs.get i) (fl j (FC.wPassC par W x))) =
      (fun i => R2 j (bs.get i) (fl j (FC.wPassC par W x))) :=
    funext fun i => hR _ (List.get_mem bs i)
  have hm : (fun i => cn1 j (bs.get i)) = (fun i => cn2 j (bs.get i)) :=
    funext fun i => hc _ (List.get_mem bs i)
  unfold wStepF
  rw [ht, hm]

/-- **The filtered copy reads the provider and the modes only at the births it executes**, the provider at
the FILTERED states of the run. -/
theorem wRunF_congr {R1 R2 : Prov L} {cn1 cn2 : TabMode} (ω : Disorder) (o : ℤ)
    (fl : ℕ → GState L → GState L) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (N : ℕ)
    (hR : ∀ j < N, ∀ q ∈ birthsAt H j,
      R1 j q (fl j (FC.wPassC par W (wRunF par W R2 cn2 ω o fl Y0 F0 H j))) =
        R2 j q (fl j (FC.wPassC par W (wRunF par W R2 cn2 ω o fl Y0 F0 H j))))
    (hc : ∀ j < N, ∀ q ∈ birthsAt H j, cn1 j q = cn2 j q) :
    wRunF par W R1 cn1 ω o fl Y0 F0 H N = wRunF par W R2 cn2 ω o fl Y0 F0 H N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    show wStepF par W R1 cn1 ω o fl N (birthsAt H N) (wRunF par W R1 cn1 ω o fl Y0 F0 H N) =
      wStepF par W R2 cn2 ω o fl N (birthsAt H N) (wRunF par W R2 cn2 ω o fl Y0 F0 H N)
    rw [ih (fun j hj => hR j (Nat.lt_succ_of_lt hj)) (fun j hj => hc j (Nat.lt_succ_of_lt hj))]
    exact wStepF_congr par W ω o fl N _ _ (hR N (Nat.lt_succ_self N)) (hc N (Nat.lt_succ_self N))

/-- **The frames of a provider along its filtered run**: the birth `b` gets the rotation produced at the
filtered state of clock `b.1`. -/
def framesWF (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (fl : ℕ → GState L → GState L)
    (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) : Bix → unitaryGroup (Config L) ℂ :=
  fun b => R b.1 b.2 (fl b.1 (FC.wPassC par W (wRunF par W R cn ω o fl Y0 F0 H b.1)))

/-- **P3a (ii) for the filtered copy**: freezing a provider at its own frames along the filtered run does not
change the filtered run, for every set `T` of frozen births and every filter. -/
theorem wRunF_freeze (T : Bix → Prop) (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
    (fl : ℕ → GState L → GState L) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist) (N : ℕ) :
    wRunF par W (mixProv T (frzProv (framesWF par W R cn ω o fl Y0 F0 H)) R) cn ω o fl Y0 F0 H N =
      wRunF par W R cn ω o fl Y0 F0 H N :=
  wRunF_congr par W ω o fl Y0 F0 H N
    (fun j _ q _ => by
      unfold mixProv frzProv framesWF
      split_ifs <;> rfl)
    (fun _ _ _ _ => rfl)

/-- At the identity filter the frames are Dan's `framesW`. -/
theorem framesWF_id (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) :
    framesWF par W R cn ω o (fun _ => id) Y0 F0 H = framesW par W R cn ω o Y0 F0 H := by
  funext b
  unfold framesWF framesW
  rw [wRunF_id]
  rfl

end Port

/-! ## 3. The filtered run at a generic row -/

section Row
variable (ρ : FormalRow)

/-- A filter family at a row: per input `y` and clock, a map of states (skeleton data in the intended uses). -/
abbrev FltG := (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L

/-- **The filtered copy at the row** (`QPFRow.runG` with the filter `fl y` applied before each clock's births). -/
def runFG (fl : FltG ρ) (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) : ℕ → WSt ρ.L :=
  wRunF ρ.par' (W ρ y) R cn (ρ.emb y) 0 (fl y) (start ρ y) I1Geom.reg0 ρ.hist

/-- The state on which the births of clock `k` act in the filtered copy. -/
def zFG (fl : FltG ρ) (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (k : ℕ) : GState ρ.L :=
  fl y k (FC.wPassC ρ.par' (W ρ y) (runFG ρ fl R cn y k))

/-- The row value of the filtered copy. -/
def FeFG (fl : FltG ρ) (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) : ℝ :=
  readG ρ (runFG ρ fl R cn y ρ.clock)

/-- **The row value of the filtered run** (own provider, run's tables). -/
def valF (fl : FltG ρ) (y : ρ.κ → ℝ) : ℝ := FeFG ρ fl (ownG ρ y) (fun _ _ => false) y

/-- The frames of a provider along the filtered copy. -/
def framesFG (fl : FltG ρ) (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) : Bix → Frm ρ.L :=
  framesWF ρ.par' (W ρ y) R cn (ρ.emb y) 0 (fl y) (start ρ y) I1Geom.reg0 ρ.hist

/-- **`Φ` of the filtered copy**: births of `T` frozen at `p`, the others in-run at `y`. -/
def PhiFG (fl : FltG ρ) (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) : ℝ :=
  FeFG ρ fl (mixProv T (frzProv p) (ownG ρ y)) cn y

/-- **The comparison frames of the filtered gauge run.** -/
def piFG (fl : FltG ρ) (T : Bix → Prop) (cn : TabMode) (pv : (ρ.κ → ℝ) → Prov ρ.L) (x y : ρ.κ → ℝ) :
    Bix → Frm ρ.L :=
  framesFG ρ fl (gaugeProvG ρ T pv x y) cn y

/-- **The identity filter gives Dan's copy.** -/
theorem runFG_id (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (N : ℕ) :
    runFG ρ (fun _ _ => id) R cn y N = runG ρ R cn y N :=
  wRunF_id ρ.par' (W ρ y) R cn (ρ.emb y) 0 (start ρ y) I1Geom.reg0 ρ.hist N

theorem valF_id (y : ρ.κ → ℝ) : valF ρ (fun _ _ => id) y = val ρ y := by
  unfold valF FeFG val FeG
  rw [runFG_id]

theorem PhiFG_id (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) :
    PhiFG ρ (fun _ _ => id) T cn y p = PhiG ρ T cn y p := by
  unfold PhiFG FeFG PhiG FeG
  rw [runFG_id]

theorem piFG_id (T : Bix → Prop) (cn : TabMode) (pv : (ρ.κ → ℝ) → Prov ρ.L) (x y : ρ.κ → ℝ) :
    piFG ρ (fun _ _ => id) T cn pv x y = piG ρ T cn pv x y := by
  unfold piFG framesFG piG framesG
  exact framesWF_id _ _ _ _ _ _ _ _ _

/-- **The ghost-free copy of `QPFRowRing` is the filtered copy at `isoFl`.** -/
theorem runIsoG_eq (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) :
    runIsoG ρ R cn y = runFG ρ (isoFl ρ) R cn y := rfl

/-- **Where the filter fixes the pass states of the copy, the filtered copy is the copy.** -/
theorem runFG_eq_of_fix (fl : FltG ρ) (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (N : ℕ)
    (h : ∀ k < N, fl y k (FC.wPassC ρ.par' (W ρ y) (runG ρ R cn y k)) =
      FC.wPassC ρ.par' (W ρ y) (runG ρ R cn y k)) :
    runFG ρ fl R cn y N = runG ρ R cn y N :=
  wRunF_eq_of_fix ρ.par' (W ρ y) R cn (ρ.emb y) 0 (fl y) (start ρ y) I1Geom.reg0 ρ.hist N h

/-- P3a (ii) at the row: freezing a provider at its own frames along the filtered copy. -/
theorem FeFG_freeze (fl : FltG ρ) (T : Bix → Prop) (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) :
    FeFG ρ fl (mixProv T (frzProv (framesFG ρ fl R cn y)) R) cn y = FeFG ρ fl R cn y := by
  unfold FeFG runFG framesFG
  rw [wRunF_freeze]

/-- **`Φ_F y (π_F x y)` is the filtered gauge run's row value** (`QPFRow.phi_piG` for the filtered copy). -/
theorem phi_piFG (fl : FltG ρ) (T : Bix → Prop) (cn : TabMode) (pv : (ρ.κ → ℝ) → Prov ρ.L)
    (x y : ρ.κ → ℝ) :
    PhiFG ρ fl T cn y (piFG ρ fl T cn pv x y) = FeFG ρ fl (gaugeProvG ρ T pv x y) cn y := by
  have h : mixProv T (frzProv (piFG ρ fl T cn pv x y)) (ownG ρ y) =
      mixProv T (frzProv (framesFG ρ fl (gaugeProvG ρ T pv x y) cn y)) (gaugeProvG ρ T pv x y) := by
    funext j q Z
    by_cases hT : T (j, q)
    · simp only [mixProv, gaugeProvG, hT, ↓reduceIte]
      rfl
    · simp only [mixProv, gaugeProvG, hT, ↓reduceIte]
  unfold PhiFG
  rw [h, FeFG_freeze]

/-- **The ghost-free filter isolates every filtered copy at the row's tested births**, whatever the provider
(`QPFRowRing.isoAt_zIsoG` for `runFG`). -/
theorem isoAt_zFG_isoFl (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (k : ℕ) :
    IsoAt (W ρ y).P (zFG ρ (isoFl ρ) R cn y k) (tstAt ρ k) :=
  isoAt_zeroBad _ _ _

end Row

/-! ## 4. The route statements on the filtered run (pair-set forms of `QPFRowRad`) -/

section Stmts
variable {ρ : FormalRow} (fl : FltG ρ) (rt : RouteG ρ)

/-- `Φ` of the route on the filtered run. -/
abbrev PhiFR (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) : ℝ := PhiFG ρ fl rt.T rt.cn y p

/-- `π` of the route on the filtered run. -/
abbrev piFR (x y : ρ.κ → ℝ) : Bix → Frm ρ.L := piFG ρ fl rt.T rt.cn rt.pv x y

/-- **P3b (gauge) on the filtered run**, pair-set form. -/
def GaugeFGR (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) : Prop :=
  (∀ x ∈ D, valF ρ fl x = FeFG ρ fl (gaugeProvG ρ rt.T rt.pv x x) rt.cn x) ∧
    ∀ x y, Pr x y → valF ρ fl y = FeFG ρ fl (gaugeProvG ρ rt.T rt.pv x y) rt.cn y

/-- **P5 (sensitivity) on the filtered run**, pair-set form (frames of the FILTERED gauge run). -/
def SensFGR (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ J b y) ∧
    ∀ x y, Pr x y → |PhiFR fl rt y (piFR fl rt x y) - PhiFR fl rt y (piFR fl rt x x)| ≤
      ∑ b ∈ IxG rt, J b y * dist (piFR fl rt x y b) (piFR fl rt x x b)

/-- **P6 (endpoint) on the filtered run**, pair-set form. -/
def EndFGR (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG rt, dist (piFR fl rt x y b) (piFR fl rt x x b) ≤ QPDRA2.rho S (M b y) x y

/-- **P4 (frozen) on the filtered run**, pair-set form. -/
def FrozenFGR (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ)
    (β : ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y →
    |(PhiFR fl rt y (piFR fl rt x x) - lead y) - (PhiFR fl rt x (piFR fl rt x x) - lead x)| ≤
      QPDRA2.rho S β x y

/-- **The gauge identity on the filtered run follows from P3b of the filtered run** (as `QPFRow.basedG`):
the row value is `Φ_F` at the filtered comparison frames. -/
theorem valF_eq_phi {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hg : GaugeFGR fl rt D Pr)
    {x y : ρ.κ → ℝ} (hxy : Pr x y) : valF ρ fl y = PhiFR fl rt y (piFR fl rt x y) := by
  rw [hg.2 x y hxy]
  exact (phi_piFG ρ fl rt.T rt.cn rt.pv x y).symm

/-- At the identity filter, the filtered statements are `QPFRowRad`'s. -/
theorem gaugeFGR_id_iff (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) :
    GaugeFGR (fun _ _ => id) rt D Pr ↔ QPFRowRad.GaugeGR rt D Pr := by
  unfold GaugeFGR QPFRowRad.GaugeGR
  simp only [valF_id]
  unfold FeFG FeG
  simp only [runFG_id]

theorem sensFGR_id_iff (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (J : Bix → (ρ.κ → ℝ) → ℝ) :
    SensFGR (fun _ _ => id) rt D Pr J ↔ QPFRowRad.SensGR rt D Pr J := by
  unfold SensFGR QPFRowRad.SensGR PhiFR piFR PhiR piR
  simp only [PhiFG_id, piFG_id]

theorem endFGR_id_iff (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) :
    EndFGR (fun _ _ => id) rt Pr S M ↔ QPFRowRad.EndGR rt Pr S M := by
  unfold EndFGR QPFRowRad.EndGR piFR piR
  simp only [piFG_id]

theorem frozenFGR_id_iff (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ)
    (β : ρ.κ → ℝ) :
    FrozenFGR (fun _ _ => id) rt Pr lead S β ↔ QPFRowRad.FrozenGR rt Pr lead S β := by
  unfold FrozenFGR QPFRowRad.FrozenGR PhiFR piFR PhiR piR
  simp only [PhiFG_id, piFG_id]

end Stmts

/-! ## 5. The Type II class run of option (e) -/

section TypeII
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)

/-- **The tested births of clock `k` of a class**: the births of its pivots (the SAME list for every kept row
of the class; this fixes the tested set of the filter of option (e)). -/
def tstCls (k : ℕ) : List Trip :=
  (birthsAt c.hist k).filter fun b => @decide (bixRec (k, b) ∈ c.piv) (Classical.propDecidable _)

/-- The tested births of every Type II row of the class are the class's (no dependence on the row). -/
theorem tstAt_rowII (h : KRow) (k : ℕ) : tstAt (rowII T F γ L e c h) k = tstCls c k := rfl

/-- The run parameters of the class at a local input (the generic row's `W`). -/
abbrev Wc (x : crd (QuC e) → ℝ) : WPar := WT F T.fp γ (ofSample (QuC e) x)

/-- **The ghost-free class filter** (`zeroBad` at the class's pivots, the run's parameters at `x`). -/
def zeroCls : (crd (QuC e) → ℝ) → ℕ → GState L → GState L :=
  fun x k => zeroBad (Wc T F γ e x).P (tstCls c k)

/-- `QPFRowRing.isoFl` of every Type II row of the class is the class filter. -/
theorem isoFl_rowII (h : KRow) : isoFl (rowII T F γ L e c h) = zeroCls T F γ L e c := rfl

/-- A class filter family: per volume, key and class, a filter in the local coordinates. -/
abbrev ClsFl := (L : ℕ) → (e : CD.Key) → T2Class → (crd (QuC e) → ℝ) → ℕ → GState L → GState L

/-- The ghost-free class filter family of option (e). -/
def zeroClsF : ClsFl := fun L e c => zeroCls T F γ L e c

/-- The identity class filter family (route C). -/
def idClsF : ClsFl := fun _ _ _ _ _ => id

/-- **The filtered class run** at a local input (own provider, run's tables, mask `maskFn (Qu e) c`,
history `c.hist`). -/
def frunF (Φ : ClsFl) (x : crd (QuC e) → ℝ) : ℕ → WSt L :=
  wRunF T.fp (Wc T F γ e x) (ownProv (Wc T F γ e x).P (F.D L)) (fun _ _ => false) (ofSample (QuC e) x) 0
    (Φ L e c x) (FC.fstartY (Wc T F γ e x).P (F.n γ) (maskFn (Qu e) c) (ofSample (QuC e) x) 0 L (F.plus L))
    I1Geom.reg0 c.hist

/-- The state on which the births of clock `k` act in the filtered class run. -/
def zF (Φ : ClsFl) (x : crd (QuC e) → ℝ) (k : ℕ) : GState L :=
  Φ L e c x k (FC.wPassC T.fp (Wc T F γ e x) (frunF T F γ L e c Φ x k))

/-- The filtered class run is the filtered copy of every Type II row of the class. -/
theorem runFG_rowII (Φ : ClsFl) (h : KRow) (x : crd (QuC e) → ℝ) :
    runFG (rowII T F γ L e c h) (Φ L e c) (ownG _ x) (fun _ _ => false) x = frunF T F γ L e c Φ x := rfl

/-- **The filtered domain** `D_c^{gap}` of the filtered run: unit on `Q`, hard on the mask, the gate of every
pivot `1` in the filtered run, `GapOK` at the filtered state of its clock (the state its gate reads), and `GapOK`
at every in-`Q` birth of the class history (the new clause of `GapClause`). -/
def domF (Φ : ClsFl) : Set (crd (QuC e) → ℝ) :=
  {x | (∀ z ∈ Qu e, BlockUnit (ofSample (QuC e) x) z) ∧
    (∀ z ∈ c.mask, z ∈ Qu e → (F.n γ).τ0 ≤ |transverse (ofSample (QuC e) x) z|) ∧
    (∀ p ∈ c.piv, ((frunF T F γ L e c Φ x (p.k + 1)).gt p.B).1 = 1 ∧
      I1WAgree.GapOK (Wc T F γ e x) (ofSample (QuC e) x) 0 (zF T F γ L e c Φ x p.k) (p.C, p.B, p.S)) ∧
    ∀ k, ∀ q ∈ birthsAt c.hist k, QUBxRowsRef.bbox F γ L k q.2.2 ⊆ Qu e →
      I1WAgree.GapOK (Wc T F γ e x) (ofSample (QuC e) x) 0 (zF T F γ L e c Φ x k) q}

/-- **The semantics of option (e) at a class filter family `Φ`**: rows of the filtered run, domain `domF`. -/
def semF (Φ : ClsFl) : ClsSem :=
  ⟨fun L e c h x => valF (rowII T F γ L e c h) (Φ L e c) x, fun L e c => domF T F γ L e c Φ⟩

/-- **The fixing hypothesis at one input**: the class filter fixes the pass state of the unfiltered class run
`frun` at every clock. -/
def FixAt (Φ : ClsFl) (x : crd (QuC e) → ℝ) : Prop :=
  ∀ k, Φ L e c x k (FC.wPassC T.fp (wpar T F γ (ofSample (QuC e) x))
      (frun T F γ L (Qu e) c (ofSample (QuC e) x) k)) =
    FC.wPassC T.fp (wpar T F γ (ofSample (QuC e) x)) (frun T F γ L (Qu e) c (ofSample (QuC e) x) k)

variable {T F γ L e c}

/-- **Where the filter fixes the class run, the filtered class run is `frun`.** -/
theorem frunF_eq_of_fix (hϑ : T.ϑ = T.fp.ϑ) {Φ : ClsFl} {x : crd (QuC e) → ℝ} (hfix : FixAt T F γ L e c Φ x)
    (N : ℕ) : frunF T F γ L e c Φ x N = frun T F γ L (Qu e) c (ofSample (QuC e) x) N := by
  have hw : wpar T F γ (ofSample (QuC e) x) = Wc T F γ e x := QPGateL.wpar_eq hϑ _
  have hrun : ∀ k, wRunR T.fp (Wc T F γ e x) (ownProv (Wc T F γ e x).P (F.D L)) (fun _ _ => false)
      (ofSample (QuC e) x) 0
      (FC.fstartY (Wc T F γ e x).P (F.n γ) (maskFn (Qu e) c) (ofSample (QuC e) x) 0 L (F.plus L))
      I1Geom.reg0 c.hist k = frun T F γ L (Qu e) c (ofSample (QuC e) x) k := by
    intro k
    rw [wRunR_own, QPMR2.frun_eq_runT T hϑ]
    rfl
  unfold frunF
  rw [wRunF_eq_of_fix _ _ _ _ _ _ _ _ _ _ N fun k _ => ?_, hrun]
  rw [hrun k]
  have := hfix k
  rw [hw] at this
  exact this

/-- The filtered state of clock `k` is the pass state of `frun` where the filter fixes the class run. -/
theorem zF_eq_of_fix (hϑ : T.ϑ = T.fp.ϑ) {Φ : ClsFl} {x : crd (QuC e) → ℝ} (hfix : FixAt T F γ L e c Φ x)
    (k : ℕ) : zF T F γ L e c Φ x k =
      FC.wPassC T.fp (wpar T F γ (ofSample (QuC e) x)) (frun T F γ L (Qu e) c (ofSample (QuC e) x) k) := by
  have hw : wpar T F γ (ofSample (QuC e) x) = Wc T F γ e x := QPGateL.wpar_eq hϑ _
  unfold zF
  rw [frunF_eq_of_fix hϑ hfix k]
  have := hfix k
  rw [hw] at this ⊢
  exact this

/-- **Rows**: where the filter fixes the class run, the rows of `semF Φ` are route C's. -/
theorem rowF_eq_of_fix (hϑ : T.ϑ = T.fp.ϑ) {Φ : ClsFl} {x : crd (QuC e) → ℝ} (hfix : FixAt T F γ L e c Φ x)
    (h : KRow) : (semF T F γ Φ).row L e c h x = (semG T F γ).row L e c h x := by
  show readG (rowII T F γ L e c h) (frunF T F γ L e c Φ x h.t) =
    rowVal T F γ L (Qu e) c h (ofSample (QuC e) x)
  rw [frunF_eq_of_fix hϑ hfix]
  rfl

/-- **Domain**: where the filter fixes the class run, `domF` is route C's `domRGap`. -/
theorem domF_iff_of_fix (hϑ : T.ϑ = T.fp.ϑ) {Φ : ClsFl} {x : crd (QuC e) → ℝ}
    (hfix : FixAt T F γ L e c Φ x) :
    x ∈ (semF T F γ Φ).dom L e c ↔ x ∈ (semG T F γ).dom L e c := by
  have hw : wpar T F γ (ofSample (QuC e) x) = Wc T F γ e x := QPGateL.wpar_eq hϑ _
  show x ∈ domF T F γ L e c Φ ↔ x ∈ QPGateL.domRGap T F γ L e c
  unfold domF QPGateL.domRGap QPGateL.DomGap Dom QPGateL.GapClause
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  simp only [frunF_eq_of_fix hϑ hfix, zF_eq_of_fix hϑ hfix, hw]
  constructor
  · rintro ⟨h1, h2, h3, h5⟩
    exact ⟨⟨h1, h2, fun p hp => (h3 p hp).1⟩, (fun p hp => (h3 p hp).2), h5⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨h1, h2, fun p hp => ⟨h3 p hp, h4 p hp⟩, h5⟩

/-- **FROZEN: the filter fixes the class run at the class sample of every record** (the form of `IsoCls` for a
general filter). -/
def FixClsStmt (T : T2Par) (Φ : ClsFl) (X : ActualBX F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      FixAt T F γ L (key F γ ω L j i) (toClass p.2) Φ (sample (crd (QuC (key F γ ω L j i))) ω)

/-- **The cover obligation passes from route C to option (e) under `FixClsStmt`.** -/
theorem coverOblS_semF_of_fix (hϑ : T.ϑ = T.fp.ϑ) {Φ : ClsFl} {X : ActualBX F γ}
    (hO : CoverOblS (semG T F γ) X) (hfix : FixClsStmt T Φ X) : CoverOblS (semF T F γ Φ) X :=
  coverOblS_of_agree hO fun L ω j i t hf p hp =>
    ⟨(domF_iff_of_fix hϑ (hfix L ω j i t hf p hp)).2,
      fun r _ => rowF_eq_of_fix hϑ (hfix L ω j i t hf p hp) r⟩

/-- **FROZEN: `IsoCls`** — the unfiltered class run at the class sample of every record is isolated at the
class's tested births of every clock (Dan's `IsoAt`, at the run's own parameters). -/
def IsoClsStmt (T : T2Par) (X : ActualBX F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t, ∀ k,
      IsoAt (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
          (frun T F γ L (Qu (key F γ ω L j i)) (toClass p.2) (ext (QuC (key F γ ω L j i)) ω) k))
        (tstCls (toClass p.2) k)

/-- **`IsoCls` is the fixing hypothesis of the ghost-free class filter** (`zeroBad_of_isoAt`). -/
theorem fixCls_of_iso (hϑ : T.ϑ = T.fp.ϑ) {X : ActualBX F γ} (h : IsoClsStmt T X) :
    FixClsStmt T (zeroClsF T F γ) X := by
  intro L ω j i t hf p hp k
  have hw := QPGateL.wpar_eq (F := F) (γ := γ) hϑ (ext (QuC (key F γ ω L j i)) ω)
  have hI := h L ω j i t hf p hp k
  show zeroBad (Wc T F γ (key F γ ω L j i) _).P (tstCls (toClass p.2) k) _ = _
  rw [show (Wc T F γ (key F γ ω L j i) (sample (crd (QuC (key F γ ω L j i))) ω)).P =
    (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P by rw [hw]; rfl]
  exact zeroBad_of_isoAt _ hI

/-- **Option (e) is sound under `IsoCls`**: route C's obligation gives option (e)'s. -/
theorem coverOblS_zeroCls_of_iso (hϑ : T.ϑ = T.fp.ϑ) {X : ActualBX F γ}
    (hO : CoverOblS (semG T F γ) X) (h : IsoClsStmt T X) : CoverOblS (semF T F γ (zeroClsF T F γ)) X :=
  coverOblS_semF_of_fix hϑ hO (fixCls_of_iso hϑ h)

end TypeII

end QPGhE
