import imbrie.QFGeoAuditR3Top
import imbrie.QFGeoExit
import imbrie.QFInrSepII
import imbrie.QRS4CStep
import imbrie.QPFRowI
import imbrie.QPFRow
import imbrie.QPFRowGenEnd
import imbrie.QPFRowRad
import imbrie.QPGeoFzRows
import imbrie.QPDRA2Ext
import imbrie.QRM12N
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QUNearDef
import imbrie.I1RLDefs
import imbrie.I1WRun

/-! # QFEgNeed · round four, geo's end of the two-sample engine: what W6 and W4 need, as Lean statements

QA workflow, round four, lead `enggeo` (Fable), SCOPING call. Memo: `imbrie/QF_EG_scope_r4.md`. New file; no
existing file edited. Nothing here is a leaf of record: the file states, in the form geo's consumer
`QFGeoAuditR3Top.RowLeafP` reads, what the frozen engine statement has to deliver, and proves the part of
"engine ⇒ consumer's field" that does not depend on how the engine is proved.

* §1 `frzTwoG`: the all-frozen two-run of a pair at a GENERIC `FormalRow` (`QRS4C.frzTwo` is typed at Type I's
  `runR`; at `QPFRow.rowI` the two are equal by `rfl`: `frzTwoG_rowI`). `EngAt` / `EngPassAt`: the engine's
  output in the form geo reads (columns `ρ.κ`, distances `|x k − y k|`, the same frozen frames `p` in both runs,
  before / after the pass of a clock). `engAt_of_leaves`: the proved clock induction `QRS4C.sampInv_run'`
  instantiates at `frzTwoG` and gives both. `EngG` (PROPOSAL): the engine statement on a pair set; `phiDist`:
  the distance floor.
* §2 the read lemma with a leading set: `read_sub_eq`, `read_lead_le`, `frozen_of_inv` (from `SampInvE`, a set
  `Ld` of leading atoms whose joint read moves like the leading part, and a per-column bound on the envelopes
  of the other atoms that see the labels: the two-point bound of `read − lead`).
* §3 W6. `baseFr rt x`: the frames of the `Φ`-run at the base point. `feG_baseFr` (proved): at `x` the `Φ`-run
  IS the all-frozen run at those frames. `SepAll` (NAMED, OPEN): the same at `y`; it is the inert lead's
  `QFInrSepII.SepRow` at any ring set that covers the births outside `T` (`sepAll_of_sepRow`). `LeadSec`
  (NAMED, OPEN): the read interface (geo's analogue of `QRS4C.HPSecEnv` plus the leading item).
  **`frozenGR_of_engine`**: `FrozenGR` at the share `βL + βS`. **`rowLeafP_of_engine`**: the consumer check at
  the row and pair set of `RowLeafP` (the W6 clause and the share clause from the engine pieces).
* §4 W4. `KPhi`: the birth matrix of a frozen birth in the `Φ`-run. `kgCG_eq`, `kbG_eq` (proved): both
  matrices of `RelModGC` are `KPhi` (at `(y, π x y)` and, under (TC), at `(x, π x x)`).
  **`relModGC_of_split`**: `RelModGC` at `θF + θS` from a frame half (fixed sample `y`, frames `π x y` against
  `π x x`: S2's kind, NOT the engine) and a sample half (frames `π x x`, samples `y` against `x`: the engine's
  kind). `KFrz`, `kPhi_base` (proved), `SepAllK` (NAMED, OPEN), `relSample_of_frz`: the sample half is the
  all-frozen pair read at the birth matrix. `env_entry`: the arithmetic of the entry decay.

NOT stated here (see the memo §5): the step from `EngPassAt` and the budget of a birth to the all-frozen
bound of its birth matrix (`QFGeoPB.birthOp_sub_le_T` with the assigned envelopes), the frame half of W4, the
content of `LeadSec`, `SepAll`, `SepAllK`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QFEgNeed

/-! ## 1. The all-frozen two-run at a generic row, and the engine's output in geo's form -/

section Two
open MBL Matrix ImbrieModel PX PX.PW I1RLDefs QUO2aRun QUO2a QUNear QPFRow

variable (ρ : FormalRow)

/-- **The two all-frozen runs of a pair at a generic formal row**: every birth frozen at `p`, table modes
`cn`, samples `x` and `y`. -/
def frzTwoG (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) : QUNv.TwoRun ρ.L where
  par := ρ.par'
  par' := ρ.par'
  W := QPFRow.W ρ x
  W' := QPFRow.W ρ y
  R := frzProv p
  R1 := frzProv p
  cn := cn
  ω := ρ.emb x
  ω' := ρ.emb y
  o := 0
  o' := 0
  Y0 := start ρ x
  Y0' := start ρ y
  F0 := I1Geom.reg0
  H := ρ.hist
  hm := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  hpar := rfl

theorem frzTwoG_rA (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) (j : ℕ) :
    (frzTwoG ρ cn p x y).rA j = runG ρ (frzProv p) cn x j := rfl

theorem frzTwoG_rB (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) (j : ℕ) :
    (frzTwoG ρ cn p x y).rB j = runG ρ (frzProv p) cn y j := rfl

/-- The frozen provider does not read the state (a generic `rfl`: checked at the concrete states of
`frzTwoG`, a bare `rfl` makes the kernel unfold both runs). -/
private theorem frzProv_any {L : ℕ} (p : Bix → Frm L) (j : ℕ) (q : Trip) (Z Z' : GState L) :
    frzProv p j q Z = frzProv p j q Z' := rfl

/-- Equal rotation tuples (the frozen frames do not read the state). -/
theorem frzTwoG_rot (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) (j : ℕ) :
    (frzTwoG ρ cn p x y).tB j = (frzTwoG ρ cn p x y).tA j :=
  funext fun _ => frzProv_any p j _ ((frzTwoG ρ cn p x y).zB j) ((frzTwoG ρ cn p x y).zA j)

/-- **At a Type I row the generic two-run is `QRS4C.frzTwo`** (so one statement over `frzTwoG` serves both
consumers). -/
theorem frzTwoG_rowI (F : QPRun.RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ)
    (r : QPRLK.RowKey'') (cn : TabMode) (p : Bix → unitaryGroup (Config L) ℂ) (x y : QPT1Price.coords e → ℝ) :
    frzTwoG (rowI F par' γ L e n r) cn p x y = QRS4C.frzTwo F par' γ L e r.1 cn p x y := rfl

/-- **The engine's output at one all-frozen pair, before the pass of clock `j`** (geo's form): the two runs
at the SAME frozen frames `p` correspond within `QRS4C.SampInvE`, columns `k ∈ S ⊆ ρ.κ`, column distances
`|x k − y k|`. -/
def EngAt (cn : TabMode) (Wc ε us Ct : ℝ) (S : Finset ρ.κ) (φ : ρ.κ → Fin ρ.L → ℝ)
    (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) (j : ℕ) : Prop :=
  ∃ (σ : QRS4C.Sec)
    (E : LocIso (UL ρ.L) (runG ρ (frzProv p) cn x j).Y (runG ρ (frzProv p) cn y j).Y),
    QRS4C.SampInvE Wc ε us Ct S φ (fun k => |x k - y k|) σ E

/-- **The same after the completed pass of clock `j`** (the states the birth matrices of clock `j` read). -/
def EngPassAt (cn : TabMode) (Wc ε us Ct : ℝ) (S : Finset ρ.κ) (φ : ρ.κ → Fin ρ.L → ℝ)
    (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) (j : ℕ) : Prop :=
  ∃ (σ : QRS4C.Sec)
    (E : LocIso (UL ρ.L) (FC.wPassC ρ.par' (QPFRow.W ρ x) (runG ρ (frzProv p) cn x j))
      (FC.wPassC ρ.par' (QPFRow.W ρ y) (runG ρ (frzProv p) cn y j))),
    QRS4C.SampInvE Wc ε us Ct S φ (fun k => |x k - y k|) σ E

/-- **The engine statement in the form geo asks for (PROPOSAL; the freeze is `engcore`'s).** On a pair set
`Pr`, at frames `fr x` that depend on the base point only, with constants `Wc ε us Ct` and a floor `φ` fixed
before the pair: the all-frozen pair corresponds within `SampInvE` before the pass of every clock `≤` the
row's (W6 reads the row's clock) and after the pass of every clock below it (W4 reads the birth matrices
there). Geo's instance: `cn := modeOf ρ.tst`, `Pr :=` the joint pairs of the row's group in `D_c^{gap}`,
`S :=` the pivot coordinates, `fr := baseFr (routeAC ρ)` (§3), `φ := phiDist site Cφ`. -/
def EngG (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ)
    (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) (Wc ε us Ct : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ) : Prop :=
  ∀ x y, Pr x y → (∀ j, j ≤ ρ.clock → EngAt ρ cn Wc ε us Ct S φ (fr x) x y j) ∧
    ∀ j, j < ρ.clock → EngPassAt ρ cn Wc ε us Ct S φ (fr x) x y j

/-- **The distance floor geo asks for**: `φ k s = |s − site k| / Cφ` (`site k` the lattice site of the
coordinate `k`; sites of `Fin L` read as integers from the origin `0`). -/
def phiDist {κ : Type} {L : ℕ} (site : κ → ℤ) (Cφ : ℝ) : κ → Fin L → ℝ :=
  fun k s => |((((s : ℕ) : ℤ) - site k : ℤ) : ℝ)| / Cφ

/-- **The proved clock induction serves the generic row**: from the start, the pass transfer and the step
facts of `frzTwoG`, the engine's output before the pass of every clock `≤ N` and after the pass of every
clock `< N`. (The step leaf is `QRS4C.sampStepLemmaW`, proved.) -/
theorem engAt_of_leaves {cn : TabMode} {p : Bix → Frm ρ.L} {x y : ρ.κ → ℝ} {N : ℕ}
    (ok : (frzTwoG ρ cn p x y).OK N) (Wc ε us Ct : ℝ) (hW : 0 ≤ Wc) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hus : 0 ≤ us) (S : Finset ρ.κ) (φ : ρ.κ → Fin ρ.L → ℝ) (pl : QRS4C.SPlan) (har : pl.Step N)
    (e0 : LocIso (UL ρ.L) ((frzTwoG ρ cn p x y).rA 0).Y ((frzTwoG ρ cn p x y).rB 0).Y)
    (h0 : QRS4C.SampInvE Wc ε us Ct S φ (fun k => |x k - y k|) (pl.σ 0) e0)
    (hpass : ∀ j (hj : j < N)
      (e : LocIso (UL ρ.L) ((frzTwoG ρ cn p x y).rA j).Y ((frzTwoG ρ cn p x y).rB j).Y),
      QRS4C.SampInvE Wc ε us Ct S φ (fun k => |x k - y k|) (pl.σ j) e →
      QRS4C.SampInvE Wc ε us Ct S φ (fun k => |x k - y k|) (pl.σP j)
        (QUNv.passIsoN (QUNv.TwoRun.ctx ok j hj e) ((frzTwoG ρ cn p x y).πA j)
          ((frzTwoG ρ cn p x y).πB j)))
    (hfacts : ∀ j, j < N → QRS4C.SStepFacts (frzTwoG ρ cn p x y) Wc ε us Ct S φ j) :
    (∀ j, j ≤ N → EngAt ρ cn Wc ε us Ct S φ p x y j) ∧
      ∀ j, j < N → EngPassAt ρ cn Wc ε us Ct S φ p x y j := by
  have h := QRS4C.sampInv_run' QRS4C.sampStepLemmaW ok Wc ε us Ct hW hε hε1 hus S φ
    (fun k => |x k - y k|) pl har e0 h0 hpass hfacts
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨e, he⟩ := h j hj
    exact ⟨pl.σ j, e, he⟩
  · obtain ⟨e, he⟩ := h j hj.le
    exact ⟨pl.σP j, QUNv.passIsoN (QUNv.TwoRun.ctx ok j hj e) ((frzTwoG ρ cn p x y).πA j)
      ((frzTwoG ρ cn p x y).πB j), hpass j hj e he⟩

end Two

/-! ## 2. The read lemma with a leading set -/

section Read
open I1RLDefs QUNear QPFRow I1WRun

variable {ρ : FormalRow}

/-- The move of the readout contribution of the atom `j` along a correspondence. -/
def dRow (w w' : WSt ρ.L) (e : LocIso (UL ρ.L) w.Y w'.Y) (j : w.Y.st.aIdx) : ℝ :=
  QFGeoExit.rowC ρ w.Y.st.plus (w'.Y.st.atom (eaU e j)).op -
    QFGeoExit.rowC ρ w.Y.st.plus (w.Y.st.atom j).op

/-- **The readout moves by the sum of the atoms' moves.** -/
theorem read_sub_eq (w w' : WSt ρ.L) (e : LocIso (UL ρ.L) w.Y w'.Y) :
    readG ρ w' - readG ρ w = ∑ j, dRow w w' e j := by
  have hplus : w'.Y.st.plus = w.Y.st.plus := funext fun i => e.plus i (Finset.mem_univ i)
  have hD' : w'.Y.st.D = ∑ j, (w'.Y.st.atom (eaU e j)).op :=
    (Fintype.sum_equiv (eaU e) (fun j => (w'.Y.st.atom (eaU e j)).op) (fun j' => (w'.Y.st.atom j').op)
      fun _ => rfl).symm
  have hD : w.Y.st.D = ∑ j, (w.Y.st.atom j).op := rfl
  rw [QFGeoExit.readG_eq, QFGeoExit.readG_eq, hplus, hD', hD, QFGeoExit.rowC_sum, QFGeoExit.rowC_sum,
    ← Finset.sum_sub_distrib]
  rfl

/-- One atom's move: zero unless it sees the labels, at most twice its norm move. -/
theorem dRow_abs_le (w w' : WSt ρ.L) (e : LocIso (UL ρ.L) w.Y w'.Y) (j : w.Y.st.aIdx) :
    |dRow w w' e j| ≤
      if QFGeoExit.Sees ρ e j then 2 * ‖(w'.Y.st.atom (eaU e j)).op - (w.Y.st.atom j).op‖ else 0 := by
  by_cases hs : QFGeoExit.Sees ρ e j
  · simp only [hs, ↓reduceIte]
    exact QUP5.abs_row_sub_le _ _ _ _
  · simp only [hs, ↓reduceIte]
    have h0 : QFGeoExit.rowC ρ w.Y.st.plus (w'.Y.st.atom (eaU e j)).op =
        QFGeoExit.rowC ρ w.Y.st.plus (w.Y.st.atom j).op := not_not.1 hs
    unfold dRow
    rw [h0, sub_self, abs_zero]

/-- **The readout minus a leading part**: the leading atoms `Ld` are kept exact, the others enter through
their norm moves, and only if they see the labels. -/
theorem read_lead_le (w w' : WSt ρ.L) (e : LocIso (UL ρ.L) w.Y w'.Y) (Ld : Finset w.Y.st.aIdx)
    (l l' : ℝ) :
    |(readG ρ w' - l') - (readG ρ w - l)| ≤
      |∑ j ∈ Ld, dRow w w' e j - (l' - l)| +
        ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ e j then
          2 * ‖(w'.Y.st.atom (eaU e j)).op - (w.Y.st.atom j).op‖ else 0) := by
  have e1 : (readG ρ w' - l') - (readG ρ w - l) =
      (∑ j ∈ Ld, dRow w w' e j - (l' - l)) + ∑ j ∈ Ldᶜ, dRow w w' e j := by
    have h := read_sub_eq w w' e
    rw [← Finset.sum_add_sum_compl Ld] at h
    linarith
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => dRow_abs_le w w' e j)

/-- **The two-point bound of `read − lead` from the two-sample item invariant.** `hlead`: the leading atoms
move like the leading part, up to `Σ βL c · dv c`. `hsec`: for every coefficient family under the envelope
(I2), twice the coefficients of the other atoms that see the labels sum, per column, to at most `βS c`. -/
theorem frozen_of_inv {Wc ε us Ct : ℝ} {S : Finset ρ.κ} {φ : ρ.κ → Fin ρ.L → ℝ} {dv : ρ.κ → ℝ}
    {σ : QRS4C.Sec} (hdv : ∀ c ∈ S, 0 ≤ dv c) {w w' : WSt ρ.L} {e : LocIso (UL ρ.L) w.Y w'.Y}
    (h : QRS4C.SampInvE Wc ε us Ct S φ dv σ e) (Ld : Finset w.Y.st.aIdx) (l l' : ℝ)
    (βL βS : ρ.κ → ℝ)
    (hlead : |∑ j ∈ Ld, dRow w w' e j - (l' - l)| ≤ ∑ c ∈ S, βL c * dv c)
    (hsec : ∀ ua : ρ.κ → w.Y.st.aIdx → ℝ, (∀ c j, 0 ≤ ua c j) →
      (∀ c ∈ S, ∀ j, ua c j ≤ QPS2.env Wc ε us (QRS4C.tW Ct (w.Y.st.atom j)) (w.Y.st.atom j).grade 0
        (QRS4C.sFloor (φ c) (aSupp w.Y j))) →
      ∀ c ∈ S, ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ e j then 2 * ua c j else 0) ≤ βS c) :
    |(readG ρ w' - l') - (readG ρ w - l)| ≤ ∑ c ∈ S, (βL c + βS c) * dv c := by
  obtain ⟨ua, -, -, hua, -, -, hI1, -, -, hI2, -, -, -, -, -⟩ := h
  have hs := hsec ua hua hI2
  have h2 : ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ e j then
        2 * ‖(w'.Y.st.atom (eaU e j)).op - (w.Y.st.atom j).op‖ else 0) ≤ ∑ c ∈ S, βS c * dv c := by
    calc ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ e j then
          2 * ‖(w'.Y.st.atom (eaU e j)).op - (w.Y.st.atom j).op‖ else 0)
        ≤ ∑ j ∈ Ldᶜ, ∑ c ∈ S, (if QFGeoExit.Sees ρ e j then 2 * ua c j else 0) * dv c := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hsj : QFGeoExit.Sees ρ e j
          · simp only [hsj, ↓reduceIte]
            have h1 := hI1 j
            have e2 : ∑ c ∈ S, 2 * ua c j * dv c = 2 * ∑ c ∈ S, ua c j * dv c := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ => by ring
            rw [e2]
            linarith
          · simp only [hsj, ↓reduceIte, zero_mul, Finset.sum_const_zero, le_refl]
      _ = ∑ c ∈ S, (∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ e j then 2 * ua c j else 0)) * dv c := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ c ∈ S, βS c * dv c :=
          Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_right (hs c hc) (hdv c hc)
  have e3 : ∑ c ∈ S, (βL c + βS c) * dv c = ∑ c ∈ S, βL c * dv c + ∑ c ∈ S, βS c * dv c := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [e3]
  exact (read_lead_le w w' e Ld l l').trans (add_le_add hlead h2)

end Read

/-! ## 3. W6: `FrozenGR` from the engine at the all-frozen pair -/

section W6
open I1WRun I1RLDefs QUNear QUO2aRun QUO2a QPFRow QPDRA2 QPFRowRad

variable {ρ : FormalRow}

theorem mixProv_true (A B : Prov ρ.L) : mixProv (fun _ => True) A B = A := by
  funext j q Z
  simp only [mixProv, ↓reduceIte]

/-- **A run frozen at ALL its own frames is the run.** -/
theorem runG_frz_self (R : Prov ρ.L) (cn : TabMode) (x : ρ.κ → ℝ) (N : ℕ) :
    runG ρ (frzProv (framesG ρ R cn x)) cn x N = runG ρ R cn x N := by
  have h : runG ρ (mixProv (fun _ => True) (frzProv (framesG ρ R cn x)) R) cn x N = runG ρ R cn x N := by
    unfold runG framesG
    rw [wRunR_freeze]
  rw [mixProv_true] at h
  exact h

/-- **The frames of the `Φ`-run at the base point** (frame tuple `π x x` on the frozen births, the run's own
rotations at `x` elsewhere): the frames at which geo calls the engine. -/
abbrev baseFr (rt : RouteG ρ) (x : ρ.κ → ℝ) : Bix → Frm ρ.L :=
  QFInrSepII.frPhi rt (piR rt x x) x

/-- The all-frozen run of geo's call at the sample `z`, at the row's clock. -/
abbrev stFz (rt : RouteG ρ) (x z : ρ.κ → ℝ) : WSt ρ.L :=
  runG ρ (frzProv (baseFr rt x)) rt.cn z ρ.clock

/-- **At the base point the `Φ`-run is the all-frozen run** (proved: `wRunR_freeze`). -/
theorem feG_baseFr (rt : RouteG ρ) (x : ρ.κ → ℝ) :
    FeG ρ (frzProv (baseFr rt x)) rt.cn x = PhiR rt x (piR rt x x) := by
  show readG ρ (runG ρ (frzProv (framesG ρ (QFInrSepII.phiProv rt (piR rt x x) x) rt.cn x)) rt.cn x
    ρ.clock) = readG ρ (runG ρ (QFInrSepII.phiProv rt (piR rt x x) x) rt.cn x ρ.clock)
  rw [runG_frz_self]

/-- **(SEP-all) (NAMED, OPEN).** At every pair, the `Φ`-run at `y` with the frame tuple `π x x` reads the
same row value as the all-frozen run at `y` with the frames of the `Φ`-run at `x`: the births outside `T`
(ring births, pivots outside the read cone, anything else) may be frozen at the base point's rotations. -/
def SepAll (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) : Prop :=
  ∀ x y, Pr x y → FeG ρ (frzProv (baseFr rt x)) rt.cn y = PhiR rt y (piR rt x x)

/-- On a frozen birth the base frames are the frame tuple. -/
theorem baseFr_T (rt : RouteG ρ) (x : ρ.κ → ℝ) {b : Bix} (hT : rt.T b) :
    baseFr rt x b = piR rt x x b := by
  obtain ⟨j, q⟩ := b
  show mixProv rt.T (frzProv (piR rt x x)) (ownG ρ x) j q _ = _
  unfold mixProv
  simp only [hT, ↓reduceIte]
  rfl

/-- **(SEP-all) is the inert lead's `SepRow` at a ring set that covers the births outside `T`** (so the
statement of record `QFInrSepII.SepRow` has the right shape; what is new is the ring set: all of `¬ T`). -/
theorem sepAll_of_sepRow {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {Ring : Bix → Prop}
    (hcov : ∀ b, rt.T b ∨ Ring b) (h : QFInrSepII.SepRow rt Pr Ring) : SepAll rt Pr := by
  intro x y hxy
  have h1 := h x y hxy x (Or.inl rfl) (piR rt x x) (Or.inl rfl)
  have hp : mixProv Ring (frzProv (baseFr rt x)) (QFInrSepII.phiProv rt (piR rt x x) y) =
      frzProv (baseFr rt x) := by
    funext j q Z
    by_cases hR : Ring (j, q)
    · simp only [mixProv, hR, ↓reduceIte]
    · have hT : rt.T (j, q) := (hcov (j, q)).resolve_right hR
      have e2 := baseFr_T rt x hT
      show (if Ring (j, q) then frzProv (baseFr rt x) j q Z
        else (if rt.T (j, q) then frzProv (piR rt x x) j q Z else ownG ρ y j q Z)) = baseFr rt x (j, q)
      simp only [hR, hT, ↓reduceIte]
      exact e2.symm
  rw [← h1]
  show FeG ρ (frzProv (baseFr rt x)) rt.cn y =
    FeG ρ (mixProv Ring (frzProv (baseFr rt x)) (QFInrSepII.phiProv rt (piR rt x x) y)) rt.cn y
  rw [hp]

/-- **The read interface of W6 (NAMED, OPEN; geo's analogue of `QRS4C.HPSecEnv` with the leading item).**
At every pair and every correspondence of the two all-frozen states there is a set `Ld` of leading atoms
such that (lead) their joint read moves like the leading part up to `ρ_S(βL)`, and (sector) for every
coefficient family under the envelope (I2) of the engine, twice the coefficients of the atoms outside `Ld`
that see the row's labels sum, per column, to at most `βS`. -/
def LeadSec (rt : RouteG ρ) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (lead : (ρ.κ → ℝ) → ℝ)
    (S : Finset ρ.κ) (Wc ε us Ct : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ) (βL βS : ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ E : LocIso (UL ρ.L) (stFz rt x x).Y (stFz rt x y).Y,
    ∃ Ld : Finset (stFz rt x x).Y.st.aIdx,
      |∑ j ∈ Ld, dRow (stFz rt x x) (stFz rt x y) E j - (lead y - lead x)| ≤ rho S βL x y ∧
      ∀ ua : ρ.κ → (stFz rt x x).Y.st.aIdx → ℝ, (∀ c j, 0 ≤ ua c j) →
        (∀ c ∈ S, ∀ j, ua c j ≤ QPS2.env Wc ε us (QRS4C.tW Ct ((stFz rt x x).Y.st.atom j))
          ((stFz rt x x).Y.st.atom j).grade 0 (QRS4C.sFloor (φ c) (aSupp (stFz rt x x).Y j))) →
        ∀ c ∈ S, ∑ j ∈ Ldᶜ, (if QFGeoExit.Sees ρ E j then 2 * ua c j else 0) ≤ βS c

/-- **W6 from the engine.** `FrozenGR` at the share `βL + βS` from (SEP-all), the engine's output at the
all-frozen pair at the base frames at the row's clock, and the read interface. -/
theorem frozenGR_of_engine {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {Wc ε us Ct : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {βL βS : ρ.κ → ℝ} (hsep : SepAll rt Pr)
    (heng : ∀ x y, Pr x y → EngAt ρ rt.cn Wc ε us Ct S φ (baseFr rt x) x y ρ.clock)
    (hread : LeadSec rt Pr lead S Wc ε us Ct φ βL βS) :
    FrozenGR rt Pr lead S (fun k => βL k + βS k) := by
  intro x y hxy
  obtain ⟨σ, E, hE⟩ := heng x y hxy
  obtain ⟨Ld, hl, hs⟩ := hread x y hxy E
  have e1 := hsep x y hxy
  have e2 := feG_baseFr rt x
  have key := frozen_of_inv (fun c _ => abs_nonneg (x c - y c)) hE Ld (lead x) (lead y) βL βS hl hs
  rw [← e1, ← e2]
  exact key

/-- The same from the proposed engine statement `EngG` at the base frames. -/
theorem frozenGR_of_engG {rt : RouteG ρ} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {Wc ε us Ct : ℝ} {φ : ρ.κ → Fin ρ.L → ℝ}
    {βL βS : ρ.κ → ℝ} (hsep : SepAll rt Pr)
    (heng : EngG ρ rt.cn Pr S (baseFr rt) Wc ε us Ct φ)
    (hread : LeadSec rt Pr lead S Wc ε us Ct φ βL βS) :
    FrozenGR rt Pr lead S (fun k => βL k + βS k) :=
  frozenGR_of_engine hsep (fun x y hxy => (heng x y hxy).1 ρ.clock le_rfl) hread

end W6

/-! ### Consumer check: the W6 clause and the share clause of `RowLeafP` -/

section Leaf
open ImbrieModel QUO2aRun QRM12N QPFRowRad QPGeoFz

variable (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) (Λp : QPBXTCCertP.LeadProv) (C : I1BRun.Consts)
  (dstar : ℝ) (sp : ℕ → ℝ)

/-- **`RowLeafP` with its W6 clause from the engine.** At the row and pair set of the leaf of record: W5
(`SensGR`), W4 (`RelModGC`) and W7 (`WProdOff`) as they stand; W6 at the share `βL + βS` from (SEP-all), the
engine at the all-frozen pair (frames `baseFr`, table modes `modeOf tst`, columns the pivot coordinates) and
the read interface; and the share condition `βL + βS + frameFz ≤ betaFz`. -/
theorem rowLeafP_of_engine (G : QPBXTCCertP.DRGeoP) (Ld : Ledg) {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : QPT2Cat.T2Class} (P : QPBXTCCert.Plan T F γ L e n c C dstar) (v : Fin c.rows.length)
    (o : QPBXTCCertP.OwnW) {Wc ε us Ct : ℝ}
    {φ : (rowC T F γ sp L e c (c.rows.get v)).κ → Fin (rowC T F γ sp L e c (c.rows.get v)).L → ℝ}
    {βL βS : (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ}
    (J : Bix → ((rowC T F γ sp L e c (c.rows.get v)).κ → ℝ) → ℝ)
    (θ : Bix → (rowC T F γ sp L e c (c.rows.get v)).κ → ℝ)
    (hs : SensGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))) J)
    (hr : QRRA.RelModGC (rowC T F γ sp L e c (c.rows.get v))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPDR.piv (P.d.pivot (P.d.group v))) θ)
    (hw : QFGeoLedP.WProdOff (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (QPGateL.domRGap T F γ L e c) (QPDR.piv (P.d.pivot (P.d.group v))) J
      (QRM12.Mθ (rowC T F γ sp L e c (c.rows.get v)) 2 θ) Ld
      (fun k => floorK C dstar (P.kind v k)) (QFGeoAuditR2.HomGrpC T F γ G P v))
    (hsep : SepAll (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v))))
    (heng : ∀ x y, JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y →
      EngAt (rowC T F γ sp L e c (c.rows.get v))
        (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))).cn Wc ε us Ct
        (QPDR.piv (P.d.pivot (P.d.group v))) φ
        (baseFr (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))) x) x y
        (rowC T F γ sp L e c (c.rows.get v)).clock)
    (hread : LeadSec (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPBXTCCertP.OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v))) Wc ε us Ct φ
      βL βS)
    (hβ : ∀ k ∈ QPDR.piv (P.d.pivot (P.d.group v)),
      βL k + βS k + frameFz C dstar (P.kind v k) ≤ betaFz C dstar (P.kind v k)) :
    QFGeoAuditR3Top.RowLeafP T F γ Λp C dstar sp G Ld P v o := by
  have hf : FrozenGR (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v)))
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (QPBXTCCertP.OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v)))
      (fun k => βL k + βS k) := frozenGR_of_engine hsep heng hread
  exact ⟨J, θ, fun k => βL k + βS k, hs, hr, hf, hβ, hw⟩

end Leaf

/-! ## 4. W4: the two halves of the relative modulus -/

section W4
open MBL PX PX.RS QUO2aRun QUO2a QPFRow QPFRowGen QPDRA2

variable (ρ : FormalRow)

/-- **The birth matrix of the birth `b` in the `Φ`-run of `routeAC` at the sample `y` with the frame tuple
`p`** (after the completed pass of clock `b.1`; parameters of the base point `x`, as in `QRRA.KgCG`). -/
abbrev KPhi (x y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (b : Bix) : Op ρ.L :=
  birthOp (QPFRow.W ρ x).P (FC.wPassC ρ.par' (QPFRow.W ρ y)
    (runG ρ (mixProv ρ.tst (frzProv p) (ownG ρ y)) (modeOf ρ.tst) y b.1)) b.2.1 b.2.2.1

/-- The gauge run is the `Φ`-run at its own frames (the run form of `QPFRow.phi_piG`). -/
theorem runG_phi_pi (T : Bix → Prop) (cn : TabMode) (pv : (ρ.κ → ℝ) → Prov ρ.L) (x y : ρ.κ → ℝ)
    (N : ℕ) :
    runG ρ (mixProv T (frzProv (piG ρ T cn pv x y)) (ownG ρ y)) cn y N =
      runG ρ (gaugeProvG ρ T pv x y) cn y N := by
  have h : mixProv T (frzProv (piG ρ T cn pv x y)) (ownG ρ y) =
      mixProv T (frzProv (framesG ρ (gaugeProvG ρ T pv x y) cn y)) (gaugeProvG ρ T pv x y) := by
    funext j q Z
    by_cases hT : T (j, q)
    · simp only [mixProv, gaugeProvG, hT, ↓reduceIte]
      rfl
    · simp only [mixProv, gaugeProvG, hT, ↓reduceIte]
  rw [h]
  unfold runG framesG
  rw [wRunR_freeze]

/-- **The gauge-run birth matrix of `RelModGC` is `KPhi` at the frame tuple `π x y`.** -/
theorem kgCG_eq (x y : ρ.κ → ℝ) (b : Bix) :
    QRRA.KgCG ρ x y b = KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b := by
  show birthOp (QPFRow.W ρ x).P (FC.wPassC ρ.par' (QPFRow.W ρ y)
      (runG ρ (gaugeProvG ρ ρ.tst (pvAG ρ) x y) (modeOf ρ.tst) y b.1)) b.2.1 b.2.2.1 =
    birthOp (QPFRow.W ρ x).P (FC.wPassC ρ.par' (QPFRow.W ρ y)
      (runG ρ (mixProv ρ.tst (frzProv (piG ρ ρ.tst (modeOf ρ.tst) (pvAG ρ) x y)) (ownG ρ y))
        (modeOf ρ.tst) y b.1)) b.2.1 b.2.2.1
  rw [runG_phi_pi]

/-- **The base birth matrix of `RelModGC` is `KPhi` at `(x, π x x)`**, with a canonical rule and (TC) at the
tested births of the run at `x` below the clock of `b`. -/
theorem kbG_eq (hD : QPGauge.Canon (ρ.F.D ρ.L)) {x : ρ.κ → ℝ} {b : Bix}
    (htc : ∀ j' < b.1, QRD7.TabCanonG ρ (modeOf ρ.tst) x j') :
    KbG ρ x b = KPhi ρ x x (piR (QRRA.routeAC ρ) x x) b := by
  rw [← kgCG_eq]
  show birthOp (QPFRow.W ρ x).P (zG ρ x b.1) b.2.1 b.2.2.1 =
    birthOp (QPFRow.W ρ x).P (QRRA.ZgCG ρ x x b.1) b.2.1 b.2.2.1
  rw [QRRA.zgCG_base ρ hD htc]

theorem rho_add (S : Finset ρ.κ) (a b : ρ.κ → ℝ) (x y : ρ.κ → ℝ) :
    rho S (fun k => a k + b k) x y = rho S a x y + rho S b x y := by
  unfold rho
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **W4 from its two halves.** `hF` (frame half): at the fixed sample `y`, the birth matrix moves by at
most `g ρ_S(θF)` between the frame tuples `π x y` and `π x x` (a frame sensitivity of the birth matrix, of
S2's kind, composed with the endpoint bounds of the earlier births; NOT the two-sample engine). `hS` (sample
half): at the fixed frame tuple `π x x`, it moves by at most `g ρ_S(θS)` between the samples `y` and `x`
(the two-sample engine's kind). -/
theorem relModGC_of_split {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    (θF θS : Bix → ρ.κ → ℝ) (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (htc : ∀ x y, Pr x y → ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (hF : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b - KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (θF b) x y)
    (hS : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b - KPhi ρ x x (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (θS b) x y) :
    QRRA.RelModGC ρ Pr S (fun b k => θF b k + θS b k) := by
  intro x y hxy b hb
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 (Finset.mem_filter.1 hb).1).1
  rw [kgCG_eq, kbG_eq ρ hD (fun j' hj' => htc x y hxy j' (lt_trans hj' hbc)), rho_add, mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hF x y hxy b hb) (hS x y hxy b hb))

/-- **The birth matrix of `b` in the all-frozen run** at the sample `y`, frames `p`, table modes `cn`. -/
abbrev KFrz (cn : TabMode) (x y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (b : Bix) : Op ρ.L :=
  birthOp (QPFRow.W ρ x).P (FC.wPassC ρ.par' (QPFRow.W ρ y) (runG ρ (frzProv p) cn y b.1)) b.2.1 b.2.2.1

/-- **At the base point the `Φ`-run's birth matrix is the all-frozen run's** (proved: `wRunR_freeze`). -/
theorem kPhi_base (x : ρ.κ → ℝ) (b : Bix) :
    KPhi ρ x x (piR (QRRA.routeAC ρ) x x) b =
      KFrz ρ (modeOf ρ.tst) x x (baseFr (QRRA.routeAC ρ) x) b := by
  show birthOp (QPFRow.W ρ x).P (FC.wPassC ρ.par' (QPFRow.W ρ x)
      (runG ρ (QFInrSepII.phiProv (QRRA.routeAC ρ) (piR (QRRA.routeAC ρ) x x) x) (modeOf ρ.tst) x b.1))
      b.2.1 b.2.2.1 =
    birthOp (QPFRow.W ρ x).P (FC.wPassC ρ.par' (QPFRow.W ρ x)
      (runG ρ (frzProv (framesG ρ (QFInrSepII.phiProv (QRRA.routeAC ρ) (piR (QRRA.routeAC ρ) x x) x)
        (modeOf ρ.tst) x)) (modeOf ρ.tst) x b.1)) b.2.1 b.2.2.1
  rw [runG_frz_self]

/-- **(SEP-K) (NAMED, OPEN).** At every pair and frozen birth, the birth matrix in the `Φ`-run at `y` with
the frame tuple `π x x` is the one of the all-frozen run at `y` with the base frames: the births outside
`T` before `b` may be frozen at the base point's rotations without changing the birth matrix of `b`. -/
def SepAllK (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) : Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
    KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b =
      KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b

/-- **The sample half of W4 is the all-frozen pair, read at the birth matrix** (under (SEP-K)). -/
theorem relSample_of_frz {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} (θS : Bix → ρ.κ → ℝ)
    (hsep : SepAllK ρ Pr)
    (hK : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b -
          KFrz ρ (modeOf ρ.tst) x x (baseFr (QRRA.routeAC ρ) x) b‖ ≤ gLG ρ x b * rho S (θS b) x y) :
    ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b - KPhi ρ x x (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (θS b) x y := by
  intro x y hxy b hb
  rw [hsep x y hxy b hb, kPhi_base]
  exact hK x y hxy b hb

/-- **The arithmetic of the entry decay.** The envelope of a new table of core size `n` at the spatial floor
`f` is at most `Wc Ct n ε^{w dq}` as soon as `w · dq ≤ us · f` (e.g. `f ≥ dq / Cφ` and `w ≤ us / Cφ`). -/
theorem env_entry {Wc ε us Ct w dq f : ℝ} (n : ℕ) (hW : 0 ≤ Wc) (hCt : 0 ≤ Ct) (h0 : 0 < ε)
    (h1 : ε ≤ 1) (hf : w * dq ≤ us * f) (hf0 : 0 ≤ f) :
    QPS2.env Wc ε us (Ct * n) 0 0 f ≤ Wc * (Ct * n) * ε ^ (w * dq) := by
  unfold QPS2.env
  have hm : max (max ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ)) f = f := by
    simp only [Nat.cast_zero, max_self]
    exact max_eq_right hf0
  rw [hm, abs_of_nonneg (mul_nonneg hCt (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h0 h1 hf)
    (mul_nonneg hW (mul_nonneg hCt (Nat.cast_nonneg n)))

end W4

end QFEgNeed
