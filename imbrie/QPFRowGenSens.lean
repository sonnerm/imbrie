import imbrie.QPFRowRing
import imbrie.QUP5Sens
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPDRA2Ext
import imbrie.I1WRun
import imbrie.QPT1Price
import imbrie.QPRLKey

/-! # QPFRowGenSens · P5's ledger lemma at the generic row, on a pair set (S2, mechanical part)

Round 1 of `QA_ROADMAP.md`, item 6 (log `QP_FROWGEN_log.md`). A copy of Dan's `QUP5.LedgerLip`,
`QUP5.sens_of_ledgerLip`, `QUP5.LedgerSplit`, `QUP5.ledgerLip_of_split` (file `QUP5Sens.lean`) at the
generic formal row `QPFRow.FormalRow`, on an arbitrary point set `D` and pair set `Pr`
(`QPFRowRad.SensGR`'s form: `JointP` for our rows, radial or line-connected pairs for Dan's), for both
* the real frozen run (`stG`, value `PhiR`, conclusion `QPFRowRad.SensGR`), and
* the ghost-free copy of `QPFRowRing` (`stIsoG`, value `PhiIsoR`, conclusion `QPFRowRing.SensIsoGR`).

**§1. Run facts.** `runG_plus`, `runIsoG_plus`: the roster `plus` is constant along both copies (so the
readout at the Type II labels `lab z I (plus)` compares the same labels); `readG_sub_le`: the readout moves
by at most `2 ‖ΔD‖` (Dan's `phi_sub_le`, `Λ = 2`); `mem_IxG_lt`; `clkG_congr`, `clkIsoG_congr` (the clock
map reads only the frames of the frozen births of its clock).

**§2. The ledger on a pair set**, one statement for any state family `st` (`LedgerLipSt`), its two
instances `LedgerLipGR` (real run) and `LedgerLipIsoGR` (ghost-free copy), the explicit weights `JexpG`
(`J_b(y) = 2 c_b(y) ∏_{k ∈ (b.1, clock)} (1 + θ_k(y))`), and the theorems **`sensGR_of_ledgerLip`**,
**`sensIsoGR_of_ledgerLip`**. The split form: `LedgerSplitSt` (injection + Lipschitz step), with
`ledgerLipGR_of_split`, `ledgerLipIsoGR_of_split`.

**§3. Pair form.** `relP ρ S` (line-connected pairs of `dom`), `sensG_of_GR` (`SensGR` at every `relP S`
gives the pair form `SensG`), `sensIsoG_of_GR`.

**§4. Dan's original as an instance.** `ledgerLipGR_of_ledgerLip`: at every witnessed row of a
`QUO2a.Route`, Dan's `LedgerLip` IS the generic ledger at `rowI` on `relP S` (field by field, by
definition); **`sens_of_ledgerLip_G`**: Dan's conclusion `QUO2a.SensStmt F par' γ Rt (Jexp F θ c)`
re-derived through the generic theorem (`QPFRow.sensStmt_iff`).

What is NOT here (frozen, S2 proper): the per-item two-run invariant and the PV-shell Lipschitz lemma.
They are what would prove `LedgerLipGR.step` (or `LedgerSplitSt.lip`), i.e. the `step` field is the frozen
input.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2aRun QUO2a QPFRow QPDRA2 I1WRun

namespace QPFRowGen

/-! ## 1. Run facts -/

section RunFacts
variable (ρ : FormalRow)

/-- The roster `plus` is constant along the provider copy. -/
theorem runG_plus (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (k : ℕ) :
    (runG ρ R cn y k).Y.st.plus = (start ρ y).st.plus := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- The roster `plus` is constant along the ghost-free copy. -/
theorem runIsoG_plus (R : Prov ρ.L) (cn : TabMode) (y : ρ.κ → ℝ) (k : ℕ) :
    (QPFRowRing.runIsoG ρ R cn y k).Y.st.plus = (start ρ y).st.plus := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- **The readout** (Dan's `QUP5.phi_sub_le`, `Λ = 2`): two states with the same roster have row values
within twice the operator norm of the difference of their references. -/
theorem readG_sub_le (w w' : WSt ρ.L) (h : w.Y.st.plus = w'.Y.st.plus) :
    |readG ρ w - readG ρ w'| ≤ 2 * ‖w.Y.st.D - w'.Y.st.D‖ := by
  unfold readG Weak.eref
  rw [h]
  exact QUP5.abs_row_sub_le _ _ _ _

variable {ρ}

/-- Every frozen birth of a route is born before the row's clock (Dan's `QUP5.mem_Ix_lt`). -/
theorem mem_IxG_lt {rt : RouteG ρ} {b : Bix} (hb : b ∈ IxG rt) : b.1 < ρ.clock :=
  ((mem_bixG ρ).1 (Finset.mem_filter.1 hb).1).1

variable (ρ)

/-- **The frozen run** of `(T, cn)` at `y` with frames `p` (Dan's `QUP5.stF`). -/
abbrev stG (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (k : ℕ) : WSt ρ.L :=
  runG ρ (mixProv T (frzProv p) (ownG ρ y)) cn y k

/-- **Its clock map** (Dan's `QUP5.clkF`). -/
abbrev clkG (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (k : ℕ) :
    WSt ρ.L → WSt ρ.L :=
  wStepR ρ.par' (W ρ y) (mixProv T (frzProv p) (ownG ρ y)) cn (ρ.emb y) 0 k
    (I1OpRun.birthsAt ρ.hist k)

/-- **The frozen ghost-free copy** of `(T, cn)` at `y` with frames `p`. -/
abbrev stIsoG (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (k : ℕ) :
    WSt ρ.L :=
  QPFRowRing.runIsoG ρ (mixProv T (frzProv p) (ownG ρ y)) cn y k

/-- Its clock map (the completed pass, the isolation filter, the births). -/
abbrev clkIsoG (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (k : ℕ) :
    WSt ρ.L → WSt ρ.L :=
  QPFRowRing.wStepF ρ.par' (W ρ y) (mixProv T (frzProv p) (ownG ρ y)) cn (ρ.emb y) 0
    (QPFRowRing.isoFl ρ y) k (I1OpRun.birthsAt ρ.hist k)

theorem stG_succ (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (k : ℕ) :
    stG ρ T cn y p (k + 1) = clkG ρ T cn y p k (stG ρ T cn y p k) := rfl

theorem stIsoG_succ (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (k : ℕ) :
    stIsoG ρ T cn y p (k + 1) = clkIsoG ρ T cn y p k (stIsoG ρ T cn y p k) := rfl

theorem stG_zero (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p p' : Bix → Frm ρ.L) :
    stG ρ T cn y p 0 = stG ρ T cn y p' 0 := rfl

theorem stIsoG_zero (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) (p p' : Bix → Frm ρ.L) :
    stIsoG ρ T cn y p 0 = stIsoG ρ T cn y p' 0 := rfl

theorem phiR_eq (rt : RouteG ρ) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) :
    PhiR rt y p = readG ρ (stG ρ rt.T rt.cn y p ρ.clock) := rfl

theorem phiIsoR_eq (rt : RouteG ρ) (y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) :
    QPFRowRing.PhiIsoR rt y p = readG ρ (stIsoG ρ rt.T rt.cn y p ρ.clock) := rfl

/-- The frames the clock map of clock `k` reads are those of the births of `T` of clock `k`. -/
theorem mix_congr (T : Bix → Prop) (y : ρ.κ → ℝ) {p p' : Bix → Frm ρ.L} {k : ℕ} (hk : k < ρ.clock)
    (h : ∀ b ∈ (bixG ρ).filter T, b.1 = k → p b = p' b) {q : Trip}
    (hq : q ∈ I1OpRun.birthsAt ρ.hist k) (Z : GState ρ.L) :
    mixProv T (frzProv p) (ownG ρ y) k q Z = mixProv T (frzProv p') (ownG ρ y) k q Z := by
  unfold mixProv frzProv
  by_cases hT : T (k, q)
  · simp only [hT, ↓reduceIte]
    exact h (k, q) (Finset.mem_filter.2 ⟨(mem_bixG ρ).2 ⟨hk, hq⟩, hT⟩) rfl
  · simp only [hT, ↓reduceIte]

/-- **The clock map reads the frames of the frozen births of that clock only** (Dan's
`QUP5.clkF_congr`). -/
theorem clkG_congr (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) {p p' : Bix → Frm ρ.L} {k : ℕ}
    (hk : k < ρ.clock) (h : ∀ b ∈ (bixG ρ).filter T, b.1 = k → p b = p' b) (z : WSt ρ.L) :
    clkG ρ T cn y p k z = clkG ρ T cn y p' k z :=
  wStepR_congr ρ.par' _ _ _ k _ z (fun _ hq => mix_congr ρ T y hk h hq _) (fun _ _ => rfl)

/-- The same for the ghost-free copy. -/
theorem clkIsoG_congr (T : Bix → Prop) (cn : TabMode) (y : ρ.κ → ℝ) {p p' : Bix → Frm ρ.L} {k : ℕ}
    (hk : k < ρ.clock) (h : ∀ b ∈ (bixG ρ).filter T, b.1 = k → p b = p' b) (z : WSt ρ.L) :
    clkIsoG ρ T cn y p k z = clkIsoG ρ T cn y p' k z := by
  have ht : (fun i => mixProv T (frzProv p) (ownG ρ y) k ((I1OpRun.birthsAt ρ.hist k).get i)
        (QPFRowRing.isoFl ρ y k (FC.wPassC ρ.par' (W ρ y) z))) =
      (fun i => mixProv T (frzProv p') (ownG ρ y) k ((I1OpRun.birthsAt ρ.hist k).get i)
        (QPFRowRing.isoFl ρ y k (FC.wPassC ρ.par' (W ρ y) z))) :=
    funext fun i => mix_congr ρ T y hk h (List.get_mem _ i) _
  unfold clkIsoG QPFRowRing.wStepF
  rw [ht]

end RunFacts

/-! ## 2. The ledger on a pair set -/

section Ledger
variable {ρ : FormalRow}

/-- **The explicit weights of P5** (Dan's `QUP5.Jexp` at one row):
`J_b(y) = 2 · c_b(y) · ∏_{k ∈ [b.1 + 1, clock)} (1 + θ_k(y))`. -/
def JexpG (ρ : FormalRow) (θ : ℕ → (ρ.κ → ℝ) → ℝ) (c : Bix → (ρ.κ → ℝ) → ℝ) :
    Bix → (ρ.κ → ℝ) → ℝ :=
  fun b y => 2 * c b y * QUP5.prop (fun k => θ k y) b.1 ρ.clock

/-- **The ledger hypotheses for a state family `st`** (any copy whose state at `y` with frames `p` after
clock `k` is `st y p k`), on a point set `D` and a pair set `Pr`: a ledger distance `sd` vanishing on the
diagonal and dominating the reference, excesses `θ ≥ 0`, injections `c ≥ 0` on `D`, and the one-clock
bound of the two based runs (`π x y` against `π x x`) at the pairs of `Pr`. -/
structure LedgerLipSt (rt : RouteG ρ) (st : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℕ → WSt ρ.L)
    (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (sd : WSt ρ.L → WSt ρ.L → ℝ)
    (θ : ℕ → (ρ.κ → ℝ) → ℝ) (c : Bix → (ρ.κ → ℝ) → ℝ) : Prop where
  refl : ∀ z, sd z z ≤ 0
  dom : ∀ z z' : WSt ρ.L, ‖z.Y.st.D - z'.Y.st.D‖ ≤ sd z z'
  θ_nonneg : ∀ k y, 0 ≤ θ k y
  c_nonneg : ∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ c b y
  step : ∀ x y, Pr x y → ∀ k < ρ.clock,
    sd (st y (piR rt x y) (k + 1)) (st y (piR rt x x) (k + 1)) ≤
      (1 + θ k y) * sd (st y (piR rt x y) k) (st y (piR rt x x) k) +
        ∑ b ∈ (IxG rt).filter (fun b => b.1 = k), c b y * dist (piR rt x y b) (piR rt x x b)

/-- **The ledger hypotheses of P5 at a generic row, real frozen run** (Dan's `QUP5.LedgerLip`). -/
abbrev LedgerLipGR (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (sd : WSt ρ.L → WSt ρ.L → ℝ) (θ : ℕ → (ρ.κ → ℝ) → ℝ) (c : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  LedgerLipSt rt (stG ρ rt.T rt.cn) D Pr sd θ c

/-- **The ledger hypotheses of P5 at a generic row, ghost-free copy** (`QPFRowRing.runIsoG`). -/
abbrev LedgerLipIsoGR (rt : RouteG ρ) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (sd : WSt ρ.L → WSt ρ.L → ℝ) (θ : ℕ → (ρ.κ → ℝ) → ℝ) (c : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  LedgerLipSt rt (stIsoG ρ rt.T rt.cn) D Pr sd θ c

/-- **The core** (Dan's proof of `sens_of_ledgerLip`, for any state family whose start does not depend
on the frames, whose roster at the clock does not either, and whose value is the readout at the clock). -/
theorem sens_of_ledgerLipSt {rt : RouteG ρ} {st : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℕ → WSt ρ.L}
    {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {sd : WSt ρ.L → WSt ρ.L → ℝ}
    {θ : ℕ → (ρ.κ → ℝ) → ℝ} {c : Bix → (ρ.κ → ℝ) → ℝ} (Φ : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ)
    (hΦ : ∀ y p, Φ y p = readG ρ (st y p ρ.clock))
    (h0 : ∀ y p p', st y p 0 = st y p' 0)
    (hplus : ∀ y p p', (st y p ρ.clock).Y.st.plus = (st y p' ρ.clock).Y.st.plus)
    (h : LedgerLipSt rt st D Pr sd θ c) :
    (∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ JexpG ρ θ c b y) ∧
      ∀ x y, Pr x y → |Φ y (piR rt x y) - Φ y (piR rt x x)| ≤
        ∑ b ∈ IxG rt, JexpG ρ θ c b y * dist (piR rt x y b) (piR rt x x b) := by
  have hθ : ∀ (y : ρ.κ → ℝ) k, 0 ≤ 1 + θ k y := fun y k => by linarith [h.θ_nonneg k y]
  refine ⟨fun b hb y hy => ?_, fun x y hxy => ?_⟩
  · exact mul_nonneg (mul_nonneg zero_le_two (h.c_nonneg b hb y hy)) (QUP5.prop_nonneg (hθ y) _ _)
  · have hread : |Φ y (piR rt x y) - Φ y (piR rt x x)| ≤
        2 * sd (st y (piR rt x y) ρ.clock) (st y (piR rt x x) ρ.clock) := by
      rw [hΦ, hΦ]
      exact (readG_sub_le ρ _ _ (hplus y _ _)).trans
        (mul_le_mul_of_nonneg_left (h.dom _ _) zero_le_two)
    have h00 : sd (st y (piR rt x y) 0) (st y (piR rt x x) 0) ≤ 0 := by
      rw [h0 y (piR rt x y) (piR rt x x)]
      exact h.refl _
    have hs := QUP5.sens_of_ledger (IxG rt) Prod.fst ρ.clock (fun b hb => mem_IxG_lt hb)
      (fun p => Φ y p) (fun p k => st y p k) sd 2 (fun k => θ k y) (fun b => c b y)
      (piR rt x y) (piR rt x x) zero_le_two (hθ y) h00 (fun k hk => h.step x y hxy k hk) hread
    refine hs.trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    simp only [JexpG]

/-- **P5 at a generic row on a pair set from the ledger hypotheses** (Dan's `QUP5.sens_of_ledgerLip`),
with the explicit weights `JexpG`. -/
theorem sensGR_of_ledgerLip {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {sd : WSt ρ.L → WSt ρ.L → ℝ} {θ : ℕ → (ρ.κ → ℝ) → ℝ} {c : Bix → (ρ.κ → ℝ) → ℝ}
    (h : LedgerLipGR rt D Pr sd θ c) : QPFRowRad.SensGR rt D Pr (JexpG ρ θ c) :=
  sens_of_ledgerLipSt (PhiR rt) (phiR_eq ρ rt) (stG_zero ρ rt.T rt.cn)
    (fun y _ _ => (runG_plus ρ _ _ y _).trans (runG_plus ρ _ _ y _).symm) h

/-- **P5 of the ghost-free copy on a pair set from its ledger hypotheses**, same weights. With
`QPFRowRing.sensGR_of_ringBlind` this gives P5 of the row under `RingBlindGR`. -/
theorem sensIsoGR_of_ledgerLip {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {sd : WSt ρ.L → WSt ρ.L → ℝ} {θ : ℕ → (ρ.κ → ℝ) → ℝ}
    {c : Bix → (ρ.κ → ℝ) → ℝ} (h : LedgerLipIsoGR rt D Pr sd θ c) :
    QPFRowRing.SensIsoGR rt D Pr (JexpG ρ θ c) :=
  sens_of_ledgerLipSt (QPFRowRing.PhiIsoR rt) (phiIsoR_eq ρ rt) (stIsoG_zero ρ rt.T rt.cn)
    (fun y _ _ => (runIsoG_plus ρ _ _ y _).trans (runIsoG_plus ρ _ _ y _).symm) h

/-- **P5 of the row through the ghost-free copy**: the ledger of the ghost-free copy and `RingBlindGR`. -/
theorem sensGR_of_ledgerLipIso_ringBlind {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {sd : WSt ρ.L → WSt ρ.L → ℝ} {θ : ℕ → (ρ.κ → ℝ) → ℝ}
    {c : Bix → (ρ.κ → ℝ) → ℝ} (hb : QPFRowRing.RingBlindGR rt Pr)
    (h : LedgerLipIsoGR rt D Pr sd θ c) : QPFRowRad.SensGR rt D Pr (JexpG ρ θ c) :=
  QPFRowRing.sensGR_of_ringBlind hb (sensIsoGR_of_ledgerLip h)

/-- **The split form** for a state family with clock maps `clk` (Dan's `QUP5.LedgerSplit`): one injection
step at a fixed state (`inj`: the two clock maps at the gauge-framed state) and one Lipschitz step at the
base frames (`lip`). -/
structure LedgerSplitSt (rt : RouteG ρ) (st : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℕ → WSt ρ.L)
    (clk : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℕ → WSt ρ.L → WSt ρ.L)
    (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (sd : WSt ρ.L → WSt ρ.L → ℝ)
    (θ : ℕ → (ρ.κ → ℝ) → ℝ) (c : Bix → (ρ.κ → ℝ) → ℝ) : Prop where
  refl : ∀ z, sd z z ≤ 0
  dom : ∀ z z' : WSt ρ.L, ‖z.Y.st.D - z'.Y.st.D‖ ≤ sd z z'
  tri : ∀ a b c, sd a c ≤ sd a b + sd b c
  θ_nonneg : ∀ k y, 0 ≤ θ k y
  c_nonneg : ∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ c b y
  inj : ∀ x y, Pr x y → ∀ k < ρ.clock,
    sd (clk y (piR rt x y) k (st y (piR rt x y) k)) (clk y (piR rt x x) k (st y (piR rt x y) k)) ≤
      ∑ b ∈ (IxG rt).filter (fun b => b.1 = k), c b y * dist (piR rt x y b) (piR rt x x b)
  lip : ∀ x y, Pr x y → ∀ k < ρ.clock,
    sd (clk y (piR rt x x) k (st y (piR rt x y) k)) (clk y (piR rt x x) k (st y (piR rt x x) k)) ≤
      (1 + θ k y) * sd (st y (piR rt x y) k) (st y (piR rt x x) k)

theorem ledgerLipSt_of_split {rt : RouteG ρ} {st : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℕ → WSt ρ.L}
    {clk : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℕ → WSt ρ.L → WSt ρ.L}
    {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {sd : WSt ρ.L → WSt ρ.L → ℝ}
    {θ : ℕ → (ρ.κ → ℝ) → ℝ} {c : Bix → (ρ.κ → ℝ) → ℝ}
    (hsucc : ∀ y p k, st y p (k + 1) = clk y p k (st y p k))
    (h : LedgerSplitSt rt st clk D Pr sd θ c) : LedgerLipSt rt st D Pr sd θ c where
  refl := h.refl
  dom := h.dom
  θ_nonneg := h.θ_nonneg
  c_nonneg := h.c_nonneg
  step x y hxy k hk := by
    rw [hsucc, hsucc]
    exact QUP5.step_of_split sd h.tri _ _ _ _ _ _ (h.inj x y hxy k hk) (h.lip x y hxy k hk)

/-- The split form of the real frozen run gives its ledger (Dan's `QUP5.ledgerLip_of_split`). -/
theorem ledgerLipGR_of_split {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {sd : WSt ρ.L → WSt ρ.L → ℝ} {θ : ℕ → (ρ.κ → ℝ) → ℝ}
    {c : Bix → (ρ.κ → ℝ) → ℝ}
    (h : LedgerSplitSt rt (stG ρ rt.T rt.cn) (clkG ρ rt.T rt.cn) D Pr sd θ c) :
    LedgerLipGR rt D Pr sd θ c :=
  ledgerLipSt_of_split (stG_succ ρ rt.T rt.cn) h

/-- The split form of the ghost-free copy gives its ledger. -/
theorem ledgerLipIsoGR_of_split {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {sd : WSt ρ.L → WSt ρ.L → ℝ} {θ : ℕ → (ρ.κ → ℝ) → ℝ}
    {c : Bix → (ρ.κ → ℝ) → ℝ}
    (h : LedgerSplitSt rt (stIsoG ρ rt.T rt.cn) (clkIsoG ρ rt.T rt.cn) D Pr sd θ c) :
    LedgerLipIsoGR rt D Pr sd θ c :=
  ledgerLipSt_of_split (stIsoG_succ ρ rt.T rt.cn) h

end Ledger

/-! ## 3. The pair form -/

section PairForm
variable {ρ : FormalRow}

/-- The line-connected pairs of `dom` over `S` (the pairs of the pair-form statements of `QPFRow`). -/
def relP (ρ : FormalRow) (S : Finset ρ.κ) (x y : ρ.κ → ℝ) : Prop :=
  x ∈ ρ.dom ∧ y ∈ ρ.dom ∧ Rel ρ.box S x y

/-- **The pair-set form at every `relP S` is the pair form.** -/
theorem sensG_of_GR {rt : RouteG ρ} {J : Bix → (ρ.κ → ℝ) → ℝ}
    (h : ∀ S, QPFRowRad.SensGR rt ρ.dom (relP ρ S) J) : SensG rt J :=
  ⟨(h ∅).1, fun S x hx y hy hr => (h S).2 x y ⟨hx, hy, hr⟩⟩

theorem sensGR_of_G {rt : RouteG ρ} {J : Bix → (ρ.κ → ℝ) → ℝ} (h : SensG rt J) (S : Finset ρ.κ) :
    QPFRowRad.SensGR rt ρ.dom (relP ρ S) J :=
  ⟨h.1, fun x y hxy => h.2 S x hxy.1 y hxy.2.1 hxy.2.2⟩

theorem sensIsoG_of_GR {rt : RouteG ρ} {J : Bix → (ρ.κ → ℝ) → ℝ}
    (h : ∀ S, QPFRowRing.SensIsoGR rt ρ.dom (relP ρ S) J) : QPFRowRing.SensIsoG rt J :=
  ⟨(h ∅).1, fun S x hx y hy hr => (h S).2 x y ⟨hx, hy, hr⟩⟩

end PairForm

/-! ## 4. Dan's original is an instance -/

section Dan
open QPT1Price QPRLK
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **Dan's `LedgerLip` is the generic ledger at every witnessed row**, on the line-connected pairs of
`Dr''` over any `S` (field by field, by definition: `stF = stG`, `piRt = piR`, `Ix = IxG` at `rowI`). -/
theorem ledgerLipGR_of_ledgerLip {Rt : Route F} {sd : (L : ℕ) → I1WRun.WSt L → I1WRun.WSt L → ℝ}
    {θ : QUP5.ClkFam} {c : WtFam} (h : QUP5.LedgerLip F par' γ Rt sd θ c) {L : ℕ} {e : CD.Key}
    {n : ℕ} {r : RowKey''} (hr : (rowBase'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e ≠ 0)
    (S : Finset (coords e)) :
    LedgerLipGR (routeI F par' γ Rt L e n r) (Dr'' F par' γ L e n r)
      (relP (rowI F par' γ L e n r) S) (sd L) (θ L e n r) (c L e n r) where
  refl := h.refl L
  dom := h.dom L
  θ_nonneg := h.θ_nonneg L e n r
  c_nonneg := h.c_nonneg L e n r
  step x y hxy k hk := h.step L e n r hr h0 S x hxy.1 y hxy.2.1 hxy.2.2 k hk

/-- **Dan's `QUP5.sens_of_ledgerLip`, re-derived through the generic row**: same hypotheses, same
conclusion (`QUO2a.SensStmt` with Dan's weights `QUP5.Jexp`). -/
theorem sens_of_ledgerLip_G {Rt : Route F} {sd : (L : ℕ) → I1WRun.WSt L → I1WRun.WSt L → ℝ}
    {θ : QUP5.ClkFam} {c : WtFam} (h : QUP5.LedgerLip F par' γ Rt sd θ c) :
    SensStmt F par' γ Rt (QUP5.Jexp F θ c) :=
  (sensStmt_iff Rt _).2 fun _ _ _ _ hr h0 =>
    sensG_of_GR fun S => sensGR_of_ledgerLip (ledgerLipGR_of_ledgerLip h hr h0 S)

end Dan

end QPFRowGen
