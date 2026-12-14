import imbrie.QFEcR5
import imbrie.QFEgCls

/-! # QFEgR6 · round six, lead `enggeo` (Opus): the radius-frozen pair at geo's end, and frozen worker statements

QA workflow, round six, track `enggeo`. New file; no existing file edited. Log: `imbrie/QF_EG_log_r6.md`.

**D-EC7 (engcore's proposal `QFEcR5.twoR`), taken provisionally at W4.** The sample half of W4
(all-frozen run at `y` against the all-frozen run at `x`, base frames) is split at the radius-frozen run:
its second run has the parameter record (window radii) and the gate disorder of `x` and the start of `y`.
* `KFrzR`: the birth matrix of `b` in that run (`(twoR …).zB`); `kFrzR_diag` (`= KFrz` on the diagonal).
* `RadHalf` (NAMED, OPEN): the radius half, `KFrz x y` against `KFrzR x y` (one start `y`, radii of `y` vs `x`).
* `SampR` (NAMED; for the engine at `twoR`): `KFrzR x y` against `KFrz x x`.
* `relSample_of_twoR`, **`relModGC_of_twoR`**: W4 `RelModGC` at `θF + θN + θR + θS` from the frame half,
  `SepBdK` at `θN`, `RadHalf` at `θR`, `SampR` at `θS`.
The radius half is NOT local in the coordinates (round-six log, decision D-EG6); the split is frozen so
that the engine's sample half can be read at `twoR`, where the radius reads are equal in the two runs.

**Frozen statements for workers (round six).**
* `SumFrzR`, `NeFrzR`, `SampROfEngRFStmt` (task `QFEgSmR`): `SampR` from `QFEcR5.EngRF` at the canonical
  ledger, through the same read as `QFEgEnd.relSample_of_engL`.
* `TabShiftStmt` (task `QFEgShf`, D-EG4 probe (b)): a diagonal term that depends only on the sites outside `Q`
  shifts `QUCore.tabΛ Q` by its difference at the two labels.
* `LedW7Stmt` (task `QFEgLedW`): a ledger with `LedS` at the constants of record and W7's numeric ranges.
* `RecDecayStmt`, `ThetaItDecayStmt`, `DecClassStmt` (task `QFEgDec`): the clock recursion of the frame
  half (`QFEgCls.thetaIt`) stays in a decay class when the weights contract it.

**D-EG6 (new; log §B): the per-coordinate shares of geo's leaf against the window radii.** The rule's
windows `rad ω (boxP …) · δ(grade)` (`QFEcBox.win_withRq_rad`) and gate scales read the Euclidean radius of
boxes reaching `≥ 12358 a_{k−1}` sites beyond a record (`QFEcBox.reach_ge`), and the cutoff of record is
smooth with a transition on `1 < |t| < 2` (`Birth.Stage.Cutoff`). So the TRUE line of a row (spread `−1`: no
frozen birth, `QFGeoNoCone.tst_rowC_neg`) moves with a pivot coordinate at distance `d` from the affected set
through the window of every record near the row whose box contains it, at second order in the record
[paper], with no decay in `d`; the share of an upper entry is `bt^{d/2}` (`Cbox = 2`). Proposal (a): cap the
DR distance at `D0` (`geoIPcap`, §5), so that far pivots are upper entries at distance `D0`; the radius
terms of the line, of W4 and of W7 then fit the share `bt^{D0/2}` for `D0 ≲ 2 c a_1` (`c` the magnitude
rate per grade) [paper].
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QFEgR6

/-! ## 1. The radius-frozen split of W4's sample half -/

section Two
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun I1RLDefs QUNear QUO2aRun QUO2a QPFRow
  QPFRowGen QPRun QPDRA2 QPFRowRad QFEgNeed QFEgR5Sep

variable (ρ : FormalRow)

/-- **The birth matrix of `b` in the radius-frozen run at `y`** (the second run of `QFEcR5.twoR`: parameter
record and gate disorder of `x`, start of `y`, frames `p`). -/
abbrev KFrzR (cn : TabMode) (x y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (b : Bix) : Op ρ.L :=
  birthOp (QPFRow.W ρ x).P ((QFEcR5.twoR ρ cn p x y).zB b.1) b.2.1 b.2.2.1

/-- On the diagonal the radius-frozen run is the all-frozen run at `x`. -/
theorem kFrzR_diag (cn : TabMode) (x : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (b : Bix) :
    KFrzR ρ cn x x p b = KFrz ρ cn x x p b := rfl

/-- `KFrz` is the birth matrix of the second run of the all-frozen pair. -/
theorem kFrz_eq_zB (cn : TabMode) (x y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (b : Bix) :
    KFrz ρ cn x y p b = birthOp (QPFRow.W ρ x).P ((QFEcFrz.two ρ cn p x y).zB b.1) b.2.1 b.2.2.1 := rfl

/-- At the base point, `KFrz` is the birth matrix of the FIRST run of the radius-frozen pair. -/
theorem kFrz_eq_zA_twoR (cn : TabMode) (x y : ρ.κ → ℝ) (p : Bix → Frm ρ.L) (b : Bix) :
    KFrz ρ cn x x p b = birthOp (QPFRow.W ρ x).P ((QFEcR5.twoR ρ cn p x y).zA b.1) b.2.1 b.2.2.1 := rfl

/-- **(NAMED, OPEN) The radius half of W4.** At every pair and frozen birth, the birth matrix of `b` in the
all-frozen run at `y` (radii of `y`) and in the radius-frozen run at `y` (radii of `x`), base frames, differ by
at most `gLG ρ x b · ρ_S(θR b)(x, y)`. -/
def RadHalf (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (θR : Bix → ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
    ‖KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b -
        KFrzR ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b‖ ≤ gLG ρ x b * rho S (θR b) x y

/-- **(NAMED) The sample half at the radius-frozen pair** (the engine's kind, at `twoR`). -/
def SampR (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (θS : Bix → ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
    ‖KFrzR ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b -
        KFrz ρ (modeOf ρ.tst) x x (baseFr (QRRA.routeAC ρ) x) b‖ ≤ gLG ρ x b * rho S (θS b) x y

theorem rho_add3 (S : Finset ρ.κ) (a b c : ρ.κ → ℝ) (x y : ρ.κ → ℝ) :
    rho S (fun k => a k + b k + c k) x y = rho S a x y + rho S b x y + rho S c x y := by
  unfold rho
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The sample half of W4 through the radius-frozen pair**: `SepBdK` (Φ-run against the all-frozen run at
`y`), `RadHalf` (radii of `y` against radii of `x`), `SampR` (the engine at `twoR`). -/
theorem relSample_of_twoR {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} (θN θR θS : Bix → ρ.κ → ℝ)
    (hN : SepBdK ρ Pr S θN) (hR : RadHalf ρ Pr S θR) (hS : SampR ρ Pr S θS) :
    ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b - KPhi ρ x x (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (fun k => θN b k + θR b k + θS b k) x y := by
  intro x y hxy b hb
  rw [kPhi_base, rho_add3, mul_add, mul_add]
  have h1 := hN x y hxy b hb
  have h2 := hR x y hxy b hb
  have h3 := hS x y hxy b hb
  have t1 := norm_sub_le_norm_sub_add_norm_sub (KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b)
    (KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b)
    (KFrz ρ (modeOf ρ.tst) x x (baseFr (QRRA.routeAC ρ) x) b)
  have t2 := norm_sub_le_norm_sub_add_norm_sub (KFrz ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b)
    (KFrzR ρ (modeOf ρ.tst) x y (baseFr (QRRA.routeAC ρ) x) b)
    (KFrz ρ (modeOf ρ.tst) x x (baseFr (QRRA.routeAC ρ) x) b)
  linarith

/-- **W4 through the radius-frozen pair (consumer form of D-EC7).** `RelModGC` at `θF + (θN + θR + θS)`
from the frame half `hF`, `SepBdK` at `θN`, `RadHalf` at `θR`, `SampR` at `θS` (with a canonical rule and
(TC) below the clock). -/
theorem relModGC_of_twoR {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    (θF θN θR θS : Bix → ρ.κ → ℝ) (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (htc : ∀ x y, Pr x y → ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (hF : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x y) b - KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b‖ ≤
        gLG ρ x b * rho S (θF b) x y)
    (hN : SepBdK ρ Pr S θN) (hR : RadHalf ρ Pr S θR) (hS : SampR ρ Pr S θS) :
    QRRA.RelModGC ρ Pr S (fun b k => θF b k + (θN b k + θR b k + θS b k)) :=
  relModGC_of_split ρ θF (fun b k => θN b k + θR b k + θS b k) hD htc hF
    (relSample_of_twoR ρ θN θR θS hN hR hS)

/-! ### Frozen statement for worker `QFEgSmR`: the engine at `twoR` gives `SampR` -/

/-- Summable pending norms after the pass, in the second run of the radius-frozen pair. -/
def SumFrzR : Prop :=
  ∀ (cn : TabMode) (p : Bix → Frm ρ.L) (x y : ρ.κ → ℝ) (j : ℕ),
    Summable fun q => ‖(((QFEcR5.twoR ρ cn p x y).zB j).st.pend.entry q).op‖

/-- Nonempty origins after the pass, in both runs of the radius-frozen pair, below the row's clock. -/
def NeFrzR (cn : TabMode) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (fr : (ρ.κ → ℝ) → Bix → Frm ρ.L) : Prop :=
  ∀ x y, Pr x y → ∀ j, j < ρ.clock →
    (∀ q, (((QFEcR5.twoR ρ cn (fr x) x y).zA j).ori q).I.Nonempty) ∧
      ∀ q, (((QFEcR5.twoR ρ cn (fr x) x y).zB j).ori q).I.Nonempty

/-- **FOR A WORKER (`QFEgSmR`): the sample half at `twoR` from the engine at `twoR`.** The proof should follow
`QFEgEnd.relSample_of_engL` with `QFEcFrz.two` replaced by `QFEcR5.twoR`; the read interface `BirthSecL` is
the one of record (it reads the FIRST run only, which `two` and `twoR` share). -/
def SampROfEngRFStmt : Prop :=
  ∀ (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (Wc ε us : ℝ) (φ : ρ.κ → Fin ρ.L → ℝ)
    (θS : Bix → ρ.κ → ℝ),
    QFEgEnd.BirthReadStmt ρ.L → SumFrzR ρ →
    NeFrzR ρ (modeOf ρ.tst) Pr (baseFr (QRRA.routeAC ρ)) →
    QFEcR5.EngRF ρ (modeOf ρ.tst) Pr S (baseFr (QRRA.routeAC ρ)) Wc ε us φ →
    QFEgEnd.BirthSecL ρ Pr S Wc ε us φ
      (fun x y => QFEcFrz.ledC (QFEcFrz.two ρ (modeOf ρ.tst) (baseFr (QRRA.routeAC ρ) x) x y) Wc ε us φ) θS →
    SampR ρ Pr S θS

end Two

/-! ## 2. Frozen statement for worker `QFEgShf` (D-EG4, probe (b)): the table term under an outside shift -/

section Shift
open MBL Matrix

/-- **FOR A WORKER (`QFEgShf`).** A diagonal term `f` that depends only on the sites outside `Q` is a scalar
on every slice of `Q`, so it shifts the table term `QUCore.tabΛ Q` by `f u − f v` (both slices Hermitian). -/
def TabShiftStmt : Prop :=
  ∀ (L : ℕ) (Q : Finset (Fin L)) (A : Op L) (f : Config L → ℝ),
    (∀ x y : Config L, (∀ i, i ∉ Q → x i = y i) → f x = f y) →
    ∀ u v : Config L,
      (ImbrieModel.BHFibers.slice Q A (ImbrieModel.BHFibers.labels Q u).2).IsHermitian →
      (ImbrieModel.BHFibers.slice Q A (ImbrieModel.BHFibers.labels Q v).2).IsHermitian →
      QUCore.tabΛ Q (A + Matrix.diagonal (fun z => ((f z : ℝ) : ℂ))) u v = QUCore.tabΛ Q A u v + (f u - f v)

end Shift

/-! ## 3. Frozen statement for worker `QFEgLedW`: a ledger for W7 at the constants of record -/

section Ledger
open ImbrieModel QXFinal3

/-- **FOR A WORKER (`QFEgLedW`).** At every `γ` in range and every `δ ≥ 1/10` there is a ledger with
`QFGeoAuditR3Top.LedS` at the constants of record (`QUFin.Csg`, `dstar = 2`), the rule's `ε`, and the ranges
that `QFEgAuditR5W.wProdOff_rec` asks: `0 ≤ lam`, `0 < r ≤ 1 + 1/400000`, `us − r ≤ 10`,
`(1 + ε^δ)/(1 − ε^δ) ≤ Dbar`; and a prefactor `A ≥ ε^{−5}`. -/
def LedW7Stmt (Crec : QRPC.ConstRec) [QRPC.Adm Crec] : Prop :=
  ∀ (P : DisorderLaw) {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (δ : ℝ), 1 / 10 ≤ δ →
    ∃ Ld : QPGeoFz.Ledg, QFGeoAuditR3Top.LedS Ld (QUFin.Csg Crec hγ) 2 ∧
      Ld.ε = ((F3g Crec P QUConst.qStar).P γ).ε ∧ 0 ≤ Ld.lam ∧ 0 < Ld.r ∧ Ld.r ≤ 1 + 1 / 400000 ∧
      Ld.us - Ld.r ≤ 10 ∧ (1 + Ld.ε ^ δ) / (1 - Ld.ε ^ δ) ≤ Ld.Dbar ∧ Ld.ε ^ (-(5 : ℝ)) ≤ Ld.A

end Ledger

/-! ## 4. Frozen statements for worker `QFEgDec`: the decay class of the frame half's clock recursion -/

section Dec
open MBL Matrix ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun I1RLDefs QUNear QUO2aRun QUO2a QPFRow
  QPFRowGen QPRun QPDRA2 QPFRowRad

/-- **FOR A WORKER (`QFEgDec`), abstract form.** On a finite set `U` of births ordered by a clock, a family `θ`
bounded by `M`-weighted sums over earlier births of `θ + r` stays below `(η0 η1 / (1 − η1)) · D` when the
weights contract the class (`Σ M D ≤ η1 D`, `η1 < 1`) and `r ≤ η0 D`. -/
def RecDecayStmt : Prop :=
  ∀ {β κ : Type} (U : Finset β) (clk : β → ℕ) (B : β → Finset β) (M : β → β → ℝ) (θ r D : β → κ → ℝ)
    (η0 η1 : ℝ),
    (∀ b ∈ U, B b ⊆ U) → (∀ b ∈ U, ∀ b' ∈ B b, clk b' < clk b) → (∀ b b', 0 ≤ M b b') →
    0 ≤ η0 → 0 ≤ η1 → η1 < 1 →
    (∀ b ∈ U, ∀ k, r b k ≤ η0 * D b k) →
    (∀ b ∈ U, ∀ k, ∑ b' ∈ B b, M b b' * D b' k ≤ η1 * D b k) →
    (∀ b ∈ U, ∀ k, θ b k ≤ ∑ b' ∈ B b, M b b' * (θ b' k + r b' k)) →
    ∀ b ∈ U, ∀ k, θ b k ≤ (η0 * η1 / (1 - η1)) * D b k

/-- **FOR A WORKER (`QFEgDec`), the instance at the explicit modulus of round five** (`g0 ≡ 1`, as in
`QFEgAuditR5.thetaF`): the clock iteration `QFEgCls.thetaIt` at the row's clock stays in a class `D` that the
block-weighted kernel `JKm b b' · 2 √|Inside (clip B_b')|` contracts. -/
def ThetaItDecayStmt : Prop :=
  ∀ (ρ : FormalRow) (JKm : Bix → Bix → ℝ) (θR D : Bix → ρ.κ → ℝ) (η0 η1 : ℝ),
    (∀ b b', 0 ≤ JKm b b') → (∀ b k, 0 ≤ θR b k) → 0 ≤ η0 → 0 ≤ η1 → η1 < 1 →
    (∀ b ∈ IxG (QRRA.routeAC ρ), ∀ k, θR b k ≤ η0 * D b k) →
    (∀ b ∈ IxG (QRRA.routeAC ρ), ∀ k,
      ∑ b' ∈ QFEgR5Fr.Before ρ b,
        JKm b b' * (2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b'.2.2.1)))) * D b' k ≤
          η1 * D b k) →
    ∀ b ∈ IxG (QRRA.routeAC ρ), ∀ k,
      QFEgCls.thetaIt ρ JKm (fun _ => 1) θR ρ.clock b k ≤ (η0 * η1 / (1 - η1)) * D b k

/-- **FOR A WORKER (`QFEgDec`), the decay class W7 reads.** For `D b k = A ε^{−t·tag b} ε^{w·dq b k}`
(`0 < ε ≤ 1`, `0 ≤ A`, `0 ≤ t`, `0 ≤ w`), with tags nondecreasing along the clock, the entry leg Lipschitz
along a distance `dd` (`dq b k ≤ dq b' k + dd b b'`), and the block-weighted kernel at most
`η b b' · ε^{w·dd b b'}` with `Σ_{b'} η b b' ≤ η1`: the contraction hypothesis of `ThetaItDecayStmt`. -/
def DecClassStmt : Prop :=
  ∀ (ρ : FormalRow) (JKm : Bix → Bix → ℝ) (η : Bix → Bix → ℝ) (dq : Bix → ρ.κ → ℝ) (dd : Bix → Bix → ℝ)
    (A ε t w η1 : ℝ),
    0 < ε → ε ≤ 1 → 0 ≤ A → 0 ≤ t → 0 ≤ w →
    (∀ b ∈ IxG (QRRA.routeAC ρ), ∀ b' ∈ QFEgR5Fr.Before ρ b,
      ((QPGeoFz.tagB ρ b' : ℕ) : ℝ) ≤ ((QPGeoFz.tagB ρ b : ℕ) : ℝ)) →
    (∀ b ∈ IxG (QRRA.routeAC ρ), ∀ b' ∈ QFEgR5Fr.Before ρ b, ∀ k, dq b k ≤ dq b' k + dd b b') →
    (∀ b ∈ IxG (QRRA.routeAC ρ), ∀ b' ∈ QFEgR5Fr.Before ρ b,
      JKm b b' * (2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b'.2.2.1)))) ≤
        η b b' * ε ^ (w * dd b b')) →
    (∀ b ∈ IxG (QRRA.routeAC ρ), ∀ b' ∈ QFEgR5Fr.Before ρ b, 0 ≤ η b b') →
    (∀ b ∈ IxG (QRRA.routeAC ρ), ∑ b' ∈ QFEgR5Fr.Before ρ b, η b b' ≤ η1) →
    ∀ b ∈ IxG (QRRA.routeAC ρ), ∀ k,
      ∑ b' ∈ QFEgR5Fr.Before ρ b,
        JKm b b' * (2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b'.2.2.1)))) *
          (A * ε ^ (-(t * ((QPGeoFz.tagB ρ b' : ℕ) : ℝ))) * ε ^ (w * dq b' k)) ≤
        η1 * (A * ε ^ (-(t * ((QPGeoFz.tagB ρ b : ℕ) : ℝ))) * ε ^ (w * dq b k))

end Dec

/-! ## 5. D-EG6 option (a): the capped DR geometry (PROPOSAL) -/

section Cap
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop QXFinal3 QPSpine QPGeoFz QPPiv9a QRYShM QPBXTCCertYC QPBXTCCls QPClsWin
  QPBXTCCertP QPBXTCCertYH QUY2Erase CLEx

/-- **The capped DR geometry (PROPOSAL, D-EG6 (a))**: `QRGeoKP.geoIP` with the channel-aware distance capped at
`D0`. A pivot coordinate farther than `D0` from the affected set is an upper entry at distance `D0`. -/
def geoIPcap (F : RuleFam) (γ : ℝ) (ι : T2Class → KRow → PX.FH.BirthRec → Prop) (D0 : ℝ) : DRGeoP :=
  ⟨fun c h k => min (distK c h k) D0, 1, safeKP F γ 318, ι⟩

theorem geoIPcap_safe (F : RuleFam) (γ : ℝ) (ι : T2Class → KRow → PX.FH.BirthRec → Prop) (D0 : ℝ) :
    (geoIPcap F γ ι D0).safe = (QRGeoKP.geoIP F γ ι).safe := rfl

theorem geoIPcap_inert (F : RuleFam) (γ : ℝ) (ι : T2Class → KRow → PX.FH.BirthRec → Prop) (D0 : ℝ) :
    (geoIPcap F γ ι D0).inert = (QRGeoKP.geoIP F γ ι).inert := rfl

theorem geoIPcap_cg (F : RuleFam) (γ : ℝ) (ι : T2Class → KRow → PX.FH.BirthRec → Prop) (D0 : ℝ) :
    (geoIPcap F γ ι D0).cg = (QRGeoKP.geoIP F γ ι).cg := rfl

/-- `ReadCov` reads only `inert`: the same at the capped geometry. -/
theorem readCov_cap_iff (F : RuleFam) (γ : ℝ) (ι : T2Class → KRow → PX.FH.BirthRec → Prop) (D0 : ℝ)
    (c : T2Class) : ReadCov (geoIPcap F γ ι D0) c ↔ ReadCov (QRGeoKP.geoIP F γ ι) c := Iff.rfl

/-- The capped distance is the uncapped one below the cap. -/
theorem geoIPcap_dist_of_le (F : RuleFam) (γ : ℝ) (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {D0 : ℝ}
    (c : T2Class) (h : KRow) (k : ℤ × Fin 3) (hk : distK c h k ≤ D0) :
    (geoIPcap F γ ι D0).dist c h k = (QRGeoKP.geoIP F γ ι).dist c h k := by
  show min (distK c h k) D0 = distK c h k
  exact min_eq_left hk

end Cap

end QFEgR6
