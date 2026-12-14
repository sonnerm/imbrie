import imbrie.QUO2bP6
import imbrie.QUP5Alg
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPDRA2Ext
import imbrie.QUO2aRun
import imbrie.QXFinal3

/-! # QUP5Sens · P5 (sensitivity `J`) at the rows: the ledger induction for the frozen run

Round of 2026-12-07 21:00, row `QUP5` (`UP_BRIEF2.md`). Log: `QU_P5_log.md`. Abstract induction and
algebraic layers: `QUP5Alg.lean`.

**The frozen run** of a route `Rt` at `y` with frame tuple `p` (`stF`): QUO2a's provider copy with the
frozen births of `Rt` rotated by `p` and the other births in-run; `PhiRt … y p` is its row value at the
row's clock. Its clock map is `clkF` (`stF_succ`, by `rfl`), and the clock map reads the frames of the
births of that clock only (`clkF_congr`).

**Proved at the row level** (any route):
* `stF_zero`: the frozen runs of all frame tuples start at the same state;
* `phi_sub_le`: **the readout** `|Φ y p − Φ y p'| ≤ 2 ‖D(p) − D(p')‖` (the references at the row's clock;
  `eref` reads diagonal entries), so the readout constant is `Λ = 2`;
* `mem_Ix_lt`: every frozen birth is born before the row's clock.

**The named hypotheses** (`LedgerLip`): a ledger distance `sd` on the run's states that vanishes on the
diagonal and dominates the reference (`‖ΔD‖ ≤ sd`), and the one-clock bound between the two frozen runs
of the based form (`π x y` against `π x x`) with Lipschitz excess `θ_k(y) ≥ 0` and frame injections
`c_b(y) ≥ 0` of the births of that clock. `LedgerSplit` gives the one-clock bound from one injection
step at a fixed state (`inj`) and one Lipschitz step at fixed frames (`lip`, pass + step, ring births
in-run): `ledgerLip_of_split`.

**P5** (`sens_of_ledgerLip`): `QUO2a.SensStmt F par' γ Rt (Jexp F θ c)` with the explicit weights
`J_b(y) = 2 · c_b(y) · ∏_{k = b.1+1}^{jOf − 1} (1 + θ_k(y))`. At `F3 P qStar`: `sens_routeB_F3` (route B,
canonical tables, any comparison provider), `sens_routeART_F3` (the run's tables, QUO2b's route).

**P7 with QUO2b's moduli.** `prod_of_bounds`: `ProdStmt` with `N_b(c) = 2 c̄_b ∏(1 + θ̄_k) M̄_b(c)`
from uniform bounds; `late_free_ART`, `late_core_ART`: the late statements at `F3` for the run's-tables
route from `LedgerLip`, QUO2b's `endStmt_P6` hypotheses, the bounds, and the other frozen statements.
`r3_F3`: at the constants of `late_core` (`QUFin.Cs`, `d* = 2`) a carried record of grade `m + 1` through
a birth whose gap is `ε^{κ_B m}` exceeds the core budget `b̃^m` once `κ_B m > 1 + κ_B`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QUP5
open QPT1Price QPRLT1 QPDRA QPRLK QPDRA2 QUO2aRun

/-- Per-clock Lipschitz excesses `θ_k(y)` of a row (`L e n r k y`). -/
abbrev ClkFam := ℕ → (e : CD.Key) → ℕ → RowKey'' → ℕ → (coords e → ℝ) → ℝ

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **The frozen run of a route at `y` with frames `p`**: its state after clock `k`. -/
abbrev stF (Rt : QUO2a.Route F) (L : ℕ) (e : CD.Key) (r : RowKey'') (y : coords e → ℝ)
    (p : QUO2aRun.Bix → QUO2a.Frm L) (k : ℕ) : I1WRun.WSt L :=
  runR F par' γ L e r.1 (mixProv (Rt.T L e r) (frzProv p) (ownAt F γ L e y)) (Rt.cn L e r) y k

/-- **The clock map of the frozen run** (the completed pass, then the births of the clock, frozen
births rotated by `p`, the others in-run). -/
abbrev clkF (Rt : QUO2a.Route F) (L : ℕ) (e : CD.Key) (r : RowKey'') (y : coords e → ℝ)
    (p : QUO2aRun.Bix → QUO2a.Frm L) (k : ℕ) : I1WRun.WSt L → I1WRun.WSt L :=
  wStepR par' (WT F par' γ (ofBox e y)) (mixProv (Rt.T L e r) (frzProv p) (ownAt F γ L e y))
    (Rt.cn L e r) (ofBox e y) 0 k (I1OpRun.birthsAt (decH r.1.1) k)

variable {F par' γ}

theorem stF_succ (Rt : QUO2a.Route F) (L : ℕ) (e : CD.Key) (r : RowKey'') (y : coords e → ℝ)
    (p : QUO2aRun.Bix → QUO2a.Frm L) (k : ℕ) :
    stF F par' γ Rt L e r y p (k + 1) = clkF F par' γ Rt L e r y p k (stF F par' γ Rt L e r y p k) :=
  rfl

/-- The frozen runs of all frame tuples start at the same state. -/
theorem stF_zero (Rt : QUO2a.Route F) (L : ℕ) (e : CD.Key) (r : RowKey'') (y : coords e → ℝ)
    (p p' : QUO2aRun.Bix → QUO2a.Frm L) :
    stF F par' γ Rt L e r y p 0 = stF F par' γ Rt L e r y p' 0 := rfl

/-- **The readout**: the row value of the frozen run moves by at most twice the operator norm of the
difference of the references at the row's clock (`Λ = 2`). -/
theorem phi_sub_le (Rt : QUO2a.Route F) (L : ℕ) (e : CD.Key) (r : RowKey'') (y : coords e → ℝ)
    (p p' : QUO2aRun.Bix → QUO2a.Frm L) :
    |QUO2a.PhiRt F par' γ Rt L e r y p - QUO2a.PhiRt F par' γ Rt L e r y p'| ≤
      2 * ‖(stF F par' γ Rt L e r y p (jOf F.par e)).Y.st.D -
        (stF F par' γ Rt L e r y p' (jOf F.par e)).Y.st.D‖ :=
  abs_row_sub_le _ _ _ _

/-- Every frozen birth of a row is born before the row's clock. -/
theorem mem_Ix_lt {Rt : QUO2a.Route F} {L : ℕ} {e : CD.Key} {r : RowKey''} {b : QUO2aRun.Bix}
    (hb : b ∈ QUO2a.Ix F Rt L e r) : b.1 < jOf F.par e := by
  have hb' := (Finset.mem_filter.1 hb).1
  unfold QUGCaRoot.bix at hb'
  obtain ⟨k, hk, hbk⟩ := Finset.mem_biUnion.1 hb'
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hbk
  exact Finset.mem_range.1 hk

/-- **The clock map reads the frames of the frozen births of that clock only.** -/
theorem clkF_congr (Rt : QUO2a.Route F) (L : ℕ) (e : CD.Key) (r : RowKey'') (y : coords e → ℝ)
    {p p' : QUO2aRun.Bix → QUO2a.Frm L} {k : ℕ} (hk : k < jOf F.par e)
    (h : ∀ b ∈ QUO2a.Ix F Rt L e r, b.1 = k → p b = p' b) (z : I1WRun.WSt L) :
    clkF F par' γ Rt L e r y p k z = clkF F par' γ Rt L e r y p' k z := by
  refine wStepR_congr par' _ _ _ k _ z (fun q hq => ?_) (fun _ _ => rfl)
  unfold mixProv frzProv
  by_cases hT : Rt.T L e r (k, q)
  · simp only [hT, ↓reduceIte]
    refine h (k, q) (Finset.mem_filter.2 ⟨?_, hT⟩) rfl
    unfold QUGCaRoot.bix
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, List.mem_toFinset]
    exact ⟨k, hk, q, hq, rfl⟩
  · simp only [hT, ↓reduceIte]

end Row

/-! ## The ledger hypotheses and P5 -/

section Ledger
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **The named hypotheses of P5** for a route `Rt`: a ledger distance `sd` on the run's states
(vanishing on the diagonal, dominating the operator norm of the reference), Lipschitz excesses `θ ≥ 0`,
frame injections `c ≥ 0` on the frozen births, and the one-clock bound of the two frozen runs of the
based form (`π x y`, `π x x`) at every point pair of `Dr''` that the statement uses. -/
structure LedgerLip (Rt : QUO2a.Route F) (sd : (L : ℕ) → I1WRun.WSt L → I1WRun.WSt L → ℝ)
    (θ : ClkFam) (c : QUO2a.WtFam) : Prop where
  refl : ∀ L (z : I1WRun.WSt L), sd L z z ≤ 0
  dom : ∀ L (z z' : I1WRun.WSt L), ‖z.Y.st.D - z'.Y.st.D‖ ≤ sd L z z'
  θ_nonneg : ∀ L e n r k (y : coords e → ℝ), 0 ≤ θ L e n r k y
  c_nonneg : ∀ L e n (r : RowKey''), ∀ b ∈ QUO2a.Ix F Rt L e r, ∀ y ∈ Dr'' F par' γ L e n r,
    0 ≤ c L e n r b y
  step : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ S : Finset (coords e), ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (Ar (F.n γ).τ0 e r.1) S x y → ∀ k < jOf F.par e,
        sd L (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x y) (k + 1))
            (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x) (k + 1)) ≤
          (1 + θ L e n r k y) *
              sd L (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x y) k)
                (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x) k) +
            ∑ b ∈ (QUO2a.Ix F Rt L e r).filter (fun b => b.1 = k),
              c L e n r b y * dist (QUO2a.piRt F par' γ Rt L e n r x y b)
                (QUO2a.piRt F par' γ Rt L e n r x x b)

/-- **The explicit weights of P5**: `J_b(y) = 2 · c_b(y) · ∏_{k ∈ [b.1 + 1, jOf)} (1 + θ_k(y))`
(readout constant `2`, the frame injection of the birth at its clock, the Lipschitz excesses of the
later clocks). -/
def Jexp (θ : ClkFam) (c : QUO2a.WtFam) : QUO2a.WtFam :=
  fun L e n r b y => 2 * c L e n r b y * prop (fun k => θ L e n r k y) b.1 (jOf F.par e)

variable {F par' γ}

/-- **P5 for any route from the ledger hypotheses**, with the explicit weights `Jexp`. -/
theorem sens_of_ledgerLip {Rt : QUO2a.Route F} {sd : (L : ℕ) → I1WRun.WSt L → I1WRun.WSt L → ℝ}
    {θ : ClkFam} {c : QUO2a.WtFam} (h : LedgerLip F par' γ Rt sd θ c) :
    QUO2a.SensStmt F par' γ Rt (Jexp F θ c) := by
  intro L e n r hr h0
  have hθ : ∀ (y : coords e → ℝ) k, 0 ≤ 1 + θ L e n r k y := fun y k => by
    linarith [h.θ_nonneg L e n r k y]
  refine ⟨fun b hb y hy => ?_, fun S x hx y hy hrel => ?_⟩
  · exact mul_nonneg (mul_nonneg zero_le_two (h.c_nonneg L e n r b hb y hy))
      (prop_nonneg (hθ y) _ _)
  · have hread : |QUO2a.PhiRt F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x y) -
        QUO2a.PhiRt F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x)| ≤
        2 * sd L (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x y) (jOf F.par e))
          (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x) (jOf F.par e)) :=
      (phi_sub_le Rt L e r y _ _).trans (mul_le_mul_of_nonneg_left (h.dom L _ _) zero_le_two)
    have h00 : sd L (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x y) 0)
        (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x) 0) ≤ 0 := by
      rw [stF_zero Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x)
        (QUO2a.piRt F par' γ Rt L e n r x y)]
      exact h.refl L _
    have hs := sens_of_ledger (QUO2a.Ix F Rt L e r) Prod.fst (jOf F.par e)
      (fun b hb => mem_Ix_lt hb) (fun p => QUO2a.PhiRt F par' γ Rt L e r y p)
      (fun p k => stF F par' γ Rt L e r y p k) (sd L) 2 (fun k => θ L e n r k y)
      (fun b => c L e n r b y) (QUO2a.piRt F par' γ Rt L e n r x y)
      (QUO2a.piRt F par' γ Rt L e n r x x) zero_le_two (hθ y) h00
      (fun k hk => h.step L e n r hr h0 S x hx y hy hrel k hk) hread
    refine hs.trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
    simp only [Jexp]

/-- **One clock = one injection step at a fixed state + one Lipschitz step at fixed frames.**
`inj`: at the state of the gauge-framed run, the two clock maps differ only through the frames of the
frozen births of that clock (`clkF_congr`); `lip`: the clock map at the base frames `π x x` (the
completed pass and the births, ring births in-run) is `(1 + θ)`-Lipschitz between the two states. -/
structure LedgerSplit (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (Rt : QUO2a.Route F)
    (sd : (L : ℕ) → I1WRun.WSt L → I1WRun.WSt L → ℝ)
    (θ : ClkFam) (c : QUO2a.WtFam) : Prop where
  refl : ∀ L (z : I1WRun.WSt L), sd L z z ≤ 0
  dom : ∀ L (z z' : I1WRun.WSt L), ‖z.Y.st.D - z'.Y.st.D‖ ≤ sd L z z'
  tri : ∀ L (a b c : I1WRun.WSt L), sd L a c ≤ sd L a b + sd L b c
  θ_nonneg : ∀ L e n r k (y : coords e → ℝ), 0 ≤ θ L e n r k y
  c_nonneg : ∀ L e n (r : RowKey''), ∀ b ∈ QUO2a.Ix F Rt L e r, ∀ y ∈ Dr'' F par' γ L e n r,
    0 ≤ c L e n r b y
  inj : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ S : Finset (coords e), ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (Ar (F.n γ).τ0 e r.1) S x y → ∀ k < jOf F.par e,
        sd L (clkF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x y) k
              (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x y) k))
            (clkF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x) k
              (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x y) k)) ≤
          ∑ b ∈ (QUO2a.Ix F Rt L e r).filter (fun b => b.1 = k),
            c L e n r b y * dist (QUO2a.piRt F par' γ Rt L e n r x y b)
              (QUO2a.piRt F par' γ Rt L e n r x x b)
  lip : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ S : Finset (coords e), ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (Ar (F.n γ).τ0 e r.1) S x y → ∀ k < jOf F.par e,
        sd L (clkF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x) k
              (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x y) k))
            (clkF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x) k
              (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x) k)) ≤
          (1 + θ L e n r k y) *
            sd L (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x y) k)
              (stF F par' γ Rt L e r y (QUO2a.piRt F par' γ Rt L e n r x x) k)

theorem ledgerLip_of_split {Rt : QUO2a.Route F} {sd : (L : ℕ) → I1WRun.WSt L → I1WRun.WSt L → ℝ}
    {θ : ClkFam} {c : QUO2a.WtFam} (h : LedgerSplit F par' γ Rt sd θ c) :
    LedgerLip F par' γ Rt sd θ c where
  refl := h.refl
  dom := h.dom
  θ_nonneg := h.θ_nonneg
  c_nonneg := h.c_nonneg
  step L e n r hr h0 S x hx y hy hrel k hk := by
    rw [stF_succ, stF_succ]
    exact step_of_split (sd L) (h.tri L) _ _ _ _ _ _ (h.inj L e n r hr h0 S x hx y hy hrel k hk)
      (h.lip L e n r hr h0 S x hx y hy hrel k hk)

end Ledger

/-! ## At `F3 P qStar`: route B (canonical tables) and the run's-tables route -/

section F3
open QXFinal3

/-- **P5 for route B at `F3 P qStar`** (tested births frozen, canonical tables; any comparison
provider), with the explicit weights `Jexp`. -/
theorem sens_routeB_F3 {P : DisorderLaw} {γ : ℝ}
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)
    {sd : (L : ℕ) → I1WRun.WSt L → I1WRun.WSt L → ℝ} {θ : ClkFam} {c : QUO2a.WtFam}
    (h : LedgerLip (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2a.routeB (F3 P QUConst.qStar) γ pv) sd θ c) :
    QUO2a.SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2a.routeB (F3 P QUConst.qStar) γ pv) (Jexp (F3 P QUConst.qStar) θ c) :=
  sens_of_ledgerLip h

/-- **P5 for the run's-tables route at `F3 P qStar`** (QUO2b's `routeART`, aligned provider). -/
theorem sens_routeART_F3 {P : DisorderLaw} {γ : ℝ}
    {sd : (L : ℕ) → I1WRun.WSt L → I1WRun.WSt L → ℝ} {θ : ClkFam} {c : QUO2a.WtFam}
    (h : LedgerLip (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) sd θ c) :
    QUO2a.SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) (Jexp (F3 P QUConst.qStar) θ c) :=
  sens_of_ledgerLip h

end F3

/-! ## P7: the product with the endpoint moduli -/

section Prod
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

theorem prop_mono {θ θ' : ℕ → ℝ} (hθ : ∀ k, 0 ≤ 1 + θ k) (hle : ∀ k, θ k ≤ θ' k) (k0 j : ℕ) :
    prop θ k0 j ≤ prop θ' k0 j :=
  Finset.prod_le_prod₀ (fun k _ => hθ k) (fun k _ => by linarith [hle k])

/-- **`ProdStmt` for the weights `Jexp`** from uniform bounds `c ≤ c̄`, `θ ≤ θ̄`, `0 ≤ M ≤ M̄`:
`N_b(c) = 2 c̄_b ∏_{k ∈ [b.1+1, jOf)} (1 + θ̄_k) M̄_b(c)`. -/
theorem prod_of_bounds {Rt : QUO2a.Route F} {θ : ClkFam} {c : QUO2a.WtFam} {M : QUO2a.EndFam}
    (cb : ℕ → (e : CD.Key) → ℕ → RowKey'' → QUO2aRun.Bix → ℝ)
    (θb : ℕ → (e : CD.Key) → ℕ → RowKey'' → ℕ → ℝ)
    (Mb : ℕ → (e : CD.Key) → ℕ → RowKey'' → QUO2aRun.Bix → coords e → ℝ)
    (hθ : ∀ L e n r k (y : coords e → ℝ), 0 ≤ θ L e n r k y ∧ θ L e n r k y ≤ θb L e n r k)
    (hc : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ b ∈ QUO2a.Ix F Rt L e r, ∀ y ∈ Dr'' F par' γ L e n r,
        0 ≤ c L e n r b y ∧ c L e n r b y ≤ cb L e n r b)
    (hM : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ b ∈ QUO2a.Ix F Rt L e r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ c',
        0 ≤ M L e n r b y c' ∧ M L e n r b y c' ≤ Mb L e n r b c') :
    QUO2a.ProdStmt F par' γ Rt (Jexp F θ c) M
      (fun L e n r b c' => 2 * cb L e n r b * prop (θb L e n r) b.1 (jOf F.par e) * Mb L e n r b c') := by
  intro L e n r hr h0 b hb y hy c'
  obtain ⟨hc0, hc1⟩ := hc L e n r hr h0 b hb y hy
  obtain ⟨hM0, hM1⟩ := hM L e n r hr h0 b hb y hy c'
  have hθ1 : ∀ k, 0 ≤ 1 + θ L e n r k y := fun k => by linarith [(hθ L e n r k y).1]
  have hp := prop_mono hθ1 (fun k => (hθ L e n r k y).2) b.1 (jOf F.par e)
  have hp0 := prop_nonneg hθ1 b.1 (jOf F.par e)
  show 2 * c L e n r b y * prop (fun k => θ L e n r k y) b.1 (jOf F.par e) * M L e n r b y c' ≤ _
  have h1 : 2 * c L e n r b y * prop (fun k => θ L e n r k y) b.1 (jOf F.par e) ≤
      2 * cb L e n r b * prop (θb L e n r) b.1 (jOf F.par e) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hc1 zero_le_two) hp hp0
      (mul_nonneg zero_le_two (hc0.trans hc1))
  exact mul_le_mul h1 hM1 hM0 (mul_nonneg (mul_nonneg zero_le_two (hc0.trans hc1))
    (hp0.trans hp))

end Prod

/-! ## The late statements for the run's-tables route with QUO2b's P6 -/

section LateART
open QXFinal3

/-- QUO2b's moduli `2 √N_b θ_b c`. -/
def Mart (θr : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → QUGCaRoot.Bix → coords e → ℝ) :
    QUO2a.EndFam :=
  fun L e n r b _ c => 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θr L e n r b c

/-- **`late_free` for the run's-tables route at `F3`** from: P5's ledger hypotheses (`LedgerLip`, the
weights `Jexp`), QUO2b's P6 hypotheses (`hstart`, `hctx`, `hrel`; the canonical rule holds at `F3`),
uniform bounds `c ≤ c̄`, `θ ≤ θ̄` and `θr ≥ 0`, and the remaining frozen statements of the route
(P3b, P4, the free closure at `N_b(c) = 2 c̄_b ∏(1 + θ̄_k) · 2 √N_b θr_b(c)`). -/
theorem late_free_ART {P : DisorderLaw} {γ : ℝ}
    {sd : (L : ℕ) → I1WRun.WSt L → I1WRun.WSt L → ℝ} {θ : ClkFam} {c : QUO2a.WtFam} {βf : ℝ}
    (hL : LedgerLip (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) sd θ c)
    (θr : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → QUGCaRoot.Bix → coords e → ℝ)
    (hstart : ∀ L e n (r : RowKey''), ∀ y ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      I1WHerm.HermSt (FC.fstartY (WT (F3 P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e y)).P
        ((F3 P QUConst.qStar).n γ) (maskL e r.1) (ofBox e y) 0 L ((F3 P QUConst.qStar).plus L)).st)
    (hctx : ∀ L e n (r : RowKey''), (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      ∀ x ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ b ∈ QUO2a.Ix (F3 P QUConst.qStar)
        (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) L e r,
        QUO2b.SlicesOnGuard (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 b.1 b.2 x)
    (hrel : ∀ L e n (r : RowKey''), (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      ∀ S : Finset (coords e), ∀ x ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ y ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        Rel (Ar ((F3 P QUConst.qStar).n γ).τ0 e r.1) S x y →
        ∀ b ∈ QUO2a.Ix (F3 P QUConst.qStar)
          (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) L e r,
          ‖QUO2b.KgT (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y b -
              QUO2b.Kb (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 b.1 b.2 x‖ ≤
            QUGCaGate.gL (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 b.1 b.2 x *
              QPDRA2.rho S (θr L e n r b) x y)
    (hθr : ∀ L e n r b c', 0 ≤ θr L e n r b c')
    (cb : ℕ → (e : CD.Key) → ℕ → RowKey'' → QUO2aRun.Bix → ℝ)
    (θb : ℕ → (e : CD.Key) → ℕ → RowKey'' → ℕ → ℝ)
    (hθ : ∀ L e n r k (y : coords e → ℝ), θ L e n r k y ≤ θb L e n r k)
    (hc : ∀ L e n (r : RowKey''), (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      ∀ b ∈ QUO2a.Ix (F3 P QUConst.qStar)
        (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) L e r,
      ∀ y ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r, c L e n r b y ≤ cb L e n r b)
    (hg : QUO2a.GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ))
    (hf : QUO2a.FrozenFreeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) βf)
    (hcl : QUO2a.FreeClosure (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) βf
      (fun L e n r b c' => 2 * cb L e n r b * prop (θb L e n r) b.1 (jOf (F3 P QUConst.qStar).par e) *
        (2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θr L e n r b c'))) :
    QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ := by
  have he := QUO2b.endStmt_P6 (F := F3 P QUConst.qStar) (par' := QUConst.qStar.par1) (γ := γ)
    (fun L => QPDFull.Dfull_canon L) θr hstart hctx hrel
  have hp := prod_of_bounds (Rt := QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (θ := θ) (c := c) (M := Mart θr) cb θb (fun L e n r b c' =>
      2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θr L e n r b c')
    (fun L e n r k y => ⟨hL.θ_nonneg L e n r k y, hθ L e n r k y⟩)
    (fun L e n r hr h0 b hb y hy => ⟨hL.c_nonneg L e n r b hb y hy, hc L e n r hr h0 b hb y hy⟩)
    (fun L e n r _ _ b _ y _ c' => ⟨mul_nonneg (by positivity) (hθr L e n r b c'), le_rfl⟩)
  exact QUO2a.late_free_F3 hg hf (sens_routeART_F3 hL) he hp hcl

/-- **`late_core` for the run's-tables route at `F3`** (same hypotheses for P5, P6, P7; the core form of
P4 with its closure at the same `N_b(c)`). -/
theorem late_core_ART {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    {sd : (L : ℕ) → I1WRun.WSt L → I1WRun.WSt L → ℝ} {θ : ClkFam} {c : QUO2a.WtFam}
    (hL : LedgerLip (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) sd θ c)
    (θr : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → QUGCaRoot.Bix → coords e → ℝ)
    (hstart : ∀ L e n (r : RowKey''), ∀ y ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      I1WHerm.HermSt (FC.fstartY (WT (F3 P QUConst.qStar) QUConst.qStar.par1 γ (ofBox e y)).P
        ((F3 P QUConst.qStar).n γ) (maskL e r.1) (ofBox e y) 0 L ((F3 P QUConst.qStar).plus L)).st)
    (hctx : ∀ L e n (r : RowKey''), (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      ∀ x ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ b ∈ QUO2a.Ix (F3 P QUConst.qStar)
        (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) L e r,
        QUO2b.SlicesOnGuard (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 b.1 b.2 x)
    (hrel : ∀ L e n (r : RowKey''), (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      ∀ S : Finset (coords e), ∀ x ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
      ∀ y ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r,
        Rel (Ar ((F3 P QUConst.qStar).n γ).τ0 e r.1) S x y →
        ∀ b ∈ QUO2a.Ix (F3 P QUConst.qStar)
          (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) L e r,
          ‖QUO2b.KgT (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r x y b -
              QUO2b.Kb (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 b.1 b.2 x‖ ≤
            QUGCaGate.gL (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e r.1 b.1 b.2 x *
              QPDRA2.rho S (θr L e n r b) x y)
    (hθr : ∀ L e n r b c', 0 ≤ θr L e n r b c')
    (cb : ℕ → (e : CD.Key) → ℕ → RowKey'' → QUO2aRun.Bix → ℝ)
    (θb : ℕ → (e : CD.Key) → ℕ → RowKey'' → ℕ → ℝ)
    (hθ : ∀ L e n r k (y : coords e → ℝ), θ L e n r k y ≤ θb L e n r k)
    (hc : ∀ L e n (r : RowKey''), (rowBase'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r).Nonempty →
      jOf (F3 P QUConst.qStar).par e ≠ 0 →
      ∀ b ∈ QUO2a.Ix (F3 P QUConst.qStar)
        (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) L e r,
      ∀ y ∈ Dr'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ L e n r, c L e n r b y ≤ cb L e n r b)
    (hg : QUO2a.GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ))
    (hf : QUO2a.FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ
      (QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ) (QUFin.Cs hγ) 2 QUConst.qStar.CQ
      (fun L e n r b c' => 2 * cb L e n r b * prop (θb L e n r) b.1 (jOf (F3 P QUConst.qStar).par e) *
        (2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θr L e n r b c'))) :
    QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Cs hγ) 2
      QUConst.qStar.CQ := by
  have he := QUO2b.endStmt_P6 (F := F3 P QUConst.qStar) (par' := QUConst.qStar.par1) (γ := γ)
    (fun L => QPDFull.Dfull_canon L) θr hstart hctx hrel
  have hp := prod_of_bounds (Rt := QUO2b.routeART (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (θ := θ) (c := c) (M := Mart θr) cb θb (fun L e n r b c' =>
      2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θr L e n r b c')
    (fun L e n r k y => ⟨hL.θ_nonneg L e n r k y, hθ L e n r k y⟩)
    (fun L e n r hr h0 b hb y hy => ⟨hL.c_nonneg L e n r b hb y hy, hc L e n r hr h0 b hb y hy⟩)
    (fun L e n r _ _ b _ y _ c' => ⟨mul_nonneg (by positivity) (hθr L e n r b c'), le_rfl⟩)
  exact QUO2a.late_core_F3 hγ hg hf (sens_routeART_F3 hL) he hp

end LateART

/-! ## R3 at the constants of `late_core` -/

section R3F3
open QXFinal3

/-- **R3 at the constants of the field `late_core`** (`QUFin.Cs hγ`, `d* = 2`, so `τ = 1`): a frozen
birth of tag `m` whose gap is `ε^{κ_B m}` (the scale of `Dr''`'s test) carrying a record of grade `m + 1`
(mass `b̃^{m+1}`) has `J · M ≥ b̃^{m+1} ε^{−κ_B m}`, which exceeds the core budget `b̃^{τ m}` of
`LateCoreBoxStmt` as soon as `κ_B m > 1 + κ_B` (the dimension factor `2^{|clip B|/2}` and `1/τ₀` only add
to it). -/
theorem r3_F3 {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) (m : ℕ)
    (hm : 1 + (F3 P QUConst.qStar).bp.κB < (F3 P QUConst.qStar).bp.κB * m) :
    (QUFin.Cs hγ).bt ^ (min 1 (2 / (QUFin.Cs hγ).Cbox) * (m : ℝ)) <
      (QUFin.Cs hγ).bt ^ ((m : ℝ) + 1) *
        ((F3 P QUConst.qStar).P γ).ε ^ (-(F3 P QUConst.qStar).bp.κB * (m : ℝ)) := by
  have hε := QXFinal.eps_X hγ
  have hε6 := QUFin.eps_le_sixth hγ
  have hε1 : ((F3 P QUConst.qStar).P γ).ε < 1 := lt_of_le_of_lt hε6 (by norm_num)
  rw [QUFin.Cs_Cbox, QUFin.Cs_bt, QUFin.bs_eq hγ]
  have hmin : min (1 : ℝ) (2 / 2) = 1 := by norm_num
  rw [hmin, one_mul, ← Real.rpow_mul hε.1.le, ← Real.rpow_mul hε.1.le]
  have h := r3_fails (κ := (F3 P QUConst.qStar).bp.κB) (θN := 0) hε.1 hε1 m (by simpa using hm)
  simpa using h

end R3F3

end QUP5
