import imbrie.QUO2bRun
import imbrie.QUO2aStmt
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPDRA2Ext

/-! # QUO2bEnd · QUO2a's frozen P6 (`QUO2a.EndStmt`) for route B with the aligned provider

Round of 2026-12-07 20:00, item 2, row `QUO2b`. Log: `QU_O2B_log.md`. Imports QUO2a's `QUO2aStmt`
(as built at 20:30 on 2026-12-07; if QUO2a changes it, rebuild this file).

* `pvA`: the aligned comparison provider of base `x` in the shape of `QUO2aRun.Prov` / `QUO2a.Route.pv`
  (`rotAc (clip B) (refOf x j q) (K_B(Z))`, `refOf x j q` = the run's own rotation at `x`);
  `routeA` = QUO2a's route B with it; `Zg`, `Kg`: the post-pass states and birth matrices of the gauge run.
* `piRt_eq`: the comparison frame of a frozen birth is `rotAc (clip B) (refOf x) (K^g_b(x; y))`
  (definitional).
* **`endStmt_aligned`**: `QUO2a.EndStmt` for `routeA` with moduli `M_b(y)_c = 2 √N_b θ_b c`
  (`N_b = 2^{|clip B|}`), from the named hypotheses: canonical rule, `ε ≥ 0`, `hbase` (P3a of the gauge
  run at its base point, QUO2a's side), `hherm` (Hermitian birth matrices along the gauge run), `hB`
  (`clip B ≠ ∅`), `hctx` (`SlicesOnGuard`), `hrel` (relative modulus `‖K^g_b(x; y) − K_b(x)‖ ≤
  g_b(x) ρ_S(θ_b; x, y)`). The gaps come from `QUGCaGate.slice_gaps_Dr` (tested births, `Dr`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Matrix
open MBL ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QUO2b
open QPT1Price QPRLT1 QPDRA QPRLK QPDRA2

section EndB
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **The aligned comparison provider of base `x`** (`handoff_DRO2.md` finding 3) in the shape of
`QUO2aRun.Prov` and of `QUO2a.Route.pv`: the birth `q = (C, B, S)` of history clock `j` gets
`rotAc (clip B) (refOf x j q) (K_B(Z))`, the reference `refOf x j q` being the run's own rotation of that
birth at `x` (`refB`). (`birthOp` reads its parameter record only through `b`, which `F.Pr γ ω` does not
change, so the sample used here is immaterial.) -/
def pvA (L : ℕ) (e : CD.Key) (_n : ℕ) (r : RowKey'') (x : coords e → ℝ) : QUO2aRun.Prov L :=
  fun j q Z => rotAc (clip L q.2.1) (refB F par' γ L e r.1 j q x)
    (birthOp (F.Pr γ (ofBox e x)) Z q.1 q.2.1)

/-- Route B of `QUO2aStmt` with the aligned provider. -/
abbrev routeA : QUO2a.Route F := QUO2a.routeB F γ (pvA F par' γ)

/-- The post-pass state at clock `j` of the gauge run of base `x`, read at `y` (route B, aligned
provider). -/
abbrev Zg (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (x y : coords e → ℝ) (j : ℕ) : GState L :=
  FC.wPassC par' (WT F par' γ (ofBox e y))
    (QUO2aRun.runR F par' γ L e r.1
      (QUO2a.gaugeProv F γ L e (QUO2a.Tst F γ L e r.1) (pvA F par' γ L e n r) x y)
      (QUO2aRun.modeOf (QUO2a.Tst F γ L e r.1)) y j)

/-- The birth matrix of the frozen birth `b` in the gauge run of base `x`, at `y`. -/
abbrev Kg (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (x y : coords e → ℝ) (b : QUGCaRoot.Bix) :
    Op L :=
  birthOp (F.Pr γ (ofBox e x)) (Zg F par' γ L e n r x y b.1) b.2.1 b.2.2.1

variable {F par' γ}

theorem mem_Ix {L : ℕ} {e : CD.Key} {r : RowKey''} {b : QUGCaRoot.Bix}
    (hb : b ∈ QUO2a.Ix F (routeA F par' γ) L e r) :
    b ∈ QUGCaRoot.bix F e r ∧ QUO2a.Tst F γ L e r.1 b :=
  Finset.mem_filter.1 hb

/-- **The comparison frames of route B with the aligned provider** at a frozen birth:
`π x y b = rotAc (clip B) (refOf x b) (K^g_b(x; y))`. Definitional. -/
theorem piRt_eq {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x y : coords e → ℝ)
    {b : QUGCaRoot.Bix} (hT : QUO2a.Tst F γ L e r.1 b) :
    ((QUO2a.piRt F par' γ (routeA F par' γ) L e n r x y b : QUO2a.Frm L) :
        unitaryGroup (Config L) ℂ) =
      rotAc (clip L b.2.2.1) (refB F par' γ L e r.1 b.1 b.2 x) (Kg F par' γ L e n r x y b) := by
  show QUO2aRun.mixProv (QUO2a.Tst F γ L e r.1) (pvA F par' γ L e n r x) (QUO2aRun.ownAt F γ L e y)
    b.1 b.2 (Zg F par' γ L e n r x y b.1) = _
  unfold QUO2aRun.mixProv
  rw [ite_eq_left hT]
  rfl

/-- **FROZEN-STATEMENT DISCHARGE: P6 (`QUO2a.EndStmt`) for route B with the aligned provider**, with the
moduli `M_b(y)_c = 2 √N_b θ_b c` (`N_b = 2^{|clip B|}`, independent of `y`). Named hypotheses:
* `hD`: the family's rule is canonical (`Dfull` at `F3`: `QPDFull.Dfull_canon`); `hε`: `ε ≥ 0`;
* `hbase` (P3a for the gauge run at its base point; QUO2a's side): at `x`, the gauge run of base `x`
  has the run's post-pass state at the clock of every frozen birth;
* `hherm`: the gauge run's birth matrices are Hermitian;
* `hB`: the frozen births meet the volume (`clip B ≠ ∅`);
* `hctx`: `SlicesOnGuard` (the birth matrix at `x` is read on its guard);
* `hrel`: the relative modulus of the gauge run's birth matrix with respect to the gap at the base
  point, `‖K^g_b(x; y) − K_b(x)‖ ≤ g_b(x) · Σ_{c∈S} θ_b c |x_c − y_c|` (DR's `‖∂K_B‖/g_B`). -/
theorem endStmt_aligned (hD : ∀ L, QPGauge.Canon (F.D L)) (hε : 0 ≤ (F.P γ).ε)
    (θ : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → QUGCaRoot.Bix → coords e → ℝ)
    (hbase : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUO2a.Ix F (routeA F par' γ) L e r,
        Zg F par' γ L e n r x x b.1 = QUDRBirth.zL F par' γ L e r.1 b.1 x)
    (hherm : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      ∀ b ∈ QUO2a.Ix F (routeA F par' γ) L e r, (Kg F par' γ L e n r x y b).IsHermitian)
    (hB : ∀ L e (r : RowKey''), ∀ b ∈ QUO2a.Ix F (routeA F par' γ) L e r,
      (clip L b.2.2.1).Nonempty)
    (hctx : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUO2a.Ix F (routeA F par' γ) L e r,
        SlicesOnGuard F par' γ L e r.1 b.1 b.2 x)
    (hrel : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ S : Finset (coords e), ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        Rel (Ar (F.n γ).τ0 e r.1) S x y → ∀ b ∈ QUO2a.Ix F (routeA F par' γ) L e r,
          ‖Kg F par' γ L e n r x y b - Kb F par' γ L e r.1 b.1 b.2 x‖ ≤
            QUGCaGate.gL F par' γ L e r.1 b.1 b.2 x * QPDRA2.rho S (θ L e n r b) x y) :
    QUO2a.EndStmt F par' γ (routeA F par' γ)
      (fun L e n r b _ c => 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) *
        θ L e n r b c) := by
  intro L e n r hr h0 S x hx y hy hrel' b hb
  obtain ⟨hbix, hT⟩ := mem_Ix hb
  have hbox : (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
      (QUDRBirth.zL F par' γ L e r.1 b.1 x).st.k b.2.2.2).sites ⊆ resBox e := by
    rw [QUDRBirth.zL_k]
    exact hT.2.2
  have hq : b.2 ∈ I1OpRun.birthsAt (decH r.1.1) b.1 := hT.1
  -- the frames at the base point are the run's own
  have hπx : ((QUO2a.piRt F par' γ (routeA F par' γ) L e n r x x b : QUO2a.Frm L) :
      unitaryGroup (Config L) ℂ) = refB F par' γ L e r.1 b.1 b.2 x := by
    rw [piRt_eq x x hT]
    have hK : Kg F par' γ L e n r x x b = Kb F par' γ L e r.1 b.1 b.2 x := by
      show birthOp (F.Pr γ (ofBox e x)) (Zg F par' γ L e n r x x b.1) b.2.1 b.2.2.1 = _
      rw [hbase L e n r hr h0 x hx b hb]
    rw [hK]
    refine rotAc_rule (hD L) _ _ fun e' => ?_
    obtain ⟨y', hy'⟩ := hctx L e n r hr h0 x hx b hb e'
    obtain ⟨hA, -⟩ := (QUGCaGate.slice_gaps_Dr hx.1 hq (hB L e r b hb) hε y').1 hbox
    rw [hy']
    exact hA
  have hmain := endpoint_tested_rho (S := S) (y := y) hx.1 hq (hB L e r b hb) hε hbox (hD L)
    (hctx L e n r hr h0 x hx b hb) (Kg F par' γ L e n r x y b) (hherm L e n r hr h0 x hx y hy b hb)
    (hrel L e n r hr h0 S x hx y hy hrel' b hb)
  have e2 : dist (QUO2a.piRt F par' γ (routeA F par' γ) L e n r x y b)
      (QUO2a.piRt F par' γ (routeA F par' γ) L e n r x x b) =
      dist (rotAc (clip L b.2.2.1) (refB F par' γ L e r.1 b.1 b.2 x) (Kg F par' γ L e n r x y b))
        (refB F par' γ L e r.1 b.1 b.2 x) := by
    show dist ((QUO2a.piRt F par' γ (routeA F par' γ) L e n r x y b : QUO2a.Frm L) :
        unitaryGroup (Config L) ℂ)
      ((QUO2a.piRt F par' γ (routeA F par' γ) L e n r x x b : QUO2a.Frm L) :
        unitaryGroup (Config L) ℂ) = _
    rw [piRt_eq x y hT, hπx]
    rfl
  rw [e2]
  exact hmain

end EndB

end QUO2b
