import imbrie.QUO2bEnd
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPDRA2Ext

/-! # QUO2bEndRT · QUO2a's frozen P6 for route B with the RUN'S tables: base-point recovery proved

Round of 2026-12-07 20:00, item 2, row `QUO2b`. Log: `QU_O2B_log.md`. QUO2a's F4 (`QU_O2A_log.md`): the
route with the run's own tables (`cn = false`) is admissible for `QUO2a.Route`; there P3b is pure gauge.

* `routeART`: frozen births = tested births (`QUO2a.Tst`), provider `pvA` (aligned), tables as the run writes
  them; `ZgT`, `KgT` (states and birth matrices of its gauge run); `piRtT_eq` (definitional frames).
* `mem_IxT_of_tst`, `slices_herm_tested` (Hermitian slices of a tested birth matrix at `x ∈ Dr`, from
  `SlicesOnGuard` and `QUGCaGate.slice_gaps_Dr`).
* **`zgT_base`**: P3a for the gauge run at its base point, PROVED: at `x ∈ Dr''` the gauge run of base `x` read
  at `x` has the run's post-pass state at every clock (`rotAc_rule` at each tested birth, QUO2a's
  `wRunR_congr`, `runR_own`).
* **`endStmt_alignedRT`**: `QUO2a.EndStmt F par' γ routeART (2 √N_b θ_b)` from: canonical rule, `ε ≥ 0`,
  `hherm`, `hB`, `hctx` (`SlicesOnGuard`), `hrel` (relative modulus). No base-point hypothesis.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Matrix
open MBL ImbrieModel PX PX.PW PX.RS QPRun QPT1Def

namespace QUO2b
open QPT1Price QPRLT1 QPDRA QPRLK QPDRA2

section EndRT
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **Route B with the run's own tables** (QUO2a's F4: admissible for `QUO2a.Route`) and the aligned
provider: the tested births are rotated by `pvA`, every table is written as the run writes it. -/
def routeART : QUO2a.Route F where
  T := fun L e r => QUO2a.Tst F γ L e r.1
  cn := fun _ _ _ _ _ => false
  pv := pvA F par' γ

/-- The post-pass state at clock `j` of the gauge run of base `x`, at `y` (route `routeART`). -/
abbrev ZgT (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (x y : coords e → ℝ) (j : ℕ) : GState L :=
  FC.wPassC par' (WT F par' γ (ofBox e y))
    (QUO2aRun.runR F par' γ L e r.1
      (QUO2a.gaugeProv F γ L e (QUO2a.Tst F γ L e r.1) (pvA F par' γ L e n r) x y)
      (fun _ _ => false) y j)

/-- The birth matrix of the frozen birth `b` in that gauge run. -/
abbrev KgT (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (x y : coords e → ℝ) (b : QUGCaRoot.Bix) :
    Op L :=
  birthOp (F.Pr γ (ofBox e x)) (ZgT F par' γ L e n r x y b.1) b.2.1 b.2.2.1

variable {F par' γ}

theorem mem_IxT {L : ℕ} {e : CD.Key} {r : RowKey''} {b : QUGCaRoot.Bix}
    (hb : b ∈ QUO2a.Ix F (routeART F par' γ) L e r) :
    b ∈ QUGCaRoot.bix F e r ∧ QUO2a.Tst F γ L e r.1 b :=
  Finset.mem_filter.1 hb

theorem piRtT_eq {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x y : coords e → ℝ)
    {b : QUGCaRoot.Bix} (hT : QUO2a.Tst F γ L e r.1 b) :
    ((QUO2a.piRt F par' γ (routeART F par' γ) L e n r x y b : QUO2a.Frm L) :
        unitaryGroup (Config L) ℂ) =
      rotAc (clip L b.2.2.1) (refB F par' γ L e r.1 b.1 b.2 x) (KgT F par' γ L e n r x y b) := by
  show QUO2aRun.mixProv (QUO2a.Tst F γ L e r.1) (pvA F par' γ L e n r x) (QUO2aRun.ownAt F γ L e y)
    b.1 b.2 (ZgT F par' γ L e n r x y b.1) = _
  unfold QUO2aRun.mixProv
  rw [ite_eq_left hT]
  rfl

/-- A tested birth of the row is a birth of `bix`, hence of `Ix`. -/
theorem mem_IxT_of_tst {L : ℕ} {e : CD.Key} {r : RowKey''} {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hT : QUO2a.Tst F γ L e r.1 (j, q)) : (j, q) ∈ QUO2a.Ix F (routeART F par' γ) L e r := by
  refine Finset.mem_filter.2 ⟨?_, hT⟩
  unfold QUGCaRoot.bix
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, List.mem_toFinset]
  exact ⟨j, hT.2.1, q, hT.1, rfl⟩

/-- Hermitian slices of a tested birth matrix at a point of `Dr`, from `SlicesOnGuard` and the test. -/
theorem slices_herm_tested {L : ℕ} {e : CD.Key} {r : RowKey} {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    {x : coords e → ℝ} (hx : x ∈ Dr F par' γ L e r) (hq : q ∈ I1OpRun.birthsAt (decH r.1) k)
    (hB : (clip L q.2.1).Nonempty) (hε : 0 ≤ (F.P γ).ε)
    (hbox : (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (QUDRBirth.zL F par' γ L e r k x).st.k
      q.2.2).sites ⊆ resBox e)
    (hctx : SlicesOnGuard F par' γ L e r k q x) :
    ∀ e' : BHFibers.Outside (clip L q.2.1),
      (BHFibers.slice (clip L q.2.1) (Kb F par' γ L e r k q x) e').IsHermitian := by
  intro e'
  obtain ⟨y', hy'⟩ := hctx e'
  obtain ⟨hA, -⟩ := (QUGCaGate.slice_gaps_Dr hx hq hB hε y').1 hbox
  rw [hy']
  exact hA

/-- **P3a for the gauge run at its base point, PROVED for the run's tables**: at `x ∈ Dr''`, the gauge
run of base `x` read at `x` has the run's post-pass states at every clock (exact recovery `rotAc_rule` at
every tested birth, `QUO2aRun.wRunR_congr`, `runR_own`). -/
theorem zgT_base (hD : ∀ L, QPGauge.Canon (F.D L)) (hε : 0 ≤ (F.P γ).ε) {L : ℕ} {e : CD.Key}
    {n : ℕ} {r : RowKey''} {x : coords e → ℝ} (hx : x ∈ Dr'' F par' γ L e n r)
    (hB : ∀ b ∈ QUO2a.Ix F (routeART F par' γ) L e r, (clip L b.2.2.1).Nonempty)
    (hctx : ∀ b ∈ QUO2a.Ix F (routeART F par' γ) L e r, SlicesOnGuard F par' γ L e r.1 b.1 b.2 x)
    (j : ℕ) : ZgT F par' γ L e n r x x j = QUDRBirth.zL F par' γ L e r.1 j x := by
  have hrun : QUO2aRun.runR F par' γ L e r.1
      (QUO2a.gaugeProv F γ L e (QUO2a.Tst F γ L e r.1) (pvA F par' γ L e n r) x x)
      (fun _ _ => false) x j =
      QUO2aRun.runR F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x j := by
    refine QUO2aRun.wRunR_congr par' _ _ _ _ _ _ j (fun j' _ q hq => ?_) (fun _ _ _ _ => rfl)
    have hs := QUO2aRun.runR_own F par' γ L e r.1 x j'
    unfold QUO2aRun.runR at hs
    rw [hs]
    by_cases hT : QUO2a.Tst F γ L e r.1 (j', q)
    · simp only [QUO2a.gaugeProv, QUO2aRun.mixProv, hT, ↓reduceIte]
      have hb := mem_IxT_of_tst (par' := par') hT
      have hbox : (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
          (QUDRBirth.zL F par' γ L e r.1 j' x).st.k q.2.2).sites ⊆ resBox e := by
        rw [QUDRBirth.zL_k]
        exact hT.2.2
      have hherm := slices_herm_tested hx.1 hT.1 (hB _ hb) hε hbox (hctx _ hb)
      exact rotAc_rule (hD L) _ _ hherm
    · simp only [QUO2a.gaugeProv, QUO2aRun.mixProv, hT, ↓reduceIte]
  show FC.wPassC par' (WT F par' γ (ofBox e x)) (QUO2aRun.runR F par' γ L e r.1
      (QUO2a.gaugeProv F γ L e (QUO2a.Tst F γ L e r.1) (pvA F par' γ L e n r) x x)
      (fun _ _ => false) x j) = _
  rw [hrun, QUO2aRun.runR_own]

/-- **QUO2a's frozen P6 (`QUO2a.EndStmt`) for route B with the run's tables and the aligned provider**,
moduli `M_b(y)_c = 2 √N_b θ_b c`, from: canonical rule, `ε ≥ 0`, `hherm` (Hermitian birth matrices along
the gauge run), `hB` (`clip B ≠ ∅`), `hctx` (`SlicesOnGuard` at the base point), `hrel` (the relative
modulus). The base-point recovery (`hbase` of `endStmt_aligned`) is PROVED here (`zgT_base`). -/
theorem endStmt_alignedRT (hD : ∀ L, QPGauge.Canon (F.D L)) (hε : 0 ≤ (F.P γ).ε)
    (θ : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → QUGCaRoot.Bix → coords e → ℝ)
    (hherm : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      ∀ b ∈ QUO2a.Ix F (routeART F par' γ) L e r, (KgT F par' γ L e n r x y b).IsHermitian)
    (hB : ∀ L e (r : RowKey''), ∀ b ∈ QUO2a.Ix F (routeART F par' γ) L e r,
      (clip L b.2.2.1).Nonempty)
    (hctx : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUO2a.Ix F (routeART F par' γ) L e r,
        SlicesOnGuard F par' γ L e r.1 b.1 b.2 x)
    (hrel : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ S : Finset (coords e), ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        Rel (Ar (F.n γ).τ0 e r.1) S x y → ∀ b ∈ QUO2a.Ix F (routeART F par' γ) L e r,
          ‖KgT F par' γ L e n r x y b - Kb F par' γ L e r.1 b.1 b.2 x‖ ≤
            QUGCaGate.gL F par' γ L e r.1 b.1 b.2 x * QPDRA2.rho S (θ L e n r b) x y) :
    QUO2a.EndStmt F par' γ (routeART F par' γ)
      (fun L e n r b _ c => 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) *
        θ L e n r b c) := by
  intro L e n r hr h0 S x hx y hy hrel' b hb
  obtain ⟨_, hT⟩ := mem_IxT hb
  have hbox : (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L
      (QUDRBirth.zL F par' γ L e r.1 b.1 x).st.k b.2.2.2).sites ⊆ resBox e := by
    rw [QUDRBirth.zL_k]
    exact hT.2.2
  have hq : b.2 ∈ I1OpRun.birthsAt (decH r.1.1) b.1 := hT.1
  have hπx : ((QUO2a.piRt F par' γ (routeART F par' γ) L e n r x x b : QUO2a.Frm L) :
      unitaryGroup (Config L) ℂ) = refB F par' γ L e r.1 b.1 b.2 x := by
    rw [piRtT_eq x x hT]
    have hK : KgT F par' γ L e n r x x b = Kb F par' γ L e r.1 b.1 b.2 x := by
      show birthOp (F.Pr γ (ofBox e x)) (ZgT F par' γ L e n r x x b.1) b.2.1 b.2.2.1 = _
      rw [zgT_base hD hε hx (hB L e r) (hctx L e n r hr h0 x hx) b.1]
    rw [hK]
    exact rotAc_rule (hD L) _ _
      (slices_herm_tested hx.1 hq (hB L e r b hb) hε hbox (hctx L e n r hr h0 x hx b hb))
  have hmain := endpoint_tested_rho (S := S) (y := y) hx.1 hq (hB L e r b hb) hε hbox (hD L)
    (hctx L e n r hr h0 x hx b hb) (KgT F par' γ L e n r x y b) (hherm L e n r hr h0 x hx y hy b hb)
    (hrel L e n r hr h0 S x hx y hy hrel' b hb)
  have e2 : dist (QUO2a.piRt F par' γ (routeART F par' γ) L e n r x y b)
      (QUO2a.piRt F par' γ (routeART F par' γ) L e n r x x b) =
      dist (rotAc (clip L b.2.2.1) (refB F par' γ L e r.1 b.1 b.2 x) (KgT F par' γ L e n r x y b))
        (refB F par' γ L e r.1 b.1 b.2 x) := by
    show dist ((QUO2a.piRt F par' γ (routeART F par' γ) L e n r x y b : QUO2a.Frm L) :
        unitaryGroup (Config L) ℂ)
      ((QUO2a.piRt F par' γ (routeART F par' γ) L e n r x x b : QUO2a.Frm L) :
        unitaryGroup (Config L) ℂ) = _
    rw [piRtT_eq x y hT, hπx]
    rfl
  rw [e2]
  exact hmain

end EndRT

end QUO2b
