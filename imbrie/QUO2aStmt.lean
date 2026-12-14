import imbrie.QUO2aRun
import imbrie.QUGCaRoot
import imbrie.QUGCbStmt
import imbrie.QUFin
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRSplit
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPDRA2Ext
import imbrie.QXFinal3

/-! # QUO2aStmt · DR-O2: `Φ`, the frozen statements P3b–P7, the L theorems

Round of 2026-12-07 20:00, row `QUO2a` (`UP_BRIEF2.md`; design `handoff_DRO2.md`). Log: `QU_O2A_log.md`.
The run copy (`runR`, providers, canonical tables, P3a) is `QUO2aRun.lean`.

**Objects** (at a row `r`, frozen set `T` of births, table modes `cn`):
* `Phi T cn y p`: the row value at `y` of the copy in which every birth of `T` takes the FROZEN rotation
  `p b` (`frzProv`) and every other birth keeps the run's own rotation at `y` (`ownAt`); new tables by `cn`.
  It reads `p` only on `T` (`phi_congr`).
* the gauge run of base `x` at `y`: the births of `T` rotated by the provider `pv x` (QUO2b's aligned
  provider `rotA (refOf x)`, kept abstract), the others in-run (`gaugeProv`);
* `piF … x y : Bix → Frm L`: its frames, read along it at `y` (`framesR`). `phi_piF` (P3a (ii)):
  `Φ y (π x y)` IS the gauge run's row value.
* `fe_eq_phi_own` (P3a): `Fe x = Φ x (own frames)` with the run's tables; `gauge_base_of_recovery`: P3b at the
  base point (run's tables) from exact recovery of the provider at the actual run's states.

**Route B (`routeB`)**: `T` = the TESTED births of the row (`Tst`: box in `Q`; `tst_iff`: QUGCb's `Tested`),
canonical tables on them (`handoff_DRO2.md` finding 2), ring births NOT frozen (they keep `sRot` and their
own table). Why not route A: see the log, §§1–2 (`QUGCbStmt.RingInertStmt` speaks of diagonalising rules in the
actual run at one point; no frozen-frame evaluation is such a run, so it is not consumable by the L theorems;
in route B it can serve inside the proof of P3b, for degenerate ring births absorbing a tested birth).

**Frozen statements** (`Prop`s, for any `Route`; per row: `Ix` = frozen births among `QUGCaRoot.bix`):
* `GaugeStmt` (P3b): `Fe y = ` the gauge run of base `x` at `y`, for all `x, y ∈ Dr''`;
* `FrozenFreeStmt βf` (P4, free rows, at the base frame `π x x`, a chosen changed free site);
* `FrozenCoreStmt C d* C_Q N` (P4, core rows: M4 data, card or box, frozen rate `2 b̃^{τm}`, and the core
  closure `Σ_b N_b(c) ≤ b̃^{τm}` on `S`);
* `SensStmt J` (P5, based: `|Φ y (π x y) − Φ y (π x x)| ≤ Σ_b J_b(y) dist(π x y b, π x x b)`);
* `EndStmt M` (P6: `dist(π x y b, π x x b) ≤ Σ_{c∈S} M_b(y)_c |x_c − y_c|`, every `S`);
* `ProdStmt J M N` (P7, product form: `J_b(y) M_b(y)_c ≤ N_b(c)`; QUGCc's gap-proportional weights fit);
* `FreeClosure βf N` (P7: `βf + Σ_b N_b(c) ≤ 2/5`).

**L theorems** (QUGCa's `pairLip_of_productFrames`): `lateFreeEx_of_frozen` gives `QUAudDR.LateFreeExStmt`,
`lateCoreBox_of_frozen` gives `QUFin.LateCoreBoxStmt`; at `F3 P qStar` in the exact types of `QUFin.dr_now`:
`late_free_F3`, `late_core_F3` (at `QUFin.Cs hγ`, `d* = 2`), `dr_of_frozen` (the field `dr`), and the field
forms `late_free_field`, `late_core_field` (the fields `late_free`, `late_core` of `QUFin.RemainingNow`).

**Vacuity** (log §1): with NO frozen birth (`routeNone`) every frozen statement but P4 holds trivially and
P4 is the conclusion (`frozenFree_none_iff`: `FrozenFreeStmt routeNone (2/5) ↔ LateFreeExStmt`); in route
B the same happens at every row without a tested birth (`routeB_eq_fe_of_noTested`: `Φ = Fe` there).
Route B's frozen births pass `Dr''`'s gap test (`routeB_gapOK`, the input of P6). Risk R3:
`r3_condition_fails_Cs` (the handoff's sufficient condition is false at the constants of `late_core`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT1Def

namespace QUO2a
open QPT1Price QPRLT1 QPDR QPDRA QPRLK QPDRA2 QUO2aRun

/-! ## 0. The frame space -/

/-- **The frame space**: unitaries on the configurations, with the `L²` operator-norm distance. -/
def Frm (L : ℕ) : Type := Matrix.unitaryGroup (Config L) ℂ

open scoped Matrix.Norms.L2Operator in
instance instPMFrm (L : ℕ) : PseudoMetricSpace (Frm L) :=
  inferInstanceAs (PseudoMetricSpace (Matrix.unitaryGroup (Config L) ℂ))

/-! ## 1. `Φ`, the gauge run, the comparison frames -/

section Row
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **`Φ`** (`handoff_DRO2.md`): the row value at `y` of the copy in which the births of `T` take the
frozen rotations `p` and every other birth keeps the run's own rotation at `y`; tables by `cn`. -/
def Phi (T : Bix → Prop) (cn : TabMode) (y : coords e → ℝ) (p : Bix → Frm L) : ℝ :=
  FeR F par' γ L e r (mixProv T (frzProv p) (ownAt F γ L e y)) cn y

/-- **The gauge run of base `x` at `y`**: the births of `T` rotated by the provider `pv x`, the others
in-run. -/
def gaugeProv (T : Bix → Prop) (pv : (coords e → ℝ) → Prov L) (x y : coords e → ℝ) : Prov L :=
  mixProv T (pv x) (ownAt F γ L e y)

/-- **The comparison frames `π x y`**: the frames of the gauge run of base `x`, read along it at `y`
(the birth `b` gets `pv x b.1 b.2 (Z_{b.1}(y))`). -/
def piF (T : Bix → Prop) (cn : TabMode) (pv : (coords e → ℝ) → Prov L) (x y : coords e → ℝ) :
    Bix → Frm L :=
  framesR F par' γ L e r (gaugeProv F γ L e T pv x y) cn y

/-- **P3a (ii) at the comparison frames**: `Φ y (π x y)` is the row value of the gauge run of base `x`
at `y`. -/
theorem phi_piF (T : Bix → Prop) (cn : TabMode) (pv : (coords e → ℝ) → Prov L)
    (x y : coords e → ℝ) :
    Phi F par' γ L e r T cn y (piF F par' γ L e r T cn pv x y) =
      FeR F par' γ L e r (gaugeProv F γ L e T pv x y) cn y := by
  have h : mixProv T (frzProv (piF F par' γ L e r T cn pv x y)) (ownAt F γ L e y) =
      mixProv T (frzProv (framesR F par' γ L e r (gaugeProv F γ L e T pv x y) cn y))
        (gaugeProv F γ L e T pv x y) := by
    funext j q Z
    by_cases hT : T (j, q)
    · simp only [mixProv, gaugeProv, hT, ↓reduceIte]
      rfl
    · simp only [mixProv, gaugeProv, hT, ↓reduceIte]
  unfold Phi
  rw [h, FeR_freeze]

/-- **P3a: `Fe x = Φ x (own frames)`**, with the run's tables (`cn = false`): freeze the births of `T` at
the rotations the run produces at `x`. -/
theorem fe_eq_phi_own (T : Bix → Prop) (x : coords e → ℝ) :
    QUT1Ref.Fe F par' γ L e r x =
      Phi F par' γ L e r T (fun _ _ => false) x
        (framesR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x) :=
  fe_eq_own_frames F par' γ L e r T x

/-- **`Φ` reads the frames of the births of `T` only.** -/
theorem phi_congr (T : Bix → Prop) (cn : TabMode) (y : coords e → ℝ) {p p' : Bix → Frm L}
    (h : ∀ b, T b → p b = p' b) :
    Phi F par' γ L e r T cn y p = Phi F par' γ L e r T cn y p' := by
  have hm : mixProv T (frzProv p) (ownAt F γ L e y) =
      mixProv T (frzProv p') (ownAt F γ L e y) := by
    funext j q Z
    by_cases hT : T (j, q)
    · simp only [mixProv, frzProv, hT, ↓reduceIte]
      exact h _ hT
    · simp only [mixProv, hT, ↓reduceIte]
  unfold Phi
  rw [hm]

/-- **With no frozen birth executed and the run's tables, `Φ` is `Fe` at every frame tuple** (`Φ` is then
constant in the frames: the vacuity case of the route). -/
theorem phi_eq_fe_of_none (T : Bix → Prop) (cn : TabMode) (y : coords e → ℝ) (p : Bix → Frm L)
    (hT : ∀ j < jOf F.par e, ∀ q ∈ I1OpRun.birthsAt (decH r.1) j, ¬ T (j, q))
    (hc : ∀ j < jOf F.par e, ∀ q ∈ I1OpRun.birthsAt (decH r.1) j, cn j q = false) :
    Phi F par' γ L e r T cn y p = QUT1Ref.Fe F par' γ L e r y := by
  have hrun := runR_congr F par' γ L e r (R1 := mixProv T (frzProv p) (ownAt F γ L e y))
    (R2 := ownAt F γ L e y) (cn1 := cn) (cn2 := fun _ _ => false) y (jOf F.par e)
    (fun j hj q hq Z => by simp only [mixProv, hT j hj q hq, ↓reduceIte])
    (fun j hj q hq => hc j hj q hq)
  rw [← FeR_own]
  unfold Phi FeR
  rw [hrun]

/-- **P3b at the base point, with the run's tables, from exact recovery.** If the provider of base `x`
returns, at every frozen birth executed before the row's clock and at the state of the local run `runL`
at `x`, the run's own rotation (QUO2b's `rotA_of_canon`/`rotA_UFm`: the aligned rotation at its own
reference is that reference), then the gauge run of base `x` at `x`, with the run's tables, has row value
`Fe x`. (With canonical tables the table identity `QUO2aRun.conj_canonTab` along the run is needed too.) -/
theorem gauge_base_of_recovery (T : Bix → Prop) (pv : (coords e → ℝ) → Prov L) (x : coords e → ℝ)
    (hrec : ∀ j < jOf F.par e, ∀ q ∈ I1OpRun.birthsAt (decH r.1) j, T (j, q) →
      pv x j q (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x j)) =
        ownAt F γ L e x j q (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r x j))) :
    QUT1Ref.Fe F par' γ L e r x =
      FeR F par' γ L e r (gaugeProv F γ L e T pv x x) (fun _ _ => false) x := by
  have hrun : runR F par' γ L e r (gaugeProv F γ L e T pv x x) (fun _ _ => false) x (jOf F.par e) =
      runR F par' γ L e r (ownAt F γ L e x) (fun _ _ => false) x (jOf F.par e) := by
    refine wRunR_congr par' _ _ _ _ _ _ (jOf F.par e) (fun j hj q hq => ?_) (fun _ _ _ _ => rfl)
    have hs := runR_own F par' γ L e r x j
    unfold runR at hs
    rw [hs]
    by_cases hT : T (j, q)
    · simp only [gaugeProv, mixProv, hT, ↓reduceIte]
      exact hrec j hj q hq hT
    · simp only [gaugeProv, mixProv, hT, ↓reduceIte]
  rw [← FeR_own]
  unfold FeR
  rw [hrun]

end Row

/-! ## 2. The route and the frozen statements -/

/-- **The choices of the frame route at every row**: the frozen births `T`, the table modes `cn`, and the
comparison provider `pv x` of each base point `x` (QUO2b's aligned provider `rotA (refOf x)`). -/
structure Route (F : RuleFam) where
  T : (L : ℕ) → CD.Key → RowKey'' → Bix → Prop
  cn : (L : ℕ) → CD.Key → RowKey'' → TabMode
  pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L

/-- Per-birth weights `J_b(y)` of a row. -/
abbrev WtFam := ℕ → (e : CD.Key) → ℕ → RowKey'' → Bix → (coords e → ℝ) → ℝ
/-- Per-birth, per-coordinate endpoint moduli `M_b(y)_c` of a row. -/
abbrev EndFam := ℕ → (e : CD.Key) → ℕ → RowKey'' → Bix → (coords e → ℝ) → coords e → ℝ
/-- Per-birth, per-coordinate products `N_b(c)` of a row. -/
abbrev SumFam := ℕ → (e : CD.Key) → ℕ → RowKey'' → Bix → coords e → ℝ

section Stmts
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)

/-- **The frozen births of the row**: the births of the local history before the row's clock
(`QUGCaRoot.bix`) that the route freezes. -/
def Ix (Rt : Route F) (L : ℕ) (e : CD.Key) (r : RowKey'') : Finset Bix :=
  (QUGCaRoot.bix F e r).filter (Rt.T L e r)

/-- `Φ` of the route at a row. -/
abbrev PhiRt (Rt : Route F) (L : ℕ) (e : CD.Key) (r : RowKey'') (y : coords e → ℝ)
    (p : Bix → Frm L) : ℝ :=
  Phi F par' γ L e r.1 (Rt.T L e r) (Rt.cn L e r) y p

/-- `π` of the route at a row. -/
abbrev piRt (Rt : Route F) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') (x y : coords e → ℝ) :
    Bix → Frm L :=
  piF F par' γ L e r.1 (Rt.T L e r) (Rt.cn L e r) (Rt.pv L e n r) x y

/-- **FROZEN. P3b (gauge).** At every two points of `Dr''` of a witnessed later-clock row, the row value
at `y` is the row value of the gauge run of base `x` at `y` (frozen births rotated by `pv x`, tables by
`cn`; the other births in-run). For route B and QUO2b's aligned provider this is QP_GAUGE §5 item 6 for
canonical providers at the tested births (simple slices on `Dr''`) plus the canonical-table identity
(`QUO2aRun.conj_canonTab`). -/
def GaugeStmt (Rt : Route F) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      QUT1Ref.Fe F par' γ L e r.1 y =
        FeR F par' γ L e r.1 (gaugeProv F γ L e (Rt.T L e r) (Rt.pv L e n r) x y) (Rt.cn L e r) y

/-- **FROZEN. P4, free rows.** At a witnessed later-clock row with a changed free site, at some changed
free site `d` (chosen here, used by the conclusion): with the frames frozen at the base frame `π x x`,
`Φ − a h_d` moves by at most `βf |Δh_d|` between two points of `Dr''` on one `h_d`-line. -/
def FrozenFreeStmt (Rt : Route F) (βf : ℝ) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d ∧
      ∃ hd : ((d : ℕ) : ℤ) ∈ CD.box e,
        ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
          Rel (Ar (F.n γ).τ0 e r.1) {QUT1Zero.kOf e d hd} x y →
          |(PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r x x) -
              QUPreAe.aOf r.1 d * y (QUT1Zero.kOf e d hd)) -
            (PhiRt F par' γ Rt L e r x (piRt F par' γ Rt L e n r x x) -
              QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd))| ≤
            rho {QUT1Zero.kOf e d hd} (fun _ => βf) x y

/-- **FROZEN. P4 and the core closure, core rows.** At a witnessed later-clock row with no changed free
site: M4 data (`QUDRBirth.CoreM4`, P8), the card or box conjunct of `QUFin.LateCoreBoxStmt` verbatim, the
frozen-frame pairwise bound of `Φ − Λ` at the rate `2 b̃^{τm}` (base frame `π x x`), and the closure
`Σ_b N_b(c) ≤ b̃^{τm}` on `S`. -/
def FrozenCoreStmt (Rt : Route F) (C : I1BRun.Consts) (dstar CQ : ℝ) (Nf : SumFam) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∀ d : Fin L, ¬ QPDRL.ChangedFree F par' γ L e n r d) →
    ∃ M : QUDRBirth.CoreM4 F γ e n (Dr'' F par' γ L e n r),
      ((1 ≤ M.m ∧ (M.S.card : ℝ) ≤ CQ * M.m) ∨
        ∃ (ω : Disorder) (k : ℕ) (SB : PP.Iv), M.m = F.par.a (k + 1) ∧
          (SB.len : ℝ) ≤ F.par.G * F.par.a (k + 1) ∧
          M.S ⊆ QPDRP9.boxCoords e (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) SB)) ∧
      (∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        Rel (Ar (F.n γ).τ0 e r.1) M.S x y →
        |(PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r x x) - eigΛ M.K M.ia M.ib y) -
            (PhiRt F par' γ Rt L e r x (piRt F par' γ Rt L e n r x x) - eigΛ M.K M.ia M.ib x)| ≤
          rho M.S (fun _ => 2 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m)) x y) ∧
      ∀ c ∈ M.S, ∑ b ∈ Ix F Rt L e r, Nf L e n r b c ≤ C.bt ^ (min 1 (dstar / C.Cbox) * M.m)

/-- **FROZEN. P5 (sensitivity), based form.** Nonnegative per-birth weights `J_b(y)`, and, for two points
of `Dr''` line-connected along some `S`, the row value at `y` moves between the frames `π x y` and the base
frames `π x x` by at most `Σ_b J_b(y) dist`. -/
def SensStmt (Rt : Route F) (Jf : WtFam) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∀ b ∈ Ix F Rt L e r, ∀ y ∈ Dr'' F par' γ L e n r, 0 ≤ Jf L e n r b y) ∧
    ∀ S : Finset (coords e), ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (Ar (F.n γ).τ0 e r.1) S x y →
      |PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r x y) -
          PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r x x)| ≤
        ∑ b ∈ Ix F Rt L e r, Jf L e n r b y *
          dist (piRt F par' γ Rt L e n r x y b) (piRt F par' γ Rt L e n r x x b)

/-- **FROZEN. P6 (endpoint frame bound).** For every set `S` of coordinates and two points of `Dr''`
line-connected along `S`, the frame of every frozen birth moves by at most `Σ_{c∈S} M_b(y)_c |x_c − y_c|`
(QUO2b's `endpoint_gap` with the gaps of `Dr''`, `QUGCbStmt.gapOK_of_tested`). -/
def EndStmt (Rt : Route F) (Mf : EndFam) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ S : Finset (coords e), ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (Ar (F.n γ).τ0 e r.1) S x y → ∀ b ∈ Ix F Rt L e r,
        dist (piRt F par' γ Rt L e n r x y b) (piRt F par' γ Rt L e n r x x b) ≤
          rho S (Mf L e n r b y) x y

/-- **FROZEN. P7, the product bound** `J_b(y) M_b(y)_c ≤ N_b(c)` (weights proportional to the gap and
moduli inverse to it, QUGCc (F1), fit). -/
def ProdStmt (Rt : Route F) (Jf : WtFam) (Mf : EndFam) (Nf : SumFam) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    ∀ b ∈ Ix F Rt L e r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ c,
      Jf L e n r b y * Mf L e n r b y c ≤ Nf L e n r b c

/-- **FROZEN. P7, the free closure** `βf + Σ_b N_b(c) ≤ 2/5`. -/
def FreeClosure (Rt : Route F) (βf : ℝ) (Nf : SumFam) : Prop :=
  ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
    (∃ d : Fin L, QPDRL.ChangedFree F par' γ L e n r d) →
    ∀ c, βf + ∑ b ∈ Ix F Rt L e r, Nf L e n r b c ≤ 2 / 5

end Stmts

/-! ## 3. The L theorems -/

section L
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The based gauge** (P3b with P3a (ii)): `Fe y = Φ y (π x y)` on `Dr''`. -/
theorem based {Rt : Route F} (hg : GaugeStmt F par' γ Rt) {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey''} (hr : (rowBase'' F par' γ L e n r).Nonempty) (h0 : jOf F.par e ≠ 0)
    {x y : coords e → ℝ} (hx : x ∈ Dr'' F par' γ L e n r) (hy : y ∈ Dr'' F par' γ L e n r) :
    QUT1Ref.Fe F par' γ L e r.1 y = PhiRt F par' γ Rt L e r y (piRt F par' γ Rt L e n r x y) := by
  rw [hg L e n r hr h0 x hx y hy]
  exact (phi_piF F par' γ L e r.1 _ _ _ x y).symm

/-- **L, free rows: `QUAudDR.LateFreeExStmt` from P3b, P4, P5, P6, P7** (any route). -/
theorem lateFreeEx_of_frozen {Rt : Route F} {βf : ℝ} {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hg : GaugeStmt F par' γ Rt) (hf : FrozenFreeStmt F par' γ Rt βf)
    (hs : SensStmt F par' γ Rt Jf) (he : EndStmt F par' γ Rt Mf)
    (hp : ProdStmt F par' γ Rt Jf Mf Nf) (hc : FreeClosure F par' γ Rt βf Nf) :
    QUAudDR.LateFreeExStmt F par' γ := by
  intro L e n r hr h0 hex
  obtain ⟨d, hd, hdb, hfro⟩ := hf L e n r hr h0 hex
  refine ⟨d, hd, hdb, ?_⟩
  obtain ⟨hJ0, hsens⟩ := hs L e n r hr h0
  have hpl := QUGCaRoot.pairLip_of_productFrames (A := Ar (F.n γ).τ0 e r.1)
    (S := {QUT1Zero.kOf e d hdb}) (β := fun _ => βf) (D := Dr'' F par' γ L e n r)
    (g := fun x => QUT1Ref.Fe F par' γ L e r.1 x - QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hdb))
    (Ix F Rt L e r)
    (fun y p => PhiRt F par' γ Rt L e r y p - QUPreAe.aOf r.1 d * y (QUT1Zero.kOf e d hdb))
    (piRt F par' γ Rt L e n r) (Jf L e n r) (Mf L e n r) (Nf L e n r) hJ0
    (fun b hb y hy c _ => hp L e n r hr h0 b hb y hy c)
    (fun x hx y hy _ => by rw [based hg hr h0 hx hy])
    (fun x hx => by rw [based hg hr h0 hx hx])
    hfro
    (fun x hx y hy hrel => by
      simp only [sub_sub_sub_cancel_right]
      exact hsens _ x hx y hy hrel)
    (fun x hx y hy hrel b hb _ => he L e n r hr h0 _ x hx y hy hrel b hb)
  exact QUFin.pairLip_mono hpl fun c _ => hc L e n r hr h0 hex c

/-- **L, core rows: `QUFin.LateCoreBoxStmt` from P3b, P4 (with the core closure), P5, P6, P7.** -/
theorem lateCoreBox_of_frozen {Rt : Route F} {C : I1BRun.Consts} {dstar CQ : ℝ} {Jf : WtFam}
    {Mf : EndFam} {Nf : SumFam}
    (hg : GaugeStmt F par' γ Rt) (hf : FrozenCoreStmt F par' γ Rt C dstar CQ Nf)
    (hs : SensStmt F par' γ Rt Jf) (he : EndStmt F par' γ Rt Mf)
    (hp : ProdStmt F par' γ Rt Jf Mf Nf) :
    QUFin.LateCoreBoxStmt F par' γ C dstar CQ := by
  intro L e n r hr h0 hno
  obtain ⟨M, hcb, hfro, hcl⟩ := hf L e n r hr h0 hno
  refine ⟨M, hcb, ?_⟩
  obtain ⟨hJ0, hsens⟩ := hs L e n r hr h0
  have hpl := QUGCaRoot.pairLip_of_productFrames (A := Ar (F.n γ).τ0 e r.1)
    (S := M.S) (β := fun _ => 2 * C.bt ^ (min 1 (dstar / C.Cbox) * M.m))
    (D := Dr'' F par' γ L e n r)
    (g := fun x => QUT1Ref.Fe F par' γ L e r.1 x - eigΛ M.K M.ia M.ib x)
    (Ix F Rt L e r)
    (fun y p => PhiRt F par' γ Rt L e r y p - eigΛ M.K M.ia M.ib y)
    (piRt F par' γ Rt L e n r) (Jf L e n r) (Mf L e n r) (Nf L e n r) hJ0
    (fun b hb y hy c _ => hp L e n r hr h0 b hb y hy c)
    (fun x hx y hy _ => by rw [based hg hr h0 hx hy])
    (fun x hx => by rw [based hg hr h0 hx hx])
    hfro
    (fun x hx y hy hrel => by
      simp only [sub_sub_sub_cancel_right]
      exact hsens _ x hx y hy hrel)
    (fun x hx y hy hrel b hb _ => he L e n r hr h0 _ x hx y hy hrel b hb)
  refine QUFin.pairLip_mono hpl fun c hc => ?_
  have h := hcl c hc
  linarith

end L

/-! ## 4. Route B: freeze the tested births only -/

/-- **A tested birth of the row** (box in `Q`, so `Dr''` tests its gap): a birth of the local history at
a clock before the row's whose box `boxS … (j + 1) S` lies in `resBox e`. -/
def Tst (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (b : Bix) : Prop :=
  b.2 ∈ I1OpRun.birthsAt (decH r.1) b.1 ∧ b.1 < jOf F.par e ∧
    (I1WRun.boxS F.bp (F.P γ) 0 L (b.1 + 1) b.2.2.2).sites ⊆ resBox e

/-- `Tst` is QUGCb's `Tested`, at every point. -/
theorem tst_iff (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ)
    (b : Bix) : Tst F γ L e r b ↔ QUGCbStmt.Tested F γ L e r x b.1 b.2 := Iff.rfl

/-- **Route B**: the tested births are frozen and write canonical tables; the ring births keep the run's
own rotation and table. `pv` is the comparison provider (QUO2b). -/
def routeB (F : RuleFam) (γ : ℝ)
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L) : Route F where
  T := fun L e r => Tst F γ L e r.1
  cn := fun L e r => modeOf (Tst F γ L e r.1)
  pv := pv

section RouteB
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)

/-- **Route B's `Φ` reads no ring frame** (by construction). -/
theorem routeB_reads_tested {L : ℕ} {e : CD.Key} (r : RowKey'') (y : coords e → ℝ)
    {p p' : Bix → Frm L} (h : ∀ b, Tst F γ L e r.1 b → p b = p' b) :
    PhiRt F par' γ (routeB F γ pv) L e r y p = PhiRt F par' γ (routeB F γ pv) L e r y p' :=
  phi_congr F par' γ L e r.1 _ _ y h

/-- **The frozen births of route B pass the gap test of `Dr''`** (input of P6): at every point of `Dr''`,
every birth of `Ix` passes `GapOK` (`0 < g_B`, all slice gaps `≥ 2 g_B`) at the state of the local run
after the completed pass of its clock (`QUGCbStmt.gapOK_of_tested`). -/
theorem routeB_gapOK {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {x : coords e → ℝ}
    (hx : x ∈ Dr'' F par' γ L e n r) {b : Bix} (hb : b ∈ Ix F (routeB F γ pv) L e r) :
    I1WAgree.GapOK (WT F par' γ (ofBox e x)) (ofBox e x) 0
      (FC.wPassC par' (WT F par' γ (ofBox e x)) (runL F par' γ L e r.1 x b.1)) b.2 :=
  QUGCbStmt.gapOK_of_tested hx ((tst_iff F γ L e r.1 x b).1 (Finset.mem_filter.1 hb).2)

/-- **At a row with no tested birth route B freezes nothing**: `Φ = Fe` at every frame tuple, so there
the frozen statement P4 is the late statement itself. -/
theorem routeB_eq_fe_of_noTested {L : ℕ} {e : CD.Key} (r : RowKey'') (y : coords e → ℝ)
    (p : Bix → Frm L) (h : ∀ b, ¬ Tst F γ L e r.1 b) :
    PhiRt F par' γ (routeB F γ pv) L e r y p = QUT1Ref.Fe F par' γ L e r.1 y :=
  phi_eq_fe_of_none F par' γ L e r.1 _ _ y p (fun j _ q _ => h (j, q))
    (fun j _ q _ => decide_eq_false (h (j, q)))

end RouteB

/-! ## 5. Vacuity: with no frozen birth the frozen statements are the conclusion -/

/-- The route that freezes no birth. -/
def routeNone (F : RuleFam)
    (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L) : Route F where
  T := fun _ _ _ _ => False
  cn := fun _ _ _ _ _ => false
  pv := pv

section None
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ)
  (pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L)

theorem phiNone {L : ℕ} {e : CD.Key} (r : RowKey'') (y : coords e → ℝ) (p : Bix → Frm L) :
    PhiRt F par' γ (routeNone F pv) L e r y p = QUT1Ref.Fe F par' γ L e r.1 y :=
  phi_eq_fe_of_none F par' γ L e r.1 _ _ y p (fun _ _ _ _ h => h) (fun _ _ _ _ => rfl)

theorem ix_none (L : ℕ) (e : CD.Key) (r : RowKey'') : Ix F (routeNone F pv) L e r = ∅ := by
  unfold Ix
  exact Finset.filter_false_of_mem fun _ _ h => h

theorem gauge_none : GaugeStmt F par' γ (routeNone F pv) := by
  intro L e n r _ _ x _ y _
  have h : gaugeProv F γ L e ((routeNone F pv).T L e r) ((routeNone F pv).pv L e n r) x y =
      ownAt F γ L e y := by
    funext j q Z
    simp only [gaugeProv, mixProv, routeNone, ↓reduceIte]
  rw [h]
  exact (FeR_own F par' γ L e r.1 y).symm

theorem sens_none : SensStmt F par' γ (routeNone F pv) (fun _ _ _ _ _ _ => 0) := by
  intro L e n r _ _
  refine ⟨fun _ _ _ _ => le_rfl, fun _ x _ y _ _ => ?_⟩
  rw [phiNone, phiNone, sub_self, abs_zero]
  simp

theorem end_none (Mf : EndFam) : EndStmt F par' γ (routeNone F pv) Mf := by
  intro L e n r _ _ S x _ y _ _ b hb
  rw [ix_none] at hb
  exact absurd hb (Finset.notMem_empty b)

theorem prod_none (Jf : WtFam) (Mf : EndFam) (Nf : SumFam) :
    ProdStmt F par' γ (routeNone F pv) Jf Mf Nf := by
  intro L e n r _ _ b hb
  rw [ix_none] at hb
  exact absurd hb (Finset.notMem_empty b)

theorem closure_none (Nf : SumFam) : FreeClosure F par' γ (routeNone F pv) (2 / 5) Nf := by
  intro L e n r _ _ _ c
  rw [ix_none, Finset.sum_empty, add_zero]

/-- **The formal vacuity check**: with no frozen birth, the frozen free statement at rate `2/5` IS the late
free statement (P3b, P5, P6, P7 hold trivially: `gauge_none`, `sens_none`, `end_none`, `prod_none`,
`closure_none`). So the route is a reduction only through the births it freezes. -/
theorem frozenFree_none_iff :
    FrozenFreeStmt F par' γ (routeNone F pv) (2 / 5) ↔ QUAudDR.LateFreeExStmt F par' γ := by
  constructor
  · intro h
    exact lateFreeEx_of_frozen (gauge_none F par' γ pv) h (sens_none F par' γ pv)
      (end_none F par' γ pv (fun _ _ _ _ _ _ _ => 0))
      (prod_none F par' γ pv _ _ (fun _ _ _ _ _ _ => 0)) (closure_none F par' γ pv _)
  · intro h L e n r hr h0 hex
    obtain ⟨d, hd, hdb, hp⟩ := h L e n r hr h0 hex
    refine ⟨d, hd, hdb, fun x hx y hy hrel => ?_⟩
    rw [phiNone, phiNone]
    exact hp x hx y hy hrel

end None

/-! ## 6. At `F3 P qStar`, in the exact types of `QUFin.dr_now` -/

section F3
open QXFinal3

/-- **The late free statement at `F3 P qStar`** (the argument `hfree` of `QUFin.dr_now`). -/
theorem late_free_F3 {P : DisorderLaw} {γ : ℝ} {Rt : Route (F3 P QUConst.qStar)} {βf : ℝ}
    {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hg : GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt)
    (hf : FrozenFreeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt βf)
    (hs : SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf)
    (he : EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Mf)
    (hp : ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf Mf Nf)
    (hc : FreeClosure (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt βf Nf) :
    QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  lateFreeEx_of_frozen hg hf hs he hp hc

/-- **The late core statement at `F3 P qStar`, `QUFin.Cs hγ`, `d* = 2`** (the argument `hcore` of
`QUFin.dr_now`). -/
theorem late_core_F3 {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    {Rt : Route (F3 P QUConst.qStar)} {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hg : GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt)
    (hf : FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt (QUFin.Cs hγ) 2
      QUConst.qStar.CQ Nf)
    (hs : SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf)
    (he : EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Mf)
    (hp : ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf Mf Nf) :
    QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Cs hγ) 2
      QUConst.qStar.CQ :=
  lateCoreBox_of_frozen hg hf hs he hp

/-- **The field `dr` at `γ`** from `ext` and the frozen statements of one route (through `QUFin.dr_now`). -/
theorem dr_of_frozen {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    {Rt : Route (F3 P QUConst.qStar)} {βf : ℝ} {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hext : QPDRL.ExtLateStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ)
    (hg : GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt)
    (hs : SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf)
    (he : EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Mf)
    (hp : ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf Mf Nf)
    (hf : FrozenFreeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt βf)
    (hfc : FreeClosure (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt βf Nf)
    (hc : FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ Rt (QUFin.Cs hγ) 2
      QUConst.qStar.CQ Nf) :
    QPRLK.DRT1Hyp'' (F3 P QUConst.qStar) QUConst.qStar.par1 γ QXFinal2.K1 :=
  QUFin.dr_now hγ hext (late_free_F3 hg hf hs he hp hfc) (late_core_F3 hγ hg hc hs he hp)

/-- **The field `late_free` of `QUFin.RemainingNow`** from the frozen statements at every coupling. -/
theorem late_free_field {P : DisorderLaw} (Rt : ℝ → Route (F3 P QUConst.qStar)) (βf : ℝ → ℝ)
    (Jf : ℝ → WtFam) (Mf : ℝ → EndFam) (Nf : ℝ → SumFam)
    (hg : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ))
    (hf : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      FrozenFreeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ) (βf γ))
    (hs : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ) (Jf γ))
    (he : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ) (Mf γ))
    (hp : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ) (Jf γ) (Mf γ) (Nf γ))
    (hc : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      FreeClosure (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ) (βf γ) (Nf γ)) :
    ∀ γ, (F3 P QUConst.qStar).InRange γ →
      QUAudDR.LateFreeExStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ :=
  fun γ hγ => late_free_F3 (hg γ hγ) (hf γ hγ) (hs γ hγ) (he γ hγ) (hp γ hγ) (hc γ hγ)

/-- **The field `late_core` of `QUFin.RemainingNow`** from the frozen statements at every coupling. -/
theorem late_core_field {P : DisorderLaw} (Rt : ℝ → Route (F3 P QUConst.qStar))
    (Jf : ℝ → WtFam) (Mf : ℝ → EndFam) (Nf : ℝ → SumFam)
    (hg : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      GaugeStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ))
    (hf : ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      FrozenCoreStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ) (QUFin.Cs hγ) 2
        QUConst.qStar.CQ (Nf γ))
    (hs : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      SensStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ) (Jf γ))
    (he : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      EndStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ) (Mf γ))
    (hp : ∀ γ, (F3 P QUConst.qStar).InRange γ →
      ProdStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (Rt γ) (Jf γ) (Mf γ) (Nf γ)) :
    ∀ γ (hγ : (F3 P QUConst.qStar).InRange γ),
      QUFin.LateCoreBoxStmt (F3 P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Cs hγ) 2
        QUConst.qStar.CQ :=
  fun γ hγ => late_core_F3 hγ (hg γ hγ) (hf γ hγ) (hs γ hγ) (he γ hγ) (hp γ hγ)

/-- **Risk R3 is not covered at the constants of the field `late_core`.** `handoff_DRO2.md`'s sufficient
condition for the frame term of the records created before a birth and carried as `T g T*` is
`β_B (1 − τ)/2 > κ_B`, `τ = min 1 (d*/C_box)`. At `QUFin.Cs hγ` and `d* = 2` (`C_box = 2`) `τ = 1`, and the
condition fails for every `β_B`: `κ_B = 2.5·10⁻⁶ > 0` at `F3`. -/
theorem r3_condition_fails_Cs {P : DisorderLaw} {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ)
    (βB : ℝ) :
    βB * (1 - min 1 (2 / (QUFin.Cs hγ).Cbox)) / 2 < (F3 P QUConst.qStar).bp.κB := by
  rw [QUFin.Cs_Cbox]
  have hκ : (0 : ℝ) < (F3 P QUConst.qStar).bp.κB := QPConstEx.κBT_pos
  norm_num
  exact hκ

end F3

end QUO2a

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUO2a
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QXFinal3

set_option linter.unusedSectionVars false in
theorem late_free_F3g {P : DisorderLaw} {γ : ℝ} {Rt : Route (F3g Crec P QUConst.qStar)} {βf : ℝ}
    {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hg : GaugeStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt)
    (hf : FrozenFreeStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt βf)
    (hs : SensStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf)
    (he : EndStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt Mf)
    (hp : ProdStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf Mf Nf)
    (hc : FreeClosure (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt βf Nf) :
    QUAudDR.LateFreeExStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ :=
  lateFreeEx_of_frozen hg hf hs he hp hc

theorem late_core_F3g {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    {Rt : Route (F3g Crec P QUConst.qStar)} {Jf : WtFam} {Mf : EndFam} {Nf : SumFam}
    (hg : GaugeStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt)
    (hf : FrozenCoreStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt (QUFin.Csg Crec hγ) 2
      QUConst.qStar.CQ Nf)
    (hs : SensStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf)
    (he : EndStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt Mf)
    (hp : ProdStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ Rt Jf Mf Nf) :
    QUFin.LateCoreBoxStmt (F3g Crec P QUConst.qStar) QUConst.qStar.par1 γ (QUFin.Csg Crec hγ) 2
      QUConst.qStar.CQ :=
  lateCoreBox_of_frozen hg hf hs he hp

end QUO2a
