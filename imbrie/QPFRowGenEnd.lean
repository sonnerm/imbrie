import imbrie.QPFRowGenSens
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPDRA2Ext
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPT1Def

/-! # QPFRowGenEnd · P6 (the endpoint frame bound) at the generic row, on a pair set, at a gap factor `c`
(S3, the algebra of Dan's `QUO2b.endStmt_P6`)

Round 1 of `QA_ROADMAP.md`, item 6 (log `QP_FROWGEN_log.md`). A copy of `QUO2bP6.lean` (and of the parts of
`QUO2bEndRT`, `QUO2bRun`, `QUO2bHerm` it reads) at the generic formal row `QPFRow.FormalRow`:

**§1. The route and its objects.** At a row `ρ`: the base-point birth matrix `KbG` (on the run's post-pass
state `zG`), the run's own rotation `refG` (the reference), the gap scale `gLG` (`g_B`), the aligned
comparison provider `pvAG` (`rotAc (clip B) (refG x b) (K_B(Z))`), the route **`routeARTG`** (the tested
births `ρ.tst` frozen, the run's own tables, provider `pvAG`), the gauge run's birth matrix `KgTG`.

**§2. Named residuals of P6** (frozen, not proved here): `HermStartG` (Hermitian start on `dom`),
`CtxG` (`SlicesOnGuardG` at the base point: the birth matrix is read on its guard; S7), `RelModG` (the
relative modulus of the gauge run's birth matrix; E3/E4 of `QU_PLAN_END.md`, an instance of S2). The gap
test is `QPFRow.TestGapG ρ c` (Type I: `c = 2`, `testGap_rowI`; Type II: from A8).

**§3. The chain.** `zG_herm`, `slicesG_herm`, `kgTG_herm` (Hermiticity from the start), `piR_routeARTG`
(`π x y b = rotAc (clip B) (ref_x) (K_g(x, y))`), `zgTG_base` (P3a at the base point: the gauge run of base
`x` read at `x` IS the run, from the canonical rule), `endpoint_testedG` (the matrix lemma at gap factor
`c`: `‖rotAc ref K' − ref‖ ≤ (4/c) √N ‖K' − K_B‖ / g_B`), and **`endGR_P6`**: `QPFRowRad.EndGR` on any pair
set inside `dom`, moduli `M_b(·)_c' = (4/c) √N_b θ_b c'`.

**§4. Dan's original as an instance.** `pvA_eq`, `routeART_eq` (Dan's `QUO2b.routeART` at `rowI` IS
`routeARTG`), and **`endStmt_P6_G`**: Dan's `QUO2b.endStmt_P6` (same hypotheses, same conclusion)
re-derived through `endGR_P6` at `c = 2`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2aRun QUO2a QPFRow QPDRA2

namespace QPFRowGen

/-! ## 1. The route and its objects -/

section Objects
variable (ρ : FormalRow)

/-- The birth matrix `K_B` of the birth `b` of the row's run at `x` (Dan's `QUO2b.Kb`). -/
abbrev KbG (x : ρ.κ → ℝ) (b : Bix) : Op ρ.L := birthOp (W ρ x).P (zG ρ x b.1) b.2.1 b.2.2.1

/-- The run's own rotation of the birth `b` at `x`: the reference (Dan's `QUO2b.refB`). -/
abbrev refG (x : ρ.κ → ℝ) (b : Bix) : unitaryGroup (Config ρ.L) ℂ :=
  I1OpStep.sRot (W ρ x).P (ρ.F.D ρ.L) (zG ρ x b.1) b.2.1 b.2.2.1

/-- The gap scale `g_B` of the birth `b` at `x` (Dan's `QUGCaGate.gL`). -/
abbrev gLG (x : ρ.κ → ℝ) (b : Bix) : ℝ := I1WRun.gB (W ρ x) (ρ.emb x) 0 ρ.L (zG ρ x b.1).st.k b.2.2.2

/-- **The aligned comparison provider of base `x`** (Dan's `QUO2b.pvA`). -/
def pvAG (x : ρ.κ → ℝ) : Prov ρ.L :=
  fun j q Z => QUO2b.rotAc (clip ρ.L q.2.1) (refG ρ x (j, q)) (birthOp (W ρ x).P Z q.1 q.2.1)

/-- **Route B with the run's own tables and the aligned provider** (Dan's `QUO2b.routeART`). -/
def routeARTG : RouteG ρ := ⟨ρ.tst, fun _ _ => false, pvAG ρ⟩

/-- The post-pass state at clock `j` of the gauge run of base `x`, at `y` (Dan's `QUO2b.ZgT`). -/
abbrev ZgTG (x y : ρ.κ → ℝ) (j : ℕ) : GState ρ.L :=
  FC.wPassC ρ.par' (W ρ y) (runG ρ (gaugeProvG ρ ρ.tst (pvAG ρ) x y) (fun _ _ => false) y j)

/-- The birth matrix of the frozen birth `b` in that gauge run (Dan's `QUO2b.KgT`). -/
abbrev KgTG (x y : ρ.κ → ℝ) (b : Bix) : Op ρ.L := birthOp (W ρ x).P (ZgTG ρ x y b.1) b.2.1 b.2.2.1

/-! ## 2. The named residuals -/

/-- **Named residual: the birth matrix is read on its guard** (Dan's `QUO2b.SlicesOnGuard`): every slice
of `K_B(x)` is one of the slices the gap test reads. -/
def SlicesOnGuardG (x : ρ.κ → ℝ) (b : Bix) : Prop :=
  ∀ e' : BHFibers.Outside (clip ρ.L b.2.2.1),
    ∃ y' : I1FEmb.Cfg (clip ρ.L b.2.2.2 \ clip ρ.L b.2.2.1),
      BHFibers.slice (clip ρ.L b.2.2.1) (KbG ρ x b) e' =
        BHFibers.slice (clip ρ.L b.2.2.1) (KbG ρ x b)
          (I1WRun.ctxOut (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y')

/-- **Named residual: the Hermitian start** on the domain (Dan's `hstart`). -/
def HermStartG : Prop := ∀ y ∈ ρ.dom, I1WHerm.HermSt (start ρ y).st

/-- **Named residual: the frozen births are read on their guards at every base point** (Dan's `hctx`). -/
def CtxG : Prop := ∀ x ∈ ρ.dom, ∀ b ∈ IxG (routeARTG ρ), SlicesOnGuardG ρ x b

/-- **Named residual: the relative modulus** of the gauge run's birth matrix on a pair set (Dan's
`hrel`): `‖K_g(x, y) − K_B(x)‖ ≤ g_B(x) · ρ_S(θ_b)(x, y)`. -/
def RelModG (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (S : Finset ρ.κ) (θ : Bix → ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y → ∀ b ∈ IxG (routeARTG ρ),
    ‖KgTG ρ x y b - KbG ρ x b‖ ≤ gLG ρ x b * rho S (θ b) x y

end Objects

/-! ## 3. The chain -/

section Chain
variable (ρ : FormalRow)

/-- The run's post-pass states are Hermitian once its start is. -/
theorem zG_herm {x : ρ.κ → ℝ} (h0 : I1WHerm.HermSt (start ρ x).st) (j : ℕ) :
    I1WHerm.HermSt (zG ρ x j).st :=
  (QUO2b.hermSt_wRunR (par := ρ.par') (W := W ρ x) (R := ownG ρ x) (ω := ρ.emb x) (o := 0)
    (F0 := I1Geom.reg0) (H := ρ.hist) h0 j).2

theorem slicesG_herm {x : ρ.κ → ℝ} (h0 : I1WHerm.HermSt (start ρ x).st) (b : Bix)
    (e' : BHFibers.Outside (clip ρ.L b.2.2.1)) :
    (BHFibers.slice (clip ρ.L b.2.2.1) (KbG ρ x b) e').IsHermitian :=
  (I1VFrame.birthOp_herm _ _ (zG_herm ρ h0 b.1) _ _).submatrix _

/-- The birth matrices of the gauge run are Hermitian once the start at `y` is. -/
theorem kgTG_herm (x : ρ.κ → ℝ) {y : ρ.κ → ℝ} (h0 : I1WHerm.HermSt (start ρ y).st) (b : Bix) :
    (KgTG ρ x y b).IsHermitian :=
  I1VFrame.birthOp_herm _ _
    (QUO2b.hermSt_wRunR (par := ρ.par') (W := W ρ y) (R := gaugeProvG ρ ρ.tst (pvAG ρ) x y)
      (ω := ρ.emb y) (o := 0) (F0 := I1Geom.reg0) (H := ρ.hist) h0 b.1).2 _ _

/-- **The comparison frame of a tested birth** (Dan's `QUO2b.piRtT_eq`). -/
theorem piR_routeARTG (x y : ρ.κ → ℝ) {b : Bix} (hT : ρ.tst b) :
    ((piR (routeARTG ρ) x y b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) =
      QUO2b.rotAc (clip ρ.L b.2.2.1) (refG ρ x b) (KgTG ρ x y b) := by
  obtain ⟨j, q⟩ := b
  show mixProv ρ.tst (pvAG ρ x) (ownG ρ y) j q (ZgTG ρ x y j) = _
  unfold mixProv
  rw [ite_eq_left hT]
  rfl

/-- **P3a at the base point** (Dan's `QUO2b.zgT_base'`): with a canonical rule and a Hermitian start, the
gauge run of base `x` read at `x` is the run. -/
theorem zgTG_base (hD : QPGauge.Canon (ρ.F.D ρ.L)) {x : ρ.κ → ℝ}
    (h0 : I1WHerm.HermSt (start ρ x).st) (j : ℕ) : ZgTG ρ x x j = zG ρ x j := by
  have hrun : runG ρ (gaugeProvG ρ ρ.tst (pvAG ρ) x x) (fun _ _ => false) x j =
      runG ρ (ownG ρ x) (fun _ _ => false) x j := by
    refine wRunR_congr ρ.par' _ _ _ _ _ _ j (fun j' _ q _ => ?_) (fun _ _ _ _ => rfl)
    by_cases hT : ρ.tst (j', q)
    · simp only [gaugeProvG, mixProv, hT, ↓reduceIte]
      exact QUO2b.rotAc_rule hD _ _ (slicesG_herm ρ h0 (j', q))
    · simp only [gaugeProvG, mixProv, hT, ↓reduceIte]
  show FC.wPassC ρ.par' (W ρ x) (runG ρ (gaugeProvG ρ ρ.tst (pvAG ρ) x x) (fun _ _ => false) x j) = _
  rw [hrun]
  rfl

/-- **The matrix lemma at a tested birth, gap factor `c`** (Dan's `QUO2b.endpoint_tested'` at `c = 2`):
for every Hermitian `K'`, `‖rotAc (clip B) ref K' − ref‖ ≤ (4/c) √N ‖K' − K_B(x)‖ / g_B(x)`. -/
theorem endpoint_testedG {c : ℝ} (hc : 0 < c) (hD : QPGauge.Canon (ρ.F.D ρ.L)) {x : ρ.κ → ℝ}
    {b : Bix} (hgap : GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 c) (hctx : SlicesOnGuardG ρ x b)
    (h0 : I1WHerm.HermSt (start ρ x).st) (K' : Op ρ.L) (hK' : K'.IsHermitian) :
    ‖(QUO2b.rotAc (clip ρ.L b.2.2.1) (refG ρ x b) K').val - (refG ρ x b).val‖ ≤
      4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
        ‖K' - KbG ρ x b‖ / gLG ρ x b := by
  have hg : 0 < gLG ρ x b := hgap.1
  have hK := fun e' => slicesG_herm ρ h0 b e'
  have hg' : 0 < c * gLG ρ x b / 2 := by positivity
  have hgap' : ∀ e' a a', a ≠ a' →
      2 * (c * gLG ρ x b / 2) ≤ |(hK e').eigenvalues a - (hK e').eigenvalues a'| := by
    intro e' a a' haa
    obtain ⟨y', hy'⟩ := hctx e'
    have h1 : c * gLG ρ x b ≤
        |I1WRun.lam (KbG ρ x b) (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y' a -
          I1WRun.lam (KbG ρ x b) (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y' a'| :=
      hgap.2 y' a a' haa
    have hH : (BHFibers.slice (clip ρ.L b.2.2.1) (KbG ρ x b)
        (I1WRun.ctxOut (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y')).IsHermitian := by
      rw [← hy']
      exact hK e'
    have hl : ∀ a'', I1WRun.lam (KbG ρ x b) (clip ρ.L b.2.2.1) (clip ρ.L b.2.2.2) y' a'' =
        hH.eigenvalues a'' := by
      intro a''
      unfold I1WRun.lam
      simp only [hH, ↓reduceDIte]
    rw [hl, hl] at h1
    rw [QUGaugeBorel.eigenvalues_congr hy' (hK e') hH]
    have e2 : 2 * (c * gLG ρ x b / 2) = c * gLG ρ x b := by ring
    rw [e2]
    exact h1
  have hmain := QUO2b.endpoint_ctrl (fun e' => (ρ.F.D ρ.L).U (clip ρ.L b.2.2.1)
      (BHFibers.slice (clip ρ.L b.2.2.1) (KbG ρ x b) e')) hK
    (fun e' => hD _ _ (hK e')) (fun e' => hK'.submatrix _) hg' hgap'
  refine hmain.trans (le_of_eq ?_)
  field_simp
  ring

/-- **P6 at a generic row, on a pair set, gap factor `c`** (Dan's `QUO2b.endStmt_P6` at `c = 2`): from the
canonical rule, the gap test `TestGapG ρ c`, and the three named residuals, the endpoint frame bound
`QPFRowRad.EndGR` of `routeARTG` with moduli `(4/c) √N_b θ_b`. -/
theorem endGR_P6 {c : ℝ} (hc : 0 < c) (hD : QPGauge.Canon (ρ.F.D ρ.L)) (hgap : TestGapG ρ c)
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ} (θ : Bix → ρ.κ → ℝ)
    (hPd : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom) (hstart : HermStartG ρ) (hctx : CtxG ρ)
    (hrel : RelModG ρ Pr S θ) :
    QPFRowRad.EndGR (routeARTG ρ) Pr S (fun b _ c' =>
      4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) * θ b c') := by
  intro x y hxy b hb
  obtain ⟨hx, hy⟩ := hPd x y hxy
  have hbx := Finset.mem_filter.1 hb
  have hT : ρ.tst b := hbx.2
  have hx0 := hstart x hx
  have hπx : ((piR (routeARTG ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) = refG ρ x b := by
    rw [piR_routeARTG ρ x x hT]
    have hK : KgTG ρ x x b = KbG ρ x b := by
      show birthOp (W ρ x).P (ZgTG ρ x x b.1) b.2.1 b.2.2.1 = _
      rw [zgTG_base ρ hD hx0 b.1]
    rw [hK]
    exact QUO2b.rotAc_rule hD _ _ (slicesG_herm ρ hx0 b)
  have hg : 0 < gLG ρ x b := (hgap x hx b hbx.1 hT).1
  have hmain := endpoint_testedG ρ hc hD (hgap x hx b hbx.1 hT) (hctx x hx b hb) hx0
    (KgTG ρ x y b) (kgTG_herm ρ x (hstart y hy) b)
  have e2 : dist (piR (routeARTG ρ) x y b) (piR (routeARTG ρ) x x b) =
      ‖(QUO2b.rotAc (clip ρ.L b.2.2.1) (refG ρ x b) (KgTG ρ x y b)).val - (refG ρ x b).val‖ := by
    show dist ((piR (routeARTG ρ) x y b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ)
      ((piR (routeARTG ρ) x x b : Frm ρ.L) : unitaryGroup (Config ρ.L) ℂ) = _
    rw [piR_routeARTG ρ x y hT, hπx]
    exact QUO2b.dist_unitary _ _
  rw [e2, QUO2b.rho_smul]
  refine hmain.trans ?_
  rw [div_le_iff₀ hg]
  calc 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
        ‖KgTG ρ x y b - KbG ρ x b‖
      ≤ 4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) *
          (gLG ρ x b * rho S (θ b) x y) := by
        gcongr
        exact hrel x y hxy b hb
    _ = _ := by ring

end Chain

/-! ### The pair form -/

section PairForm
variable {ρ : FormalRow}

/-- **The pair-set form at every `relP S` is the pair form** `QPFRow.EndG`. -/
theorem endG_of_GR {rt : RouteG ρ} {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ}
    (h : ∀ S, QPFRowRad.EndGR rt (relP ρ S) S M) : EndG rt M :=
  fun S x hx y hy hr b hb => h S x y ⟨hx, hy, hr⟩ b hb

/-- **P6 at a generic row in the pair form** (every `S`, line-connected pairs of `dom`). -/
theorem endG_P6 (ρ : FormalRow) {c : ℝ} (hc : 0 < c) (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (hgap : TestGapG ρ c) (θ : Bix → ρ.κ → ℝ) (hstart : HermStartG ρ) (hctx : CtxG ρ)
    (hrel : ∀ S, RelModG ρ (relP ρ S) S θ) :
    EndG (routeARTG ρ) (fun b _ c' =>
      4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) * θ b c') :=
  endG_of_GR fun S => endGR_P6 ρ hc hD hgap θ (fun _ _ h => ⟨h.1, h.2.1⟩) hstart hctx (hrel S)

/-- **P6 at a row whose domain tests the gate** (Type II: `QPFRowII.domGated_rowII`), with A8 at factor
`c` as the gap input (`QPFRow.testGap_of_A8`). -/
theorem endGR_P6_of_A8 (ρ : FormalRow) {c : ℝ} (hc : 0 < c) (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (hd : DomGated ρ) (hA8 : A8G ρ c) {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {S : Finset ρ.κ}
    (θ : Bix → ρ.κ → ℝ) (hPd : ∀ x y, Pr x y → x ∈ ρ.dom ∧ y ∈ ρ.dom) (hstart : HermStartG ρ)
    (hctx : CtxG ρ) (hrel : RelModG ρ Pr S θ) :
    QPFRowRad.EndGR (routeARTG ρ) Pr S (fun b _ c' =>
      4 / c * Real.sqrt (Fintype.card (BHFibers.Inside (clip ρ.L b.2.2.1))) * θ b c') :=
  endGR_P6 ρ hc hD (testGap_of_A8 ρ hd hA8) θ hPd hstart hctx hrel

end PairForm

/-! ## 4. Dan's original is an instance -/

section Dan
open QPT1Price QPRLT1 QPDRA QPRLK QPT1Def
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- The generic post-pass state at `rowI` is Dan's `QUDRBirth.zL`. -/
theorem zG_rowI {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x : coords e → ℝ) (j : ℕ) :
    zG (rowI F par' γ L e n r) x j = QUDRBirth.zL F par' γ L e r.1 j x := by
  unfold zG
  exact congrArg _ (runR_own F par' γ L e r.1 x j)

/-- **Dan's aligned provider is the generic one at `rowI`.** -/
theorem pvA_eq (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') :
    QUO2b.pvA F par' γ L e n r = pvAG (rowI F par' γ L e n r) := by
  funext x j q Z
  show QUO2b.rotAc _ (I1OpStep.sRot _ _ (QUDRBirth.zL F par' γ L e r.1 j x) _ _) _ =
    QUO2b.rotAc _ (I1OpStep.sRot _ _ (zG (rowI F par' γ L e n r) x j) _ _) _
  rw [zG_rowI]
  rfl

/-- **Dan's route `QUO2b.routeART` at `rowI` is `routeARTG`.** -/
theorem routeART_eq (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey'') :
    routeI F par' γ (QUO2b.routeART F par' γ) L e n r = routeARTG (rowI F par' γ L e n r) := by
  show (⟨_, _, QUO2b.pvA F par' γ L e n r⟩ : RouteG (rowI F par' γ L e n r)) = ⟨_, _, _⟩
  rw [pvA_eq]
  rfl

theorem kgTG_rowI {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x y : coords e → ℝ) (b : Bix) :
    KgTG (rowI F par' γ L e n r) x y b = QUO2b.KgT F par' γ L e n r x y b := by
  show birthOp _ (FC.wPassC _ _ (runG _ (gaugeProvG _ _ (pvAG (rowI F par' γ L e n r)) x y) _ y b.1))
      _ _ =
    birthOp _ (FC.wPassC _ _ (runG _ (gaugeProvG _ _ (QUO2b.pvA F par' γ L e n r) x y) _ y b.1)) _ _
  rw [pvA_eq]
  rfl

theorem kbG_rowI {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x : coords e → ℝ) (b : Bix) :
    KbG (rowI F par' γ L e n r) x b = QUO2b.Kb F par' γ L e r.1 b.1 b.2 x := by
  show birthOp _ (zG (rowI F par' γ L e n r) x b.1) _ _ = _
  rw [zG_rowI]
  rfl

theorem gLG_rowI {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x : coords e → ℝ) (b : Bix) :
    gLG (rowI F par' γ L e n r) x b = QUGCaGate.gL F par' γ L e r.1 b.1 b.2 x := by
  show I1WRun.gB _ _ 0 L (zG (rowI F par' γ L e n r) x b.1).st.k _ = _
  rw [zG_rowI]
  rfl

/-- **Dan's `QUO2b.endStmt_P6`, re-derived through the generic row** (`endGR_P6` at `c = 2`, the gap test
`testGap_rowI`): same hypotheses, same conclusion. -/
theorem endStmt_P6_G (hD : ∀ L, QPGauge.Canon (F.D L))
    (θ : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → QUGCaRoot.Bix → coords e → ℝ)
    (hstart : ∀ L e n (r : RowKey''), ∀ y ∈ Dr'' F par' γ L e n r, I1WHerm.HermSt
      (FC.fstartY (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L)).st)
    (hctx : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUO2a.Ix F (QUO2b.routeART F par' γ) L e r,
        QUO2b.SlicesOnGuard F par' γ L e r.1 b.1 b.2 x)
    (hrel : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ S : Finset (coords e), ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
        Rel (Ar (F.n γ).τ0 e r.1) S x y → ∀ b ∈ QUO2a.Ix F (QUO2b.routeART F par' γ) L e r,
          ‖QUO2b.KgT F par' γ L e n r x y b - QUO2b.Kb F par' γ L e r.1 b.1 b.2 x‖ ≤
            QUGCaGate.gL F par' γ L e r.1 b.1 b.2 x * QPDRA2.rho S (θ L e n r b) x y) :
    QUO2a.EndStmt F par' γ (QUO2b.routeART F par' γ)
      (fun L e n r b _ c => 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) *
        θ L e n r b c) := by
  refine (endStmt_iff _ _).2 fun L e n r hr h0 => ?_
  have hix : IxG (routeARTG (rowI F par' γ L e n r)) =
      QUO2a.Ix F (QUO2b.routeART F par' γ) L e r := by
    rw [← routeART_eq]
    rfl
  have hctx' : CtxG (rowI F par' γ L e n r) := by
    intro x hx b hb
    rw [hix] at hb
    intro e'
    obtain ⟨y', hy'⟩ := hctx L e n r hr h0 x hx b hb e'
    refine ⟨y', ?_⟩
    rw [kbG_rowI]
    exact hy'
  have hrel' : ∀ S, RelModG (rowI F par' γ L e n r) (relP (rowI F par' γ L e n r) S) S (θ L e n r) := by
    intro S x y hxy b hb
    rw [hix] at hb
    rw [kgTG_rowI, kbG_rowI, gLG_rowI]
    exact hrel L e n r hr h0 S x hxy.1 y hxy.2.1 hxy.2.2 b hb
  have h := endG_P6 (rowI F par' γ L e n r) two_pos (hD L) (testGap_rowI F par' γ L e n r)
    (θ L e n r) (hstart L e n r) hctx' hrel'
  have e42 : (4 : ℝ) / 2 = 2 := by norm_num
  rw [e42, ← routeART_eq] at h
  exact h

end Dan

end QPFRowGen
