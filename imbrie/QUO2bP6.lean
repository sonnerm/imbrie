import imbrie.QUO2bHerm
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPDRA2Ext

/-! # QUO2bP6 · QUO2a's frozen P6 for the run's-tables route from three named hypotheses

Round of 2026-12-07 20:00, item 2, row `QUO2b`. Log: `QU_O2B_log.md`.

* `zL_herm`, `slices_herm_start`: the local run's post-pass states and the slices of its birth matrices
  are Hermitian once the local start is (`QUDRBirth.hermSt_wRunC`, `I1VFrame.birthOp_herm`).
* `endpoint_tested'`: P6 at a tested birth with the slices' Hermiticity from the start and the gaps from
  `Dr`'s `GapOK` directly (no `clip B ≠ ∅`).
* `zgT_base'`: the base-point recovery of the gauge run, from the Hermitian start.
* **`endStmt_P6`**: `QUO2a.EndStmt F par' γ routeART (fun … b _ c => 2 √N_b θ_b c)` from the canonical rule
  and exactly three named hypotheses: `hstart` (Hermitian local start at every point of `Dr''`), `hctx`
  (`SlicesOnGuard` at the base point), `hrel` (the relative modulus of the gauge run's birth matrix).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Matrix
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QUO2b
open QPT1Price QPRLT1 QPDRA QPRLK QPDRA2

section NoB
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- The local run's post-pass states are Hermitian once its start is. -/
theorem zL_herm {L : ℕ} {e : CD.Key} {r : RowKey} {x : coords e → ℝ}
    (h0 : I1WHerm.HermSt
      (FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)).st)
    (k : ℕ) : I1WHerm.HermSt (QUDRBirth.zL F par' γ L e r k x).st :=
  (QUDRBirth.hermSt_wRunC h0 k).2

/-- Every slice of the birth matrix at `x` is Hermitian once the local start is. -/
theorem slices_herm_start {L : ℕ} {e : CD.Key} {r : RowKey} {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    {x : coords e → ℝ}
    (h0 : I1WHerm.HermSt
      (FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)).st)
    (e' : BHFibers.Outside (clip L q.2.1)) :
    (BHFibers.slice (clip L q.2.1) (Kb F par' γ L e r k q x) e').IsHermitian :=
  (I1VFrame.birthOp_herm _ _ (zL_herm h0 k) _ _).submatrix _

/-- **P6 at a tested birth without `clip B ≠ ∅`**: the slices' Hermiticity comes from the Hermitian
start, the gaps from `Dr`'s test `GapOK` directly. -/
theorem endpoint_tested' {L : ℕ} {e : CD.Key} {r : RowKey} {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    {x : coords e → ℝ} (hx : x ∈ Dr F par' γ L e r) (hq : q ∈ I1OpRun.birthsAt (decH r.1) k)
    (hbox : (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (QUDRBirth.zL F par' γ L e r k x).st.k
      q.2.2).sites ⊆ resBox e)
    (hD : QPGauge.Canon (F.D L)) (hctx : SlicesOnGuard F par' γ L e r k q x)
    (h0 : I1WHerm.HermSt
      (FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)).st)
    (K' : Op L) (hK' : K'.IsHermitian) :
    ‖(rotAc (clip L q.2.1) (refB F par' γ L e r k q x) K').val - (refB F par' γ L e r k q x).val‖ ≤
      2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L q.2.1))) *
        ‖K' - Kb F par' γ L e r k q x‖ / QUGCaGate.gL F par' γ L e r k q x := by
  have hok := QUDRBirth.gapOK_of_Dr hx hq hbox
  have hg : 0 < QUGCaGate.gL F par' γ L e r k q x := hok.1
  have hK := fun e' => slices_herm_start (k := k) (q := q) h0 e'
  have hgap : ∀ e' a b, a ≠ b → 2 * QUGCaGate.gL F par' γ L e r k q x ≤
      |(hK e').eigenvalues a - (hK e').eigenvalues b| := by
    intro e' a b hab
    obtain ⟨y, hy⟩ := hctx e'
    have h1 := hok.2 y a b hab
    have hH : (QUDRBirth.birthSlice F par' γ L e r k q y x).IsHermitian := by
      rw [← hy]
      exact hK e'
    have hl : ∀ c, I1WRun.lam (birthOp (WT F par' γ (ofBox e x)).P (QUDRBirth.zL F par' γ L e r k x)
        q.1 q.2.1) (RS.clip L q.2.1) (RS.clip L q.2.2) y c = hH.eigenvalues c := by
      intro c
      rw [QUGCaGate.lam_eq_slice]
      simp only [hH, ↓reduceDIte]
    rw [hl, hl] at h1
    have hev := QUGaugeBorel.eigenvalues_congr hy (hK e') hH
    rw [hev]
    exact h1
  exact endpoint_ctrl (fun e' => (F.D L).U (clip L q.2.1)
      (BHFibers.slice (clip L q.2.1) (Kb F par' γ L e r k q x) e')) hK
    (fun e' => hD _ _ (hK e')) (fun e' => hK'.submatrix _) hg hgap

/-- The base-point recovery of the run's-tables route without `clip B ≠ ∅` (Hermitian start). -/
theorem zgT_base' (hD : ∀ L, QPGauge.Canon (F.D L)) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}
    {x : coords e → ℝ}
    (h0 : I1WHerm.HermSt
      (FC.fstartY (WT F par' γ (ofBox e x)).P (F.n γ) (maskL e r.1) (ofBox e x) 0 L (F.plus L)).st)
    (j : ℕ) : ZgT F par' γ L e n r x x j = QUDRBirth.zL F par' γ L e r.1 j x := by
  have hrun : QUO2aRun.runR F par' γ L e r.1
      (QUO2a.gaugeProv F γ L e (QUO2a.Tst F γ L e r.1) (pvA F par' γ L e n r) x x)
      (fun _ _ => false) x j =
      QUO2aRun.runR F par' γ L e r.1 (QUO2aRun.ownAt F γ L e x) (fun _ _ => false) x j := by
    refine QUO2aRun.wRunR_congr par' _ _ _ _ _ _ j (fun j' _ q _ => ?_) (fun _ _ _ _ => rfl)
    have hs := QUO2aRun.runR_own F par' γ L e r.1 x j'
    unfold QUO2aRun.runR at hs
    rw [hs]
    by_cases hT : QUO2a.Tst F γ L e r.1 (j', q)
    · simp only [QUO2a.gaugeProv, QUO2aRun.mixProv, hT, ↓reduceIte]
      exact rotAc_rule (hD L) _ _ fun e' => slices_herm_start (k := j') (q := q) h0 e'
    · simp only [QUO2a.gaugeProv, QUO2aRun.mixProv, hT, ↓reduceIte]
  show FC.wPassC par' (WT F par' γ (ofBox e x)) (QUO2aRun.runR F par' γ L e r.1
      (QUO2a.gaugeProv F γ L e (QUO2a.Tst F γ L e r.1) (pvA F par' γ L e n r) x x)
      (fun _ _ => false) x j) = _
  rw [hrun, QUO2aRun.runR_own]

/-- **QUO2a's frozen P6 for route B with the run's tables and the aligned provider, from three named
hypotheses**: `hstart` (Hermitian local start at every point of `Dr''`), `hctx` (`SlicesOnGuard`: the
birth matrix at the base point is read on its guard), `hrel` (the relative modulus of the gauge run's
birth matrix). The canonical rule `hD` holds at `F3` (`QPDFull.Dfull_canon`). Moduli `2 √N_b θ_b`. -/
theorem endStmt_P6 (hD : ∀ L, QPGauge.Canon (F.D L))
    (θ : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → QUGCaRoot.Bix → coords e → ℝ)
    (hstart : ∀ L e n (r : RowKey''), ∀ y ∈ Dr'' F par' γ L e n r, I1WHerm.HermSt
      (FC.fstartY (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L)).st)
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
  have hx0 := hstart L e n r x hx
  have hπx : ((QUO2a.piRt F par' γ (routeART F par' γ) L e n r x x b : QUO2a.Frm L) :
      unitaryGroup (Config L) ℂ) = refB F par' γ L e r.1 b.1 b.2 x := by
    rw [piRtT_eq x x hT]
    have hK : KgT F par' γ L e n r x x b = Kb F par' γ L e r.1 b.1 b.2 x := by
      show birthOp (F.Pr γ (ofBox e x)) (ZgT F par' γ L e n r x x b.1) b.2.1 b.2.2.1 = _
      rw [zgT_base' hD hx0 b.1]
    rw [hK]
    exact rotAc_rule (hD L) _ _ fun e' => slices_herm_start (k := b.1) (q := b.2) hx0 e'
  have hg : 0 < QUGCaGate.gL F par' γ L e r.1 b.1 b.2 x := (QUDRBirth.gapOK_of_Dr hx.1 hq hbox).1
  have hmain := endpoint_tested' hx.1 hq hbox (hD L) (hctx L e n r hr h0 x hx b hb) hx0
    (KgT F par' γ L e n r x y b) (kgT_herm x y (hstart L e n r y hy) b)
  have e2 : dist (QUO2a.piRt F par' γ (routeART F par' γ) L e n r x y b)
      (QUO2a.piRt F par' γ (routeART F par' γ) L e n r x x b) =
      ‖(rotAc (clip L b.2.2.1) (refB F par' γ L e r.1 b.1 b.2 x) (KgT F par' γ L e n r x y b)).val -
        (refB F par' γ L e r.1 b.1 b.2 x).val‖ := by
    show dist ((QUO2a.piRt F par' γ (routeART F par' γ) L e n r x y b : QUO2a.Frm L) :
        unitaryGroup (Config L) ℂ)
      ((QUO2a.piRt F par' γ (routeART F par' γ) L e n r x x b : QUO2a.Frm L) :
        unitaryGroup (Config L) ℂ) = _
    rw [piRtT_eq x y hT, hπx]
    exact dist_unitary _ _
  rw [e2, rho_smul]
  refine hmain.trans ?_
  rw [div_le_iff₀ hg]
  calc 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) *
        ‖KgT F par' γ L e n r x y b - Kb F par' γ L e r.1 b.1 b.2 x‖
      ≤ 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) *
          (QUGCaGate.gL F par' γ L e r.1 b.1 b.2 x * QPDRA2.rho S (θ L e n r b) x y) := by
        gcongr
        exact hrel L e n r hr h0 S x hx y hy hrel' b hb
    _ = _ := by ring

end NoB

end QUO2b
