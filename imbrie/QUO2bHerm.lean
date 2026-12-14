import imbrie.QUO2bEndRT
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPDRA2Ext
import imbrie.I1WRun

/-! # QUO2bHerm · Hermiticity along the provider copy; P6 for the run's-tables route from a Hermitian start

Round of 2026-12-07 20:00, item 2, row `QUO2b`. Log: `QU_O2B_log.md`.

* `herm_outStR_false`, **`hermSt_wRunR`**: along QUO2a's copy `wRunR` with the run's tables, for EVERY
  provider, every state and every post-pass state is Hermitian once the start is (the analogue of
  `QUDRBirth.hermSt_wRunC`; `I1WHerm.herm_out` holds for any step datum, `herm_cpassC`, `splitT_herm_ord`).
* `kgT_herm`: the gauge run's birth matrices are Hermitian (`I1VFrame.birthOp_herm`).
* **`endStmt_alignedRT'`**: `QUO2a.EndStmt` for `routeART` with moduli `2 √N_b θ_b` from: canonical rule,
  `ε ≥ 0`, `hstart` (Hermitian local start at every point of `Dr''`, the `h0` of
  `QUDRBirth.birthSlice_herm`), `hB`, `hctx` (`SlicesOnGuard`), `hrel` (relative modulus).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QUO2b
open QPT1Price QPRLT1 QPDRA QPRLK QPDRA2

section Herm
open I1WRun PX.FC PX.GF PX.GF.SP2
variable {L : ℕ}

/-- The output of a step with the run's tables is Hermitian when its input is (any rotations). -/
theorem herm_outStR_false {Z : GState L} (g : PX.PW.GData Z) (hZ : I1WHerm.HermSt Z.st) :
    I1WHerm.HermSt (QUO2aRun.outStR g (fun _ => false)) := by
  rw [QUO2aRun.outStR_false]
  exact I1WHerm.herm_out g hZ

/-- **Hermiticity along the provider copy with the run's tables**, for EVERY provider, from a Hermitian
start (the analogue of `QUDRBirth.hermSt_wRunC`). -/
theorem hermSt_wRunR {par : I1FRun.Params} {W : WPar} {R : QUO2aRun.Prov L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {F0 : PP.Reg} {H : I1Hist.Hist} (h0 : I1WHerm.HermSt Y0.st) :
    ∀ j, I1WHerm.HermSt (QUO2aRun.wRunR par W R (fun _ _ => false) ω o Y0 F0 H j).Y.st ∧
      I1WHerm.HermSt
        (FC.wPassC par W (QUO2aRun.wRunR par W R (fun _ _ => false) ω o Y0 F0 H j)).st := by
  intro j
  induction j with
  | zero =>
    have h : I1WHerm.HermSt (QUO2aRun.wRunR par W R (fun _ _ => false) ω o Y0 F0 H 0).Y.st := h0
    exact ⟨h, herm_cpassC W.P _ _ _ h (fun i => splitT_herm_ord par _ h i)⟩
  | succ j ih =>
    have h1 : I1WHerm.HermSt
        (QUO2aRun.wRunR par W R (fun _ _ => false) ω o Y0 F0 H (j + 1)).Y.st :=
      herm_outStR_false _ ih.2
    exact ⟨h1, herm_cpassC W.P _ _ _ h1 (fun i => splitT_herm_ord par _ h1 i)⟩

end Herm

section EndH
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- The birth matrices of the gauge run of `routeART` are Hermitian once the local start is. -/
theorem kgT_herm {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} (x y : coords e → ℝ)
    (h0 : I1WHerm.HermSt
      (FC.fstartY (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L)).st)
    (b : QUGCaRoot.Bix) : (KgT F par' γ L e n r x y b).IsHermitian :=
  I1VFrame.birthOp_herm _ _ (hermSt_wRunR h0 b.1).2 _ _

/-- **QUO2a's frozen P6 for route B with the run's tables and the aligned provider**, with the
Hermiticity hypothesis replaced by the Hermiticity of the local start at every point of `Dr''`. Named
hypotheses left: `hstart` (Hermitian local start; the `h0` of `QUDRBirth.birthSlice_herm`), `hB`, `hctx`
(`SlicesOnGuard`), `hrel` (relative modulus). -/
theorem endStmt_alignedRT' (hD : ∀ L, QPGauge.Canon (F.D L)) (hε : 0 ≤ (F.P γ).ε)
    (θ : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → QUGCaRoot.Bix → coords e → ℝ)
    (hstart : ∀ L e n (r : RowKey''), ∀ y ∈ Dr'' F par' γ L e n r, I1WHerm.HermSt
      (FC.fstartY (WT F par' γ (ofBox e y)).P (F.n γ) (maskL e r.1) (ofBox e y) 0 L (F.plus L)).st)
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
        θ L e n r b c) :=
  endStmt_alignedRT hD hε θ
    (fun L e n r _ _ x _ y hy b _ => kgT_herm x y (hstart L e n r y hy) b) hB hctx hrel

end EndH

end QUO2b
