import imbrie.QFGeoS2TDef
import imbrie.QFGeoS2TRun
import imbrie.QPFRow
import imbrie.QPFRowI
import imbrie.QPRLKey
import imbrie.QPRun
import imbrie.QPS2JRun
import imbrie.QPT1Price

/-! # QFTyIS2 · P5 of Type I's free rows from geo's repaired S2 residual `S2ResT`

QA workflow, typeI, round 3, task E. Log: `imbrie/QF_TYI_S2_log.md`. New file; no existing file edited.

* `hsens_free_radial`: the hypothesis `hsens` of `QRS4F.freeRowRad_S4F` from `S2ResT` at the radial pairs of `D`.
  (The pair-form `sensG_AC_T`, the route-A statement `sensStmt_routeA_F3gT`, `hsens_free_gen`, `hsens_free` and the
  consumer check `freeRowRad_of_S2ResT` were removed as unused in the restructure of 2026-12-11.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QFTyIS2

open ImbrieModel QPRun QPT1Price QPRLK QPFRow QPS2 QFGeoS2TDef

/-! ## 5. The radial form: `S2ResT` only at the radial pairs of `D` -/

/-- **`hsens` of `QRS4F.freeRowRad_S4F` from `S2ResT` at the radial pairs `(x, dil {k₀} u x)` of `D` only**
(any family, any set `D`; no `SensStmt`, no `Dr''` containment, no witnessed-row guard: `S2ResT` is asked only at
the pairs the consumer reads). Weights `16·1813(1+C) ε^{160 P_b}` with `P_b` the row's floors. -/
theorem hsens_free_radial (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) {C ε Γ : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ (160 : ℝ))
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {d : Fin L} (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (Pf : QUO2aRun.Bix → ℕ) (φ : QUO2aRun.Bix → Fin L → ℝ) (θP θS : ℕ → ℝ)
    (hθP : ∀ k, 0 ≤ θP k) (hθS : ∀ k, 0 ≤ θS k)
    (hsum : ∑ k ∈ range (rowI F par' γ L e n r).clock, thetaPS θP θS k ≤ 1 / 2)
    {D : Set (coords e → ℝ)}
    (h : ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ D →
      S2ResT (QRRA.routeAC (rowI F par' γ L e n r)) (fun _ _ => id) x
        (SLPolar.dil {QUT1Zero.kOf e d hd} u x) C ε Γ Pf φ θP θS) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ D →
      |QUO2a.PhiRt F par' γ (QUO2a.routeB F γ (QUO2b.pvA F par' γ)) L e r
            (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (QUO2a.piRt F par' γ (QUO2a.routeB F γ (QUO2b.pvA F par' γ)) L e n r x
            (SLPolar.dil {QUT1Zero.kOf e d hd} u x)) -
        QUO2a.PhiRt F par' γ (QUO2a.routeB F γ (QUO2b.pvA F par' γ)) L e r
            (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (QUO2a.piRt F par' γ (QUO2a.routeB F γ (QUO2b.pvA F par' γ)) L e n r x x)| ≤
        ∑ b ∈ QUO2a.Ix F (QUO2a.routeB F γ (QUO2b.pvA F par' γ)) L e r,
          (16 * (1813 * (1 + C)) * ε ^ ((160 : ℝ) * (Pf b : ℝ))) *
          dist (QUO2a.piRt F par' γ (QUO2a.routeB F γ (QUO2b.pvA F par' γ)) L e n r x
              (SLPolar.dil {QUT1Zero.kOf e d hd} u x) b)
            (QUO2a.piRt F par' γ (QUO2a.routeB F γ (QUO2b.pvA F par' γ)) L e n r x x b) := by
  have hG := sensGR_AC_T (rowI F par' γ L e n r) QFGeoS2TRun.sensACT (D := D)
    (Pr := fun x y => ∃ u : ℝ, 0 < u ∧ x ∈ D ∧ y = SLPolar.dil {QUT1Zero.kOf e d hd} u x ∧ y ∈ D)
    hC hε hε1 hΓ0 hΓ Pf φ θP θS hθP hθS hsum
    (by rintro x y ⟨u, hu, hx, rfl, hy⟩; exact h x hx u hu hy)
  intro x hx u hu hux
  have h2 := hG.2 x _ ⟨u, hu, hx, rfl, hux⟩
  rw [← QRRA.routeAC_rowI (F := F) (par' := par') (γ := γ) L e n r] at h2
  exact h2

end QFTyIS2
