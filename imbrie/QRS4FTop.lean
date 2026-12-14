import imbrie.QCRad
import imbrie.QPRLKey
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QRS4F
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QRS4FTop · S4 free rows at `F3 P qStar`: S5's `ProvIn` form, the consumer check, quick leaves

Log: `imbrie/QR_S4F_log.md`.

* `provCtrl_pvA` (proved): QUO2b's aligned provider is controlled on the birth's block (`QUP4.ProvCtrl`), the
  input of `QUP4.endFr_comm_zop` (the `comm` field of the step facts).
* `hfro_of_S4F`, `freeRowRad_S4F`: the rows route (below). (`frozenFree_F3_prov` and `frozenRouteAC_of_S4F` were
  removed as unused in the restructure of 2026-12-11.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QRS4F

open ImbrieModel QPRun QPT1Price QPRLK QUO2aRun QUO2a

/-- **QUO2b's aligned provider is controlled on the birth's block** (proved; `QUO2b.rotAc` is
`BHFibers.controlled` by definition). -/
theorem provCtrl_pvA (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : QUP4.ProvCtrl (QUO2b.pvA F par' γ) :=
  fun _ _ _ _ _ _ _ _ => ⟨_, rfl⟩

/-! ## The rows route (`RowsSrc` → `rows_late` / `radD` → `QCPair.FreeRowRad` via `QCRad.freeRowRad_of_phi`) -/

section RowsRoute
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
  {pv : (L : ℕ) → (e : CD.Key) → ℕ → RowKey'' → (coords e → ℝ) → Prov L}

/-- **The radial frozen bound `hfro` of `QCRad.freeRowRad_of_phi`** on ANY domain `D`, at `Rt = routeB F γ pv`,
`k₀ = kOf e d hd`, `a = aOf r d`, from ring inertness and the S4F leaves at the radial pairs of `D` (proved). -/
theorem hfro_of_S4F (hS : ExcStepLemma) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {d : Fin L}
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) {βf : ℝ} {D : Set (coords e → ℝ)}
    (hpair : ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ D →
      PhiRt F par' γ (routeB F γ pv) L e r (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt F par' γ (routeB F γ pv) L e n r x x) =
        QUP4.Psi F par' γ pv L e n r x (SLPolar.dil {QUT1Zero.kOf e d hd} u x) ∧
      ExcIn F par' γ pv L e n r d (QUT1Zero.kOf e d hd) βf x (SLPolar.dil {QUT1Zero.kOf e d hd} u x)) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ D →
      |(PhiRt F par' γ (routeB F γ pv) L e r (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
            (piRt F par' γ (routeB F γ pv) L e n r x x) -
            QUPreAe.aOf r.1 d * SLPolar.dil {QUT1Zero.kOf e d hd} u x (QUT1Zero.kOf e d hd)) -
          (PhiRt F par' γ (routeB F γ pv) L e r x (piRt F par' γ (routeB F γ pv) L e n r x x) -
            QUPreAe.aOf r.1 d * x (QUT1Zero.kOf e d hd))| ≤
        (∑ c ∈ ({QUT1Zero.kOf e d hd} : Finset (coords e)), βf * |x c|) * |u - 1| := by
  intro x hx u hu hux
  obtain ⟨hi, hE⟩ := hpair x hx u hu hux
  refine (frozen_pair F par' γ pv hS hd hi hE).trans (le_of_eq ?_)
  rw [Finset.sum_singleton]
  have hk : SLPolar.dil {QUT1Zero.kOf e d hd} u x (QUT1Zero.kOf e d hd) = u * x (QUT1Zero.kOf e d hd) := by
    simp [SLPolar.dil]
  rw [hk, show u * x (QUT1Zero.kOf e d hd) - x (QUT1Zero.kOf e d hd) =
    (u - 1) * x (QUT1Zero.kOf e d hd) by ring, abs_mul]
  ring

/-- **Consumer check on the rows route**: `QCPair.FreeRowRad` from `QCRad.freeRowRad_of_phi` with its `hfro`
supplied by S4F (the other inputs passed through unchanged). -/
noncomputable def freeRowRad_S4F (hS : ExcStepLemma) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {d : Fin L}
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (ha : |QUPreAe.aOf r.1 d| = 2) {βf : ℝ} {D : Set (coords e → ℝ)}
    (Fx : (coords e → ℝ) → ℝ) (ext : ∀ x ∈ D, Fx x = QUT1Ref.Fe F par' γ L e r.1 x)
    (Jf : Bix → (coords e → ℝ) → ℝ) (Mf : Bix → (coords e → ℝ) → coords e → ℝ) (Nf : Bix → coords e → ℝ)
    (hJ0 : ∀ b ∈ Ix F (routeB F γ pv) L e r, ∀ y ∈ D, 0 ≤ Jf b y)
    (hprod : ∀ b ∈ Ix F (routeB F γ pv) L e r, ∀ y ∈ D, ∀ c ∈ ({QUT1Zero.kOf e d hd} : Finset (coords e)),
      Jf b y * Mf b y c ≤ Nf b c)
    (hgy : ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ D →
      QUT1Ref.Fe F par' γ L e r.1 (SLPolar.dil {QUT1Zero.kOf e d hd} u x) =
        PhiRt F par' γ (routeB F γ pv) L e r (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt F par' γ (routeB F γ pv) L e n r x (SLPolar.dil {QUT1Zero.kOf e d hd} u x)))
    (hgx : ∀ x ∈ D, QUT1Ref.Fe F par' γ L e r.1 x =
      PhiRt F par' γ (routeB F γ pv) L e r x (piRt F par' γ (routeB F γ pv) L e n r x x))
    (hpair : ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ D →
      PhiRt F par' γ (routeB F γ pv) L e r (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt F par' γ (routeB F γ pv) L e n r x x) =
        QUP4.Psi F par' γ pv L e n r x (SLPolar.dil {QUT1Zero.kOf e d hd} u x) ∧
      ExcIn F par' γ pv L e n r d (QUT1Zero.kOf e d hd) βf x (SLPolar.dil {QUT1Zero.kOf e d hd} u x))
    (hsens : ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ D →
      |PhiRt F par' γ (routeB F γ pv) L e r (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt F par' γ (routeB F γ pv) L e n r x (SLPolar.dil {QUT1Zero.kOf e d hd} u x)) -
        PhiRt F par' γ (routeB F γ pv) L e r (SLPolar.dil {QUT1Zero.kOf e d hd} u x)
          (piRt F par' γ (routeB F γ pv) L e n r x x)| ≤
        ∑ b ∈ Ix F (routeB F γ pv) L e r, Jf b (SLPolar.dil {QUT1Zero.kOf e d hd} u x) *
          dist (piRt F par' γ (routeB F γ pv) L e n r x (SLPolar.dil {QUT1Zero.kOf e d hd} u x) b)
            (piRt F par' γ (routeB F γ pv) L e n r x x b))
    (hend : ∀ x ∈ D, ∀ u : ℝ, 0 < u → SLPolar.dil {QUT1Zero.kOf e d hd} u x ∈ D →
      ∀ b ∈ Ix F (routeB F γ pv) L e r,
      dist (piRt F par' γ (routeB F γ pv) L e n r x (SLPolar.dil {QUT1Zero.kOf e d hd} u x) b)
          (piRt F par' γ (routeB F γ pv) L e n r x x b) ≤
        (∑ c ∈ ({QUT1Zero.kOf e d hd} : Finset (coords e)),
          Mf b (SLPolar.dil {QUT1Zero.kOf e d hd} u x) c * |x c|) * |u - 1|)
    (hclos : βf + ∑ b ∈ Ix F (routeB F γ pv) L e r, Nf b (QUT1Zero.kOf e d hd) ≤ 2 / 5) :
    QCPair.FreeRowRad e D Fx :=
  QCRad.freeRowRad_of_phi (QUT1Zero.kOf e d hd) (QUPreAe.aOf r.1 d) ha Fx ext Jf Mf Nf βf hJ0 hprod hgy hgx
    (hfro_of_S4F hS hd hpair) hsens hend hclos

end RowsRoute

end QRS4F
