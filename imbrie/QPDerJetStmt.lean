import imbrie.QPDerInvW
import imbrie.QPDerFam

/-! # QPDerJetStmt · the frozen statement of the jet inventory (package DER-JET)

Along the pivot line `ω u := ofBox e (update z (kOf e d hd) u)` with `|Γ_d| ≥ τ₀ > 0`, the weighted
inventory of the prefix run holds for the jet amplitude `amp + t · sup_s |∂_u row|` with `C₀ ↦ 2 C₀`.
See `QP_DER_log.md` §3, §4. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QPDerJet
open ImbrieModel ImbrieModel.Prefix.Inventory QPDerInvW QPDerFam
open Birth.Stage (Cutoff Numerics)

/-- **The jet inventory statement.** -/
def JetStmt (L N : ℕ) (χ : Cutoff) (n : Numerics) (C₀ C₁ τ₀ : ℝ) (e : CD.Key)
    (z : QPT1Price.coords e → ℝ) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (mask : ℤ → Bool) (γ : ℝ) : Prop :=
  0 < τ₀ →
  τ₀ ≤ |transverse (QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) 0)) ((d : ℕ) : ℤ)| →
  CondW χ n C₀ →
  (∀ s, |deriv χ.χ s| ≤ C₁) →
  0 < n.ε ^ n.κpre → n.ε ^ n.κpre ≤ 1 →
  ∀ (k p : ℕ) (i : ℤ) (u : ℝ),
    ((((fRun χ n N mask γ (fun u => QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) u)) 0 L k).diagonal ++
        (fRun χ n N mask γ (fun u => QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) u)) 0 L k).regular).filter
        (fun f => decide ((f 0).degree = p ∧ (f 0).visit.Mem i))).map
      (fun f => (amp (f u) +
          (τ₀ * n.ε ^ n.κpre * C₀ / (2 * C₀ + 3 * C₁)) *
            ⨆ s, |deriv (fun v => (f v).row s) u|) /
        wt n (QPRLT1.ofBox e (Function.update z (QUT1Zero.kOf e d hd) 0)) 0 (f 0).visit)).sum
    ≤ (base (2 * C₀) k γ (n.ε ^ n.κpre)) ^ p

end QPDerJet
