import imbrie.QPS2KRun
import imbrie.QPS2JRun
import imbrie.QPFRow

/-! The actual frozen filtered run with the scalar S2 step clauses derived.
The pass and state-validity residuals are unchanged.  New columns enter in
`itemInv_stepResZero`, so their zero coefficients are never forgotten. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace QPS2K
open ImbrieModel PX PX.PW QPS2 QPFRow

theorem itemInv_stZF_from_primitives {ρ : FormalRow} (rt : RouteG ρ) (fl : (ρ.κ → ℝ) → ℕ → GState ρ.L → GState ρ.L)
    (x y : ρ.κ → ℝ) (hfl : MetaZF (fl y)) {ε u Γ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u)
    (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u) (Pf : QUO2aRun.Bix → ℕ)
    (φ : QUO2aRun.Bix → Fin ρ.L → ℝ) (W₀ : ℝ) (hW₀ : 0 ≤ W₀) (θP θS : ℕ → ℝ) (_hθP : ∀ k, 0 ≤ θP k)
    (_hθS : ∀ k, 0 ≤ θS k) (N : ℕ) (_hN : N ≤ ρ.clock)
    (ok : OKF ρ fl rt.T rt.cn y (piR rt x x) (piR rt x y) N)
    (hpass : ∀ k (hk : k < N), PassRes (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y
      (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y (ok.okA k hk) (ok.okB k hk) (ok.neA k hk) (ok.neB k hk)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x x) k).F
        (stZF ρ fl rt.T rt.cn y (piR rt x x) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x x) k).Y.st)
      (I1WTRun.compPrimT ρ.par' (W ρ y).P (stZF ρ fl rt.T rt.cn y (piR rt x y) k).F
        (stZF ρ fl rt.T rt.cn y (piR rt x y) k).gt (stZF ρ fl rt.T rt.cn y (piR rt x y) k).Y.st)
      (Wrun W₀ (thetaPS θP θS) k) (Wrun W₀ (thetaPS θP θS) k * (1 + θP k)) ε u Pf φ
      (colsAt (IxG rt) k) (fun b => dist (piR rt x y b) (piR rt x x b)))
    (hstep : ∀ k (hk : k < N), StepResZero (W ρ y).P
      (zF ρ fl rt.T rt.cn y (piR rt x x) k) (zF ρ fl rt.T rt.cn y (piR rt x y) k)
      (ok.nfA k hk) (ok.nfB k hk) (rgF ρ fl rt.T rt.cn y (piR rt x x) k)
      (I1OpRun.birthsAt ρ.hist k)
      (tMix rt.T (piR rt x x) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
        (zF ρ fl rt.T rt.cn y (piR rt x x) k))
      (tMix rt.T (piR rt x y) (ownG ρ y) k (I1OpRun.birthsAt ρ.hist k)
        (zF ρ fl rt.T rt.cn y (piR rt x y) k))
      (fun τ => rt.cn k ((I1OpRun.birthsAt ρ.hist k).get τ.1))
      (Wrun W₀ (thetaPS θP θS) k * (1 + θP k))
      (Wrun W₀ (thetaPS θP θS) k * (1 + θP k) * (1 + θS k)) ε u Γ Pf φ
      (colsAt (IxG rt) k) (colsAt (IxG rt) (k + 1)) (fun b => dist (piR rt x y b) (piR rt x x b))) :
    ∀ j ≤ N, ItemInv (Wrun W₀ (thetaPS θP θS) j) ε u Pf φ (colsAt (IxG rt) j)
      (fun b => dist (piR rt x y b) (piR rt x x b))
      (stZF ρ fl rt.T rt.cn y (piR rt x x) j).Y (stZF ρ fl rt.T rt.cn y (piR rt x y) j).Y := by
  refine itemInv_run_cols _ _ W₀ (thetaPS θP θS) N ?_ fun k hk h => ?_
  · rw [colsAt_zero]
    exact itemInv_start_ZF ρ fl rt.T rt.cn (W := W₀) hW₀ hε.le Pf φ ∅ _ y (piR rt x x) (piR rt x y)
  · have hW2 : Wrun W₀ (thetaPS θP θS) k * (1 + thetaPS θP θS k) =
        Wrun W₀ (thetaPS θP θS) k * (1 + θP k) * (1 + θS k) := by unfold thetaPS; ring
    rw [hW2]
    -- the pass
    have h1 := itemInv_passRes (hpass k hk) h
    -- the filter
    have h2 := itemInv_metaZF hfl k h1
    -- The step itself constructs and retains the zero extension from old columns.
    have h4 := itemInv_stepResZero hε hε1 hu hΓ0 hΓ
      (colsAt_mono (IxG rt) (Nat.le_succ k)) (hstep k hk) h2
    -- the second run commits the same register
    obtain ⟨hkk, hFF⟩ := stZF_kF ρ fl rt.T rt.cn y (metaZF_k hfl) (piR rt x x) (piR rt x y) k
    have hR : rgF ρ fl rt.T rt.cn y (piR rt x y) k = rgF ρ fl rt.T rt.cn y (piR rt x x) k := by
      unfold rgF; rw [hkk, hFF]
    rw [stZF_succ_Y, stZF_succ_Y, hR]
    exact h4

end QPS2K
