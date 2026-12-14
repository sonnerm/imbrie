import imbrie.QFEgR5Fr
import imbrie.QFEgNeed
import imbrie.QUO2aRun
import imbrie.QPDRA2Ext

/-! # QFEgCls · round five, `enggeo`, task T5-cls: `FrClos` is always solvable

`FrClos` (`QFEgR5Fr`) asks for a nonnegative-or-not `θF` with, at every frozen birth `b`, the earlier births'
endpoint moduli at `θF + θR`, weighted by `JK`, paid by `gLG(x, b) · θF b k`. The explicit solution is the clock
recursion `thetaIt`: `θF b = (Σ_{b' earlier} JKm b b' · Mθ(θF + θR) b') / g0 b`, solved by iteration (`thetaIt n`
is exact on births of clock `< n`). So W4 rests on `KSens` alone (with the numerical bounds `JK ≤ JKm`, `g0 ≤ gLG`).
New file; no existing file edited.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Finset

namespace QFEgCls

open QUO2aRun QPFRow QPFRowGen QPDRA2 QFEgNeed

/-- The clock iteration for the closure of the recursion. -/
def thetaIt (ρ : FormalRow) (JKm : Bix → Bix → ℝ) (g0 : Bix → ℝ) (θR : Bix → ρ.κ → ℝ) :
    ℕ → Bix → ρ.κ → ℝ
  | 0 => fun _ _ => 0
  | n + 1 => fun b k =>
      (∑ b' ∈ QFEgR5Fr.Before ρ b, JKm b b' *
        QRM12.Mθ ρ 2 (fun b'' k' => thetaIt ρ JKm g0 θR n b'' k' + θR b'' k') b' (fun _ => 0) k) / g0 b

section
variable (ρ : FormalRow) (JKm : Bix → Bix → ℝ) (g0 : Bix → ℝ) (θR : Bix → ρ.κ → ℝ)

/-- **(1)** The iterates are nonnegative. -/
theorem thetaIt_nonneg (hJKm : ∀ b b', 0 ≤ JKm b b') (hg0 : ∀ b, 0 < g0 b)
    (hθR : ∀ b k, 0 ≤ θR b k) : ∀ n b k, 0 ≤ thetaIt ρ JKm g0 θR n b k := by
  intro n
  induction n with
  | zero => intro b k; simp [thetaIt]
  | succ n ih =>
    intro b k
    simp only [thetaIt]
    refine div_nonneg (Finset.sum_nonneg fun b' _ => mul_nonneg (hJKm _ _) ?_) (hg0 b).le
    unfold QRM12.Mθ
    have := ih b' k
    have := hθR b' k
    positivity

/-- **(2)** `thetaIt n` is stable on births of clock `< n`. -/
theorem thetaIt_stable : ∀ n (b : Bix), b.1 < n → thetaIt ρ JKm g0 θR n b = thetaIt ρ JKm g0 θR (n + 1) b := by
  intro n
  induction n with
  | zero => intro b hb; exact absurd hb (Nat.not_lt_zero _)
  | succ n ih =>
    intro b hb
    funext k
    show (∑ b' ∈ QFEgR5Fr.Before ρ b, JKm b b' *
        QRM12.Mθ ρ 2 (fun b'' k' => thetaIt ρ JKm g0 θR n b'' k' + θR b'' k') b' (fun _ => 0) k) / g0 b =
      (∑ b' ∈ QFEgR5Fr.Before ρ b, JKm b b' *
        QRM12.Mθ ρ 2 (fun b'' k' => thetaIt ρ JKm g0 θR (n + 1) b'' k' + θR b'' k') b' (fun _ => 0) k) / g0 b
    congr 1
    refine Finset.sum_congr rfl fun b' hb' => ?_
    have hlt : b'.1 < b.1 := (Finset.mem_filter.1 hb').2
    have h := ih b' (by omega)
    unfold QRM12.Mθ
    beta_reduce
    rw [congrFun h k]

/-- **(3)** `FrClos` holds for `θF = thetaIt ρ.clock`. -/
theorem frClos_thetaIt (hJKm : ∀ b b', 0 ≤ JKm b b') (hg0 : ∀ b, 0 < g0 b) (hθR : ∀ b k, 0 ≤ θR b k)
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (S : Finset ρ.κ) (JK : Bix → Bix → (ρ.κ → ℝ) → ℝ)
    (hJK : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), ∀ b' ∈ QFEgR5Fr.Before ρ b, JK b b' y ≤ JKm b b')
    (hgl : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), g0 b ≤ QPFRowGen.gLG ρ x b) :
    QFEgR5Fr.FrClos ρ Pr S JK (thetaIt ρ JKm g0 θR ρ.clock) θR := by
  intro x y hxy b hb k hk
  have hbc : b.1 < ρ.clock := ((mem_bixG ρ).1 (Finset.mem_filter.1 hb).1).1
  have hnn := thetaIt_nonneg ρ JKm g0 θR hJKm hg0 hθR
  have hst : thetaIt ρ JKm g0 θR ρ.clock b k = thetaIt ρ JKm g0 θR (ρ.clock + 1) b k :=
    congrFun (thetaIt_stable ρ JKm g0 θR ρ.clock b hbc) k
  have hdef : thetaIt ρ JKm g0 θR (ρ.clock + 1) b k * g0 b =
      ∑ b' ∈ QFEgR5Fr.Before ρ b, JKm b b' *
        QRM12.Mθ ρ 2 (fun b'' k' => thetaIt ρ JKm g0 θR ρ.clock b'' k' + θR b'' k') b' y k := by
    show (∑ b' ∈ QFEgR5Fr.Before ρ b, JKm b b' *
        QRM12.Mθ ρ 2 (fun b'' k' => thetaIt ρ JKm g0 θR ρ.clock b'' k' + θR b'' k') b' (fun _ => 0) k) / g0 b *
      g0 b = _
    exact div_mul_cancel₀ _ (hg0 b).ne'
  have hMnn : ∀ b' : Bix, 0 ≤ QRM12.Mθ ρ 2
      (fun b'' k' => thetaIt ρ JKm g0 θR ρ.clock b'' k' + θR b'' k') b' y k := by
    intro b'
    unfold QRM12.Mθ
    have := hnn ρ.clock b' k
    have := hθR b' k
    positivity
  calc ∑ b' ∈ QFEgR5Fr.Before ρ b, JK b b' y *
        QRM12.Mθ ρ 2 (fun b'' k' => thetaIt ρ JKm g0 θR ρ.clock b'' k' + θR b'' k') b' y k
      ≤ ∑ b' ∈ QFEgR5Fr.Before ρ b, JKm b b' *
        QRM12.Mθ ρ 2 (fun b'' k' => thetaIt ρ JKm g0 θR ρ.clock b'' k' + θR b'' k') b' y k :=
        Finset.sum_le_sum fun b' hb' =>
          mul_le_mul_of_nonneg_right (hJK x y hxy b hb b' hb') (hMnn b')
    _ = thetaIt ρ JKm g0 θR ρ.clock b k * g0 b := by rw [hst, hdef]
    _ ≤ thetaIt ρ JKm g0 θR ρ.clock b k * QPFRowGen.gLG ρ x b :=
        mul_le_mul_of_nonneg_left (hgl x y hxy b hb) (hnn _ b k)
    _ = _ := by ring

/-- **(4)** Existence of a nonnegative solution of `FrClos`. -/
theorem exists_frClos (hJKm : ∀ b b', 0 ≤ JKm b b') (hg0 : ∀ b, 0 < g0 b) (hθR : ∀ b k, 0 ≤ θR b k)
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (S : Finset ρ.κ) (JK : Bix → Bix → (ρ.κ → ℝ) → ℝ)
    (hJK : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), ∀ b' ∈ QFEgR5Fr.Before ρ b, JK b b' y ≤ JKm b b')
    (hgl : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), g0 b ≤ QPFRowGen.gLG ρ x b) :
    ∃ θF : Bix → ρ.κ → ℝ, (∀ b k, 0 ≤ θF b k) ∧ QFEgR5Fr.FrClos ρ Pr S JK θF θR :=
  ⟨thetaIt ρ JKm g0 θR ρ.clock, thetaIt_nonneg ρ JKm g0 θR hJKm hg0 hθR ρ.clock,
    frClos_thetaIt ρ JKm g0 θR hJKm hg0 hθR S JK hJK hgl⟩

/-- **(5) Consumer check**: `relModGC_rec` with `FrClos` discharged by `thetaIt`. -/
theorem relModGC_of_KSens (hD : QPGauge.Canon (ρ.F.D ρ.L)) {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D) {S : Finset ρ.κ}
    (hgap : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 2)
    (hctx : ∀ x ∈ D, ∀ b ∈ IxG (QRRA.routeAC ρ), SlicesOnGuardG ρ x b)
    (htc : ∀ x ∈ D, ∀ j < ρ.clock, QRD7.TabCanonG ρ (modeOf ρ.tst) x j)
    (JK : Bix → Bix → (ρ.κ → ℝ) → ℝ)
    (hJK0 : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), ∀ b' ∈ QFEgR5Fr.Before ρ b, 0 ≤ JK b b' y)
    (hsens : QFEgR5Fr.KSens ρ Pr JK)
    (hR : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ),
      ‖KPhi ρ x y (piR (QRRA.routeAC ρ) x x) b - KbG ρ x b‖ ≤ gLG ρ x b * rho S (θR b) x y)
    (hJKm : ∀ b b', 0 ≤ JKm b b') (hg0 : ∀ b, 0 < g0 b) (hθR : ∀ b k, 0 ≤ θR b k)
    (hJK : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), ∀ b' ∈ QFEgR5Fr.Before ρ b, JK b b' y ≤ JKm b b')
    (hgl : ∀ x y, Pr x y → ∀ b ∈ IxG (QRRA.routeAC ρ), g0 b ≤ QPFRowGen.gLG ρ x b) :
    QRRA.RelModGC ρ Pr S (fun b k => thetaIt ρ JKm g0 θR ρ.clock b k + θR b k) :=
  QFEgR5Fr.relModGC_rec ρ hD hPd hgap hctx htc JK (thetaIt ρ JKm g0 θR ρ.clock) θR hJK0 hsens
    (frClos_thetaIt ρ JKm g0 θR hJKm hg0 hθR S JK hJK hgl) hR

end

end QFEgCls
