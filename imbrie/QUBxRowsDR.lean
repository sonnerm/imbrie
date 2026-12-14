import imbrie.QPDRACert
import imbrie.QPDRAW8
import imbrie.QPDRCert
import imbrie.QPDRALine
import imbrie.QPT2Moment

/-! # QUBxRowsDR · DR's line lemmas M1, M2, M4 and `RowsData.toSplit`

Round QA against upstream (2026-12-07), package **QUBxRows** (goal 5). Log: `imbrie/QU_BXROWS_log.md`.

`QPDR.KeptRowsDR` for the record of a term asks certificate data, counts, Borel domain and rows, slope
floors and DR's split `ClassSplit` of the kept rows. This file states the analytic part in the
vocabulary of Type I's row data (`QPRLK.FreeRowOn`, `CoreRowOn`; DR2's presentations of
`QPDRAW8`), so that one proof of the line lemmas serves the Type I field `dr` and `kept_dr`:

* **M1** (the run differentiable along coordinate lines, W8 presenting the line function): a.e. on
  every line, the remainder `F_v − Λ_v` is presented by `Pres70` (own block of a core), `PresFree`
  (own block of a free label), `Pres67` (upper entries) or `Pres66` (lower entries); `PK` names the
  kind, `PK.rate` its derivative bound (`PK.deriv_le`: DR (10.1), (8.3), (8.6), (8.4));
* **M2** (local Lipschitz regularity along lines): the same line functions are Lipschitz on segments;
* **M4** (the leading part): `Lead` (homogeneous of degree one under joint dilations with gap `g'`),
  and the free label `Lead.free` (`Λ = a x_{k₀}`, `|a| = 2`);
* **M3 is not needed**: the row function of a class, `rowVal` at `ofSample Q x`, is defined on the
  whole product domain by fixed syntax (the class fixes history and mask; no principal is chosen). -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open Set Finset
open ImbrieModel ImbrieModel.SLRows
open QPDR QPDR.CertSplit QPDRA QPT2Moment

namespace QUBxRowsDR

/-! ## M1: the kinds of line presentations -/

/-- **The kind of the presentation of a line** (M1): own block of a pure core of tag `m` (DR (10.1),
`Pres70`), own block of a free label with bare coefficient `a` (DR (8.3), `PresFree`), an upper entry
at distance `d` (DR (8.6), `Pres67`), a lower entry (DR (8.4), `Pres66`). -/
inductive PK
  | core (m : ℕ)
  | free (a : ℝ)
  | up (d : ℝ)
  | low

/-- The presentation of a kind. -/
def PK.Pres (C : I1BRun.Consts) (dstar : ℝ) : PK → (ℝ → ℝ) → ℝ → Prop
  | .core m => Pres70 C m dstar
  | .free a => PresFree C a
  | .up d => Pres67 C d
  | .low => Pres66 C

/-- The derivative bound of a kind.

CHANGED 2026-12-08 (Michael's decision): the free kind's rate is `max (2 b̃/(1−b̃)) (2/5)` instead of
`2 b̃/(1−b̃)`. It is still an upper bound on the derivative (`PK.deriv_le`), and it lets the free-row
closure run with Type I's ledger at rate 2/5 (`QPFRowRate`: at `2 b̃/(1−b̃)` it fails for `b̃ < 3/23`);
in KC it enters only `own_free` (`g₀ + rate ≤ 2`). -/
def PK.rate (C : I1BRun.Consts) (dstar : ℝ) : PK → ℝ
  | .core m => 3 * C.bt ^ (min 1 (dstar / C.Cbox) * m)
  | .free _ => max (2 * (C.bt / (1 - C.bt))) (2 / 5)
  | .up d => 3 * C.bt ^ (d / C.Cbox)
  | .low => 3

/-- **A presented line has the derivative bound of its kind** (DR2's `deriv_le_of_*`). -/
theorem PK.deriv_le {C : I1BRun.Consts} {dstar : ℝ} (hbt : 0 < C.bt) :
    ∀ (k : PK) {ψ : ℝ → ℝ} {s : ℝ}, k.Pres C dstar ψ s → |deriv ψ s| ≤ k.rate C dstar
  | .core _, _, _, h => deriv_le_of_pres70 h hbt
  | .free _, _, _, h => (deriv_le_of_presFree h).trans (le_max_left _ _)
  | .up _, _, _, h => deriv_le_of_pres67 h hbt
  | .low, _, _, h => deriv_le_of_pres66 h

theorem PK.rate_nonneg (C : I1BRun.Consts) (dstar : ℝ) : ∀ k : PK, 0 ≤ k.rate C dstar
  | .core _ => mul_nonneg (by norm_num) (Real.rpow_nonneg C.hbt.1 _)
  | .free _ => by
    have h1 := C.hbt.1
    have h2 := C.hbt.2
    have : 0 ≤ C.bt / (1 - C.bt) := div_nonneg h1 (by linarith)
    show 0 ≤ max (2 * (C.bt / (1 - C.bt))) (2 / 5)
    exact le_max_of_le_left (by linarith)
  | .up _ => mul_nonneg (by norm_num) (Real.rpow_nonneg C.hbt.1 _)
  | .low => by show (0 : ℝ) ≤ 3; norm_num

/-! ## M4: the leading part of a row -/

/-- **The leading part of row `v`** of a certificate class: homogeneous of degree one under the
joint dilations of its group (its own block scaled by `u v`), with gap `g'` per unit of its block's
sup norm (the `hom`, `gap` fields of `ClassSplit` for one row). -/
structure Lead (c : CertClass) (v : Fin c.rows) where
  Λ : (c.coords → ℝ) → ℝ
  g' : ℝ
  hom : ∀ x ∈ c.dom, ∀ u : Fin c.rows → ℝ, (∀ w, 0 < u w) →
    dilB (c.pivot (c.group v)) u x ∈ c.dom →
      Λ (dilB (c.pivot (c.group v)) u x) = u v * Λ x
  gap : ∀ x ∈ c.dom, ∀ N, IsNorm (c.pivot (c.group v)) x v N → g' * N ≤ |Λ x|

/-- **A free label** (CP2-P (4.1), DR (8.3)): the block of `v` is the single field coordinate `k₀`,
`Λ = a x_{k₀}`, gap `|a|`. -/
def Lead.free {c : CertClass} {v : Fin c.rows} (k₀ : c.coords)
    (hb : ∀ k, c.pivot (c.group v) k = some v ↔ k = k₀) (a : ℝ) : Lead c v where
  Λ x := a * x k₀
  g' := |a|
  hom x _ u _ _ := by
    have h0 : c.pivot (c.group v) k₀ = some v := (hb k₀).mpr rfl
    simp only [dilB, h0]
    ring
  gap x _ N hN := by
    obtain ⟨-, k, hk, hN⟩ := hN
    rw [(hb k).mp hk] at hN
    rw [abs_mul, hN]

/-! ## The analytic data of the kept rows of a class -/

/-- **DR-LINK's analytic data for a certificate class** (Type I's `FreeRowOn`/`CoreRowOn` for a
class with several rows in Hölder groups): the product domain, the leading part of every row (M4),
the kind of the presentation of every pivot coordinate of the row's group (M1, own and other blocks),
Lipschitz regularity of the remainder on segments (M2), the slope after the own-block rate
(DR (10.2)–(10.4)) and the weights (CP2-P §6.3). -/
structure RowsData (c : CertClass) (K : Consts) (C : I1BRun.Consts) (dstar : ℝ) where
  A : c.coords → Set ℝ
  hD : c.dom ⊆ QPDR.Prod A
  ray : ∀ k, RayConv (A k)
  lead : ∀ v, Lead c v
  hblk : ∀ j k i, c.pivot j k = some i → c.group i = j
  kind : Fin c.rows → c.coords → PK
  /-- **M2**: the remainder is Lipschitz on the segments of every pivot line of the group -/
  lip : ∀ v, ∀ z ∈ QPDR.Prod A, ∀ k ∈ piv (c.pivot (c.group v)), ∀ a b : ℝ, uIcc a b ⊆ A k →
    ∃ K' : ℝ≥0, LipschitzOnWith K'
      (fun s => c.row v (Function.update z k s) - (lead v).Λ (Function.update z k s)) (uIcc a b)
  /-- **M1**: a.e. on every pivot line of the group, the remainder is presented by its kind -/
  pres : ∀ v, ∀ z ∈ QPDR.Prod A, ∀ k ∈ piv (c.pivot (c.group v)), ∀ᵐ s, s ∈ A k →
    (kind v k).Pres C dstar
      (fun s => c.row v (Function.update z k s) - (lead v).Λ (Function.update z k s)) s
  /-- DR (10.2)–(10.4): the slope after the own-block rate -/
  slope_le : ∀ v, c.slope v ≤ (lead v).g' -
    blk (c.pivot (c.group v)) (fun v k => (kind v k).rate C dstar) v v
  w : Fin c.rows → ℝ
  w_pos : ∀ v, 0 < w v
  /-- CP2-P §6.3: the weighted upper entries -/
  weights : ∀ v, ∑ k ∈ (univ.filter (c.group · = c.group v)).erase v,
    blk (c.pivot (c.group v)) (fun v k => (kind v k).rate C dstar) v k * w k ≤
      K.ηJ * (c.slope v * w v)

/-- **DR's split from the line data** (`QPDRA.ClassSplit.ofLine`, the rates from the presentations). -/
def RowsData.toSplit {c : CertClass} {K : Consts} {C : I1BRun.Consts} {dstar : ℝ}
    (R : RowsData c K C dstar) (hbt : 0 < C.bt) : ClassSplit c K := by
  refine ClassSplit.ofLine R.A R.hD (fun v => (R.lead v).Λ) (fun v => (R.lead v).g')
    (fun v k => (R.kind v k).rate C dstar) R.w R.hblk (fun v => (R.lead v).hom)
    (fun v => (R.lead v).gap) (fun v k => PK.rate_nonneg C dstar _) (fun v => ?_)
    R.slope_le R.w_pos R.weights
  refine ⟨fun k _ => R.ray k, R.lip v, ?_⟩
  exact lineRate_of_pres (G := fun x => c.row v x - (R.lead v).Λ x)
    (β := fun k => (R.kind v k).rate C dstar) (fun k => (R.kind v k).Pres C dstar)
    (fun k _ _ _ h => PK.deriv_le hbt (R.kind v k) h) (R.pres v)

end QUBxRowsDR
