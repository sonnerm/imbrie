import imbrie.QPDRCert
import imbrie.QPDRALine
import imbrie.QPDRSplit

/-! # QPDRACert · the kept rows of a T2C class from line regularity (package DR2, target 2)

Round QA, package DR2; log `QP_DR2_log.md`. Paper source: DR (8.3), (8.4), (8.6), (10.1); CP2-P §6.3.

DR's `QPDR.CertSplit.ClassSplit` (the split of the kept rows of a T2B class, in `QPDR.KeptRowsDR`) asks the
remainder `G_v = F_v − Λ_v` of every row for radial increments `RadLip` along all pivot coordinates
of its group. `ClassSplit.ofLine` takes instead the paper's form, `QPDRA.LineReg` (Lipschitz on the
segments of each coordinate line of the product domain, `|∂_c G_v| ≤ β_v(c)` a.e.).

The rates come from W8 on a differentiable run through the presentations of `QPDRAW8`:
`lineRate_of_pres` packages "presented a.e. ⇒ derivative bounded a.e.":
* own block, pure core: `Pres70` ⇒ `3b̃^{τm}` (DR (10.1));
* own block, free label: `PresFree` ⇒ `2b̃/(1 − b̃)` (DR (8.3), sharp);
* other blocks of the group, upper entries: `Pres67` ⇒ `3b̃^{d/C_♯}` (DR (8.6));
* lower entries: `Pres66` ⇒ `3` (DR (8.4)).
The weighted smallness of the upper entries (CP2-P §6.3, field `weights`) is the Jacobian
arithmetic of `I1G1.ordinary_group` / `I1G1.G1d_entry` and stays a field.
-/

set_option autoImplicit false

noncomputable section
open Finset

namespace QPDRA
open QPDR ImbrieModel ImbrieModel.SLRows

/-- **A derivative bound a.e. on every line from a pointwise presentation.** If, a.e. on each line
of the product domain, the line function is presented by `P c` (one of `Pres70`, `PresFree`,
`Pres67`, `Pres66`), and every presentation bounds the derivative by `β c`, the `der` clause of
`LineReg` holds. -/
theorem lineRate_of_pres {κ : Type*} [DecidableEq κ] {A : κ → Set ℝ} {C : Finset κ}
    {G : (κ → ℝ) → ℝ} {β : κ → ℝ} (P : κ → (ℝ → ℝ) → ℝ → Prop)
    (hP : ∀ c ∈ C, ∀ ψ s, P c ψ s → |deriv ψ s| ≤ β c)
    (pres : ∀ z ∈ Prod A, ∀ c ∈ C, ∀ᵐ s, s ∈ A c → P c (fun s => G (Function.update z c s)) s) :
    ∀ z ∈ Prod A, ∀ c ∈ C, ∀ᵐ s, s ∈ A c →
      |deriv (fun s => G (Function.update z c s)) s| ≤ β c := by
  intro z hz c hc
  filter_upwards [pres z hz c hc] with s hs hmem
  exact hP c hc _ s (hs hmem)

/-- **`ClassSplit` from line regularity** (DR (8.3)/(8.4)/(8.6)/(10.1) in the paper's a.e. form):
every field of `QPDR.CertSplit.ClassSplit` as given, except `lip`, which is derived from `LineReg`. -/
def ClassSplit.ofLine {c : QPT2Moment.CertClass} {K : QPT2Moment.Consts}
    (A : c.coords → Set ℝ) (hD : c.dom ⊆ Prod A) (Λ : Fin c.rows → (c.coords → ℝ) → ℝ)
    (g' : Fin c.rows → ℝ) (β : Fin c.rows → c.coords → ℝ) (w : Fin c.rows → ℝ)
    (hblk : ∀ j k i, c.pivot j k = some i → c.group i = j)
    (hom : ∀ v, ∀ x ∈ c.dom, ∀ u : Fin c.rows → ℝ, (∀ w, 0 < u w) →
      dilB (c.pivot (c.group v)) u x ∈ c.dom → Λ v (dilB (c.pivot (c.group v)) u x) = u v * Λ v x)
    (gap : ∀ v, ∀ x ∈ c.dom, ∀ N, IsNorm (c.pivot (c.group v)) x v N → g' v * N ≤ |Λ v x|)
    (β_nonneg : ∀ v k, 0 ≤ β v k)
    (line : ∀ v, LineReg A (piv (c.pivot (c.group v))) (fun x => c.row v x - Λ v x) (β v))
    (slope_le : ∀ v, c.slope v ≤ g' v - blk (c.pivot (c.group v)) β v v)
    (w_pos : ∀ v, 0 < w v)
    (weights : ∀ v, ∑ k ∈ (univ.filter (c.group · = c.group v)).erase v,
      blk (c.pivot (c.group v)) β v k * w k ≤ K.ηJ * (c.slope v * w v)) :
    QPDR.CertSplit.ClassSplit c K :=
  ⟨A, hD, Λ, g', β, w, hblk, hom, gap, β_nonneg, fun v => radLip_of_lineReg (line v), slope_le,
    w_pos, weights⟩

end QPDRA
