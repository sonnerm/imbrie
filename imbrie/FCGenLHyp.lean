import imbrie.FCGenHyp

/-!
# FCGenLHyp · the bundle of N1 and T1 at a general rate `λ` and budget `β` (FC round, item T1λ)

`LegalRunHypL P par n C θ0 β' K lam βb` is `LegalRunHyp P par n C θ0 β' K` (`FCGenHyp`) with the
T5′/T6′ part read at rate `lam` and budget `βb` in place of `1` and `1/4`:

* fields `valid` … `crowd_small`: those of `LegalRunHyp`, unchanged (same names, same statements);
* `series`, `series_sum`: `weakTerm P K lam (1 + j) ·` in place of `weakTerm P K 1 (1 + j) ·`;
* `budget`: `ℓpreL P n C lam + ∑' j ∑' p weakTerm P K lam (1 + j) p ≤ βb`;
* `hloc : 2 * βb < lam` (new; at `lam = 1`, `βb = 1/4` it was `by norm_num` inside T1's proof).

Together `budget` and `hloc` are (C-loc) of `rule_spec.md` 1.1 step 10 at `λ_loc = lam`:
`2·(prefix load) + 2·Σ_k ℓ_k ≤ 2βb < λ_loc`.

No positivity field is added for `FrameExp` at rate `lam`: `RF.frameExp_run` needs `0 ≤ lam`, and
this follows from the fields (`lam_nonneg`: `0 ≤ ℓpreL`, `0 ≤ weakTerm`, so `0 ≤ βb < lam/2`).

`ℓpre P n C = ℓpreL P n C 1` by `rfl`; `LegalRunHyp.toL` gives the bundle at
`lam = 1`, `βb = 1/4`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace PX.FC

open MBL ImbrieModel PX PX.RS PX.SB
open Birth.Stage (Numerics)
open Prefix.Inventory (growth δstar)

/-- The cost `ℓ₀` of the start frame at rate `lam`: `Σ_{m < K P} ell C lam (|γ|/δ_*) m` over the
`K P` prefix stages (`RF.frameExp_run`). -/
def ℓpreL (P : Params) (n : Numerics) (C lam : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (SB.K P), RF.ell C lam (|P.γ| / δstar n) m

/-- **The hypothesis bundle of N1 and T1 at rate `lam` and budget `βb`.** Fields `valid` …
`crowd_small` are those of `LegalRunHyp`; `series`, `series_sum`, `budget` are at `lam`, `βb`;
`hloc` is new. Conditions on the constants only. -/
structure LegalRunHypL (P : Params) (par : PP.RegParams) (n : Numerics) (C θ0 β' : ℝ)
    (K : Count.Consts) (lam βb : ℝ) : Prop where
  valid : P.Valid
  sched : Sched P par
  eps : n.ε = P.ε
  tau_pos : 0 < n.τ0
  tau_le : n.τ0 ≤ 1
  kpre : 0 ≤ n.κpre
  profile : ∀ u, |P.χ.χ u| ≤ C
  small : 8 * growth C ^ P.a 1 * P.ε ≤ δstar n
  cpre : I1YInvR.Dpre P ≤ P.Dprev 1
  small_θ : P.Small θ0
  compat : P.Compat K
  β'_pos : 0 < β'
  cph : 4 / 3 * ((PP.sCells : ℝ) + par.G / (par.qm * β')) ≤ P.Cph
  beta : ∀ j, β' * par.a (j + 1) ≤ (P.ashell (j + 1) : ℝ)
  ksh : PZ.Ksh P.χ ≤ P.Ksh
  margin : 3 + 3 * P.κ ≤ (P.B - 1) * (1 - P.β)
  eps_aux : P.ε ≤ P.δaux
  crowd_small : (n.τ0⁻¹) ^ 3 * (2 * P.ε ^ 2) ≤ 1
  -- T5′/T6′ at rate `lam`, budget `βb`: (C-loc)
  series : ∀ j, Summable fun p => weakTerm P K lam (1 + j) p
  series_sum : Summable fun j => ∑' p, weakTerm P K lam (1 + j) p
  budget : ℓpreL P n C lam + ∑' j, ∑' p, weakTerm P K lam (1 + j) p ≤ βb
  hloc : 2 * βb < lam

namespace LegalRunHypL

variable {P : Params} {par : PP.RegParams} {n : Numerics} {C θ0 β' : ℝ} {K : Count.Consts}
  {lam βb : ℝ}

theorem cinvt (h : LegalRunHypL P par n C θ0 β' K lam βb) : 0 ≤ P.Cinvt :=
  h.compat.cinvt_nonneg

theorem C_nonneg (h : LegalRunHypL P par n C θ0 β' K lam βb) : 0 ≤ C :=
  (abs_nonneg _).trans (h.profile 0)

theorem cres (h : LegalRunHypL P par n C θ0 β' K lam βb) : 1 ≤ P.Cres := by
  linarith [h.valid.Cres]

/-- `HypY` at every unit-box sample. -/
theorem hypY (h : LegalRunHypL P par n C θ0 β' K lam βb) {ω : Disorder}
    (hω : AJGood.UnitBox ω) : HypY P par n C ω :=
  ⟨⟨h.valid, h.sched, h.eps, h.tau_pos, h.tau_le, h.kpre, h.cinvt, hω, h.C_nonneg, h.profile,
    h.small⟩, h.cpre, h.cres⟩

/-- `0 < δ_*`: from `0 < τ_0` and `ε = P.ε > 0`. -/
theorem δstar_pos (h : LegalRunHypL P par n C θ0 β' K lam βb) : 0 < δstar n :=
  mul_pos h.tau_pos (Real.rpow_pos_of_pos (h.eps ▸ h.valid.ε_pos) _)

/-- The start frame's cost is nonnegative at every rate. -/
theorem ℓpreL_nonneg (h : LegalRunHypL P par n C θ0 β' K lam βb) (lam' : ℝ) :
    0 ≤ ℓpreL P n C lam' :=
  Finset.sum_nonneg fun m _ =>
    RF.ell_nonneg h.C_nonneg (div_nonneg (abs_nonneg _) h.δstar_pos.le) m

/-- `0 ≤ βb`: from `budget`, both summands being nonnegative. -/
theorem βb_nonneg (h : LegalRunHypL P par n C θ0 β' K lam βb) : 0 ≤ βb := by
  have h1 : 0 ≤ ∑' j, ∑' p, weakTerm P K lam (1 + j) p :=
    tsum_nonneg fun j => tsum_nonneg fun p => weakTerm_nonneg h.valid K h.compat lam (1 + j) p
  linarith [h.budget, h.ℓpreL_nonneg lam]

/-- `0 ≤ lam` (what `RF.frameExp_run` asks): from `0 ≤ βb` and `hloc`. Not a field. -/
theorem lam_nonneg (h : LegalRunHypL P par n C θ0 β' K lam βb) : 0 ≤ lam := by
  linarith [h.βb_nonneg, h.hloc]

end LegalRunHypL

/-- **`LegalRunHyp` is `LegalRunHypL` at `lam = 1`, `βb = 1/4`.** -/
theorem LegalRunHyp.toL {P : Params} {par : PP.RegParams} {n : Numerics} {C θ0 β' : ℝ}
    {K : Count.Consts} (h : LegalRunHyp P par n C θ0 β' K) :
    LegalRunHypL P par n C θ0 β' K 1 (1 / 4) where
  valid := h.valid
  sched := h.sched
  eps := h.eps
  tau_pos := h.tau_pos
  tau_le := h.tau_le
  kpre := h.kpre
  profile := h.profile
  small := h.small
  cpre := h.cpre
  small_θ := h.small_θ
  compat := h.compat
  β'_pos := h.β'_pos
  cph := h.cph
  beta := h.beta
  ksh := h.ksh
  margin := h.margin
  eps_aux := h.eps_aux
  crowd_small := h.crowd_small
  series := h.series
  series_sum := h.series_sum
  budget := h.budget
  hloc := by norm_num

/-- **`FrameExp` of the start frame at rate `lam ≥ 0`, cost `ℓpreL P n C lam`**, under `SB.Hyp`
(`RF.frameExp_run`; `frameExp_start_of` is the case `lam = 1`). -/
theorem frameExp_start_ofL {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ}
    {ω : Disorder} (h : Hyp P par n C ω) (o : ℤ) (L : ℕ) (plus : Config L) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    RU.FrameExp (I1YDefs.startY P n ω o L par plus).st.U lam (ℓpreL P n C lam) :=
  RF.frameExp_run (conditions_of_hyp h) (SB.K P) P.γ o L (SB.K P) hlam

end PX.FC
