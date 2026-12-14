import imbrie.FCHyp
import imbrie.PXRunT5
import imbrie.RFFrame

/-!
# FCGenHyp · the hypothesis bundle of N1 and T1 for general parameters (FC round, item R1)

`LegalRunHyp P par n C θ0 β' K` collects, for one parameter set, the conditions that the proofs of
N1 (`legal_not_isLongY_of`, `noRefRun_of`) and T1 (`rule_run_legalY_of`) read. Every field is
a condition on the constants (`P`, `par`, `n`, `C`, `θ0`, `β'`, `K`); none mentions a sample, a
state or the run. The sample enters only through `AJGood.UnitBox ω`, a hypothesis of the theorems.

* `valid` … `cpre`: `HypY` (`SB.Hyp`, (C-pre), `C_res ≥ 1`) without its one sample field `unit`
  (`LegalRunHyp.hypY` puts it back) and without three fields implied by the others:
  `0 ≤ C_invt` (by `compat`), `0 ≤ C` (by `profile`), `1 ≤ C_res` (by `valid`, `2 ≤ C_res`);
  consumer: the start invariant `FC.startY_inv_of`.
* `β' ≤ 1` (length half) is not a field either: it follows from `beta`, `valid`, `sched`.
* `small_θ`, `compat`: `P.Small θ0`, `P.Compat K` of `RP.ruleRunS_inv`, `RU.GRunW.*`.
* `β'_pos`, `cph`, `beta`: the length half `RP.ruleRunS_isLong_iff` at `β'`.
* `ksh`, `margin`, `eps_aux`, `crowd_small`: the norm half `SK.norm_A_le_tS_tau` (the last four
  conjuncts of `SL.adm_hyps`; its first two, `0 < τ_0 ≤ 1`, are `tau_pos`, `tau_le`).
* `series`, `series_sum`, `budget`: T5′/T6′ (`RU.GRunW.weak'`, `stages'`) at rate `λ = 1`, budget
  `β = 1/4`, at the run's clocks `1 + j`, with the start frame's cost `ℓpre P n C`
  (`frameExp_start_of`, from `RF.frameExp_run`).

Design and the table field → `rule_spec.md` 1.1 row: `FC_R1_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators

namespace PX.FC

open MBL ImbrieModel PX PX.RS PX.SB
open Birth.Stage (Numerics)
open Prefix.Inventory (growth δstar)

/-- The cost `ℓ₀` of the start frame at rate `λ = 1`: `Σ_{m < K P} ell C 1 (|γ|/δ_*) m` over the
`K P = a_1 − 1` prefix stages (`RF.frameExp_run`; at `PSJ`, `C = 1`, it is `ST.ℓSJ`). -/
def ℓpre (P : Params) (n : Numerics) (C : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (SB.K P), RF.ell C 1 (|P.γ| / δstar n) m

/-- **The hypothesis bundle of N1 and T1 at general parameters.** Conditions on the constants
only; see the module docstring and `FC_R1_log.md`. -/
structure LegalRunHyp (P : Params) (par : PP.RegParams) (n : Numerics) (C θ0 β' : ℝ)
    (K : Count.Consts) : Prop where
  -- `HypY` without `unit`, and without `cinvt`, `C_nonneg`, `cres` (implied: see below)
  valid : P.Valid
  sched : Sched P par
  eps : n.ε = P.ε
  tau_pos : 0 < n.τ0
  tau_le : n.τ0 ≤ 1
  kpre : 0 ≤ n.κpre
  profile : ∀ u, |P.χ.χ u| ≤ C
  small : 8 * growth C ^ P.a 1 * P.ε ≤ δstar n
  cpre : I1YInvR.Dpre P ≤ P.Dprev 1
  -- the run's smallness and counting constants
  small_θ : P.Small θ0
  compat : P.Compat K
  -- the length half
  β'_pos : 0 < β'
  cph : 4 / 3 * ((PP.sCells : ℝ) + par.G / (par.qm * β')) ≤ P.Cph
  beta : ∀ j, β' * par.a (j + 1) ≤ (P.ashell (j + 1) : ℝ)
  -- the norm half
  ksh : PZ.Ksh P.χ ≤ P.Ksh
  margin : 3 + 3 * P.κ ≤ (P.B - 1) * (1 - P.β)
  eps_aux : P.ε ≤ P.δaux
  crowd_small : (n.τ0⁻¹) ^ 3 * (2 * P.ε ^ 2) ≤ 1
  -- T5′/T6′ at `λ = 1`, `β = 1/4`
  series : ∀ j, Summable fun p => weakTerm P K 1 (1 + j) p
  series_sum : Summable fun j => ∑' p, weakTerm P K 1 (1 + j) p
  budget : ℓpre P n C + ∑' j, ∑' p, weakTerm P K 1 (1 + j) p ≤ 1 / 4

namespace LegalRunHyp

variable {P : Params} {par : PP.RegParams} {n : Numerics} {C θ0 β' : ℝ} {K : Count.Consts}

/-- `0 ≤ C_invt`: from `Compat` (`Params.Compat.cinvt_nonneg`). -/
theorem cinvt (h : LegalRunHyp P par n C θ0 β' K) : 0 ≤ P.Cinvt := h.compat.cinvt_nonneg

/-- `0 ≤ C`: from the profile bound at `u = 0`. -/
theorem C_nonneg (h : LegalRunHyp P par n C θ0 β' K) : 0 ≤ C :=
  (abs_nonneg _).trans (h.profile 0)

/-- `1 ≤ C_res`: from `Valid` (`2 ≤ C_res`). -/
theorem cres (h : LegalRunHyp P par n C θ0 β' K) : 1 ≤ P.Cres := by
  linarith [h.valid.Cres]

/-- `β′ ≤ 1`: from `β′ a_1 ≤ a′_1 ≤ a_1` and `a_1 > 0`. -/
theorem β'_le (h : LegalRunHyp P par n C θ0 β' K) : β' ≤ 1 := by
  have h1 := h.beta 0
  have h2 : (P.ashell 1 : ℝ) ≤ par.a 1 := by
    rw [← h.sched.a 1]; exact_mod_cast Params.ashell_le_a h.valid 1
  have h3 : (0 : ℝ) < par.a 1 := by exact_mod_cast par.a_pos 1
  exact le_of_mul_le_mul_right ((h1.trans h2).trans_eq (one_mul _).symm) h3

/-- `HypY` at every unit-box sample. -/
theorem hypY (h : LegalRunHyp P par n C θ0 β' K) {ω : Disorder} (hω : AJGood.UnitBox ω) :
    HypY P par n C ω :=
  ⟨⟨h.valid, h.sched, h.eps, h.tau_pos, h.tau_le, h.kpre, h.cinvt, hω, h.C_nonneg, h.profile,
    h.small⟩, h.cpre, h.cres⟩

end LegalRunHyp

/-- The prefix inventory's `Conditions` from `SB.Hyp` (as the private `SB.sbi_cond`). -/
theorem conditions_of_hyp {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
    (h : Hyp P par n C ω) : Prefix.Inventory.Conditions P.χ n (SB.mask n ω) ω C where
  positiveThreshold := h.tau_pos
  positiveEpsilon := h.eps ▸ h.valid.ε_pos
  hard z hz := by simpa [SB.mask, Birth.Stage.hardMask] using hz
  amplitude := h.unit.1
  nonneg := h.C_nonneg
  profile := h.profile

/-- **`FrameExp` of the start frame at rate `1`, cost `ℓpre P n C`**, under `SB.Hyp` (as
`ST.frameExp_startS`, for general parameters). -/
theorem frameExp_start_of {P : Params} {par : PP.RegParams} {n : Numerics} {C : ℝ}
    {ω : Disorder} (h : Hyp P par n C ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    RU.FrameExp (I1YDefs.startY P n ω o L par plus).st.U 1 (ℓpre P n C) :=
  RF.frameExp_run (conditions_of_hyp h) (SB.K P) P.γ o L (SB.K P) zero_le_one

end PX.FC
