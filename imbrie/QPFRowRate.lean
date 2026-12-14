import imbrie.QPFRowRad
import imbrie.QCBudSum
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPDRA2Ext
import imbrie.QPFRow
import imbrie.QUBxRowsDR

/-! # QPFRowRate · the Type II closure at `PK.rate` instead of `2/5`

Round of 2026-12-08 (log `QP_FROWRATE_log.md`). The Type II-only obligation "closure at the plan's rate".

**The rate our consumer needs** (`QPFRowRad.FrozenRowsJ`, `QPFRowII.FrozenRowsII`, `QPBXTCCertP.FrozenR`): for
row `v` of an admissible plan `P`, at EVERY pivot coordinate `k` of `v`'s group (own block and the blocks of the
other rows of the group), `β_fro k + Σ_b N_b k ≤ (P.kind v k).rate C d*` (`QUBxRowsDR.PK.rate`):
* own free block: `2 b̃/(1 − b̃)`; own core block of tag `m`: `3 b̃^{τ m}` (`τ = min 1 (d*/C_♯)`);
* another block of the group at channel distance `d > 0`: `3 b̃^{d/C_♯}` (`up`); at distance `0`: `3` (`low`).
Type I: free `2/5`, core `3 b̃^{τ m}` (Dan's `2 b̃^{τm}` frozen + `b̃^{τm}` frames); no off-block kinds.

**Content.**
* §1 `closureG_of_budget` (any row, any pair set: the closure from a frozen share `a` and a frame share `f`
  with `a + f ≤ rate`), `bound_of_GR_budget` (the joint-pair bound of `QPFRowRad.bound_of_GR` with the budget
  in place of the closure).
* §2 The shares per kind: `betaShare`, `frameShare`, `shares_le_rate`; `closureG_kinds` (the closure at
  `PK.rate` of a kind map from the shares). Dan's free shares `3/10 + 1/10 = 2/5`: `danFree_fails` (they do
  not fit `PK.free` once `b̃ < 3/23`), `rate_free_le` (`PK.free` is `≤ 2/5` for `b̃ ≤ 1/6`).
* §3 The gap factor: `endpoint_gapC` (gaps `≥ c g` give the modulus `(4/c) √N ‖ΔA‖/g`; `c = 2` is QUO2b's
  `2 √N`, `c = 1` (A8) is twice it: `endpoint_gapC_one`).
* §4 The frame ledger (Mathlib-level, Dan's per-tag form `QCBudSum.term`): `frame_le_of_tags` (any target
  `X`), `term_smul` (the factor `2/c` is a factor on `A`), the instances at `u = 160`, `0 ≤ lam ≤ 1`:
  `hconst_160` (Dan's core constant condition at `2A` from `D̄ A ε ≤ 1/4`, `ε ≤ 1/2`), `free_frame_160`
  (frame `≤ ε²/2` at any tag floor `m0`).
* §5 Instances: `free_closes` (own free at `c = 1`: frame `≤ ε²` against `b̃`), `core_closes` (own core at
  `c = 1` with `A` doubled), `low_closes`, `up_closes_of_decay`, and `up_needs_decay` (no `d`-uniform frame
  share closes `up`).
* §6 KC compatibility of a parametric free rate / low rate: `kc_own_free_rate`, `kc_eta_of_rho`,
  `kc_low_free_rate`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator

namespace QPFRowRate
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QUO2aRun QUO2a QPDRA2
open QPFRow QPFRowRad QUBxRowsDR

/-! ## 1. The parametric closure -/

section Closure
variable {ρ : FormalRow} (rt : RouteG ρ)

/-- **The closure from a budget**: frozen share `a`, frame share `f`, `a + f ≤ rate` on `S`. -/
theorem closureG_of_budget {S : Finset ρ.κ} {β : ρ.κ → ℝ} {N : Bix → ρ.κ → ℝ} {rate a f : ρ.κ → ℝ}
    (hβ : ∀ k ∈ S, β k ≤ a k) (hN : ∀ k ∈ S, ∑ b ∈ IxG rt, N b k ≤ f k)
    (hs : ∀ k ∈ S, a k + f k ≤ rate k) : ClosureG rt S β N rate :=
  fun k hk => (add_le_add (hβ k hk) (hN k hk)).trans (hs k hk)

/-- **The per-birth form**: if every birth's product modulus is at most `t · e_b k` (`t` the endpoint factor,
`t = 2/c` relative to Dan's gap factor `2`) and the `e`-sum is at most `F k`, the frame share is `t · F`. -/
theorem closureG_of_perBirth {S : Finset ρ.κ} {β : ρ.κ → ℝ} {N e : Bix → ρ.κ → ℝ} {rate a F : ρ.κ → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hβ : ∀ k ∈ S, β k ≤ a k) (hN : ∀ k ∈ S, ∀ b ∈ IxG rt, N b k ≤ t * e b k)
    (hF : ∀ k ∈ S, ∑ b ∈ IxG rt, e b k ≤ F k) (hs : ∀ k ∈ S, a k + t * F k ≤ rate k) :
    ClosureG rt S β N rate := by
  refine closureG_of_budget rt hβ (fun k hk => ?_) hs
  calc ∑ b ∈ IxG rt, N b k ≤ ∑ b ∈ IxG rt, t * e b k := Finset.sum_le_sum fun b hb => hN k hk b hb
    _ = t * ∑ b ∈ IxG rt, e b k := (Finset.mul_sum _ _ _).symm
    _ ≤ t * F k := mul_le_mul_of_nonneg_left (hF k hk) ht

/-- **The joint-pair (pair-set) bound with a budget in place of the closure** (`QPFRowRad.bound_of_GR`). -/
theorem bound_of_GR_budget {rt : RouteG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}
    {Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ} {lead : (ρ.κ → ℝ) → ℝ}
    {S : Finset ρ.κ} {β rate a f : ρ.κ → ℝ} {J : Bix → (ρ.κ → ℝ) → ℝ} {M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ}
    {N : Bix → ρ.κ → ℝ} (hPD : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D)
    (hg : GaugeGR rt D Pr) (hl : LeadGaugeGR rt D Pr Lam lead) (hs : SensPsiGR rt D Pr Lam J)
    (he : EndGR rt Pr S M) (hp : ProdGR rt D S J M N) (hf : FrozenPsiGR rt Pr Lam S β)
    (hβ : ∀ k ∈ S, β k ≤ a k) (hN : ∀ k ∈ S, ∑ b ∈ IxG rt, N b k ≤ f k)
    (hb : ∀ k ∈ S, a k + f k ≤ rate k) :
    ∀ x y, Pr x y → |(val ρ y - lead y) - (val ρ x - lead x)| ≤ rho S rate x y :=
  bound_of_GR hPD hg hl hs he hp hf (closureG_of_budget rt hβ hN hb)

end Closure

/-! ## 2. The shares per kind -/

section Shares
variable (C : I1BRun.Consts) (dstar : ℝ)

/-- **The frozen share of a kind** (what P4 must deliver): free `b̃`, core `2 b̃^{τm}` (Dan's), up
`2 b̃^{d/C_♯}`, low `29/10`. -/
def betaShare : PK → ℝ
  | .core m => 2 * C.bt ^ (min 1 (dstar / C.Cbox) * m)
  | .free _ => C.bt
  | .up d => 2 * C.bt ^ (d / C.Cbox)
  | .low => 29 / 10

/-- **The frame share of a kind** (what `Σ_b N_b` may use): free `b̃`, core `b̃^{τm}` (Dan's), up `b̃^{d/C_♯}`,
low `1/10`. -/
def frameShare : PK → ℝ
  | .core m => C.bt ^ (min 1 (dstar / C.Cbox) * m)
  | .free _ => C.bt
  | .up d => C.bt ^ (d / C.Cbox)
  | .low => 1 / 10

/-- The free rate (changed 2026-12-08 in `QUBxRowsDR.PK.rate`: `max (2b̃/(1−b̃)) (2/5)`). -/
theorem rate_free_eq (a : ℝ) :
    (PK.free a).rate C dstar = max (2 * (C.bt / (1 - C.bt))) (2 / 5) := rfl

/-- `2/5 ≤` the free rate: Type I's free ledger (`3/10 + 1/10`) fits it. -/
theorem twoFifths_le_rate_free (a : ℝ) : 2 / 5 ≤ (PK.free a).rate C dstar := by
  rw [rate_free_eq]; exact le_max_right _ _

/-- `2 b̃ ≤ 2 b̃/(1 − b̃) ≤` the free rate (`0 ≤ b̃ ≤ 1/3`). -/
theorem two_bt_le_rate_free (a : ℝ) : 2 * C.bt ≤ (PK.free a).rate C dstar := by
  rw [rate_free_eq]
  have h0 := C.hbt.1
  have h1 := C.hbt.2
  have hd : 0 < 1 - C.bt := by linarith
  have : C.bt ≤ C.bt / (1 - C.bt) := by
    rw [le_div_iff₀ hd]; nlinarith
  exact le_max_of_le_left (by linarith)

/-- **The shares fit the rate of every kind.** -/
theorem shares_le_rate : ∀ k : PK, betaShare C dstar k + frameShare C dstar k ≤ k.rate C dstar
  | .core m => by simp only [betaShare, frameShare, PK.rate]; linarith
  | .free a => by
      simp only [betaShare, frameShare]
      have := two_bt_le_rate_free C dstar a
      linarith
  | .up d => by simp only [betaShare, frameShare, PK.rate]; linarith
  | .low => by simp only [betaShare, frameShare, PK.rate]; norm_num

/-- **The closure at the rates of a kind map from the shares** (the form `FrozenRowsJ` / `FrozenRowsII` ask,
with `kind = P.kind v`). -/
theorem closureG_kinds {ρ : FormalRow} (rt : RouteG ρ) {S : Finset ρ.κ} {β : ρ.κ → ℝ}
    {N : Bix → ρ.κ → ℝ} (kind : ρ.κ → PK)
    (hβ : ∀ k ∈ S, β k ≤ betaShare C dstar (kind k))
    (hN : ∀ k ∈ S, ∑ b ∈ IxG rt, N b k ≤ frameShare C dstar (kind k)) :
    ClosureG rt S β N (fun k => (kind k).rate C dstar) :=
  closureG_of_budget rt hβ hN fun k _ => shares_le_rate C dstar (kind k)

/-- **`PK.free` is at most Type I's `2/5` when `b̃ ≤ 1/6`** (equality at `b̃ = 1/6`). -/
theorem rate_free_le (a : ℝ) (h : C.bt ≤ 1 / 6) : (PK.free a).rate C dstar ≤ 2 / 5 := by
  rw [rate_free_eq]
  have hd : 0 < 1 - C.bt := by linarith
  have : C.bt / (1 - C.bt) ≤ 1 / 5 := by rw [div_le_iff₀ hd]; linarith
  exact max_le (by linarith) le_rfl

/-- **Why the free rate was changed**: with the frozen share `3/10` (`QUP4.βP4`) no frame share `f ≥ 0`
closes at the OLD free rate `2 b̃/(1 − b̃)` once `b̃ < 3/23`. (The current `PK.free` rate is
`max (2b̃/(1−b̃)) (2/5)`, `twoFifths_le_rate_free`.) -/
theorem danFree_fails (h : C.bt < 3 / 23) {f : ℝ} (hf : 0 ≤ f) :
    ¬ (3 / 10 + f ≤ 2 * (C.bt / (1 - C.bt))) := by
  have h0 := C.hbt.1
  have hd : 0 < 1 - C.bt := by linarith
  have : C.bt / (1 - C.bt) < 3 / 20 := by rw [div_lt_iff₀ hd]; linarith
  intro hc
  linarith

end Shares

/-! ## 3. The gap factor of the endpoint modulus -/

section Endpoint
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **P6 with gap factor `c`** (`QUO2b.endpoint_gap` is `c = 2`): every gap of `A` is `≥ c g`, `c, g > 0`:
`‖rotA R A' − R‖ ≤ (4/c) √N ‖A' − A‖ / g`. -/
theorem endpoint_gapC {A A' R : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    (hR : R ∈ Matrix.unitaryGroup ι ℂ)
    (hc : R * A * star R = Matrix.diagonal (fun a => (hA.eigenvalues a : ℂ)))
    {g c : ℝ} (hg : 0 < g) (hc0 : 0 < c)
    (hgap : ∀ a b, a ≠ b → c * g ≤ |hA.eigenvalues a - hA.eigenvalues b|) :
    ‖QUO2b.rotA R A' - R‖ ≤ (4 / c) * Real.sqrt (Fintype.card ι) * ‖A' - A‖ / g := by
  have hg' : 0 < c * g / 2 := by positivity
  have h := QUO2b.endpoint_gap hA hA' hR hc hg' (fun a b hab => by
    have := hgap a b hab
    calc 2 * (c * g / 2) = c * g := by ring
      _ ≤ _ := this)
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

/-- **At A8's factor `c = 1` the modulus is twice QUO2b's**: `4 √N ‖ΔA‖/g = 2 · (2 √N ‖ΔA‖/g)`. -/
theorem endpoint_gapC_one {A A' R : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    (hR : R ∈ Matrix.unitaryGroup ι ℂ)
    (hc : R * A * star R = Matrix.diagonal (fun a => (hA.eigenvalues a : ℂ)))
    {g : ℝ} (hg : 0 < g) (hgap : ∀ a b, a ≠ b → 1 * g ≤ |hA.eigenvalues a - hA.eigenvalues b|) :
    ‖QUO2b.rotA R A' - R‖ ≤ 2 * (2 * Real.sqrt (Fintype.card ι) * ‖A' - A‖ / g) := by
  refine (endpoint_gapC hA hA' hR hc hg one_pos hgap).trans (le_of_eq ?_)
  ring

end Endpoint

/-! ## 4. The frame ledger in Dan's per-tag form -/

section Ledger
open QCBudSum
variable {ι : Type*} (Bs : Finset ι) (tag : ι → ℕ) (d : ι → ℝ)

/-- The endpoint factor is a factor on the prefactor `A`. -/
theorem term_smul (t ε u lam A : ℝ) (j : ℕ) : t * term ε u lam A j = term ε u lam (t * A) j := by
  unfold term; ring

/-- **The frame sum against any target `X`** (`QCBudSum.free_closure_sum` is `X = 1/10`): births of tags
`≥ m0`, per-tag sums `≤ D̄`, `D̄ A ε^u (ε^{u−lam})^{m0} ≤ (1 − ε^{u−lam}) X`. -/
theorem frame_le_of_tags {ε u lam A Dbar X : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A)
    (hDb : 0 ≤ Dbar) (hlam : lam < u) (m0 : ℕ) (htag : ∀ b ∈ Bs, m0 ≤ tag b)
    (hD : ∀ j, ∑ b ∈ Bs.filter (fun b => tag b = j), d b ≤ Dbar)
    (hconst : Dbar * A * ε ^ u * (ε ^ (u - lam)) ^ m0 ≤ (1 - ε ^ (u - lam)) * X) :
    ∑ b ∈ Bs, d b * term ε u lam A (tag b) ≤ X := by
  have hx1 : ε ^ (u - lam) < 1 := Real.rpow_lt_one hε0.le hε1 (by linarith)
  have hd : 0 < 1 - ε ^ (u - lam) := by linarith
  have hT : ∀ j ∈ Bs.image tag, m0 ≤ j := by
    intro j hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
    exact htag b hb
  refine (sum_births_le Bs tag d hε0 hA hD).trans
    ((sum_terms_le_real hε0 hε1 hA hDb hlam m0 _ hT).trans ?_)
  rw [← mul_div_assoc, div_le_iff₀ hd]
  linarith

theorem pow_u_lam_le {ε lam : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hlam1 : lam ≤ 1) :
    ε ^ ((160 : ℝ) - lam) ≤ ε := by
  have h := Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith : ε ≤ 1)
    (by linarith : (1 : ℝ) ≤ 160 - lam)
  rwa [Real.rpow_one] at h

theorem pow_160_le {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) : ε ^ (160 : ℝ) ≤ ε ^ 3 := by
  rw [show (160 : ℝ) = ((160 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact pow_le_pow_of_le_one hε0.le (by linarith) (by norm_num)

/-- **Dan's core constant condition with `A` doubled**, at `u = 160`, `0 ≤ lam ≤ 1`: from `D̄ A ε ≤ 1/4` and
`ε ≤ 1/2`, `D̄ (2A) ε^{160} ≤ 1 − ε^{160 − lam}` (the hypothesis `hconst` of `QCBudSum.core_closure_sum` at
the prefactor `2A`). -/
theorem hconst_160 {ε lam A Dbar : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hlam1 : lam ≤ 1)
    (hA : 0 ≤ A) (hDb : 0 ≤ Dbar) (hc : Dbar * A * ε ≤ 1 / 4) :
    Dbar * (2 * A) * ε ^ (160 : ℝ) ≤ 1 - ε ^ ((160 : ℝ) - lam) := by
  have h1 := pow_u_lam_le hε0 hε2 hlam1
  have h2 := pow_160_le hε0 hε2
  have hDA : 0 ≤ Dbar * A := mul_nonneg hDb hA
  have h3 : ε ^ 3 ≤ ε := by
    calc ε ^ 3 = ε * (ε * ε) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hε0.le
      _ = ε := mul_one ε
  have h4 : Dbar * (2 * A) * ε ^ (160 : ℝ) ≤ 2 * (Dbar * A * ε) := by
    calc Dbar * (2 * A) * ε ^ (160 : ℝ) = 2 * (Dbar * A) * ε ^ (160 : ℝ) := by ring
      _ ≤ 2 * (Dbar * A) * ε := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = 2 * (Dbar * A * ε) := by ring
  linarith

/-- **The free frame at `u = 160`, any tag floor `m0`** (prefactor `A` arbitrary, e.g. Dan's doubled):
`D̄ A ε ≤ 1/4`, `ε ≤ 1/2`, `0 ≤ lam ≤ 1` give `Σ_b d_b term_b ≤ ε²/2`. -/
theorem free_frame_160 {ε lam A Dbar : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hlam1 : lam ≤ 1)
    (hA : 0 ≤ A) (hDb : 0 ≤ Dbar) (hc : Dbar * A * ε ≤ 1 / 4) (m0 : ℕ)
    (htag : ∀ b ∈ Bs, m0 ≤ tag b) (hD : ∀ j, ∑ b ∈ Bs.filter (fun b => tag b = j), d b ≤ Dbar) :
    ∑ b ∈ Bs, d b * term ε 160 lam A (tag b) ≤ ε ^ 2 / 2 := by
  refine frame_le_of_tags Bs tag d hε0 (by linarith) hA hDb (by linarith) m0 htag hD ?_
  have h1 := pow_u_lam_le hε0 hε2 hlam1
  have h2 := pow_160_le hε0 hε2
  have hx0 : 0 ≤ ε ^ ((160 : ℝ) - lam) := Real.rpow_nonneg hε0.le _
  have hxm : (ε ^ ((160 : ℝ) - lam)) ^ m0 ≤ 1 := pow_le_one₀ hx0 (by linarith)
  have hDA : 0 ≤ Dbar * A := mul_nonneg hDb hA
  have hp : 0 ≤ ε ^ (160 : ℝ) := Real.rpow_nonneg hε0.le _
  calc Dbar * A * ε ^ (160 : ℝ) * (ε ^ ((160 : ℝ) - lam)) ^ m0 ≤ Dbar * A * ε ^ (160 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hxm (mul_nonneg hDA hp)
    _ ≤ Dbar * A * ε ^ 3 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 hDA
    _ = (Dbar * A * ε) * ε ^ 2 := by ring
    _ ≤ 1 / 4 * ε ^ 2 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (1 - ε ^ ((160 : ℝ) - lam)) * (ε ^ 2 / 2) := by nlinarith [sq_nonneg ε]

end Ledger

/-! ## 5. The instances per kind -/

section Instances
open QCBudSum
variable (C : I1BRun.Consts) (dstar : ℝ)

/-- **Own free block at `c = 1`** (endpoint factor `2`): frozen share `β ≤ b̃`, Dan's frame `≤ ε²/2`
(`free_frame_160`) doubled, and `ε² ≤ b̃`: closes at `PK.free`. The frame part has a margin of about
`b̃/ε²`; the frozen share `b̃` is `3/(10 b̃)` times smaller than Dan's `3/10`. -/
theorem free_closes (a : ℝ) {β F ε : ℝ} (hβ : β ≤ C.bt) (hF : F ≤ ε ^ 2 / 2) (hε : ε ^ 2 ≤ C.bt) :
    β + 2 * F ≤ (PK.free a).rate C dstar := by
  have := two_bt_le_rate_free C dstar a
  linarith

/-- **Own core block of tag `m` at `c = 1`**: births of tags `≥ m`, Dan's per-tag ledger at the doubled
prefactor `2A` (`hconst` of `QCBudSum.core_closure_sum` at `2A`), `r + lam ≤ u`, `ε^{r m} ≤ b̃^{τ m}`, and the
frozen share `2 b̃^{τ m}`: closes at `PK.core m`. -/
theorem core_closes {ι : Type*} (Bs : Finset ι) (tag : ι → ℕ) (d : ι → ℝ) {ε u r lam A Dbar β : ℝ}
    (m : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 0 ≤ A) (hDb : 0 ≤ Dbar) (hlam : lam < u)
    (hexp : r + lam ≤ u) (htag : ∀ b ∈ Bs, m ≤ tag b)
    (hD : ∀ j, ∑ b ∈ Bs.filter (fun b => tag b = j), d b ≤ Dbar)
    (hconst : Dbar * (2 * A) * ε ^ u ≤ 1 - ε ^ (u - lam))
    (hbase : ε ^ (r * (m : ℝ)) ≤ C.bt ^ (min 1 (dstar / C.Cbox) * m))
    (hβ : β ≤ 2 * C.bt ^ (min 1 (dstar / C.Cbox) * m)) :
    β + ∑ b ∈ Bs, d b * term ε u lam (2 * A) (tag b) ≤ (PK.core m).rate C dstar := by
  have h := core_closure_sum Bs tag d hε0 hε1 (by linarith) hDb hlam hexp m htag hD hconst
  show _ ≤ 3 * C.bt ^ (min 1 (dstar / C.Cbox) * m)
  linarith

/-- **`low`**: frozen share `≤ 29/10`, frame `≤ 1/10` (Dan's free frame bound, which `free_frame_160` gives
with a large margin at `c = 1`): closes at `3`. -/
theorem low_closes {β F : ℝ} (hβ : β ≤ 29 / 10) (hF : F ≤ 1 / 10) : β + F ≤ PK.low.rate C dstar := by
  show _ ≤ 3
  linarith

/-- **`up d`, conditional on a distance-decaying ledger**: frame `≤ b̃^{d/C_♯}` and frozen share
`≤ 2 b̃^{d/C_♯}`. -/
theorem up_closes_of_decay (d : ℝ) {β F : ℝ} (hβ : β ≤ 2 * C.bt ^ (d / C.Cbox))
    (hF : F ≤ C.bt ^ (d / C.Cbox)) : β + F ≤ (PK.up d).rate C dstar := by
  show _ ≤ 3 * C.bt ^ (d / C.Cbox)
  linarith

/-- **No distance-uniform frame share closes `up`**: for every `t > 0` (e.g. Dan's free frame bound, which
does not see the distance) some distance `d > 0` has `PK.up d` below `t` (`0 < b̃`). -/
theorem up_needs_decay (hbt : 0 < C.bt) {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ (PK.up d).rate C dstar < t := by
  have hb1 : C.bt < 1 := by linarith [C.hbt.2]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < t / 3) hb1
  refine ⟨((n : ℝ) + 1) * C.Cbox, by have := C.hCbox; positivity, ?_⟩
  show 3 * C.bt ^ (((n : ℝ) + 1) * C.Cbox / C.Cbox) < t
  have hC : C.Cbox ≠ 0 := C.hCbox.ne'
  rw [mul_div_assoc, div_self hC, mul_one, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_succ]
  have : C.bt ^ n * C.bt ≤ C.bt ^ n := by
    have h0 : 0 ≤ C.bt ^ n := pow_nonneg hbt.le n
    nlinarith
  linarith

end Instances

/-! ## 6. KC compatibility of parametric free and low rates -/

section KC

/-- **KC's own-free condition at a free rate `r`** (`KCNum.own_free` is `r = 2 b̃/(1 − b̃)`): a free block has
one coordinate and gap `2`, so `g₀ + r ≤ 2` is all the plan needs; Dan's `2/5` passes for every `g₀ ≤ 8/5`. -/
theorem kc_own_free_rate {g0 r : ℝ} (h : g0 + r ≤ 2) : g0 + 1 * r ≤ 2 := by linarith

theorem kc_own_free_twoFifths {g0 : ℝ} (h : g0 ≤ 8 / 5) : g0 + 2 / 5 ≤ 2 := by linarith

/-- **`2Bρ/(1 − ρ) ≤ η_J` from `ρ ≤ η_J/(2B + η_J)`** (how `ρ` must shrink when `B` grows). -/
theorem kc_eta_of_rho {B ρ ηJ : ℝ} (hB : 0 < B) (hη : 0 < ηJ) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ ηJ / (2 * B + ηJ)) : 2 * B * ρ / (1 - ρ) ≤ ηJ := by
  have hden : 0 < 2 * B + ηJ := by linarith
  have h1 : ρ * (2 * B + ηJ) ≤ ηJ := by rwa [le_div_iff₀ hden] at hρ
  have hρ1 : ρ < 1 := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **KC (3.8) for a free block at a low rate `r_low`** (`KCNum.low_free` is `r_low = 3`): `r_low ≤ B g₀`. -/
theorem kc_low_free_rate {B g0 rlow : ℝ} (h : rlow ≤ B * g0) : 1 * rlow ≤ B * g0 := by linarith

end KC

end QPFRowRate
