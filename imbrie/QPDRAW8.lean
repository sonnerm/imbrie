import imbrie.I1BRun
import imbrie.I1BStep

/-! # QPDRAW8 · W8 on a differentiable run, read as derivative bounds of a line function (DR2)

Round QA, package DR2; log `QP_DR2_log.md`. Paper source: `CP_Derivative_Radial.md` (DR) (8.3),
(8.4), (8.6), (10.1); IB 6.3–6.4 ((66′), (67″), (70′)).

The W4–W8 bounds are in Lean for every **differentiable run** (`I1BRun.Run`, the interface of
IB §5, at one point `x₀` of one coordinate line) and every **reference** of two labels on it
(`I1BStep.Ref`, with `F = 𝔈_t(z) − 𝔈_t(z′)` along the line): `I1BStep.Ref.w8_66b`, `w8_67`, `w8_70`.
This file turns them into bounds on `deriv ψ s` for a line function `ψ` that a reference
*presents* at `s` (`E.F = ψ` near `s`, `x₀ = s`): `Pres70`, `PresFree`, `Pres67`, `Pres66`.

New here:
* `sum_pointed_le_bt` — the pointed sum `Σ_{pointed} ‖∂β‖ ≤ b̃/(1 − b̃)` (IB W7; `I1BW4.w7_sum`
  has only `≤ 1/2`);
* `w8_66a_bt` — DR (8.3) in its sharp form: `|∂F − (z_j − z′_j)| ≤ 2π_x ≤ 2b̃/(1 − b̃)`
  (the unsharpened `≤ 1` bound is too weak for a free label at `η₀ = 1/5`: the budget is
  `β ≤ η₀ · 2 = 2/5`).
-/

set_option autoImplicit false

noncomputable section
open scoped Matrix.Norms.L2Operator
open Topology I1BRun

namespace QPDRA

/-! ## The sharp pointed sum -/

section Sharp
variable {n : Type} [Fintype n] [DecidableEq n] {C : Consts} {N Bi Cl : Type}

/-- `Σ_{q ∈ Q} b̃^q ≤ b̃/(1 − b̃)` for grades `q ≥ 1`. -/
theorem sum_bt_le_bt (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 ≤ q) :
    ∑ q ∈ Q, C.bt ^ q ≤ C.bt / (1 - C.bt) := by
  obtain ⟨h0, h1⟩ := C.hbt
  have hlt : C.bt < 1 := by linarith
  have hsum : Summable (fun k : ℕ => C.bt ^ (1 + k)) := I1G1Aux.summable_geom_shift h0 hlt 1
  have htsum : ∑' k : ℕ, C.bt ^ (1 + k) = C.bt ^ 1 / (1 - C.bt) :=
    I1G1Aux.tsum_geom_shift h0 hlt 1
  have hQ' : ∑ q ∈ Q, C.bt ^ q = ∑ k ∈ Q.image (fun q => q - 1), C.bt ^ (1 + k) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun q hq => ?_
      congr 1
      have := hQ q hq
      omega
    · intro a ha b hb hab
      have := hQ a ha
      have := hQ b hb
      simp only at hab
      omega
  rw [hQ']
  calc ∑ k ∈ Q.image (fun q => q - 1), C.bt ^ (1 + k) ≤ ∑' k : ℕ, C.bt ^ (1 + k) :=
        hsum.sum_le_tsum _ fun k _ => pow_nonneg h0 _
    _ = C.bt / (1 - C.bt) := by rw [htsum, pow_one]

/-- **W7, sharp consumer form**: `Σ_{β pointed} ‖∂_xβ‖ ≤ b̃/(1 − b̃)` on a differentiable run. -/
theorem sum_pointed_le_bt [Fintype N] (R : Run n C N Bi Cl) :
    ∑ β ∈ (Finset.univ : Finset N).filter (fun β => R.pt β = true), ‖R.der β‖ ≤
      C.bt / (1 - C.bt) := by
  classical
  set sp := (Finset.univ : Finset N).filter (fun β => R.pt β = true)
  have hmaps : ∀ β ∈ sp, R.p β ∈ sp.image R.p := fun β hβ => Finset.mem_image_of_mem _ hβ
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hQ : ∀ q ∈ sp.image R.p, 1 ≤ q := by
    intro q hq
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hq
    simp only [sp, Finset.mem_filter] at hβ
    exact R.p_pos β (R.pt_nb β hβ.2)
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (sum_bt_le_bt _ hQ)
  have hfib : ∑ β ∈ sp with R.p β = q, ‖R.der β‖ = R.Pi Finset.univ q := by
    unfold Data.Pi
    rw [Finset.filter_filter]
  rw [hfib]
  exact I1BBase.Pi_le R Finset.univ (fun β _ hpt => I1BBase.der_le_K R (R.pt_nb β hpt) (I1BW4.good R β))
    (hQ q hq)

open Classical in
/-- The graded items' share, sharp: `Σ_{β graded} 2‖∂β‖ ≤ 2b̃/(1 − b̃)`. -/
theorem graded_le_bt [Fintype N] {R : Run n C N Bi Cl} (E : I1BStep.Ref R) :
    ∑ β ∈ Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p), 2 * ‖R.der (E.nm β)‖ ≤
      2 * (C.bt / (1 - C.bt)) := by
  classical
  have h := sum_pointed_le_bt R
  have hsub : (Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p)).image E.nm ⊆
      Finset.univ.filter fun m => R.pt m = true := fun m hm => by
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_filter] at hβ ⊢
    obtain ⟨p, hp⟩ := hβ.2
    exact ⟨Finset.mem_univ _, (E.kind_graded β p hp).1⟩
  have h2 : ∑ β ∈ Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p), ‖R.der (E.nm β)‖ ≤
      C.bt / (1 - C.bt) := by
    have h3 : ∑ m ∈ (Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p)).image E.nm,
        ‖R.der m‖ = ∑ β ∈ Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p),
          ‖R.der (E.nm β)‖ := Finset.sum_image (fun a _ b _ h => E.nm_inj h)
    rw [← h3]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans h
  rw [← Finset.mul_sum]
  linarith

/-- **DR (8.3) on the run, sharp** (IB 6.3 (66′) (a)): for the one bare atom `b` of the
coordinate (every other non-graded item constant), `|∂_xF − (∂t_b(z) − ∂t_b(z′))| ≤ 2b̃/(1 − b̃)`. -/
theorem w8_66a_bt [Fintype N] {R : Run n C N Bi Cl} (E : I1BStep.Ref R) (b : E.ι)
    (hb : E.own b = none)
    (hother : ∀ β, β ≠ b → (∀ p, E.kind β ≠ .graded p) → R.der (E.nm β) = 0) :
    |E.dF - (E.dtz b - E.dtz' b)| ≤ 2 * (C.bt / (1 - C.bt)) := by
  classical
  rw [E.dF_eq]
  have hsplit : ∑ β, (E.own β).elim (E.dtz β - E.dtz' β) (fun _ => 0) =
      (E.dtz b - E.dtz' b) + ∑ β ∈ Finset.univ.erase b,
        (E.own β).elim (E.dtz β - E.dtz' β) (fun _ => 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hb]
    rfl
  rw [hsplit, add_assoc, add_sub_cancel_left]
  have hrest : |(∑ β ∈ Finset.univ.erase b, (E.own β).elim (E.dtz β - E.dtz' β) (fun _ => 0)) +
      ∑ c, (E.dlz c - E.dlz' c)| ≤ ∑ β ∈ Finset.univ.erase b, E.con β () := by
    have hcore := E.core_bound
    have hcore' : ∑ β, (E.own β).elim (0 : ℝ) (fun c => if E.chg c then 2 * ‖R.der (E.nm β)‖ else 0)
        = ∑ β ∈ Finset.univ.erase b,
          (E.own β).elim (0 : ℝ) (fun c => if E.chg c then 2 * ‖R.der (E.nm β)‖ else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hb]
      simp
    rw [hcore'] at hcore
    calc |(∑ β ∈ Finset.univ.erase b, (E.own β).elim (E.dtz β - E.dtz' β) (fun _ => 0)) +
          ∑ c, (E.dlz c - E.dlz' c)|
        ≤ |∑ β ∈ Finset.univ.erase b, (E.own β).elim (E.dtz β - E.dtz' β) (fun _ => 0)| +
          |∑ c, (E.dlz c - E.dlz' c)| := abs_add_le _ _
      _ ≤ (∑ β ∈ Finset.univ.erase b, (E.own β).elim |E.dtz β - E.dtz' β| (fun _ => 0)) +
          ∑ β ∈ Finset.univ.erase b,
            (E.own β).elim 0 (fun c => if E.chg c then 2 * ‖R.der (E.nm β)‖ else 0) := by
          refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun β _ => ?_)) hcore
          cases E.own β with
          | none => exact le_rfl
          | some c => simp
      _ = ∑ β ∈ Finset.univ.erase b, E.con β () := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => ?_
          unfold I1BStep.Ref.con
          cases E.own β with
          | none => simp
          | some c => simp
  refine hrest.trans ?_
  have hle : ∑ β ∈ Finset.univ.erase b, E.con β () ≤
      ∑ β ∈ Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p), 2 * ‖R.der (E.nm β)‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase b)
      (fun β => ∃ p, E.kind β = .graded p)]
    have hz : ∑ β ∈ (Finset.univ.erase b).filter (fun β => ¬ ∃ p, E.kind β = .graded p),
        E.con β () ≤ 0 := by
      refine Finset.sum_nonpos fun β hβ => ?_
      rw [Finset.mem_filter, Finset.mem_erase, not_exists] at hβ
      have hd := hother β hβ.1.1 hβ.2
      have := E.con_le β
      rw [hd, norm_zero, mul_zero] at this
      exact this
    have hg : ∑ β ∈ (Finset.univ.erase b).filter (fun β => ∃ p, E.kind β = .graded p),
        E.con β () ≤ ∑ β ∈ Finset.univ.filter (fun β => ∃ p, E.kind β = .graded p),
          2 * ‖R.der (E.nm β)‖ := by
      refine (Finset.sum_le_sum fun β _ => E.con_le β).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun β hβ => ?_) fun _ _ _ => by positivity
      rw [Finset.mem_filter, Finset.mem_erase] at hβ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ.2⟩
    linarith
  exact hle.trans (graded_le_bt E)

end Sharp

/-! ## Presentations of a line function by a reference of a differentiable run -/

/-- **(70′) presentation at `s`** (DR §10, BW 17): a differentiable run `R` at `x₀ = s` and a
reference `E` on it whose `F` is `ψ` near `s` (the birth term of the pivot `B` already subtracted:
`ψ` is the line of `G_B`), with Lemma F′ for the items reading `B` (`p > m`) and (68) with the bond
halo: `d(Q_B, halo S⁰_{≠B}) ≥ d_* m > 0`, the coordinate in `Q_B`. -/
def Pres70 (C : Consts) (m : ℕ) (dstar : ℝ) (ψ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (N Bi Cl : Type) (_ : Fintype N)
    (R : Run n C N Bi Cl) (E : I1BStep.Ref R) (QB : Set ℤ),
    R.x₀ = s ∧ E.F =ᶠ[𝓝 s] ψ ∧ (∀ β, E.alt β → ∃ p, E.kind β = .graded p ∧ m < p) ∧
    0 < dstar * m ∧ (∀ q ∈ QB, ∀ y ∈ I1Step.halo E.S0, dstar * m ≤ |((q - y : ℤ) : ℝ)|) ∧
    R.xb ∈ QB

/-- **DR (10.1) for a presented line**: `|ψ′(s)| ≤ 3 b̃^{τm}`, `τ = min(1, d_*/C_♯)`. -/
theorem deriv_le_of_pres70 {C : Consts} {m : ℕ} {dstar : ℝ} {ψ : ℝ → ℝ} {s : ℝ}
    (h : Pres70 C m dstar ψ s) (hbt : 0 < C.bt) :
    |deriv ψ s| ≤ 3 * C.bt ^ (min 1 (dstar / C.Cbox) * m) := by
  obtain ⟨n, _, _, N, Bi, Cl, _, R, E, QB, hx0, hF, halt, hpos, h68, hx⟩ := h
  have hd : HasDerivAt ψ E.dF s := by
    have h1 := E.hF
    rw [hx0] at h1
    exact h1.congr_of_eventuallyEq hF.symm
  rw [hd.deriv]
  exact (E.w8_70 halt hpos h68 hx hbt).2

/-- **Free-label presentation at `s`** (DR (8.3)): a reference whose `F` is `ψ(t) + a t` near `s`
(`ψ` the line of the remainder `F − a x_c`), with the one bare atom `b` of the coordinate,
`∂t_b(z) − ∂t_b(z′) = a` (`a = z_j − z′_j = ±2` for `x = h_j`), and every other non-graded item
constant along the line. -/
def PresFree (C : Consts) (a : ℝ) (ψ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (N Bi Cl : Type) (_ : Fintype N)
    (R : Run n C N Bi Cl) (E : I1BStep.Ref R) (b : E.ι),
    R.x₀ = s ∧ E.F =ᶠ[𝓝 s] (fun t => ψ t + a * t) ∧ E.own b = none ∧
    (∀ β, β ≠ b → (∀ p, E.kind β ≠ .graded p) → R.der (E.nm β) = 0) ∧
    E.dtz b - E.dtz' b = a

/-- **DR (8.3) for a presented line**: `|ψ′(s)| ≤ 2b̃/(1 − b̃)`. -/
theorem deriv_le_of_presFree {C : Consts} {a : ℝ} {ψ : ℝ → ℝ} {s : ℝ} (h : PresFree C a ψ s) :
    |deriv ψ s| ≤ 2 * (C.bt / (1 - C.bt)) := by
  obtain ⟨n, _, _, N, Bi, Cl, _, R, E, b, hx0, hF, hb, hother, ha⟩ := h
  have hd : HasDerivAt (fun t => ψ t + a * t) E.dF s := by
    have h1 := E.hF
    rw [hx0] at h1
    exact h1.congr_of_eventuallyEq hF.symm
  have hlin : HasDerivAt (fun t => a * t) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have hψ : HasDerivAt ψ (E.dF - a) s := by
    refine (hd.sub hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  rw [hψ.deriv]
  have := w8_66a_bt E b hb hother
  rwa [ha] at this

/-- **(67″) presentation at `s`** (DR (8.6), the upper entries): no item reads a pivot, the
coordinate's block outside the halo of `S⁰`, at distance `≥ d` from `S⁰`. -/
def Pres67 (C : Consts) (d : ℝ) (ψ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (N Bi Cl : Type) (_ : Fintype N)
    (R : Run n C N Bi Cl) (E : I1BStep.Ref R),
    R.x₀ = s ∧ E.F =ᶠ[𝓝 s] ψ ∧ (∀ β, ¬ E.alt β) ∧ R.xb ∉ I1Step.halo E.S0 ∧
    ∀ y ∈ E.S0, d ≤ |((R.xb - y : ℤ) : ℝ)|

/-- **DR (8.6) for a presented line**: `|ψ′(s)| ≤ 3 b̃^{d/C_♯}`. -/
theorem deriv_le_of_pres67 {C : Consts} {d : ℝ} {ψ : ℝ → ℝ} {s : ℝ} (h : Pres67 C d ψ s)
    (hbt : 0 < C.bt) : |deriv ψ s| ≤ 3 * C.bt ^ (d / C.Cbox) := by
  obtain ⟨n, _, _, N, Bi, Cl, _, R, E, hx0, hF, halt, hx, hd⟩ := h
  have hD : HasDerivAt ψ E.dF s := by
    have h1 := E.hF
    rw [hx0] at h1
    exact h1.congr_of_eventuallyEq hF.symm
  rw [hD.deriv]
  exact (E.w8_67 halt hx hd hbt).2

/-- **(66′) (b) presentation at `s`** (DR (8.4), the lower entries). -/
def Pres66 (C : Consts) (ψ : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (N Bi Cl : Type) (_ : Fintype N)
    (R : Run n C N Bi Cl) (E : I1BStep.Ref R), R.x₀ = s ∧ E.F =ᶠ[𝓝 s] ψ

/-- **DR (8.4) for a presented line**: `|ψ′(s)| ≤ 3`. -/
theorem deriv_le_of_pres66 {C : Consts} {ψ : ℝ → ℝ} {s : ℝ} (h : Pres66 C ψ s) :
    |deriv ψ s| ≤ 3 := by
  obtain ⟨n, _, _, N, Bi, Cl, _, R, E, hx0, hF⟩ := h
  have hD : HasDerivAt ψ E.dF s := by
    have h1 := E.hF
    rw [hx0] at h1
    exact h1.congr_of_eventuallyEq hF.symm
  rw [hD.deriv]
  exact E.w8_66b

end QPDRA
