import imbrie.QPT1Price

/-! # QPDRSplit · the derivative package DR in radial form (package DR)

Round QA, package DR; log `QP_DR_log.md`. Paper source: `CP_Derivative_Radial.md` (DR) §§8–10,
(8.3), (10.1)–(10.4); `CP2_Event_Prices.md` (CP2-P) (4.1), (4.4), (4.5).

**The model.** A row is a scalar `F` of the local input `x : κ → ℝ` (the coordinates
`(site, channel)` of a box, channels `h, Γ, J`). DR splits it on the dilated block `S`:

  `F = Λ + G`,

* `Λ` the **leading part**: for a pure-core row the birth eigenvalue difference
  `λ_a(K(x)) − λ_b(K(x))` of a Hermitian matrix `K` homogeneous of degree one in the coordinates of
  `S = Q_B` (DR §10, `F_B^birth`); for a free label the bare term `c · h_j` with `|c| = 2`
  (DR (8.3), `z_j − z'_j = ±2`);
* `G = F − Λ` the **remainder**, whose radial increments along each coordinate of `S` are small:
  `|G(x with x_c ↦ u x_c) − G(x)| ≤ β_c |u − 1| |x_c|` (DR (10.1): `β_c = 2 Σ_{p ≥ τm} Π_x(p)`;
  DR (8.3): `β = 2π_{h_j}`). This is the coordinate form of DR's a.e. derivative bounds on the
  product domain.

All bounds are asked only on a **product domain** `W = Π_k A_k` containing the row domain `D`
(DR §0: the unit box and the hard conditions `|Γ_i| ≥ τ_0`, a product of sets). A dilation with
positive factors moves each coordinate along its own ray, so every vertex of the coordinate path
from `x` to its dilate stays in `W` (`vertex_mem`); `D` itself need not be a product nor
dilation-stable.

**Headline** `expands_of_DRRow` (DR (8.3)/(10.4) in radial form): from a split `DRRow S D F g η₀`
(homogeneous leading part with gap `g` per unit of block norm on `D`, remainder budget
`Σ_{c ∈ S} β_c ≤ η₀ g`),

  `SLRadial.Expands S D F ((1 − η₀) g)`.

Instances: `DRRow.freeLabel` (CP2-P (4.1), DR (8.3)), `hom_eig` + `gap_of_normalized` (CP2-P (4.5),
DR §10: eigenvalue homogeneity from `SmoothGate.lam_smul`, linear gap from the normalized angular
gap test). The constants step (10.3) is `tail_le` (`12 C m b̃^{τm} ≤ η₀ ε^{κ_B m}` for `m ≥ a_0`).

**T1B** (`QPT1Price.T1Hyp.row`): `exp_slopeI` gives the field `RowCert.exp` at `slopeI F K γ n`.
-/

set_option autoImplicit false

noncomputable section

namespace QPDR
open ImbrieModel ImbrieModel.SLPolar

/-! ## Coordinate paths of a dilation -/

section Path
variable {κ : Type*} [DecidableEq κ]

/-- The product domain `Π_k A k`. -/
def Prod (A : κ → Set ℝ) : Set (κ → ℝ) := {x | ∀ k, x k ∈ A k}

/-- Coordinate-wise dilation by positive factors `r`. -/
def rdil (r : κ → ℝ) (x : κ → ℝ) : κ → ℝ := fun c => r c * x c

/-- The vertex of the coordinate path: the coordinates of `A` dilated, the others not. -/
def vtx (A : Finset κ) (r : κ → ℝ) (x : κ → ℝ) : κ → ℝ :=
  fun c => if c ∈ A then r c * x c else x c

/-- **Radial coordinate increments of `G` on `W`, along the coordinates of `C`**, with rates `β`
(DR (8.3), (10.1) in increment form). -/
def RadLip (W : Set (κ → ℝ)) (C : Finset κ) (G : (κ → ℝ) → ℝ) (β : κ → ℝ) : Prop :=
  ∀ z ∈ W, ∀ c ∈ C, ∀ u : ℝ, 0 < u → Function.update z c (u * z c) ∈ W →
    |G (Function.update z c (u * z c)) - G z| ≤ β c * |u - 1| * |z c|

theorem vertex_mem (A0 : κ → Set ℝ) (A : Finset κ) (r : κ → ℝ) {x : κ → ℝ}
    (hx : x ∈ Prod A0) (hy : rdil r x ∈ Prod A0) : vtx A r x ∈ Prod A0 := by
  intro c
  by_cases h : c ∈ A
  · simpa [vtx, rdil, h] using hy c
  · simpa [vtx, h] using hx c

theorem vtx_insert (A : Finset κ) (a : κ) (ha : a ∉ A) (r x : κ → ℝ) :
    vtx (insert a A) r x = Function.update (vtx A r x) a (r a * vtx A r x a) := by
  funext c
  by_cases hc : c = a
  · subst hc; simp [vtx, ha]
  · simp [vtx, hc]

/-- **Telescoping along the coordinate path.** If `x` and its dilate lie in the product domain and
the dilation factors are `1` off `C`, the increment of `G` is at most `Σ_{c ∈ C} β_c |r_c − 1| |x_c|`. -/
theorem incr_le (A0 : κ → Set ℝ) (C : Finset κ) (G : (κ → ℝ) → ℝ) (β : κ → ℝ)
    (lip : RadLip (Prod A0) C G β) (r : κ → ℝ) (hr : ∀ c, 0 < r c) (hoff : ∀ c, c ∉ C → r c = 1)
    {x : κ → ℝ} (hx : x ∈ Prod A0) (hy : rdil r x ∈ Prod A0) :
    |G (rdil r x) - G x| ≤ ∑ c ∈ C, β c * |r c - 1| * |x c| := by
  have key : ∀ A : Finset κ, A ⊆ C →
      |G (vtx A r x) - G x| ≤ ∑ c ∈ A, β c * |r c - 1| * |x c| := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      have : vtx ∅ r x = x := by funext c; simp [vtx]
      simp [this]
    | insert a A ha ih =>
      intro hsub
      have hA : A ⊆ C := (Finset.subset_insert a A).trans hsub
      have haC : a ∈ C := hsub (Finset.mem_insert_self a A)
      have hva : vtx A r x a = x a := by simp [vtx, ha]
      have hz := vertex_mem A0 A r hx hy
      have hz' := vertex_mem A0 (insert a A) r hx hy
      rw [vtx_insert A a ha] at hz' ⊢
      have step := lip _ hz a haC (r a) (hr a) hz'
      rw [hva] at step
      rw [Finset.sum_insert ha]
      have := ih hA
      calc |G (Function.update (vtx A r x) a (r a * vtx A r x a)) - G x|
          ≤ |G (Function.update (vtx A r x) a (r a * vtx A r x a)) - G (vtx A r x)| +
            |G (vtx A r x) - G x| := abs_sub_le _ _ _
        _ ≤ _ := by rw [hva] at *; linarith
  have hfin : vtx C r x = rdil r x := by
    funext c
    by_cases hc : c ∈ C
    · simp [vtx, rdil, hc]
    · simp [vtx, rdil, hc, hoff c hc]
  simpa [hfin] using key C subset_rfl

/-- `dil S u` is the coordinate dilation with factors `u` on `S`, `1` off `S`. -/
theorem dil_eq_rdil (S : Finset κ) (u : ℝ) (x : κ → ℝ) :
    dil S u x = rdil (fun c => if c ∈ S then u else 1) x := by
  funext c
  by_cases h : c ∈ S <;> simp [dil, rdil, h]

end Path

/-! ## The split and the radial expansion -/

section Split
variable {κ : Type*} [DecidableEq κ]

/-- **DR's split of one row on its dilated block `S`** (DR (8.1), §10): the leading part `Λ`
(homogeneous of degree one under the dilations of `S` on `D`, gap `g` per unit of the block norm
`N`), and the remainder `F − Λ` with radial coordinate increments `β` on a product domain
`Prod A ⊇ D`, its total rate over the block at most `η₀ g`. -/
structure DRRow (S : Finset κ) (D : Set (κ → ℝ)) (F : (κ → ℝ) → ℝ) (g η₀ : ℝ) where
  /-- the sections of the product domain (unit box, hard conditions) -/
  A : κ → Set ℝ
  sub : D ⊆ Prod A
  /-- the leading part: birth eigenvalue difference, or the bare term `±2 h_j` -/
  Λ : (κ → ℝ) → ℝ
  /-- a norm of the block (the sup norm for the cube-polar coordinates) -/
  N : (κ → ℝ) → ℝ
  β : κ → ℝ
  hom : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D → Λ (dil S u x) = u * Λ x
  gap : ∀ x ∈ D, g * N x ≤ |Λ x|
  norm : ∀ x ∈ D, ∀ k ∈ S, |x k| ≤ N x
  N_nonneg : ∀ x ∈ D, 0 ≤ N x
  g_nonneg : 0 ≤ g
  η_le : η₀ ≤ 1
  β_nonneg : ∀ c ∈ S, 0 ≤ β c
  /-- DR (8.3)/(10.1), increment form -/
  lip : RadLip (Prod A) S (fun x => F x - Λ x) β
  /-- DR (10.2)–(10.3): the remainder's total rate is at most `η₀ g` -/
  budget : ∑ c ∈ S, β c ≤ η₀ * g

/-- **DR in radial form (DR (8.3)/(10.4)).** A row with a DR split expands along the dilations of
its block at rate `(1 − η₀) g`. -/
theorem expands_of_DRRow {S : Finset κ} {D : Set (κ → ℝ)} {F : (κ → ℝ) → ℝ} {g η₀ : ℝ}
    (R : DRRow S D F g η₀) : SLRadial.Expands S D F ((1 - η₀) * g) := by
  refine SLRadial.expands_of_split S D F R.Λ R.N R.hom R.gap R.norm R.g_nonneg R.η_le ?_
  intro x hx u hu hux
  have hW := R.sub hx
  have hW' := R.sub hux
  rw [dil_eq_rdil] at hW' ⊢
  have h := incr_le R.A S (fun x => F x - R.Λ x) R.β R.lip _
    (fun c => by by_cases h : c ∈ S <;> simp [h, hu]) (fun c hc => by simp [hc]) hW hW'
  refine h.trans ?_
  have hN := R.N_nonneg x hx
  calc ∑ c ∈ S, R.β c * |(if c ∈ S then u else 1) - 1| * |x c|
      ≤ ∑ c ∈ S, R.β c * |u - 1| * R.N x := by
        refine Finset.sum_le_sum fun c hc => ?_
        simp only [hc, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (R.norm x hx c hc)
          (mul_nonneg (R.β_nonneg c hc) (abs_nonneg _))
    _ = (∑ c ∈ S, R.β c) * (|u - 1| * R.N x) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
    _ ≤ (η₀ * g) * (|u - 1| * R.N x) :=
        mul_le_mul_of_nonneg_right R.budget (mul_nonneg (abs_nonneg _) hN)
    _ = η₀ * g * |u - 1| * R.N x := by ring

/-- A smaller slope is also an expansion rate. -/
theorem Expands.mono {S : Finset κ} {D : Set (κ → ℝ)} {F : (κ → ℝ) → ℝ} {s s' : ℝ}
    (h : SLRadial.Expands S D F s) (hs : s' ≤ s) : SLRadial.Expands S D F s' := by
  intro x hx u hu hux k hk
  refine le_trans ?_ (h x hx u hu hux k hk)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (abs_nonneg _)) (abs_nonneg _)

/-! ## The leading parts -/

/-- **Free label (CP2-P (4.1), DR (8.3)).** The bare term `a · x_{k₀}` (`a = z_j − z'_j = ±2`) on
the block `{k₀}` (the field `h_j`), with the remainder's rate `β k₀ ≤ η₀ |a|` (DR (8.3):
`β = 2π_{h_j} ≤ 2b̃/(1 − b̃)`). -/
def DRRow.freeLabel (k₀ : κ) (D : Set (κ → ℝ)) (F : (κ → ℝ) → ℝ) (a η₀ : ℝ) (A : κ → Set ℝ)
    (sub : D ⊆ Prod A) (β : κ → ℝ) (hβ : 0 ≤ β k₀) (hη : η₀ ≤ 1)
    (lip : RadLip (Prod A) {k₀} (fun x => F x - a * x k₀) β) (budget : β k₀ ≤ η₀ * |a|) :
    DRRow {k₀} D F |a| η₀ where
  A := A
  sub := sub
  Λ := fun x => a * x k₀
  N := fun x => |x k₀|
  β := β
  hom := fun x _ u _ _ => by simp only [dil, Finset.mem_singleton, ↓reduceIte]; ring
  gap := fun x _ => by rw [abs_mul]
  norm := fun x _ k hk => by rw [Finset.mem_singleton.mp hk]
  N_nonneg := fun x _ => abs_nonneg _
  g_nonneg := abs_nonneg _
  η_le := hη
  β_nonneg := fun c hc => by rw [Finset.mem_singleton.mp hc]; exact hβ
  lip := lip
  budget := by simpa using budget

/-- The birth eigenvalue difference `λ_a(K x) − λ_b(K x)` (ordered eigenvalues, `SmoothGate.lam`). -/
def eigΛ {d : ℕ} (K : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) (x : κ → ℝ) : ℝ :=
  SmoothGate.lam (K x) a - SmoothGate.lam (K x) b

/-- **Homogeneity of the birth term (DR §10).** If the birth matrix is Hermitian and homogeneous of
degree one under the dilations of the block, so is every eigenvalue difference. -/
theorem hom_eig {d : ℕ} (S : Finset κ) (K : (κ → ℝ) → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ x, (K x).IsHermitian) (hhom : ∀ x, ∀ u : ℝ, 0 < u → K (dil S u x) = (u : ℂ) • K x)
    (a b : Fin d) (x : κ → ℝ) (u : ℝ) (hu : 0 < u) :
    eigΛ K a b (dil S u x) = u * eigΛ K a b x := by
  unfold eigΛ
  rw [hhom x u hu, SmoothGate.lam_smul (hK x) hu, SmoothGate.lam_smul (hK x) hu]
  ring

/-- **The linear gap from the normalized angular gap test** (CP2-P (4.4), DR §10: the test reads the
angle `x / N(x)`). -/
theorem gap_of_normalized (S : Finset κ) (D : Set (κ → ℝ)) (Λ N : (κ → ℝ) → ℝ) (g : ℝ)
    (hΛ : ∀ x, ∀ u : ℝ, 0 < u → Λ (dil S u x) = u * Λ x) (hN0 : ∀ x ∈ D, 0 ≤ N x)
    (test : ∀ x ∈ D, 0 < N x → g ≤ |Λ (dil S (N x)⁻¹ x)|) :
    ∀ x ∈ D, g * N x ≤ |Λ x| := by
  intro x hx
  rcases (hN0 x hx).lt_or_eq with h | h
  · have t := test x hx h
    rw [hΛ x _ (inv_pos.mpr h), abs_mul, abs_of_pos (inv_pos.mpr h)] at t
    have := mul_le_mul_of_nonneg_left t h.le
    rwa [← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, mul_comm] at this
  · rw [← h, mul_zero]; exact abs_nonneg _

end Split

/-! ## The constants step DR (10.3) -/

/-- `m ε^{δm}` is nonincreasing for `m ≥ a₀` once `δ a₀ log(1/ε) ≥ 1`. -/
theorem mul_rpow_le {ε δ a₀ m : ℝ} (hε0 : 0 < ε) (ha0 : 0 < a₀) (hm : a₀ ≤ m)
    (hlog : 1 ≤ δ * a₀ * Real.log (1 / ε)) :
    m * ε ^ (δ * m) ≤ a₀ * ε ^ (δ * a₀) := by
  set L := Real.log (1 / ε)
  have hLe : ∀ y : ℝ, ε ^ y = Real.exp (-(L * y)) := by
    intro y
    have hl : Real.log ε = -L := by simp only [L, one_div, Real.log_inv, neg_neg]
    rw [Real.rpow_def_of_pos hε0, hl, neg_mul]
  rw [hLe, hLe]
  have hdL : 1 / a₀ ≤ δ * L := by
    rw [div_le_iff₀ ha0]; linarith
  have h1 : m / a₀ ≤ Real.exp ((m - a₀) / a₀) := by
    have := Real.add_one_le_exp ((m - a₀) / a₀)
    have e : (m - a₀) / a₀ + 1 = m / a₀ := by field_simp; ring
    linarith
  have h2 : (m - a₀) / a₀ ≤ L * (δ * m) - L * (δ * a₀) := by
    have : (m - a₀) / a₀ = (m - a₀) * (1 / a₀) := by ring
    rw [this]
    exact (mul_le_mul_of_nonneg_left hdL (sub_nonneg.mpr hm)).trans_eq (by ring)
  have h3 : m / a₀ ≤ Real.exp (L * (δ * m) - L * (δ * a₀)) :=
    h1.trans (Real.exp_le_exp.mpr h2)
  rw [div_le_iff₀ ha0] at h3
  calc m * Real.exp (-(L * (δ * m)))
      ≤ Real.exp (L * (δ * m) - L * (δ * a₀)) * a₀ * Real.exp (-(L * (δ * m))) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = a₀ * Real.exp (-(L * (δ * a₀))) := by
        rw [mul_comm (Real.exp _) a₀, mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- **DR (10.3).** With `b̃ ≤ ε^{β_B/2}`, `δ = β_B τ/2 − κ_B > 0`, `δ a₀ log(1/ε) ≥ 1` and
`C a₀ ε^{δa₀} ≤ η₀`, for every `m ≥ a₀`: `C m b̃^{τm} ≤ η₀ ε^{κ_B m}` (DR writes `C = 12 C_Q^rad`;
the remainder's total rate over a birth box of `d_B ≤ C_Q^rad m` coordinates is `3 d_B b̃^{τm}`,
DR (10.1)–(10.2)). -/
theorem tail_le {ε b τ βB κB δ C η₀ a₀ m : ℝ} (hε0 : 0 < ε) (hb0 : 0 ≤ b)
    (hb : b ≤ ε ^ (βB / 2)) (hτ : 0 ≤ τ) (hδ : δ = βB * τ / 2 - κB) (ha0 : 0 < a₀) (hm : a₀ ≤ m)
    (hlog : 1 ≤ δ * a₀ * Real.log (1 / ε)) (hC : 0 ≤ C) (hsmall : C * a₀ * ε ^ (δ * a₀) ≤ η₀) :
    C * m * b ^ (τ * m) ≤ η₀ * ε ^ (κB * m) := by
  have hm0 : 0 < m := ha0.trans_le hm
  have e1 : b ^ (τ * m) ≤ ε ^ (δ * m) * ε ^ (κB * m) := by
    calc b ^ (τ * m) ≤ (ε ^ (βB / 2)) ^ (τ * m) :=
          Real.rpow_le_rpow hb0 hb (mul_nonneg hτ hm0.le)
      _ = ε ^ (δ * m) * ε ^ (κB * m) := by
          rw [← Real.rpow_mul hε0.le, ← Real.rpow_add hε0, hδ]; ring_nf
  have e2 := mul_rpow_le (δ := δ) hε0 ha0 hm hlog
  have hk := Real.rpow_nonneg hε0.le (κB * m)
  calc C * m * b ^ (τ * m) ≤ C * m * (ε ^ (δ * m) * ε ^ (κB * m)) :=
        mul_le_mul_of_nonneg_left e1 (mul_nonneg hC hm0.le)
    _ = C * (m * ε ^ (δ * m)) * ε ^ (κB * m) := by ring
    _ ≤ C * (a₀ * ε ^ (δ * a₀)) * ε ^ (κB * m) := by gcongr
    _ ≤ η₀ * ε ^ (κB * m) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall hk

/-! ## T1B: the field `RowCert.exp` at the Type I slope -/

section T1
open QPT1Price

/-- **DR for a Type I row at the slope `slopeI F K γ n`**: a DR split with defect `η₀ = K.η0 < 1`
and gap `g ≥ ε^{κ_B n/q_-}` gives exactly the field `RowCert.exp`. -/
theorem exp_slopeI (F : QPRun.RuleFam) (K : T1Consts) (γ : ℝ) (n : ℕ) {κ : Type*} [DecidableEq κ]
    {S : Finset κ} {D : Set (κ → ℝ)} {Fr : (κ → ℝ) → ℝ} {g : ℝ} (R : DRRow S D Fr g K.η0)
    (hη : K.η0 < 1) (hg : (F.P γ).ε ^ (F.bp.κB * n / F.par.qm) ≤ g) :
    SLRadial.Expands S D Fr (slopeI F K γ n) :=
  Expands.mono (expands_of_DRRow R) (mul_le_mul_of_nonneg_left hg (by linarith))

/-- The gap of a pure-core row, `ε^{κ_B m}` with `m ≤ n/q_-` (CP2-P (4.5)), dominates the slope's. -/
theorem gap_core (F : QPRun.RuleFam) (γ : ℝ) (n : ℕ) {m : ℝ} (hε0 : 0 < (F.P γ).ε)
    (hε1 : (F.P γ).ε ≤ 1) (hm : F.bp.κB * m ≤ F.bp.κB * n / F.par.qm) :
    (F.P γ).ε ^ (F.bp.κB * n / F.par.qm) ≤ (F.P γ).ε ^ (F.bp.κB * m) :=
  Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hm

/-- The gap `|±2| = 2` of a free label (CP2-P (4.1)) dominates the slope's. -/
theorem gap_free (F : QPRun.RuleFam) (γ : ℝ) (n : ℕ) (hε0 : 0 < (F.P γ).ε) (hε1 : (F.P γ).ε ≤ 1)
    (hκ : 0 ≤ F.bp.κB) (hq : 0 < F.par.qm) :
    (F.P γ).ε ^ (F.bp.κB * n / F.par.qm) ≤ 2 := by
  have := Real.rpow_le_one hε0.le hε1 (div_nonneg (mul_nonneg hκ (Nat.cast_nonneg n)) hq.le)
  linarith

end T1

/-! ## Witness: `DRRow` is inhabited by a row that is not purely linear -/

/-- A free label `2 h + h/4` on one coordinate: leading part `2h`, remainder rate `1/4 ≤ η₀ · 2`. -/
def witnessRow : DRRow ({0} : Finset (Fin 1)) Set.univ (fun x => 2 * x 0 + x 0 / 4) |2| (1 / 2) :=
  DRRow.freeLabel 0 Set.univ _ 2 (1 / 2) (fun _ => Set.univ) (fun _ _ _ => Set.mem_univ _)
    (fun _ => 1 / 4) (by norm_num) (by norm_num)
    (by
      intro z _ c hc u _ _
      rw [Finset.mem_singleton.mp hc]
      simp only [Function.update_self]
      have : 2 * (u * z 0) + u * z 0 / 4 - 2 * (u * z 0) - (2 * z 0 + z 0 / 4 - 2 * z 0) =
          (1 / 4) * ((u - 1) * z 0) := by ring
      rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4), mul_assoc])
    (by norm_num)

/-- Its expansion rate is `1`. -/
theorem witness_expands :
    SLRadial.Expands ({0} : Finset (Fin 1)) Set.univ (fun x => 2 * x 0 + x 0 / 4) 1 := by
  have h := expands_of_DRRow witnessRow
  norm_num at h
  exact h

end QPDR
