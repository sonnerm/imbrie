import imbrie.ConnectorGradedProfileSlope

/-! # Field slopes of the profile surrogate with `η^6` in place of `η^8`

`Prof.prun_field_slope` (`ConnectorGradedProfileSlope.lean`) needs
`3422552064 · A j / η_j^8 ≤ σ`. The exponent `8 = 2·4` is `hi ≤ 2·n₀` times the **four**
floors `Q = 2·η^(-4)` charged to every term of one differentiated shell, because `PJet`
inflates every slope by the factor `B = 1 + Δ/r` of the differentiated floored inverse.
Only the terms in which a floored inverse is differentiated lose four floors; there the
factor in front is the *value* of numerator and connector, which is `≤ θ^(m+D)`, so
`θ^m · η^(-4m) ≤ σ^m` needs no help from the seed. The terms in which the numerator
or a connector is differentiated lose three floors. With the value bounds kept
(`QJet`: separate value and slope bounds) one differentiated shell is bounded by
`104448 · (η^(-3))^hi · σ^degree`, and `key_closure` with `Q = η^(-3)` asks for
`8 · 104448 · η^(-6) · (6 A j) ≤ σ`, that is `5013504 · A j / η_j^6 ≤ σ`.

**Result** (`prun_field_slope_sharp`): the statement of `Prof.prun_field_slope` with the
hypothesis `5013504 · A j / η_j^6 ≤ σ`. -/

noncomputable section
open MBL Finset Filter
namespace ImbrieModel.GraphRotation.ConnectorGraded.SlopeSharp
open ImbrieModel.GraphRotation.ConnectorGraded.Positive
open ImbrieModel.GraphRotation.ConnectorGraded.Count
open ImbrieModel.GraphRotation.ConnectorGraded.CountSharper (sharperBase one_le_sharperBase)
open ImbrieModel.GraphRotation.ConnectorGraded.Prof
open Slope Bounds GraphFloorResponse GraphPhysicalClasses
attribute [local instance] Classical.propDecidable
variable {L N : ℕ}

/-- A value bound `M` and a slope bound `S`, kept apart. -/
structure QJet (x : ℝ) (f : ℝ → ℝ) (M S : ℝ) : Prop where
  value : |f x| ≤ M
  slope : ∃ v, HasDerivAt f v x ∧ |v| ≤ S

theorem QJet.mono {x M S M' S' : ℝ} {f : ℝ → ℝ} (a : QJet x f M S)
    (hM : M ≤ M') (hS : S ≤ S') : QJet x f M' S' := by
  obtain ⟨v,hv,bv⟩ := a.slope
  exact ⟨a.value.trans hM, v, hv, bv.trans hS⟩

theorem QJet.mul {x M₁ S₁ M₂ S₂ : ℝ} {f g : ℝ → ℝ} (a : QJet x f M₁ S₁)
    (b : QJet x g M₂ S₂) : QJet x (fun z => f z * g z) (M₁ * M₂) (S₁ * M₂ + M₁ * S₂) := by
  have M0 := (abs_nonneg _).trans a.value
  have P0 := (abs_nonneg _).trans b.value
  obtain ⟨v,hv,bv⟩ := a.slope
  obtain ⟨w,hw,bw⟩ := b.slope
  refine ⟨by rw [abs_mul]; exact mul_le_mul a.value b.value (abs_nonneg _) M0,
    _, hv.fun_mul hw, ?_⟩
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul]
  exact add_le_add (mul_le_mul bv b.value (abs_nonneg _) ((abs_nonneg _).trans bv))
    (mul_le_mul a.value bw (abs_nonneg _) M0)

theorem QJet.neg {x M S : ℝ} {f : ℝ → ℝ} (a : QJet x f M S) :
    QJet x (fun z => -f z) M S := by
  obtain ⟨v,hv,bv⟩ := a.slope
  exact ⟨by simpa using a.value, -v, hv.neg, by simpa using bv⟩

/-- One connector factor times two floored inverses. -/
theorem patA {c X Y β ρ : ℝ} (hc : c ≤ 8) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hβ : 1 ≤ β) (hρ : 0 ≤ ρ) :
    c * X * β * β ≤ 16 * X * β ^ 3 ∧
    (c * Y * β + c * X * (β * ρ)) * β + c * X * β * (β * ρ) ≤
      32 * Y * β ^ 3 + 48 * X * β ^ 3 * ρ := by
  have b0 : 0 ≤ β := by linarith
  have b2 : β ^ 2 ≤ β ^ 3 := pow_le_pow_right₀ hβ (by norm_num)
  have e1 : 0 ≤ X * β ^ 2 := by positivity
  have e2 : 0 ≤ Y * β ^ 2 := by positivity
  have e3 : 0 ≤ X * ρ * β ^ 2 := by positivity
  have f1 := mul_le_mul_of_nonneg_left b2 hX
  have f2 := mul_le_mul_of_nonneg_left b2 hY
  have f3 := mul_le_mul_of_nonneg_left b2 (mul_nonneg hX hρ)
  have g1 := mul_le_mul_of_nonneg_right hc e1
  have g2 := mul_le_mul_of_nonneg_right hc e2
  have g3 := mul_le_mul_of_nonneg_right hc e3
  constructor
  · nlinarith
  · nlinarith

/-- Two connector factors times three floored inverses. -/
theorem patB {X₁ Y₁ X₂ Y₂ β ρ : ℝ} (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (h₁ : X₁ ≤ Y₁)
    (h₂ : X₂ ≤ Y₂) (hβ : 1 ≤ β) :
    4 * X₁ * (4 * X₂) * β * β * β ≤ 16 * (X₁ * X₂) * β ^ 3 ∧
    ((((4 * Y₁ * (4 * X₂) + 4 * X₁ * (4 * Y₂)) * β + 4 * X₁ * (4 * X₂) * (β * ρ)) * β +
        4 * X₁ * (4 * X₂) * β * (β * ρ)) * β + 4 * X₁ * (4 * X₂) * β * β * (β * ρ)) ≤
      32 * (Y₁ * Y₂) * β ^ 3 + 48 * (X₁ * X₂) * β ^ 3 * ρ := by
  have b0 : 0 ≤ β := by linarith
  have Y₁0 : 0 ≤ Y₁ := hX₁.trans h₁
  have Y₂0 : 0 ≤ Y₂ := hX₂.trans h₂
  have k1 : Y₁ * X₂ ≤ Y₁ * Y₂ := mul_le_mul_of_nonneg_left h₂ Y₁0
  have k2 : X₁ * Y₂ ≤ Y₁ * Y₂ := mul_le_mul_of_nonneg_right h₁ Y₂0
  have k3 : (Y₁ * X₂ + X₁ * Y₂) * β ^ 3 ≤ 2 * (Y₁ * Y₂) * β ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg b0 3)
  constructor
  · nlinarith [mul_nonneg hX₁ hX₂]
  · nlinarith

section Coefficient
variable {C : Type} [Fintype C] (e : ℝ → C → Config L → ℝ) (e' : C → Config L → ℝ)
    (x : ℝ) (he : ∀ c s, HasDerivAt (fun z => e z c s) (e' c s) x)
    (a t : Config L) (l₀ r₀ : ℕ) (d : C → ℕ)

include he

/-- **The coefficient of a shell, values and slopes apart.** The value is
`16 θ^D (2/r)^3`; the slope is `32 σ^D (2/r)^3 + 48 θ^D (2/r)^3 (Δ/r)`: the term with the
extra floor `Δ/r` (a differentiated inverse) carries the *value* `θ^D` of the connectors. -/
theorem coefficient_jet_sharp {σ θ r Δ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hΔ : 0 ≤ Δ)
    (hθ : 0 ≤ θ) (hθσ : θ ≤ σ)
    (hV : ConBound (e x) a t l₀ r₀ d θ) (hT : ConBound e' a t l₀ r₀ d σ)
    (hdw : ∀ l R, l ≤ l₀ → r₀ ≤ R → |dw e' a t l R| ≤ Δ)
    {n : ℕ} (idx : ShellIdx C l₀ n) :
    QJet x (fun z => coefWith (floorInv r) (e z) a l₀ r₀ t idx)
      (16 * θ ^ idx.conDeg d * (2/r)^3)
      (32 * σ ^ idx.conDeg d * (2/r)^3 + 48 * θ ^ idx.conDeg d * (2/r)^3 * (Δ/r)) := by
  have hρ : 0 ≤ Δ / r := div_nonneg hΔ hr.le
  have hβ : 1 ≤ 2 / r := (le_div_iff₀ hr).mpr (by linarith)
  have σ0 : 0 ≤ σ := hθ.trans hθσ
  have I (l R : ℕ) (hl : l ≤ l₀) (hR : r₀ ≤ R) :
      QJet x (fun z => floorInv r (dw (e z) a t l R)) (2/r) (2/r * (Δ/r)) := by
    let v := dw (e x) a t l R
    have hv := ((floorInv_smooth r).differentiable (by norm_num) v).hasDerivAt.comp x
      (dw_hasDerivAt e e' x he a t l R)
    refine ⟨(floorInv_bounds hr v).1, _, hv, ?_⟩
    rw [abs_mul]
    have h := mul_le_mul (floorInv_bounds hr v).2 (hdw l R hl hR)
      (abs_nonneg _) (by positivity)
    refine h.trans (le_of_eq ?_)
    field_simp
  have left (Y : C) (l R : ℕ) (hl : l+1 ≤ l₀) (hR : r₀ ≤ R) :
      QJet x (fun z => lch (e z) a t Y l R) (4 * θ ^ d Y) (4 * σ ^ d Y) :=
    ⟨((hV Y l R hR).1 hl).1, _, lch_hasDerivAt e e' x he a t Y l R, ((hT Y l R hR).1 hl).1⟩
  have right (Y : C) (l R : ℕ) (hl : l ≤ l₀) (hR : r₀ ≤ R) :
      QJet x (fun z => rch (e z) a t Y l R) (4 * θ ^ d Y) (4 * σ ^ d Y) :=
    ⟨(hV Y l R hR).2 hl, _, rch_hasDerivAt e e' x he a t Y l R, (hT Y l R hR).2 hl⟩
  have bridge (Y : C) (l R : ℕ) (hl : l+1 ≤ l₀) (hR : r₀ ≤ R) :
      QJet x (fun z => rch (e z) a t Y l R - rch (e z) a t Y (l+1) R)
        (8 * θ ^ d Y) (8 * σ ^ d Y) :=
    ⟨((hV Y l R hR).1 hl).2,
      _, (rch_hasDerivAt e e' x he a t Y l R).fun_sub (rch_hasDerivAt e e' x he a t Y (l+1) R),
      ((hT Y l R hR).1 hl).2⟩
  rcases idx with _ | ⟨u,Y⟩ | ⟨v,Y⟩ | ⟨u,v,Y⟩ | ⟨u,v,Y,Z⟩ | ⟨u,v,Y,Z⟩
  · refine (I l₀ r₀ le_rfl le_rfl).mono ?_ ?_
    · simp only [ShellIdx.conDeg, pow_zero, mul_one]
      nlinarith [pow_le_pow_right₀ hβ (show 1 ≤ 3 by norm_num), pow_one (2 / r)]
    · simp only [ShellIdx.conDeg, pow_zero, mul_one]
      have h3 : 2 / r ≤ (2 / r) ^ 3 := by
        simpa using pow_le_pow_right₀ hβ (show 1 ≤ 3 by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right h3 hρ]
  · have hu := u.isLt
    have P := patA (c := 4) (X := θ ^ d Y) (Y := σ ^ d Y) (β := 2 / r) (ρ := Δ / r)
      (by norm_num) (pow_nonneg hθ _) (pow_nonneg σ0 _) hβ hρ
    refine ((((left Y u.val r₀ (by omega) le_rfl).neg.mul (I _ _ (by omega) le_rfl)).mul
      (I _ _ (by omega) le_rfl))).mono ?_ ?_
    · simp only [ShellIdx.conDeg]
      nlinarith [P.1]
    · simp only [ShellIdx.conDeg]
      nlinarith [P.2]
  · have P := patA (c := 4) (X := θ ^ d Y) (Y := σ ^ d Y) (β := 2 / r) (ρ := Δ / r)
      (by norm_num) (pow_nonneg hθ _) (pow_nonneg σ0 _) hβ hρ
    refine ((((right Y l₀ (r₀+v.val) le_rfl (by omega)).neg.mul
      (I _ _ le_rfl (by omega))).mul (I _ _ le_rfl (by omega)))).mono ?_ ?_
    · simp only [ShellIdx.conDeg]
      nlinarith [P.1]
    · simp only [ShellIdx.conDeg]
      nlinarith [P.2]
  · have hu := u.isLt
    have P := patA (c := 8) (X := θ ^ d Y) (Y := σ ^ d Y) (β := 2 / r) (ρ := Δ / r)
      (by norm_num) (pow_nonneg hθ _) (pow_nonneg σ0 _) hβ hρ
    refine ((((bridge Y u.val (r₀+v.val) (by omega) (by omega)).neg.mul
      (I _ _ (by omega) (by omega))).mul (I _ _ (by omega) (by omega)))).mono ?_ ?_
    · simp only [ShellIdx.conDeg]
      nlinarith [P.1]
    · simp only [ShellIdx.conDeg]
      nlinarith [P.2]
  all_goals
    have hu := u.isLt
    have P := patB (X₁ := θ ^ d Y) (Y₁ := σ ^ d Y) (X₂ := θ ^ d Z) (Y₂ := σ ^ d Z)
      (β := 2 / r) (ρ := Δ / r) (pow_nonneg hθ _) (pow_nonneg hθ _)
      (pow_le_pow_left₀ hθ hθσ _) (pow_le_pow_left₀ hθ hθσ _) hβ
    refine (((((left Y _ _ (by omega) (by omega)).mul (right Z _ _ (by omega) (by omega))).mul
      (I _ _ (by omega) (by omega))).mul (I _ _ (by omega) (by omega))).mul
        (I _ _ (by omega) (by omega))).mono ?_ ?_
    · simp only [ShellIdx.conDeg, pow_add]
      nlinarith [P.1]
    · simp only [ShellIdx.conDeg, pow_add]
      nlinarith [P.2]

end Coefficient

/-- The arithmetic of one differentiated shell: with `2θ ≤ ησ` the slope bound
`2 (σ^m · V + θ^m · S)` of the coefficient jet is at most `104448 · (η^(-3))^m · σ^(m+D)`.
The term with the extra floor (`Δ/r`, a differentiated inverse) is paid by the value
`θ^m`: `(Δ/r) θ^m = 16 (2θ/η)^m ≤ 16 σ^m`. -/
theorem shell_arith {θ σ η : ℝ} {m D : ℕ} (hη : 0 < η) (hθ : 0 ≤ θ) (hθσ : θ ≤ σ)
    (hθη : 2 * θ ≤ η * σ) :
    2 * (σ ^ m * (16 * θ ^ D * (2 / (η ^ m / 2)) ^ 3) +
      θ ^ m * (32 * σ ^ D * (2 / (η ^ m / 2)) ^ 3 +
        48 * θ ^ D * (2 / (η ^ m / 2)) ^ 3 * (8 * 2 ^ m / (η ^ m / 2)))) ≤
      104448 * ((η⁻¹) ^ 3) ^ m * σ ^ (m + D) := by
  have σ0 : 0 ≤ σ := hθ.trans hθσ
  have f0 : 0 < η ^ m := pow_pos hη m
  set f := η ^ m with hf
  have hQ : ((η⁻¹) ^ 3) ^ m = (f⁻¹) ^ 3 := by
    simp only [hf, inv_pow]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hb : 2 / (f / 2) = 4 * f⁻¹ := by
    field_simp
    norm_num
  have hρ : 8 * 2 ^ m / (f / 2) = 16 * 2 ^ m * f⁻¹ := by
    field_simp
    norm_num
  have key : 2 ^ m * θ ^ m ≤ f * σ ^ m := by
    rw [← mul_pow, hf, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hθη m
  have fi0 : 0 ≤ f⁻¹ := inv_nonneg.mpr f0.le
  have hρθ : 16 * 2 ^ m * f⁻¹ * θ ^ m ≤ 16 * σ ^ m := by
    have := mul_le_mul_of_nonneg_left key (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) fi0)
    calc 16 * 2 ^ m * f⁻¹ * θ ^ m = 16 * f⁻¹ * (2 ^ m * θ ^ m) := by ring
      _ ≤ 16 * f⁻¹ * (f * σ ^ m) := this
      _ = 16 * σ ^ m := by field_simp
  have tD : θ ^ D ≤ σ ^ D := pow_le_pow_left₀ hθ hθσ _
  have tm : θ ^ m ≤ σ ^ m := pow_le_pow_left₀ hθ hθσ _
  have sm0 : 0 ≤ σ ^ m := pow_nonneg σ0 _
  have sD0 : 0 ≤ σ ^ D := pow_nonneg σ0 _
  have t1 : σ ^ m * θ ^ D ≤ σ ^ m * σ ^ D := mul_le_mul_of_nonneg_left tD sm0
  have t2 : θ ^ m * σ ^ D ≤ σ ^ m * σ ^ D := mul_le_mul_of_nonneg_right tm sD0
  have t3 : θ ^ D * (16 * 2 ^ m * f⁻¹ * θ ^ m) ≤ σ ^ D * (16 * σ ^ m) :=
    mul_le_mul tD hρθ (by positivity) sD0
  have g0 : 0 ≤ (f⁻¹) ^ 3 := pow_nonneg fi0 3
  rw [hb, hρ, hQ, pow_add]
  calc _ = 128 * (f⁻¹) ^ 3 * (16 * (σ ^ m * θ ^ D) + 32 * (θ ^ m * σ ^ D) +
          48 * (θ ^ D * (16 * 2 ^ m * f⁻¹ * θ ^ m))) := by ring
    _ ≤ 128 * (f⁻¹) ^ 3 * (816 * (σ ^ m * σ ^ D)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by ring

/-- **One differentiated floored and capped shell, three floors.** As
`Prof.pcapped_shell_slope`, but the numerator and the connectors are bounded in *value*
by `θ` (with `2θ ≤ ησ`) and the slope bound is `104448 · (η^(-3))^hi · σ^degree`. -/
theorem pcapped_shell_slope_sharp {F : CFamily L} (X : ℝ → CState F N)
    (e' : Con F → Config L → ℝ) (x : ℝ) (hi : ℕ) (q : (shells F hi).Label) (t : Config L)
    {η A σ θ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 < A) (hθ : 0 ≤ θ)
    (hθη : 2 * θ ≤ η * σ)
    (hE : ∀ c s, HasDerivAt (fun z => (X z).con c s) (e' c s) x)
    {v : ℝ} (hv : HasDerivAt (fun z => (X z).rows q.1.val t) v x)
    (bv : |v| ≤ σ ^ F.degree q.1.val) (bn : |(X x).rows q.1.val t| ≤ θ ^ F.degree q.1.val)
    (hV : ConBound (X x).con (F.flip q.1.val) t (F.left q.1.val) (F.right q.1.val) (conDeg F) θ)
    (hT : ConBound e' (F.flip q.1.val) t (F.left q.1.val) (F.right q.1.val) (conDeg F) σ)
    (hdw : ∀ l r, l ≤ F.left q.1.val → F.right q.1.val ≤ r →
      |dw e' (F.flip q.1.val) t l r| ≤ 8 * 2 ^ F.degree q.1.val) :
    ∃ g', HasDerivAt (fun z => pcappedShell η A F hi (X z) q t) g' x ∧
      |g'| ≤ (104448 * ((η⁻¹)^3)^hi) * σ ^ (shells F hi).degree q := by
  let m := F.degree q.1.val
  let f := η^m
  let r := f/2
  let Δ := 8 * (2:ℝ)^m
  have f0 : 0 < f := pow_pos hη _
  have f1 : f ≤ 1 := pow_le_one₀ hη.le hη1
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hΔ : 0 ≤ Δ := by positivity
  have σ0 : 0 ≤ σ := (mul_nonneg_iff_of_pos_left hη).mp (by linarith)
  have hθσ : θ ≤ σ := by nlinarith [mul_le_mul_of_nonneg_right hη1 σ0]
  have c := coefficient_jet_sharp (fun z => (X z).con) e' x hE _ t _ _ _ hr hr1 hΔ hθ hθσ hV hT hdw
    q.2
  have n : QJet x (fun z => (X z).rows q.1.val t) (θ^m) (σ^m) := ⟨bn, v, hv, bv⟩
  obtain ⟨w,hw,bw⟩ := (n.mul c).slope
  let s := A ^ (shells F hi).degree q
  have hs : 0 < s := pow_pos hA _
  have hc := ((cap_smooth s).differentiable (by norm_num) _).hasDerivAt.comp x hw
  refine ⟨_, hc, ?_⟩
  rw [abs_mul]
  refine (mul_le_mul (cap_bounds hs _).2 bw (abs_nonneg _) (by norm_num)).trans ?_
  have Q1 : 1 ≤ (η⁻¹) ^ 3 := one_le_pow₀ ((one_le_inv₀ hη).mpr hη1)
  have ar := shell_arith (m := m) (D := q.2.conDeg (conDeg F)) hη hθ hθσ hθη
  change _ ≤ (104448 * ((η⁻¹)^3)^hi) * σ ^ (m + q.2.conDeg (conDeg F))
  refine le_trans ?_ (le_trans ar ?_)
  · exact le_of_eq (by simp only [Δ, r, f])
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ Q1 q.1.property.1.le) (by norm_num)) (pow_nonneg σ0 _)

section Run
variable {η A : ℕ → ℝ} {γ : ℝ} (ω : Disorder) (o y : ℤ) (L N k : ℕ) (x : ℝ)

/-- **Field slopes of the profile surrogate, at every sample, with `η^6`.** As
`Prof.prun_field_slope`, with the hypothesis `5013504·A j/η_j^6 ≤ σ` instead of
`3422552064·A j/η_j^8 ≤ σ`. (`5013504 = 8 · 104448 · 6`.) -/
theorem prun_field_slope_sharp (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1) (hA : ∀ j, 0 < A j)
    (hAm : Monotone A) (hγ : |γ| ≤ 2 * (3 * A 0)) (hω : ∀ z, |transverse ω z| ≤ 1)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ j < k, 5013504 * A j / η j ^ 6 ≤ σ)
    (small : 7 * sharperBase * σ ≤ 1/2) :
    (∀ (i : (cfamily L N k).Label) (s : Config L), ∃ v,
      HasDerivAt (fun z => (pfiber η A γ ω o y L N k z).rows i s) v x ∧
      |v| ≤ σ ^ (cfamily L N k).degree i) ∧
    (∀ (Y : (cfamily L N k).atoms.Label) (s : Config L), ∃ v,
      HasDerivAt (fun z => (pfiber η A γ ω o y L N k z).atomRows Y s) v x ∧
      |v| ≤ σ ^ (cfamily L N k).atoms.degree Y) := by
  have K1 : (1:ℝ) ≤ 104448 := by norm_num
  induction k with
  | zero =>
    refine ⟨fun i s => ⟨0, hasDerivAt_const x (γ * transverse ω (o + ((i : Fin L).val : ℤ))),
      ?_⟩, fun Y _ => Empty.elim Y⟩
    rw [abs_zero]
    exact pow_nonneg hσ0 _
  | succ k ih =>
    obtain ⟨ihr, iha⟩ := ih (fun j hj => hσ j (by omega))
    let F := cfamily L N k
    let X := pfiber η A γ ω o y L N k
    let hi := cut (k+1)
    let u := 3 * A k
    let Q := ((η k)⁻¹)^3
    have u0 : 0 ≤ u := by have := hA k; dsimp [u]; positivity
    have ηk := hη k
    have Q1 : 1 ≤ Q := by
      have := one_le_pow₀ (n := 3) ((one_le_inv₀ ηk).mpr (hη1 k))
      dsimp [Q]; linarith
    have hσk := hσ k (by omega)
    have rate : 8 * 104448 * Q^2 * (2*u) ≤ σ := by
      refine le_of_eq_of_le ?_ hσk
      simp only [Q, u]
      field_simp
      ring
    have base : 8 * (2*u) ≤ σ := by
      have kq := one_le_mul_of_one_le_of_one_le K1 (one_le_pow₀ (n := 2) Q1)
      nlinarith [mul_nonneg (sub_nonneg.mpr kq) u0]
    have hθη : 2 * (2*u) ≤ η k * σ := by
      rw [div_le_iff₀ (pow_pos ηk 6)] at hσk
      have h6 : η k ^ 6 ≤ η k := pow_le_of_le_one ηk.le (hη1 k) (by norm_num)
      have := mul_le_mul_of_nonneg_left h6 hσ0
      have := hA k
      dsimp [u]
      nlinarith
    choose R hR bR using ihr
    choose Atm hAt bA using iha
    let E := conSlope F (bareSlope o y) Atm
    have hG := psnap_good hA γ (setField ω y x) o L N k (η := η)
    have hE : ∀ c s, HasDerivAt (fun z => (X z).con c s) (E c s) x := by
      rintro (_ | Y) s
      · exact (bare_hasDerivAt ω o y s x).congr_of_eventuallyEq (Eventually.of_forall fun z =>
          congrFun (psnap_good hA γ (setField ω y z) o L N k (η := η)).bare s)
      · exact hAt Y s
    -- seed values: the caps of the earlier rotations are at most `A k`
    have vals := prows_value (η := η) (A := A) (θ := 2*u) (setField ω y x) o L N
      (hγ.trans (by have := hAm (Nat.zero_le k); dsimp [u]; linarith)) (fun z => hω z) k
      (fun j hj => by have := hAm hj.le; dsimp [u]; linarith) (fun j _ => hA j)
    have vr := vals.1
    have va := vals.2
    have shellS (q : (shells F hi).Label) (t : Config L) : ∃ v,
        HasDerivAt (fun z => pcappedShell (η k) (A k) F hi (X z) q t) v x ∧
        |v| ≤ (104448 * Q^hi) * σ^(shells F hi).degree q := by
      by_cases live : Live L N k q.1.val
      · apply pcapped_shell_slope_sharp X E x hi q t ηk (hη1 k) (hA k) (by linarith) hθη hE
          (hR _ _) (bR _ _) (vr _ _) (conBound_good hG _ t (fun Y s => va Y s))
        · apply conBound_of_rows
          rintro (_ | Y) s
          · simpa [E,conSlope,conDeg] using (bareSlope_le (L := L) o y s)
          · exact bA Y s
        · intro l r _ _
          have span := live_span L N k q.1.val live
          have card := (card_le_card ((sub_pad _ 1).trans (hG.buffer q.1.val))).trans
            (seg_card_le _ _)
          have mc : ((maskSites (F.flip q.1.val)).card : ℝ) ≤ 3 * (F.degree q.1.val : ℝ) := by
            exact_mod_cast (show (maskSites (F.flip q.1.val)).card ≤ 3 * F.degree q.1.val by
              dsimp [F] at *; omega)
          have rem := pgap_remainder_slope ω o y L N k x hA hAt bA hσ0 small
            (F.flip q.1.val) t l r
          let g := gap (bareSlope o y) (F.flip q.1.val) (reset l r t)
          have g2 : |g| ≤ 2 := by
            unfold g gap
            have h1 := bareSlope_le o y (reset l r t)
            have h2 := bareSlope_le o y (reset l r t + F.flip q.1.val)
            exact (abs_sub _ _).trans (by linarith)
          have tri := abs_sub_abs_le_abs_sub (dw E (F.flip q.1.val) t l r) g
          have m2 : (F.degree q.1.val : ℝ) ≤ (2:ℝ)^F.degree q.1.val :=
            by exact_mod_cast (Nat.lt_two_pow_self).le
          have t1 := one_le_pow₀ (n := F.degree q.1.val) (by norm_num : (1:ℝ) ≤ 2)
          change |dw E (F.flip q.1.val) t l r - g| ≤ _ at rem
          nlinarith [mul_le_mul_of_nonneg_left small
            (show 0 ≤ 4*((maskSites (F.flip q.1.val)).card : ℝ) by positivity)]
      · have zero (z : ℝ) : (X z).rows q.1.val t = 0 := by
          by_contra ne
          exact live ((psnap_live hA γ (setField ω y z) o L N k (η := η)).1 _ ⟨t,ne⟩)
        refine ⟨0, (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => ?_), ?_⟩
        · simp only [pcappedShell,zero,zero_mul]
          exact cap_eq (pow_pos (hA k) _) (by rw [abs_zero]; exact (pow_pos (hA k) _).le)
        · rw [abs_zero]
          have : 0 ≤ Q := by linarith
          positivity
    refine ⟨?_, ?_⟩
    · rintro (i | ⟨j,c⟩) s
      · exact ⟨_, hR i.val s, bR i.val s⟩
      · choose V hV bV using shellS
        have hd := fun q => (cut_pos k).trans (shells_lower F _ hi (clower L N k) q)
        obtain ⟨v,hv,bv⟩ := layer_slope (shells F hi) F.toFamily
          (fun z => pcappedShell (η k) (A k) F hi (X z)) V (fun z => (X z).rows) R
          (fun i => weight (accepted F.toFamily hi i) (j.val+1))
          (fun i => (2*u)^F.degree i) (fun i => σ^F.degree i) x (u := u) (σ := σ)
          (Λ := 104448 * Q^hi) u0 (by linarith)
          (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) hd hV
          (fun q t => pshell_value (hA k) hi (X x) q t (hd q)) bV hR vr bR (j.val+1)
          (fun i => weight_le _ _) c s
        exact ⟨v,hv,key_closure u0 rfl K1 Q1 rate ((cut_pos k).trans (clower L N k _))
          (grade_pos _ _ hd _ c) ((cut_double k).trans (Nat.mul_le_mul_left 2 (clower L N k _)))
          bv⟩
    · rintro (Y | i) s
      · exact ⟨_, hAt Y s, bA Y s⟩
      · exact ⟨_, hR i.val s, bR i.val s⟩

end Run

/-- **The hypotheses of `prun_field_slope_sharp` are satisfiable, with non-constant
profiles.** `η j = 1/2`, `A j = a·(1 + j/(j+1))`, `σ = 1/(14·sharperBase)`,
`a = σ/(2·5013504·2^6)`. -/
theorem prun_field_slope_sharp_witness :
    let σ : ℝ := 1 / (14 * sharperBase)
    let a : ℝ := σ / (2 * 5013504 * 2 ^ 6)
    let η : ℕ → ℝ := fun _ => 1/2
    let A : ℕ → ℝ := fun j => a * (1 + (j : ℝ) / (j + 1))
    (∀ j, 0 < η j) ∧ (∀ j, η j ≤ 1) ∧ (∀ j, 0 < A j) ∧ Monotone A ∧ 0 ≤ σ ∧
      (∀ j, 5013504 * A j / η j ^ 6 ≤ σ) ∧ 7 * sharperBase * σ ≤ 1/2 := by
  intro σ a η A
  have S1 := one_le_sharperBase
  have σ0 : 0 < σ := by dsimp [σ]; positivity
  have a0 : 0 < a := by dsimp [a]; positivity
  have frac (j : ℕ) : 0 ≤ (j : ℝ) / (j + 1) ∧ (j : ℝ) / (j + 1) ≤ 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  refine ⟨fun _ => by norm_num, fun _ => by norm_num [η], fun j => ?_, ?_, σ0.le, fun j => ?_, ?_⟩
  · have := (frac j).1
    dsimp [A]; positivity
  · intro i j hij
    have hi : (0:ℝ) < (i:ℝ) + 1 := by positivity
    have hj : (0:ℝ) < (j:ℝ) + 1 := by positivity
    have hf : (i:ℝ) / (i + 1) ≤ (j:ℝ) / (j + 1) := by
      rw [div_le_div_iff₀ hi hj]
      have : (i:ℝ) ≤ j := by exact_mod_cast hij
      nlinarith
    dsimp [A]
    nlinarith
  · have hA2 : A j ≤ 2 * a := by
      have := (frac j).2
      dsimp [A]; nlinarith
    dsimp [η]
    rw [div_le_iff₀ (by norm_num)]
    have e : 5013504 * (2 * a) = σ * (1/2)^6 := by
      dsimp [a]; field_simp
    nlinarith
  · dsimp [σ]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith

end ImbrieModel.GraphRotation.ConnectorGraded.SlopeSharp
