import imbrie.QUJetCalc
import imbrie.QUPreLine
import imbrie.AFCountInduct

/-! # QUJetOcc · the jet of every occurrence of the prefix run along a pivot line (anchor form)

Round QA (against upstream), goal 12 (`dr`), prefix `QUJet`. Log: `QU_JET_log.md`.

**Setting.** A *pivot line* `ω : ℝ → Disorder` at the site `y₀` (`Pivot`): transverse fields and
bonds constant, the field of `y₀` is the coordinate `t`, every other field constant (the line
`u ↦ ofBox e (update z k₀ u)` of `QUPreAe.PrefDer` is one, `QUJetPref.pivot_ofBox`). The prefix run
is read through the symbolic occurrence run `CrowdedRun.Producer.run` (upstream): its occurrences
are evaluated at every sample (`Producer.run_eval`), and its through-site symbolic inventory
(`AFCountInduct.run_inventory`) holds for every mask and sample.

**The jet of an occurrence** at the point `u₀` of the line, at a configuration `s`:
`jv x s = |row(u₀, s)| + λ |∂_t row(t, s)|_{t = u₀}`.

**The invariant** (`RJ`, `GJ`; `B = |γ| K`, `W x = K⁻¹ B^{deg x} |α_x|`):
* a regular occurrence: `jv x s ≤ min(1, r_x) · W x`, `r_x` the radius of its window box at `u₀`
  (**anchor form**: one factor `r_x` is kept for the next inverse, `r_I ≥ |Γ_anchor|`);
* a generator: `jv g s ≤ B^{deg g} |α_g|`;
and the family `t ↦ x.term (ω t)` is `QUPreLine.Good` (`C¹` rows).

It holds for the leaves (`rj_leaf`, needs only `|Γ| ≤ 1`), scalings and the two parts of a sector
(`rj_of_scale`, `rj_weighted`, `rj_split`), the commutators (`rj_comm`, product rule) and the
inverses (**`gj_inv`**: `|∂ f_δ| ≤ (3C₁ + 2C)/δ²` from `QUJetCalc`, `δ ≥ τ₀ ε^κ` only for windows
containing the pivot, which is hard: `|Γ_{y₀}| ≥ τ₀`; every other window is paired with the factor
`min(1, r_x)` of its own record), provided
`K ≥ C/ε^κ + λ(3C₁ + 2C)/(τ₀ ε^{2κ})` and the symbolic inverse weight is `1` (`d.C = d.n.τ₀`).
No hardness is asked at any site other than the pivot (the collar site of `QUPreAe.collar_not_conditions`
is covered). `rj_run`: every occurrence of every stage satisfies it.

**Consequence** (`sum_run_le`): at every configuration `s`,
`Σ_{x ∈ diagonal of stage k} |∂_t row_x(t, s)|_{u₀} ≤ λ⁻¹ (k + 1) |γ| P_k` with
`P_k = prefixBase d k` (upstream's symbolic constant), as soon as `|γ| K P_k ≤ 1`. Only occurrences
whose visit contains the pivot move (`deriv_eq_zero_of_not_visit`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Set MBL ImbrieModel ImbrieModel.Prefix ImbrieModel.CrowdedRun

namespace QUJetOcc
open ImbrieModel.Birth.Geometry (Ival)
open ImbrieModel.Birth.Stage (Numerics Cutoff)
open ImbrieModel.Birth.Records (AgreeOn)

variable {L : ℕ}

/-! ## 1. Pivot lines -/

/-- A line moving only the field of the site `y₀`, which is the line coordinate. -/
structure Pivot (ω : ℝ → Disorder) (y₀ : ℤ) : Prop where
  line : QUPreLine.Line ω
  only : QUPreLine.OnlyField ω y₀
  at_pivot : ∀ t, field (ω t) y₀ = t

theorem mem_sites {Q : Ival} {y : ℤ} (h : Q.Mem y) : y ∈ Q.sites := Finset.mem_Icc.2 h

theorem abs_transverse_le_radius {Q : Ival} (ω : Disorder) {z : ℤ} (hz : z ∈ Q.sites) :
    |transverse ω z| ≤ Birth.Records.radius Q ω := by
  rw [QUPreLine.radius_eq]
  exact Real.abs_le_sqrt (QUPreLine.sq_le_rad2 Q ω hz)

theorem radius_nonneg (Q : Ival) (ω : Disorder) : 0 ≤ Birth.Records.radius Q ω :=
  Real.sqrt_nonneg _

theorem radius_box_mono (o : ℤ) {I J : Ival} (h : I ≤ J) (ω : Disorder) :
    Birth.Records.radius (Inventory.box o I) ω ≤ Birth.Records.radius (Inventory.box o J) ω := by
  rw [QUPreLine.radius_eq, QUPreLine.radius_eq]
  apply Real.sqrt_le_sqrt
  obtain ⟨h1, h2⟩ := Ival.le_def.1 h
  simp only [Ival.hi] at h2
  unfold QUPreLine.rad2
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      simp only [Ival.sites, Inventory.box, Ival.hi, Finset.mem_Icc] at hz ⊢
      omega
    · intro _ _ _; positivity
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      simp only [Inventory.box, Ival.hi, Finset.mem_Icc] at hz ⊢
      omega
    · intro _ _ _; positivity

theorem box_mem_iff (o : ℤ) (V : Ival) (y : ℤ) : (Inventory.box o V).Mem y ↔ V.Mem (y - o) := by
  simp only [Inventory.box, Ival.Mem, Ival.hi]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

section PivotLemmas
variable {ω : ℝ → Disorder} {y₀ : ℤ}

theorem agree_of_not_mem (hp : Pivot ω y₀) {Q : Ival} (hQ : ¬ Q.Mem y₀) (t : ℝ) :
    AgreeOn Q (ω 0) (ω t) := by
  refine ⟨fun x hx => ⟨?_, (hp.line.tr t x).symm⟩, fun k _ _ => (hp.only.2 t k).symm⟩
  have hne : x ≠ y₀ := fun h => hQ (h ▸ hx)
  exact (hp.only.1 t x hne).symm

/-- **An occurrence whose window box misses the pivot does not move along the line.** -/
theorem term_const (hp : Pivot ω y₀) {d : Setup} {b : Bool} (x : Occ d L b)
    (hx : ¬ (Inventory.box d.o (x.term (ω 0)).visit).Mem y₀) (t : ℝ) :
    x.term (ω t) = x.term (ω 0) :=
  ((x.localAt (ω 0) (ω t)).eq_of_agree (agree_of_not_mem hp hx t)).symm

theorem rad2_pivot (hp : Pivot ω y₀) {Q : Ival} (hQ : Q.Mem y₀) (t : ℝ) :
    QUPreLine.rad2 Q (ω t) = QUPreLine.rad2 Q (ω 0) + t ^ 2 := by
  have h0 : field (ω 0) y₀ = 0 := hp.at_pivot 0
  have hs : ∀ x ∈ Q.sites, field (ω t) x ^ 2 + transverse (ω t) x ^ 2 =
      (field (ω 0) x ^ 2 + transverse (ω 0) x ^ 2) + (if x = y₀ then t ^ 2 else 0) := by
    intro x _
    rw [hp.line.tr t x]
    by_cases hx : x = y₀
    · rw [ite_eq_left hx, hx, hp.at_pivot t, h0]; ring
    · rw [ite_eq_right hx, hp.only.1 t x hx]; ring
  have hb : ∀ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond (ω t) k ^ 2 = bond (ω 0) k ^ 2 :=
    fun k _ => by rw [hp.only.2 t k]
  unfold QUPreLine.rad2
  rw [Finset.sum_congr rfl hs, Finset.sum_congr rfl hb, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ite_eq_left (mem_sites hQ)]
  ring

/-- The pivot slope of the bare energy at the configuration `w`. -/
def σ (y₀ o : ℤ) (w : Config L) : ℝ :=
  ∑ i : Fin L, if o + (i.val : ℤ) = y₀ then spinSign (w i) else 0

theorem abs_σ_le (y₀ o : ℤ) (w : Config L) : |σ y₀ o w| ≤ 1 := by
  unfold σ
  by_cases h : ∃ i : Fin L, o + (i.val : ℤ) = y₀
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left hi]; unfold spinSign; split_ifs <;> simp
    · intro j _ hj
      rw [ite_eq_right]
      intro hj'
      apply hj
      apply Fin.ext
      omega
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (h i))]
    simp

theorem bare_pivot (hp : Pivot ω y₀) (o : ℤ) (w : Config L) (t : ℝ) :
    bareEnergy (ω t) o w = bareEnergy (ω 0) o w + t * σ y₀ o w := by
  have h0 : field (ω 0) y₀ = 0 := hp.at_pivot 0
  have hf : ∀ i : Fin L, field (ω t) (o + (i.val : ℤ)) * spinSign (w i) =
      field (ω 0) (o + (i.val : ℤ)) * spinSign (w i) +
        t * (if o + (i.val : ℤ) = y₀ then spinSign (w i) else 0) := by
    intro i
    by_cases hi : o + (i.val : ℤ) = y₀
    · rw [ite_eq_left hi, hi, hp.at_pivot t, h0]; ring
    · rw [ite_eq_right hi, hp.only.1 t _ hi]; ring
  have hb : ∀ k : Fin (L + 1), bond (ω t) (o + (k.val : ℤ) - 1) = bond (ω 0) (o + (k.val : ℤ) - 1) :=
    fun k => hp.only.2 t _
  unfold bareEnergy σ
  simp only [hf, hb, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem hasDerivAt_gap (hp : Pivot ω y₀) (o : ℤ) (s fl : Config L) (u₀ : ℝ) :
    HasDerivAt (fun t => bareEnergy (ω t) o s - bareEnergy (ω t) o (s + fl))
      (σ y₀ o s - σ y₀ o (s + fl)) u₀ := by
  have e : (fun t => bareEnergy (ω t) o s - bareEnergy (ω t) o (s + fl)) =
      fun t => (bareEnergy (ω 0) o s - bareEnergy (ω 0) o (s + fl)) +
        t * (σ y₀ o s - σ y₀ o (s + fl)) := by
    funext t
    rw [bare_pivot hp o s t, bare_pivot hp o (s + fl) t]
    ring
  rw [e]
  have h1 := ((hasDerivAt_id u₀).mul_const (σ y₀ o s - σ y₀ o (s + fl))).const_add
    (bareEnergy (ω 0) o s - bareEnergy (ω 0) o (s + fl))
  simpa using h1

theorem abs_gap_slope_le (y₀ o : ℤ) (s fl : Config L) : |σ y₀ o s - σ y₀ o (s + fl)| ≤ 2 := by
  have h1 := abs_σ_le y₀ o s
  have h2 := abs_σ_le y₀ o (s + fl)
  calc |σ y₀ o s - σ y₀ o (s + fl)| ≤ |σ y₀ o s| + |σ y₀ o (s + fl)| := abs_sub _ _
    _ ≤ 2 := by linarith

/-- **The window moves at speed at most `ε^κ`** along the pivot line (when it contains the pivot). -/
theorem hasDerivAt_cutoff (hp : Pivot ω y₀) (n : Numerics) (hε : 0 < n.ε) (o : ℤ) (V : Ival)
    (hV : (Inventory.box o V).Mem y₀) (hpos : 0 < QUPreLine.rad2 (Inventory.box o V) (ω 0))
    (u₀ : ℝ) :
    ∃ δ', HasDerivAt (fun t => cutoff n (ω t) o V) δ' u₀ ∧ |δ'| ≤ n.ε ^ n.κpre := by
  set A := QUPreLine.rad2 (Inventory.box o V) (ω 0) with hA_def
  set e := n.ε ^ n.κpre with he_def
  have he : 0 < e := Real.rpow_pos_of_pos hε _
  have hcut : (fun t => cutoff n (ω t) o V) = fun t => Real.sqrt (A + t ^ 2) * e := by
    funext t
    show Birth.Records.radius (Inventory.box o V) (ω t) * _ = _
    rw [QUPreLine.radius_eq, rad2_pivot hp hV t]
  have hA : HasDerivAt (fun t => A + t ^ 2) (2 * u₀) u₀ := by
    simpa using (hasDerivAt_pow 2 u₀).const_add A
  have hApos : 0 < A + u₀ ^ 2 := add_pos_of_pos_of_nonneg hpos (sq_nonneg _)
  have hs := (hA.sqrt hApos.ne').mul_const e
  refine ⟨_, hcut ▸ hs, ?_⟩
  have hsq : 0 < Real.sqrt (A + u₀ ^ 2) := Real.sqrt_pos.2 hApos
  have hab : |u₀| ≤ Real.sqrt (A + u₀ ^ 2) := Real.abs_le_sqrt (by linarith)
  rw [abs_mul, abs_of_pos he, abs_div, abs_mul, abs_two,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt (A + u₀ ^ 2))]
  calc 2 * |u₀| / (2 * Real.sqrt (A + u₀ ^ 2)) * e = |u₀| / Real.sqrt (A + u₀ ^ 2) * e := by
        field_simp
    _ ≤ 1 * e := by gcongr; exact (div_le_one hsq).2 hab
    _ = e := one_mul _

end PivotLemmas

/-! ## 2. Jets of functions of the line -/

/-- The jet `|f(u₀)| + λ|f'(u₀)|`. -/
def jet (f : ℝ → ℝ) (u₀ lam : ℝ) : ℝ := |f u₀| + lam * |deriv f u₀|

theorem jet_nonneg (f : ℝ → ℝ) (u₀ : ℝ) {lam : ℝ} (hl : 0 ≤ lam) : 0 ≤ jet f u₀ lam := by
  unfold jet; positivity

theorem jet_mul {f g : ℝ → ℝ} {u₀ lam : ℝ} (hl : 0 ≤ lam) (hf : DifferentiableAt ℝ f u₀)
    (hg : DifferentiableAt ℝ g u₀) :
    jet (fun t => f t * g t) u₀ lam ≤ jet f u₀ lam * jet g u₀ lam := by
  unfold jet
  rw [deriv_fun_mul hf hg]
  have h1 : |deriv f u₀ * g u₀ + f u₀ * deriv g u₀| ≤
      |deriv f u₀| * |g u₀| + |f u₀| * |deriv g u₀| := by
    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have h2 : 0 ≤ lam * lam * (|deriv f u₀| * |deriv g u₀|) := by positivity
  calc |f u₀ * g u₀| + lam * |deriv f u₀ * g u₀ + f u₀ * deriv g u₀|
      ≤ |f u₀| * |g u₀| + lam * (|deriv f u₀| * |g u₀| + |f u₀| * |deriv g u₀|) := by
        rw [abs_mul]; gcongr
    _ ≤ (|f u₀| + lam * |deriv f u₀|) * (|g u₀| + lam * |deriv g u₀|) := by nlinarith

theorem jet_sub {f g : ℝ → ℝ} {u₀ lam : ℝ} (hl : 0 ≤ lam) (hf : DifferentiableAt ℝ f u₀)
    (hg : DifferentiableAt ℝ g u₀) :
    jet (fun t => f t - g t) u₀ lam ≤ jet f u₀ lam + jet g u₀ lam := by
  unfold jet
  rw [deriv_fun_sub hf hg]
  have h1 := abs_sub (f u₀) (g u₀)
  have h2 := abs_sub (deriv f u₀) (deriv g u₀)
  have h3 := mul_le_mul_of_nonneg_left h2 hl
  linarith

/-! ## 3. The invariant -/

section Jet
variable (d : Setup) (ω : ℝ → Disorder) (μ : ℤ → Bool) (u₀ lam K : ℝ)

/-- The jet of an occurrence at the configuration `s`. -/
def jv {b : Bool} (x : Occ d L b) (s : Config L) : ℝ := jet (fun t => (x.term (ω t)).row s) u₀ lam

/-- `min(1, r_x)`, `r_x` the radius of the window box of `x` at `u₀`. -/
def ρ {b : Bool} (x : Occ d L b) : ℝ :=
  min 1 (Birth.Records.radius (Inventory.box d.o (x.term (ω 0)).visit) (ω u₀))

/-- The weight of a regular occurrence: `K⁻¹ (|γ|K)^{deg} |α|`. -/
def W (x : Occ d L false) : ℝ := K⁻¹ * (|d.γ| * K) ^ (x.term (ω 0)).degree * |x.α|

/-- **The invariant of a regular occurrence.** -/
def RJ (x : Occ d L false) : Prop :=
  QUPreLine.Good ω d.o μ (fun t => x.term (ω t)) ∧
    ∀ s, jv d ω u₀ lam x s ≤ ρ d ω u₀ x * W d ω K x

/-- **The invariant of a generator occurrence.** -/
def GJ (g : Occ d L true) : Prop :=
  QUPreLine.Good ω d.o μ (fun t => g.term (ω t)) ∧
    ∀ s, jv d ω u₀ lam g s ≤ (|d.γ| * K) ^ (g.term (ω 0)).degree * |g.α|

end Jet

/-- **The standing hypotheses** at the point `u₀` of a pivot line. -/
structure Hyp (d : Setup) (ω : ℝ → Disorder) (u₀ lam K : ℝ) (y₀ : ℤ) (C C₁ : ℝ) : Prop where
  piv : Pivot ω y₀
  Γle : ∀ z, |transverse (ω 0) z| ≤ 1
  τpos : 0 < d.n.τ0
  hard : d.n.τ0 ≤ |transverse (ω 0) y₀|
  εpos : 0 < d.n.ε
  e_le : d.n.ε ^ d.n.κpre ≤ 1
  χC : ∀ t, |d.χ.χ t| ≤ C
  χC1 : ∀ t, |deriv d.χ.χ t| ≤ C₁
  lam0 : 0 ≤ lam
  K0 : 0 < K
  hK : C / d.n.ε ^ d.n.κpre + lam * (3 * C₁ + 2 * C) / (d.n.τ0 * (d.n.ε ^ d.n.κpre) ^ 2) ≤ K
  ratio : d.C / d.n.τ0 = 1

section Lemmas
variable {d : Setup} {ω : ℝ → Disorder} {μ : ℤ → Bool} {u₀ lam K : ℝ} {y₀ : ℤ} {C C₁ : ℝ}

theorem jv_nonneg (h : Hyp d ω u₀ lam K y₀ C C₁) {b : Bool} (x : Occ d L b) (s : Config L) :
    0 ≤ jv d ω u₀ lam x s := jet_nonneg _ _ h.lam0

theorem abs_row_le_jv (h : Hyp d ω u₀ lam K y₀ C C₁) {b : Bool} (x : Occ d L b) (s : Config L) :
    |(x.term (ω u₀)).row s| ≤ jv d ω u₀ lam x s := by
  show _ ≤ |(x.term (ω u₀)).row s| + lam * |deriv (fun t => (x.term (ω t)).row s) u₀|
  have := h.lam0
  have : 0 ≤ lam * |deriv (fun t => (x.term (ω t)).row s) u₀| := by positivity
  linarith

theorem ρ_nonneg {b : Bool} (x : Occ d L b) : 0 ≤ ρ d ω u₀ x :=
  le_min zero_le_one (radius_nonneg _ _)

theorem ρ_le_one {b : Bool} (x : Occ d L b) : ρ d ω u₀ x ≤ 1 := min_le_left _ _

theorem ρ_le_radius {b : Bool} (x : Occ d L b) :
    ρ d ω u₀ x ≤ Birth.Records.radius (Inventory.box d.o (x.term (ω 0)).visit) (ω u₀) :=
  min_le_right _ _

theorem W_nonneg (h : Hyp d ω u₀ lam K y₀ C C₁) (x : Occ d L false) : 0 ≤ W d ω K x := by
  unfold W; have := h.K0; positivity

theorem visit_const {b : Bool} (x : Occ d L b) (t : ℝ) :
    (x.term (ω t)).visit = (x.term (ω 0)).visit := (x.localAt (ω t) (ω 0)).visit

theorem flip_const {b : Bool} (x : Occ d L b) (t : ℝ) :
    (x.term (ω t)).flip = (x.term (ω 0)).flip := (x.localAt (ω t) (ω 0)).flip

/-- **Leaves** (`|Γ| ≤ 1`; the leaf's own transverse field is in its window box). -/
theorem rj_leaf (h : Hyp d ω u₀ lam K y₀ C C₁) (i : Fin L) (hm : μ (d.o + (i.val : ℤ)) = true) :
    RJ d ω μ u₀ lam K (Occ.leaf d i) := by
  refine ⟨QUPreLine.good_leaf h.piv.line d.γ d.o i hm, fun s => ?_⟩
  have hrow : ∀ t, ((Occ.leaf d i).term (ω t)).row s = d.γ * transverse (ω 0) (d.o + i.val) :=
    fun t => by
      show d.γ * transverse (ω t) (d.o + i.val) = _
      rw [h.piv.line.tr]
  have hfun : (fun t => ((Occ.leaf d i).term (ω t)).row s) =
      fun _ => d.γ * transverse (ω 0) (d.o + i.val) := funext hrow
  have hj : jv d ω u₀ lam (Occ.leaf d i) s = |d.γ * transverse (ω 0) (d.o + i.val)| := by
    unfold jv jet
    rw [hfun, deriv_const, abs_zero, mul_zero, add_zero]
  rw [hj]
  have hdeg : ((Occ.leaf d i).term (ω 0)).degree = 1 := rfl
  have hα : (Occ.leaf d i).α = 1 := rfl
  unfold W
  rw [hdeg, hα, pow_one, abs_one, mul_one]
  have hK' : K⁻¹ * (|d.γ| * K) = |d.γ| := by field_simp [h.K0.ne']
  rw [hK', abs_mul, mul_comm (ρ d ω u₀ (Occ.leaf d i)) |d.γ|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_min (h.Γle _)
  rw [← h.piv.line.tr u₀]
  apply abs_transverse_le_radius
  show d.o + (i.val : ℤ) ∈ (Inventory.box d.o (Ival.point i.val)).sites
  simp [Inventory.box, Ival.point, Ival.sites, Ival.hi]

/-- **Scalings** (the scaled occurrence has the same visit and degree). -/
theorem rj_of_scale (h : Hyp d ω u₀ lam K y₀ C C₁) {x y : Occ d L false} (c : ℝ)
    (hyx : ∀ t, y.term (ω t) = scale c (x.term (ω t))) (hα : |c| * |x.α| ≤ |y.α|)
    (hx : RJ d ω μ u₀ lam K x) : RJ d ω μ u₀ lam K y := by
  have hfam : (fun t => y.term (ω t)) = fun t => scale c (x.term (ω t)) := funext hyx
  refine ⟨by rw [hfam]; exact QUPreLine.good_scale c hx.1, fun s => ?_⟩
  have hjv : jv d ω u₀ lam y s = |c| * jv d ω u₀ lam x s := by
    have e1 : (fun t => (y.term (ω t)).row s) = fun t => c * (x.term (ω t)).row s :=
      funext fun t => by rw [hyx t]; rfl
    show |(y.term (ω u₀)).row s| + lam * |deriv (fun t => (y.term (ω t)).row s) u₀| =
      |c| * (|(x.term (ω u₀)).row s| + lam * |deriv (fun t => (x.term (ω t)).row s) u₀|)
    rw [e1, deriv_const_mul_field', hyx u₀]
    show |c * (x.term (ω u₀)).row s| + lam * |c * deriv (fun t => (x.term (ω t)).row s) u₀| = _
    rw [abs_mul, abs_mul]
    ring
  have hρ : ρ d ω u₀ y = ρ d ω u₀ x := by unfold ρ; rw [hyx 0]; rfl
  have hdeg : (y.term (ω 0)).degree = (x.term (ω 0)).degree := by rw [hyx 0]; rfl
  rw [hjv, hρ]
  unfold W
  rw [hdeg]
  have hW0 : 0 ≤ K⁻¹ * (|d.γ| * K) ^ (x.term (ω 0)).degree := by have := h.K0; positivity
  have hρ0 := ρ_nonneg (d := d) (ω := ω) (u₀ := u₀) x
  calc |c| * jv d ω u₀ lam x s ≤ |c| * (ρ d ω u₀ x * W d ω K x) :=
        mul_le_mul_of_nonneg_left (hx.2 s) (abs_nonneg c)
    _ = ρ d ω u₀ x * (K⁻¹ * (|d.γ| * K) ^ (x.term (ω 0)).degree * (|c| * |x.α|)) := by
        unfold W; ring
    _ ≤ ρ d ω u₀ x * (K⁻¹ * (|d.γ| * K) ^ (x.term (ω 0)).degree * |y.α|) := by gcongr

theorem rj_weighted (h : Hyp d ω u₀ lam K y₀ C C₁) (c : ℝ) {x : Occ d L false}
    (hx : RJ d ω μ u₀ lam K x) : RJ d ω μ u₀ lam K (Occ.weighted c x) :=
  rj_of_scale h c (fun _ => rfl) (by show |c| * |x.α| ≤ |(|c| * x.α)|; rw [abs_mul, abs_abs]) hx

theorem rj_split (h : Hyp d ω u₀ lam K y₀ C C₁) {x : Occ d L false} (hx : RJ d ω μ u₀ lam K x)
    (off : Bool) (j : ℕ) : RJ d ω μ u₀ lam K (x.split off j) := by
  cases off
  · refine rj_of_scale h (if (x.term (ω 0)).flip = 0 then 1 else 0) (fun t => ?_) ?_ hx
    · show diagonalPart (x.term (ω t)) = _
      unfold diagonalPart
      rw [flip_const x t]
    · show _ ≤ |x.α|
      have : |(if (x.term (ω 0)).flip = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have h0 := abs_nonneg x.α
      nlinarith
  · refine rj_of_scale h (if (x.term (ω 0)).flip = 0 then 0 else 1) (fun t => ?_) ?_ hx
    · show offPart (x.term (ω t)) = _
      unfold offPart
      rw [flip_const x t]
    · show _ ≤ |2 * x.α|
      have : |(if (x.term (ω 0)).flip = 0 then (0 : ℝ) else 1)| ≤ 1 := by split_ifs <;> norm_num
      have h0 := abs_nonneg x.α
      rw [abs_mul, abs_two]
      nlinarith

/-- **Commutators** (product rule; the window box grows, so `min(1, r)` does not decrease). -/
theorem rj_comm (h : Hyp d ω u₀ lam K y₀ C C₁) {g : Occ d L true} {x : Occ d L false}
    (hg : GJ d ω μ u₀ lam K g) (hx : RJ d ω μ u₀ lam K x)
    (hj : Joins (g.term (ω 0)).visit (x.term (ω 0)).visit) (j : ℕ) :
    RJ d ω μ u₀ lam K (g.comm x j) := by
  refine ⟨QUPreLine.good_bracket hg.1 hx.1 hj, fun s => ?_⟩
  set gf := (g.term (ω 0)).flip
  set xf := (x.term (ω 0)).flip
  have hrow : (fun t => ((g.comm x j).term (ω t)).row s) = fun t =>
      (g.term (ω t)).row s * (x.term (ω t)).row (s + gf) -
        (x.term (ω t)).row s * (g.term (ω t)).row (s + xf) := by
    funext t
    show (g.term (ω t)).row s * (x.term (ω t)).row (s + (g.term (ω t)).flip) -
      (x.term (ω t)).row s * (g.term (ω t)).row (s + (x.term (ω t)).flip) = _
    rw [flip_const g t, flip_const x t]
  have dG : ∀ s', DifferentiableAt ℝ (fun t => (g.term (ω t)).row s') u₀ :=
    fun s' => ((hg.1.smooth s').differentiable one_ne_zero) u₀
  have dX : ∀ s', DifferentiableAt ℝ (fun t => (x.term (ω t)).row s') u₀ :=
    fun s' => ((hx.1.smooth s').differentiable one_ne_zero) u₀
  have hl := h.lam0
  have hP := jet_mul (u₀ := u₀) hl (dG s) (dX (s + gf))
  have hQ := jet_mul (u₀ := u₀) hl (dX s) (dG (s + xf))
  have hPQ := jet_sub (u₀ := u₀) hl ((dG s).mul (dX (s + gf))) ((dX s).mul (dG (s + xf)))
  have hjv : jv d ω u₀ lam (g.comm x j) s ≤
      jv d ω u₀ lam g s * jv d ω u₀ lam x (s + gf) + jv d ω u₀ lam x s * jv d ω u₀ lam g (s + xf) := by
    unfold jv
    rw [hrow]
    exact hPQ.trans (add_le_add hP hQ)
  set Wg := (|d.γ| * K) ^ (g.term (ω 0)).degree * |g.α|
  have hWg0 : 0 ≤ Wg := by have := h.K0; positivity
  have hρ0 := ρ_nonneg (d := d) (ω := ω) (u₀ := u₀) x
  have hW0 := W_nonneg h x
  have e1 : jv d ω u₀ lam g s * jv d ω u₀ lam x (s + gf) ≤ Wg * (ρ d ω u₀ x * W d ω K x) :=
    mul_le_mul (hg.2 s) (hx.2 _) (jv_nonneg h _ _) hWg0
  have e2 : jv d ω u₀ lam x s * jv d ω u₀ lam g (s + xf) ≤ (ρ d ω u₀ x * W d ω K x) * Wg :=
    mul_le_mul (hx.2 s) (hg.2 _) (jv_nonneg h _ _) (mul_nonneg hρ0 hW0)
  have hρ : ρ d ω u₀ x ≤ ρ d ω u₀ (g.comm x j) := by
    unfold ρ
    apply min_le_min_left
    exact radius_box_mono d.o (Ival.right_le_hull _ _) _
  have hWc : W d ω K (g.comm x j) = 2 * Wg * W d ω K x := by
    unfold W
    show K⁻¹ * (|d.γ| * K) ^ ((g.term (ω 0)).degree + (x.term (ω 0)).degree) *
      |2 * g.α * x.α| = _
    rw [pow_add, abs_mul, abs_mul, abs_two]
    ring
  rw [hWc]
  calc jv d ω u₀ lam (g.comm x j) s ≤ Wg * (ρ d ω u₀ x * W d ω K x) + ρ d ω u₀ x * W d ω K x * Wg :=
        hjv.trans (add_le_add e1 e2)
    _ = ρ d ω u₀ x * (2 * Wg * W d ω K x) := by ring
    _ ≤ ρ d ω u₀ (g.comm x j) * (2 * Wg * W d ω K x) := by
        apply mul_le_mul_of_nonneg_right hρ; positivity

/-- **Inverses** (the jet of the prefix inverse in anchor form). -/
theorem gj_inv (h : Hyp d ω u₀ lam K y₀ C C₁) {x : Occ d L false} (hx : RJ d ω μ u₀ lam K x)
    (j : ℕ) : GJ d ω μ u₀ lam K (x.inv j) := by
  refine ⟨QUPreLine.good_invert h.piv.line d.χ d.n d.o hx.1, fun s => ?_⟩
  set V := (x.term (ω 0)).visit with hV_def
  set fl := (x.term (ω 0)).flip with hfl_def
  set e := d.n.ε ^ d.n.κpre with he_def
  have he0 : 0 < e := Real.rpow_pos_of_pos h.εpos _
  have hdeg : ((x.inv j).term (ω 0)).degree = (x.term (ω 0)).degree := rfl
  have hα : (x.inv j).α = x.α := by
    show prefixInverseWeight d.C d.n x.α = x.α
    unfold prefixInverseWeight
    rw [h.ratio, one_mul]
  rw [hdeg, hα]
  have hKW : (|d.γ| * K) ^ (x.term (ω 0)).degree * |x.α| = K * W d ω K x := by
    unfold W; field_simp [h.K0.ne']
  rw [hKW]
  set X := fun t => (x.term (ω t)).row s with hX_def
  set F := fun t => d.χ.fδ (cutoff d.n (ω t) d.o V)
    (bareEnergy (ω t) d.o s - bareEnergy (ω t) d.o (s + fl)) with hF_def
  have hrow : (fun t => ((x.inv j).term (ω t)).row s) = fun t => F t * X t := by
    funext t
    show d.χ.fδ (cutoff d.n (ω t) d.o (x.term (ω t)).visit) (gap (ω t) d.o (x.term (ω t)) s) *
      (x.term (ω t)).row s = _
    rw [visit_const x t]
    unfold gap
    rw [flip_const x t]
  have hjx : jv d ω u₀ lam x s ≤ ρ d ω u₀ x * W d ω K x := hx.2 s
  have hjxX : |X u₀| ≤ jv d ω u₀ lam x s := abs_row_le_jv h x s
  have hW0 := W_nonneg h x
  have hρ0 := ρ_nonneg (d := d) (ω := ω) (u₀ := u₀) x
  set r₀ := Birth.Records.radius (Inventory.box d.o V) (ω u₀) with hr₀_def
  have hρr : ρ d ω u₀ x ≤ r₀ := ρ_le_radius x
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (h.χC 0)
  have hC10 : 0 ≤ C₁ := (abs_nonneg _).trans (h.χC1 0)
  have hτ := h.τpos
  have hl := h.lam0
  have hlamterm : 0 ≤ lam * (3 * C₁ + 2 * C) / (d.n.τ0 * e ^ 2) := by positivity
  have hCe : C / e ≤ K := le_trans (le_add_of_nonneg_right hlamterm) h.hK
  have hcut : cutoff d.n (ω u₀) d.o V = r₀ * e := rfl
  by_cases hVy : (Inventory.box d.o V).Mem y₀
  · -- the window contains the pivot: it moves, and it is `≥ τ₀ ε^κ`
    have hΓ : transverse (ω 0) y₀ ^ 2 ≤ QUPreLine.rad2 (Inventory.box d.o V) (ω 0) :=
      QUPreLine.sq_le_rad2 _ _ (mem_sites hVy)
    have hτ2 : 0 < transverse (ω 0) y₀ ^ 2 := by
      have := h.hard
      have : 0 < |transverse (ω 0) y₀| := lt_of_lt_of_le hτ this
      rw [← sq_abs]; positivity
    have hA : 0 < QUPreLine.rad2 (Inventory.box d.o V) (ω 0) := lt_of_lt_of_le hτ2 hΓ
    have hr₀τ : d.n.τ0 ≤ r₀ := by
      have h1 : |transverse (ω u₀) y₀| ≤ r₀ := abs_transverse_le_radius _ (mem_sites hVy)
      rw [h.piv.line.tr u₀] at h1
      exact h.hard.trans h1
    have hr₀ : 0 < r₀ := hτ.trans_le hr₀τ
    have hδ0 : 0 < cutoff d.n (ω u₀) d.o V := by rw [hcut]; exact mul_pos hr₀ he0
    obtain ⟨δ', hδ', hδ'le⟩ := hasDerivAt_cutoff h.piv d.n h.εpos d.o V hVy hA u₀
    have hg := hasDerivAt_gap h.piv d.o s fl u₀
    obtain ⟨F', hF', hF'le⟩ := QUJetCalc.hasDerivAt_fδ_comp d.χ h.χC h.χC1 hδ' hg hδ0
    have hXd : DifferentiableAt ℝ X u₀ := ((hx.1.smooth s).differentiable one_ne_zero) u₀
    have hF0 : |F u₀| ≤ C / cutoff d.n (ω u₀) d.o V := QUJetCalc.abs_fδ_le d.χ h.χC hδ0 _
    -- the gap moves at speed `≤ 2`, the window at speed `≤ ε^κ ≤ 1`
    have hgs := abs_gap_slope_le y₀ d.o s fl
    have hF1 : |F'| * (cutoff d.n (ω u₀) d.o V) ^ 2 ≤ 3 * C₁ + 2 * C := by
      have he1 := h.e_le
      have hδ1 : |δ'| ≤ 1 := hδ'le.trans he1
      calc |F'| * (cutoff d.n (ω u₀) d.o V) ^ 2
          ≤ C₁ * |σ y₀ d.o s - σ y₀ d.o (s + fl)| + C₁ * |δ'| + C * |σ y₀ d.o s - σ y₀ d.o (s + fl)| :=
            hF'le
        _ ≤ C₁ * 2 + C₁ * 1 + C * 2 := by gcongr
        _ = 3 * C₁ + 2 * C := by ring
    have hderiv : deriv (fun t => F t * X t) u₀ = F' * X u₀ + F u₀ * deriv X u₀ :=
      (hF'.fun_mul hXd.hasDerivAt).deriv
    have hjv_eq : jv d ω u₀ lam (x.inv j) s =
        |F u₀ * X u₀| + lam * |F' * X u₀ + F u₀ * deriv X u₀| := by
      unfold jv jet
      rw [hrow, hderiv]
    rw [hjv_eq]
    set J := jv d ω u₀ lam x s
    have hXJ : |X u₀| + lam * |deriv X u₀| = J := rfl
    -- `|F₀X₀| + λ|F'X₀ + F₀X'| ≤ (|F₀| + λ|F'|) J`
    have step1 : |F u₀ * X u₀| + lam * |F' * X u₀ + F u₀ * deriv X u₀| ≤
        (|F u₀| + lam * |F'|) * J := by
      have h1 : |F' * X u₀ + F u₀ * deriv X u₀| ≤ |F'| * |X u₀| + |F u₀| * |deriv X u₀| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      have h2 : 0 ≤ |F u₀| := abs_nonneg _
      have h3 : 0 ≤ |F'| := abs_nonneg _
      have h4 : lam * |F'| * |X u₀| ≤ lam * |F'| * J := by
        apply mul_le_mul_of_nonneg_left hjxX; positivity
      rw [← hXJ]
      calc |F u₀ * X u₀| + lam * |F' * X u₀ + F u₀ * deriv X u₀|
          ≤ |F u₀| * |X u₀| + lam * (|F'| * |X u₀| + |F u₀| * |deriv X u₀|) := by
            rw [abs_mul]; gcongr
        _ = |F u₀| * (|X u₀| + lam * |deriv X u₀|) + lam * |F'| * |X u₀| := by ring
        _ ≤ |F u₀| * (|X u₀| + lam * |deriv X u₀|) + lam * |F'| * (|X u₀| + lam * |deriv X u₀|) := by
            rw [hXJ]; linarith
        _ = (|F u₀| + lam * |F'|) * (|X u₀| + lam * |deriv X u₀|) := by ring
    -- `|F₀| ρ ≤ C/e` and `|F'| ρ ≤ (3C₁ + 2C)/(τ₀ e²)`
    have s3a : |F u₀| * ρ d ω u₀ x ≤ C / e := by
      rw [le_div_iff₀ he0]
      have hFδ : |F u₀| * cutoff d.n (ω u₀) d.o V ≤ C := by
        rw [le_div_iff₀ hδ0] at hF0; exact hF0
      calc |F u₀| * ρ d ω u₀ x * e ≤ |F u₀| * r₀ * e := by gcongr
        _ = |F u₀| * cutoff d.n (ω u₀) d.o V := by rw [hcut]; ring
        _ ≤ C := hFδ
    have s3b : |F'| * ρ d ω u₀ x ≤ (3 * C₁ + 2 * C) / (d.n.τ0 * e ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc |F'| * ρ d ω u₀ x * (d.n.τ0 * e ^ 2) ≤ |F'| * r₀ * (r₀ * e ^ 2) := by
            have : 0 ≤ |F'| := abs_nonneg _
            have : 0 ≤ e ^ 2 := by positivity
            gcongr
        _ = |F'| * (cutoff d.n (ω u₀) d.o V) ^ 2 := by rw [hcut]; ring
        _ ≤ 3 * C₁ + 2 * C := hF1
    have hJ0 : 0 ≤ J := jv_nonneg h x s
    calc |F u₀ * X u₀| + lam * |F' * X u₀ + F u₀ * deriv X u₀| ≤ (|F u₀| + lam * |F'|) * J := step1
      _ ≤ (|F u₀| + lam * |F'|) * (ρ d ω u₀ x * W d ω K x) := by
          apply mul_le_mul_of_nonneg_left hjx; positivity
      _ = (|F u₀| * ρ d ω u₀ x + lam * (|F'| * ρ d ω u₀ x)) * W d ω K x := by ring
      _ ≤ (C / e + lam * ((3 * C₁ + 2 * C) / (d.n.τ0 * e ^ 2))) * W d ω K x := by gcongr
      _ ≤ K * W d ω K x := by
          apply mul_le_mul_of_nonneg_right _ hW0
          rw [← mul_div_assoc]
          exact h.hK
  · -- the window misses the pivot: nothing moves
    have hconst : ∀ t, (x.inv j).term (ω t) = (x.inv j).term (ω 0) :=
      term_const h.piv (x.inv j) hVy
    have hd0 : deriv (fun t => ((x.inv j).term (ω t)).row s) u₀ = 0 := by
      rw [show (fun t => ((x.inv j).term (ω t)).row s) = fun _ => ((x.inv j).term (ω 0)).row s
        from funext fun t => by rw [hconst t]]
      exact deriv_const _ _
    have hrow0 : ((x.inv j).term (ω u₀)).row s = F u₀ * X u₀ := congrFun hrow u₀
    have hjv_eq : jv d ω u₀ lam (x.inv j) s = |F u₀| * |X u₀| := by
      show |((x.inv j).term (ω u₀)).row s| +
        lam * |deriv (fun t => ((x.inv j).term (ω t)).row s) u₀| = _
      rw [hd0, abs_zero, mul_zero, add_zero, hrow0, abs_mul]
    rw [hjv_eq]
    have hKW0 : 0 ≤ K * W d ω K x := mul_nonneg h.K0.le hW0
    by_cases hr : r₀ = 0
    · have hρ0' : ρ d ω u₀ x = 0 := by
        unfold ρ; rw [← hr₀_def, hr]; exact min_eq_right zero_le_one
      have hX0 : |X u₀| ≤ 0 := by
        have := hjxX.trans hjx
        rw [hρ0', zero_mul] at this
        exact this
      have hXz : |X u₀| = 0 := le_antisymm hX0 (abs_nonneg _)
      rw [hXz, mul_zero]
      exact hKW0
    · have hr₀ : 0 < r₀ := lt_of_le_of_ne (radius_nonneg _ _) (Ne.symm hr)
      have hδ0 : 0 < cutoff d.n (ω u₀) d.o V := by rw [hcut]; exact mul_pos hr₀ he0
      have hF0 : |F u₀| ≤ C / cutoff d.n (ω u₀) d.o V := QUJetCalc.abs_fδ_le d.χ h.χC hδ0 _
      have hFδ : |F u₀| * (r₀ * e) ≤ C := by
        rw [le_div_iff₀ hδ0, hcut] at hF0; exact hF0
      have hXr : |X u₀| ≤ r₀ * W d ω K x :=
        (hjxX.trans hjx).trans (mul_le_mul_of_nonneg_right hρr hW0)
      calc |F u₀| * |X u₀| ≤ |F u₀| * (r₀ * W d ω K x) :=
            mul_le_mul_of_nonneg_left hXr (abs_nonneg _)
        _ = (|F u₀| * (r₀ * e)) / e * W d ω K x := by field_simp
        _ ≤ C / e * W d ω K x := by gcongr
        _ ≤ K * W d ω K x := mul_le_mul_of_nonneg_right hCe hW0

/-! ## 4. Every occurrence of the run -/

theorem rj_layer (h : Hyp d ω u₀ lam K y₀ C C₁) (uref : Disorder) (j : ℕ)
    {gs : List (Occ d L true)} {xs : List (Occ d L false)}
    (hgs : ∀ g ∈ gs, GJ d ω μ u₀ lam K g) (hxs : ∀ x ∈ xs, RJ d ω μ u₀ lam K x) (m : ℕ) :
    ∀ y ∈ Producer.layer uref j gs xs m, RJ d ω μ u₀ lam K y := by
  induction m with
  | zero => exact hxs
  | succ m ih =>
    intro y hy
    obtain ⟨g, hg, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    split at hy
    · rename_i hjoin
      rw [List.mem_singleton] at hy
      subst hy
      have hj : Joins (g.term (ω 0)).visit (x.term (ω 0)).visit := by
        rw [(g.localAt (ω 0) uref).visit, (x.localAt (ω 0) uref).visit]
        exact hjoin
      exact rj_comm h (hgs g hg) (ih x hx) hj j
    · simp at hy

theorem rj_correction (h : Hyp d ω u₀ lam K y₀ C C₁) (uref : Disorder) (j : ℕ)
    {gs : List (Occ d L true)} {P T : List (Occ d L false)}
    (hgs : ∀ g ∈ gs, GJ d ω μ u₀ lam K g) (hP : ∀ x ∈ P, RJ d ω μ u₀ lam K x)
    (hT : ∀ x ∈ T, RJ d ω μ u₀ lam K x) (m : ℕ) :
    ∀ y ∈ Producer.correction uref j gs P T m, RJ d ω μ u₀ lam K y := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact rj_weighted h _ (rj_layer h uref j hgs hP (m + 1) x hx)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact rj_weighted h _ (rj_layer h uref j hgs hT (m + 1) x hx)

/-- **Every occurrence of every stage of the run satisfies the invariant.** -/
theorem rj_run (h : Hyp d ω u₀ lam K y₀ C C₁) (uref : Disorder) (N k : ℕ) :
    (∀ x ∈ (Producer.run d μ uref L N k).regular, RJ d ω μ u₀ lam K x) ∧
      (∀ x ∈ (Producer.run d μ uref L N k).diagonal, RJ d ω μ u₀ lam K x) := by
  induction k with
  | zero =>
    refine ⟨fun x hx => ?_, fun x hx => by simp [Producer.run, Producer.first] at hx⟩
    change x ∈ (List.ofFn (Occ.leaf d : Fin L → Occ d L false)).filter (fun x => μ x.anchor) at hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx1
    exact rj_leaf h i hx2
  | succ k ih =>
    obtain ⟨hr, hd⟩ := ih
    set s := Producer.run d μ uref L N k
    have hC : ∀ x ∈ s.regular.filter (fun x => select (k + 1) (x.term uref)),
        RJ d ω μ u₀ lam K x := fun x hx => hr x (List.mem_filter.mp hx).1
    have hKr : ∀ x ∈ s.regular.filter (fun x => !select (k + 1) (x.term uref)),
        RJ d ω μ u₀ lam K x := fun x hx => hr x (List.mem_filter.mp hx).1
    have hD : ∀ x ∈ (Producer.inputs uref (k + 1) s).diagonal, RJ d ω μ u₀ lam K x := by
      intro x hx
      change x ∈ s.diagonal ++ (s.regular.filter (fun x => select (k + 1) (x.term uref))).map
        (fun x => x.split false (k + 1)) at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hd x hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact rj_split h (hC y hy) false (k + 1)
    have hO : ∀ x ∈ (Producer.inputs uref (k + 1) s).off, RJ d ω μ u₀ lam K x := by
      intro x hx
      change x ∈ (s.regular.filter (fun x => select (k + 1) (x.term uref))).map
        (fun x => x.split true (k + 1)) at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact rj_split h (hC y hy) true (k + 1)
    have hG : ∀ g ∈ (Producer.inputs uref (k + 1) s).gs, GJ d ω μ u₀ lam K g := by
      intro g hg
      change g ∈ (Producer.inputs uref (k + 1) s).off.map (fun x => x.inv (k + 1)) at hg
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
      exact gj_inv h (hO y hy) (k + 1)
    have hCar : ∀ x ∈ (Producer.inputs uref (k + 1) s).carry, RJ d ω μ u₀ lam K x := hKr
    have hDC : ∀ x ∈ (Producer.inputs uref (k + 1) s).diagonal ++
        (Producer.inputs uref (k + 1) s).carry, RJ d ω μ u₀ lam K x := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hD x hx
      · exact hCar x hx
    refine ⟨fun x hx => ?_, hD⟩
    change x ∈ (Producer.inputs uref (k + 1) s).carry ++ (List.range N).flatMap
      (Producer.correction uref (k + 1) (Producer.inputs uref (k + 1) s).gs
        (Producer.inputs uref (k + 1) s).off
        ((Producer.inputs uref (k + 1) s).diagonal ++ (Producer.inputs uref (k + 1) s).carry)) at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hCar x hx
    · obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp hx
      exact rj_correction h uref (k + 1) hG hO hDC m x hm

/-! ## 5. The sum of the derivatives over the diagonal list -/

theorem deriv_eq_zero_of_not_visit (h : Hyp d ω u₀ lam K y₀ C C₁) {b : Bool} (x : Occ d L b)
    (hx : ¬ (x.term (ω 0)).visit.Mem (y₀ - d.o)) (s : Config L) :
    deriv (fun t => (x.term (ω t)).row s) u₀ = 0 := by
  have hb : ¬ (Inventory.box d.o (x.term (ω 0)).visit).Mem y₀ := by
    rw [box_mem_iff]; exact hx
  have hc := term_const h.piv x hb
  rw [show (fun t => (x.term (ω t)).row s) = fun _ => (x.term (ω 0)).row s
    from funext fun t => by rw [hc t]]
  exact deriv_const _ _

theorem abs_deriv_le (h : Hyp d ω u₀ lam K y₀ C C₁) (hlam : 0 < lam) {x : Occ d L false}
    (hx : RJ d ω μ u₀ lam K x) (s : Config L) :
    |deriv (fun t => (x.term (ω t)).row s) u₀| ≤
      lam⁻¹ * (if (x.term (ω 0)).visit.Mem (y₀ - d.o) then W d ω K x else 0) := by
  split_ifs with hv
  · have h1 : lam * |deriv (fun t => (x.term (ω t)).row s) u₀| ≤ jv d ω u₀ lam x s := by
      show _ ≤ |(x.term (ω u₀)).row s| + lam * |deriv (fun t => (x.term (ω t)).row s) u₀|
      have := abs_nonneg ((x.term (ω u₀)).row s); linarith
    have h2 : ρ d ω u₀ x * W d ω K x ≤ W d ω K x := by
      have := W_nonneg h x
      have := ρ_le_one (d := d) (ω := ω) (u₀ := u₀) x
      nlinarith
    rw [← div_eq_inv_mul, le_div_iff₀ hlam]
    linarith [hx.2 s]
  · rw [deriv_eq_zero_of_not_visit h x hv, abs_zero, mul_zero]

theorem sum_abs_deriv_le (h : Hyp d ω u₀ lam K y₀ C C₁) (hlam : 0 < lam) (uref : Disorder)
    (k : ℕ) (s : Config L) :
    ∀ xs : List (Occ d L false), (∀ x ∈ xs, RJ d ω μ u₀ lam K x) →
      (∀ x ∈ xs, (x.term uref).degree ≤ k) →
      (xs.map fun x => |deriv (fun t => (x.term (ω t)).row s) u₀|).sum ≤
        lam⁻¹ * K⁻¹ * ∑ m ∈ Finset.range (k + 1),
          (|d.γ| * K) ^ m * AFCount.symbolicMass xs uref m (y₀ - d.o) := by
  intro xs
  induction xs with
  | nil => intro _ _; simp [AFCount.symbolicMass, Inventory.tally]
  | cons x xs ih =>
    intro hrj hdeg
    have hx := abs_deriv_le h hlam (hrj x List.mem_cons_self) s
    have hrest := ih (fun y hy => hrj y (List.mem_cons_of_mem x hy))
      (fun y hy => hdeg y (List.mem_cons_of_mem x hy))
    have hcons : ∀ m, AFCount.symbolicMass (x :: xs) uref m (y₀ - d.o) =
        (if (x.term uref).degree = m ∧ (x.term uref).visit.Mem (y₀ - d.o) then |x.α| else 0) +
          AFCount.symbolicMass xs uref m (y₀ - d.o) := fun m => rfl
    have hdx : (x.term uref).degree = (x.term (ω 0)).degree := (x.localAt uref (ω 0)).degree
    have hvx : (x.term uref).visit = (x.term (ω 0)).visit := (x.localAt uref (ω 0)).visit
    have hk : (x.term (ω 0)).degree ∈ Finset.range (k + 1) := by
      rw [Finset.mem_range]; have := hdeg x List.mem_cons_self; omega
    have hsum : ∑ m ∈ Finset.range (k + 1), (|d.γ| * K) ^ m *
        (if (x.term uref).degree = m ∧ (x.term uref).visit.Mem (y₀ - d.o) then |x.α| else 0) =
        if (x.term (ω 0)).visit.Mem (y₀ - d.o) then
          (|d.γ| * K) ^ (x.term (ω 0)).degree * |x.α| else 0 := by
      rw [hdx, hvx]
      by_cases hv : (x.term (ω 0)).visit.Mem (y₀ - d.o)
      · simp only [hv, and_true, ite_true, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq (Finset.range (k + 1)) ((x.term (ω 0)).degree), ite_eq_left hk]
      · simp [hv]
    simp only [List.map_cons, List.sum_cons]
    simp_rw [hcons, mul_add, Finset.sum_add_distrib, hsum]
    have hWx : W d ω K x = K⁻¹ * ((|d.γ| * K) ^ (x.term (ω 0)).degree * |x.α|) := by
      unfold W; ring
    have e1 : lam⁻¹ * (if (x.term (ω 0)).visit.Mem (y₀ - d.o) then W d ω K x else 0) =
        lam⁻¹ * K⁻¹ * (if (x.term (ω 0)).visit.Mem (y₀ - d.o) then
          (|d.γ| * K) ^ (x.term (ω 0)).degree * |x.α| else 0) := by
      split_ifs <;> simp [hWx]; ring
    rw [e1] at hx
    linarith

/-- **The derivative bound for the whole diagonal list of a stage**:
`Σ_x |∂_t row_x(t, s)|_{u₀} ≤ λ⁻¹ (k + 1) |γ| P_k` when `|γ| K P_k ≤ 1`. -/
theorem sum_run_le (h : Hyp d ω u₀ lam K y₀ C C₁) (hlam : 0 < lam) (uref : Disorder) (N k : ℕ)
    (hBP : |d.γ| * K * AFCountInduct.prefixBase d k ≤ 1) (s : Config L) :
    ((Producer.run d μ uref L N k).diagonal.map
        fun x => |deriv (fun t => (x.term (ω t)).row s) u₀|).sum ≤
      lam⁻¹ * ((k + 1) * (|d.γ| * AFCountInduct.prefixBase d k)) := by
  set Pd := (Producer.run d μ uref L N k).diagonal
  have hrj := (rj_run (L := L) (μ := μ) h uref N k).2
  have hdeg : ∀ x ∈ Pd, (x.term uref).degree ≤ k := by
    intro x hx
    obtain ⟨ed, -⟩ := Producer.run_eval d μ uref uref L N k
    have hmem : x.term uref ∈ (Prefix.run d.χ d.n N μ d.γ uref d.o L k).diagonal := by
      rw [← ed]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
    exact (Prefix.run_diagonal d.χ d.n N μ d.γ uref d.o L k _ hmem).2
  have h1 := sum_abs_deriv_le (μ := μ) h hlam uref k s Pd hrj hdeg
  set P := AFCountInduct.prefixBase d k
  have hP0 : 0 < P := AFCountInduct.prefixBase_pos d k
  have hK0 := h.K0
  have hterm : ∀ m ∈ Finset.range (k + 1),
      (|d.γ| * K) ^ m * AFCount.symbolicMass Pd uref m (y₀ - d.o) ≤ |d.γ| * K * P := by
    intro m _
    have hBP0 : 0 ≤ |d.γ| * K * P := by positivity
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [AFCountLocal.symbolic_zero, mul_zero]
      exact hBP0
    · have hs := ((AFCountInduct.run_inventory d μ uref L N k) (y₀ - d.o) m).2
      calc (|d.γ| * K) ^ m * AFCount.symbolicMass Pd uref m (y₀ - d.o)
          ≤ (|d.γ| * K) ^ m * P ^ m := by
            apply mul_le_mul_of_nonneg_left hs; positivity
        _ = (|d.γ| * K * P) ^ m := by ring
        _ ≤ |d.γ| * K * P := pow_le_of_le_one hBP0 hBP (Nat.pos_iff_ne_zero.mp hm)
  have h2 := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hli : 0 ≤ lam⁻¹ * K⁻¹ := by have := hlam; positivity
  calc _ ≤ lam⁻¹ * K⁻¹ * ∑ m ∈ Finset.range (k + 1),
          (|d.γ| * K) ^ m * AFCount.symbolicMass Pd uref m (y₀ - d.o) := h1
    _ ≤ lam⁻¹ * K⁻¹ * (((k + 1 : ℕ) : ℝ) * (|d.γ| * K * P)) := mul_le_mul_of_nonneg_left h2 hli
    _ = lam⁻¹ * ((k + 1) * (|d.γ| * P)) := by
        push_cast
        field_simp

end Lemmas

end QUJetOcc
