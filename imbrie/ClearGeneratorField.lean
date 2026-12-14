import imbrie.ScaleWindow
import imbrie.ext.bounded_mbl.RatioOperator

/-! # Field secants of the generator with installed denominators -/

open MBL Matrix BoundedMBL
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace ImbrieModel.Multiscale

variable {L : ℕ}

/-- Scalar quotient secant from the bounded_mbl contracted-field estimate. -/
private theorem quotient {v v' : ℂ} {d d' g q : ℝ} (hq : 0≤q)
    (hg : 0<g) (lower : g≤|d|) (pass : ‖v'‖≤q*|d'|) :
    g*‖((d⁻¹:ℝ):ℂ)*v-((d'⁻¹:ℝ):ℂ)*v'‖ ≤ ‖v-v'‖+q*|d-d'| := by
  have nz : d≠0 := abs_pos.mp (hg.trans_le lower)
  let a := ((d⁻¹:ℝ):ℂ)*v
  let b := ((d'⁻¹:ℝ):ℂ)*v'
  have first : (d:ℂ)*a=v := by dsimp [a]; push_cast; field_simp [show (d:ℂ)≠0 by exact_mod_cast nz]
  have second : (d':ℂ)*b=v' := by
    by_cases zero : d'=0
    · have z := norm_le_zero_iff.mp (by simpa [zero] using pass)
      simp [zero,z]
    · dsimp [b]; push_cast; field_simp [show (d':ℂ)≠0 by exact_mod_cast zero]
  have small : ‖b‖≤q := by
    by_cases zero : d'=0
    · simpa [b,zero] using hq
    · rw [show ‖b‖=‖v'‖/|d'| by simp [b,div_eq_inv_mul]]
      exact (div_le_iff₀ (abs_pos.mpr zero)).mpr pass
  have iden : (d:ℂ)*(a-b)=(v-v')-((d-d':ℝ):ℂ)*b := by
    push_cast
    rw [mul_sub,first,sub_mul,second]
    ring
  calc
    _ ≤ |d| *‖a-b‖ := mul_le_mul_of_nonneg_right lower (norm_nonneg _)
    _ = ‖(d:ℂ)*(a-b)‖ := by simp
    _ ≤ _ := by
      rw [iden]
      apply (norm_sub_le ..).trans (add_le_add le_rfl _)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm q]
      exact mul_le_mul_of_nonneg_left small (abs_nonneg (d-d'))

theorem bare_field_sub (ω : Disorder) (o : ℤ) (s : Config L) (i : Fin L) (u v : ℝ) :
    bareEnergy (vary ω (o + (i.val : ℤ)) u) o s -
      bareEnergy (vary ω (o + (i.val : ℤ)) v) o s = (u-v)*spinSign (s i) := by
  simp only [bareEnergy, vary, bond, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, field]
  rw [Finset.sum_eq_single i]
  · simp [sub_mul]
  · intro j _ h
    have ne : o + (j.val : ℤ) ≠ o + (i.val : ℤ) := by
      intro eq
      apply h
      exact Fin.ext (by exact_mod_cast add_left_cancel eq)
    simp [Function.update_of_ne ne]
  · simp

/-- The installed gap changes by at most the bare slope plus the correction
slope on the two clear ends of a resampling fiber. -/
theorem GapResponse.upper_secant {o : ℤ} {paid : Disorder → BoundedMBL.Multiscale.Hulls L}
    {energy : Disorder → Config L → ℝ} {η : ℝ} (response : GapResponse o paid energy η)
    (ω : Disorder) (s z : Config L) (i : Fin L) (flip_i : s i ≠ z i) (u v : ℝ)
    (hu : Clear (paid (vary ω (o + (i.val : ℤ)) u)) i)
    (hv : Clear (paid (vary ω (o + (i.val : ℤ)) v)) i) :
    let f := vary ω (o + (i.val : ℤ))
    |(energy (f u) s - energy (f u) z) - (energy (f v) s - energy (f v) z)| ≤
      (2+η)*|u-v| := by
  intro f
  let G (x : ℝ) := energy (f x) s - energy (f x) z
  let B (x : ℝ) := bareEnergy (f x) o s - bareEnergy (f x) o z
  have corr : |(G u - B u) - (G v - B v)| ≤ η * |u-v| :=
    response ω s z i flip_i u v hu hv
  have sign : |spinSign (s i) - spinSign (z i)| = 2 := by
    revert flip_i
    generalize s i = a
    generalize z i = b
    fin_cases a <;> fin_cases b <;> norm_num [spinSign]
  have bare : |B u - B v| = 2 * |u-v| := by
    have eq : B u - B v = (u-v)*(spinSign (s i) - spinSign (z i)) := by
      dsimp only [B, f]
      rw [mul_sub]
      linarith only [bare_field_sub ω o s i u v,bare_field_sub ω o z i u v]
    rw [eq, abs_mul, sign, mul_comm]
  change |G u - G v| ≤ _
  rw [show G u-G v = (B u-B v)+((G u-B u)-(G v-B v)) by ring]
  exact (abs_add_le ..).trans ((add_le_add bare.le corr).trans_eq (by ring))

/-- The flipped-site response controls corrections for all pairs. If a pair
agrees at the varied site, route it through a label with the opposite spin. -/
theorem GapResponse.correction_secant_all {o : ℤ} {paid : Disorder → BoundedMBL.Multiscale.Hulls L}
    {energy : Disorder → Config L → ℝ} {η : ℝ} (response : GapResponse o paid energy η)
    (hn : 0 ≤ η) (ω : Disorder) (s z : Config L) (i : Fin L) (u v : ℝ)
    (hu : Clear (paid (vary ω (o + (i.val : ℤ)) u)) i)
    (hv : Clear (paid (vary ω (o + (i.val : ℤ)) v)) i) :
    let f := vary ω (o + (i.val : ℤ))
    let C (q : Config L) := (energy (f u) q - bareEnergy (f u) o q) -
      (energy (f v) q - bareEnergy (f v) o q)
    |C s-C z| ≤ (2*η)*|u-v| := by
  intro f C
  have move (q r : Config L) (opposite : q i ≠ r i) : |C q-C r| ≤ η*|u-v| := by
    have h := response ω q r i opposite u v hu hv
    dsimp only at h
    convert h using 2
    dsimp only [C,f]
    ring
  by_cases different : s i ≠ z i
  · exact (move s z different).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have same : s i = z i := not_ne_iff.mp different
  let w := flip s i
  have other : s i ≠ w i := by
    dsimp [w]
    rw [flip_same]
    generalize s i = a
    fin_cases a <;> decide
  rw [show C s-C z = (C s-C w)+(C w-C z) by ring]
  exact (abs_add_le _ _).trans
    ((add_le_add (move s w other) (move w z (same ▸ other.symm))).trans_eq (by ring))

/-- The bound for the complete gap is uniform in the pair of row labels,
including pairs that agree at the varied spin. -/
theorem GapResponse.upper_secant_all {o : ℤ} {paid : Disorder → BoundedMBL.Multiscale.Hulls L}
    {energy : Disorder → Config L → ℝ} {η : ℝ} (response : GapResponse o paid energy η)
    (hn : 0 ≤ η) (small : η ≤ 2) (ω : Disorder) (s z : Config L) (i : Fin L) (u v : ℝ)
    (hu : Clear (paid (vary ω (o + (i.val : ℤ)) u)) i)
    (hv : Clear (paid (vary ω (o + (i.val : ℤ)) v)) i) :
    let f := vary ω (o + (i.val : ℤ))
    |(energy (f u) s - energy (f u) z) - (energy (f v) s - energy (f v) z)| ≤
      (2+η)*|u-v| := by
  intro f
  by_cases different : s i ≠ z i
  · exact response.upper_secant ω s z i different u v hu hv
  have same : s i = z i := not_ne_iff.mp different
  let C (q : Config L) := (energy (f u) q - bareEnergy (f u) o q) -
    (energy (f v) q - bareEnergy (f v) o q)
  have bare := bare_field_sub ω o s i u v
  have bare' := bare_field_sub ω o z i u v
  rw [same] at bare
  have eq : (energy (f u) s-energy (f u) z)-(energy (f v) s-energy (f v) z) = C s-C z := by
    dsimp only [C,f]
    linarith only [bare,bare']
  rw [eq]
  exact (response.correction_secant_all hn ω s z i u v hu hv).trans
    (by linarith only [mul_le_mul_of_nonneg_right small (abs_nonneg (u-v))])

/-- Quotient response with arbitrary installed energies and arbitrary
endpoints, where the two-point gap variation is supplied on the tested row.
Only the first endpoint needs the floor. -/
theorem swGenerator_entry_secant (E F : Config L → ℝ) (V W : Op L)
    (s z : Config L) {g ρ a b Δ : ℝ} (hg : 0 < g) (hρ : 0 ≤ ρ)
    (floor : g ≤ |E s-E z|)
    (ratio : ‖W s z‖ ≤ ρ*|F s-F z|)
    (amplitude : ‖V s z-W s z‖ ≤ a*Δ)
    (gap : |(E s-E z)-(F s-F z)| ≤ b*Δ) :
    g*‖swGenerator E V s z - swGenerator F W s z‖ ≤ (a+ρ*b)*Δ := by
  have estimate := quotient (v := V s z) hρ hg floor ratio
  simp only [swGenerator, Matrix.of_apply]
  exact estimate.trans ((add_le_add amplitude (mul_le_mul_of_nonneg_left gap hρ)).trans_eq (by ring))

/-- Actual generator entry on an attained scale, resampling a clear site. The trial must supply the numerator's two-endpoint response. -/
theorem ScaleClass.clear_generator_entry_secant {P γ t} {p : Prices t} {o k}
    (x : ScaleClass P γ t p o L k) (V : Disorder → Op L)
    (ω : Disorder) (s z : Config L) (i : Fin L) (u v : ℝ)
    {g ρ a : ℝ} (hg : 0 < g) (hρ : 0 ≤ ρ) :
    let X := vary ω (o + (i.val : ℤ)) u
    let Y := vary ω (o + (i.val : ℤ)) v
    Clear (x.paid X) i → Clear (x.paid Y) i →
    g ≤ |x.energy X s-x.energy X z| →
    ‖V Y s z‖ ≤ ρ*|x.energy Y s-x.energy Y z| →
    ‖V X s z-V Y s z‖ ≤ a*|u-v| →
    g*‖swGenerator (x.energy X) (V X) s z-swGenerator (x.energy Y) (V Y) s z‖ ≤
      (a+ρ*(2+p.slope k))*|u-v| := by
  intro X Y hu hv floor pass amp
  exact swGenerator_entry_secant (x.energy X) (x.energy Y) (V X) (V Y) s z hg hρ
    floor pass amp (x.response.upper_secant_all (p.slope_nn k) (by linarith [p.slope_small k]) ω s z i u v hu hv)

private theorem exp_gain (t : ℝ) (k : ℕ) {a b : ℝ} (ht : 0 ≤ t) (hab : b ≤ a) :
    Real.exp (-a*t*k) ≤ Real.exp (-b*t*k) := by
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab ht) (Nat.cast_nonneg (α:=ℝ) k)]

/-- When the amplitude and passing ratio carry more powers of the disorder
than the gap floor costs, their field secant still gains a power at scale
`k`. This uses the installed response at that scale. -/
theorem ScaleClass.clear_generator_entry_graded {P γ t} {p : Prices t} {o k}
    (x : ScaleClass P γ t p o L k) (V : Disorder → Op L)
    (ω : Disorder) (s z : Config L) (i : Fin L) (u v : ℝ)
    (aRate ratioRate floorRate gain : ℝ) (ht : 0 ≤ t) (_hgain : 0 < gain)
    (ampRate : floorRate+gain ≤ aRate) (passRate : floorRate+gain ≤ ratioRate) :
    let X := vary ω (o + (i.val : ℤ)) u
    let Y := vary ω (o + (i.val : ℤ)) v
    Clear (x.paid X) i → Clear (x.paid Y) i →
    Real.exp (-floorRate*t*k) ≤ |x.energy X s-x.energy X z| →
    ‖V Y s z‖ ≤ Real.exp (-ratioRate*t*k)*|x.energy Y s-x.energy Y z| →
    ‖V X s z-V Y s z‖ ≤ Real.exp (-aRate*t*k)*|u-v| →
    ‖swGenerator (x.energy X) (V X) s z-swGenerator (x.energy Y) (V Y) s z‖ ≤
      4*Real.exp (-gain*t*k)*|u-v| := by
  intro X Y cu cv floor pass amp
  let g := Real.exp (-floorRate*t*k)
  let q := Real.exp (-gain*t*k)
  have hg : 0 < g := Real.exp_pos _
  have a : Real.exp (-aRate*t*k) ≤ g*q := (exp_gain t k ht ampRate).trans_eq (by
    dsimp [g,q]
    rw [← Real.exp_add]
    congr 1
    ring)
  have r : Real.exp (-ratioRate*t*k) ≤ g*q := (exp_gain t k ht passRate).trans_eq (by
    dsimp [g,q]
    rw [← Real.exp_add]
    congr 1
    ring)
  have s₁ : 2+p.slope k ≤ 3 := by linarith [p.slope_small k]
  have s₀ : 0 ≤ 2+p.slope k := by linarith [p.slope_nn k]
  have sec := x.clear_generator_entry_secant V ω s z i u v hg (Real.exp_pos _).le
    cu cv floor pass amp
  apply le_of_mul_le_mul_left _ hg
  exact sec.trans ((mul_le_mul_of_nonneg_right
    (add_le_add a (mul_le_mul r s₁ s₀ (by dsimp [g,q]; positivity))) (abs_nonneg _)).trans_eq (by ring))

/-- On a common sparse trial, the entrywise secants combine to an
operator-norm secant. The row-size cost depends only on the specified
menu of possible transitions. -/
theorem swGenerator_sparse_secant (E F : Config L → ℝ) (V W : Op L)
    (hV : V.IsHermitian) (hW : W.IsHermitian) (menu : Config L → Finset (Config L))
    (m : ℕ) (size : ∀ s, (menu s).card ≤ m)
    (outside : ∀ s z, z ∉ menu s → V s z = 0 ∧ W s z = 0)
    {g ρ a b Δ : ℝ} (hg : 0 < g) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hΔ : 0 ≤ Δ)
    (floor : ∀ s z, z ∈ menu s → g ≤ |E s-E z|)
    (ratio : ∀ s z, z ∈ menu s → ‖W s z‖ ≤ ρ*|F s-F z|)
    (amplitude : ∀ s z, z ∈ menu s → ‖V s z-W s z‖ ≤ a*Δ)
    (gap : ∀ s z, z ∈ menu s → |(E s-E z)-(F s-F z)| ≤ b*Δ) :
    ‖swGenerator E V-swGenerator F W‖ ≤ m*((a+ρ*b)*Δ/g) := by
  classical
  let A := swGenerator E V-swGenerator F W
  let c := (a+ρ*b)*Δ/g
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have skew : star A = -A := by
    simp only [A, star_sub, swGenerator_skew E hV, swGenerator_skew F hW]
    abel
  have symm (s z : Config L) : ‖A s z‖ = ‖A z s‖ := by
    have h := congrFun (congrFun skew s) z
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.neg_apply] at h
    simpa only [norm_star, norm_neg] using (congrArg norm h).symm
  apply norm_of_weighted_ratio_rows A (fun _ => 1) (by simp) (by positivity) symm
  intro s
  simp only [mul_one]
  have cut : (∑ z, ‖A s z‖) = ∑ z ∈ menu s, ‖A s z‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ out
    obtain ⟨h₁,h₂⟩ := outside s z out
    simp [A, swGenerator, h₁,h₂]
  rw [cut]
  calc
    _ ≤ ∑ _z ∈ menu s, c := by
      apply Finset.sum_le_sum
      intro z mem
      apply (le_div_iff₀ hg).mpr
      have sec := swGenerator_entry_secant E F V W s z hg hρ
        (floor s z mem) (ratio s z mem) (amplitude s z mem) (gap s z mem)
      simpa only [A, Matrix.sub_apply, mul_comm g] using sec
    _ = ((menu s).card:ℝ)*c := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast size s) hc

/-- An actual common clear trial inherits the sparse generator secant from
the installed gap response and an operator-norm response for its numerator. -/
theorem ScaleClass.clear_generator_sparse_secant {P γ t} {p : Prices t} {o k}
    (x : ScaleClass P γ t p o L k) (V : Disorder → Op L)
    (ω : Disorder) (i : Fin L) (u v : ℝ) (menu : Config L → Finset (Config L))
    (m : ℕ) (size : ∀ s, (menu s).card ≤ m)
    {g ρ a : ℝ} (hg : 0 < g) (hρ : 0 ≤ ρ) (ha : 0 ≤ a) :
    let X := vary ω (o + (i.val : ℤ)) u
    let Y := vary ω (o + (i.val : ℤ)) v
    Clear (x.paid X) i → Clear (x.paid Y) i →
    (V X).IsHermitian → (V Y).IsHermitian →
    (∀ s z, z ∉ menu s → V X s z = 0 ∧ V Y s z = 0) →
    (∀ s z, z ∈ menu s → g ≤ |x.energy X s-x.energy X z|) →
    (∀ s z, z ∈ menu s → ‖V Y s z‖ ≤ ρ*|x.energy Y s-x.energy Y z|) →
    ‖V X - V Y‖ ≤ a*|u-v| →
    ‖swGenerator (x.energy X) (V X)-swGenerator (x.energy Y) (V Y)‖ ≤
      m*((a+ρ*(2+p.slope k))*|u-v|/g) := by
  intro X Y hu hv hX hY out floor ratio amp
  have hn := p.slope_nn k
  have small : p.slope k ≤ 2 := by linarith [p.slope_small k]
  refine swGenerator_sparse_secant (x.energy X) (x.energy Y) (V X) (V Y) hX hY
    menu m size out hg hρ ha (by positivity) (abs_nonneg _) floor ratio ?_ ?_
  · intro s z _
    simpa only [Matrix.sub_apply] using (entry_le_norm (V X - V Y) s z).trans amp
  · intro s z _
    exact x.response.upper_secant_all hn small ω s z i u v hu hv

/-- A hard acceptance mask multiplies the generator by zero or one. -/
def maskedGenerator (active : Bool) (e : Config L → ℝ) (V : Op L) : Op L :=
  if active then swGenerator e V else 0

/-- On the common passing or common rejected branch, a hard mask preserves
the graded secant. The hypotheses about the passing branch are conditional. -/
theorem ScaleClass.masked_generator_entry_graded {P γ t} {p : Prices t} {o k}
    (x : ScaleClass P γ t p o L k) (V : Disorder → Op L) (active : Disorder → Bool)
    (ω : Disorder) (s z : Config L) (i : Fin L) (u v : ℝ)
    (aRate ratioRate floorRate gain : ℝ) (ht : 0 ≤ t) (hgain : 0 < gain)
    (ampRate : floorRate+gain ≤ aRate) (passRate : floorRate+gain ≤ ratioRate) :
    let X := vary ω (o + (i.val : ℤ)) u
    let Y := vary ω (o + (i.val : ℤ)) v
    Clear (x.paid X) i → Clear (x.paid Y) i → active X = active Y →
    (active X = true → Real.exp (-floorRate*t*k) ≤ |x.energy X s-x.energy X z|) →
    (active Y = true → ‖V Y s z‖ ≤ Real.exp (-ratioRate*t*k)*|x.energy Y s-x.energy Y z|) →
    (active X = true → ‖V X s z-V Y s z‖ ≤ Real.exp (-aRate*t*k)*|u-v|) →
    ‖maskedGenerator (active X) (x.energy X) (V X) s z-
      maskedGenerator (active Y) (x.energy Y) (V Y) s z‖ ≤ 4*Real.exp (-gain*t*k)*|u-v| := by
  intro X Y cu cv same floor ratio amp
  cases h : active X with
  | false =>
    have h' : active Y = false := same.symm.trans h
    simp [maskedGenerator, h']
    positivity
  | true =>
    have h' : active Y = true := same.symm.trans h
    simpa [maskedGenerator, h,h'] using
      x.clear_generator_entry_graded V ω s z i u v aRate ratioRate floorRate gain ht hgain
        ampRate passRate cu cv (floor h) (ratio h') (amp h)

private theorem swGenerator_entry_le_ratio (e : Config L → ℝ) (V : Op L) (s z : Config L)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (pass : ‖V s z‖ ≤ ρ*|e s-e z|) :
    ‖swGenerator e V s z‖ ≤ ρ := by
  simp only [swGenerator, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  by_cases h : e s-e z = 0
  · simp [h,hρ]
  · rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (abs_pos.mpr h)).mpr pass

/-- At a mask crossing there may be a jump of the size of the passing
ratio, even if the field values are arbitrarily close. The crossing estimate
charges that jump separately from the same-branch secant. -/
theorem maskedGenerator_entry_jump (E F : Config L → ℝ) (V W : Op L) (s z : Config L)
    (left right : Bool) (cross : left ≠ right) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ratioV : left = true → ‖V s z‖ ≤ ρ*|E s-E z|)
    (ratioW : right = true → ‖W s z‖ ≤ ρ*|F s-F z|) :
    ‖maskedGenerator left E V s z-maskedGenerator right F W s z‖ ≤ ρ := by
  cases left <;> cases right
  · exact (cross rfl).elim
  · simpa [maskedGenerator] using swGenerator_entry_le_ratio F W s z hρ (ratioW rfl)
  · simpa [maskedGenerator] using swGenerator_entry_le_ratio E V s z hρ (ratioV rfl)
  · exact (cross rfl).elim

end ImbrieModel.Multiscale
