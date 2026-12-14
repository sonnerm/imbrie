import imbrie.GraphFloorResponse

/-! # Longitudinal response through a generator attachment

A mass accounts for absolute BCH coefficients and class sums. The value
and derivative have different powers of the bare parameter. Their two-power
difference pays for differentiating the numerator inside a generator.
-/

noncomputable section
namespace ImbrieModel.GraphFloorResponse

/-- Bounds along one longitudinal fiber, uniform in its coordinate. -/
structure Response (ε L : ℝ) (n : ℕ) (w : ℝ) (f : ℝ → ℝ) : Prop where
  mass_nonneg : 0 ≤ w
  smooth : ContDiff ℝ 1 f
  value : ∀ x, |f x| ≤ w * ε^(19*n)
  field : ∀ x, |deriv f x| ≤ L*w * ε^(17*n)

theorem Response.seed {ε L a : ℝ} (he : 0 ≤ ε) (hL : 0 ≤ L) (ha : |a| ≤ ε^19) :
    Response ε L 1 1 (fun _ => a) where
  mass_nonneg := zero_le_one
  smooth := contDiff_const
  value _ := by simpa using ha
  field _ := by simp; positivity

/-- Sums at the same degree are formed before testing a class amplitude. -/
theorem Response.add {ε L w v : ℝ} {n : ℕ} {f g : ℝ → ℝ}
    (hf : Response ε L n w f) (hg : Response ε L n v g) :
    Response ε L n (w+v) (fun x => f x + g x) where
  mass_nonneg := add_nonneg hf.mass_nonneg hg.mass_nonneg
  smooth := hf.smooth.add hg.smooth
  value x := (abs_add_le _ _).trans ((add_le_add (hf.value x) (hg.value x)).trans_eq (by ring))
  field x := by
    rw [deriv_fun_add (hf.smooth.differentiable (by norm_num) x)
      (hg.smooth.differentiable (by norm_num) x)]
    exact (abs_add_le _ _).trans ((add_le_add (hf.field x) (hg.field x)).trans_eq (by ring))

theorem Response.scale {ε L w : ℝ} {n : ℕ} {f : ℝ → ℝ} (hf : Response ε L n w f) (c : ℝ) :
    Response ε L n (|c| * w) (fun x => c*f x) where
  mass_nonneg := mul_nonneg (abs_nonneg _) hf.mass_nonneg
  smooth := contDiff_const.mul hf.smooth
  value x := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf.value x) (abs_nonneg _)).trans_eq (by ring)
  field x := by
    rw [deriv_const_mul_field, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf.field x) (abs_nonneg _)).trans_eq (by ring)

/-- Extended accepted generator. On the passing event both regularizations
agree with the physical ratio of the whole numerator to its installed gap. -/
def generator (ε : ℝ) (d : ℕ) (G D : ℝ → ℝ) (x : ℝ) :=
  cap (ε^(19*d)) (G x * floorInv (ε^d) (D x))

theorem generator_eq {ε : ℝ} (he : 0 < ε) (d : ℕ) (G D : ℝ → ℝ) (x : ℝ)
    (floor : ε^d ≤ |D x|) (pass : |G x / D x| ≤ ε^(19*d)) :
    generator ε d G D x = G x / D x := by
  rw [generator, floorInv_eq (by positivity) floor, ← div_eq_mul_inv, cap_eq (by positivity) pass]

private theorem cancel_floor {ε : ℝ} (he : 0 < ε) (p d : ℕ) :
    ε^(p+d) * (ε^d)⁻¹ = ε^p := by
  rw [pow_add]
  field_simp

/-- The derivative of an extended generator may cost one additional floor
on its numerator. Its undifferentiated value retains its amplitude cap. -/
theorem generator_bounds {ε L w : ℝ} {d : ℕ} {G : ℝ → ℝ}
    (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L) (hg : Response ε L d w G)
    (D : ℝ → ℝ) (hD : ContDiff ℝ 1 D) (gap : ∀ x, |deriv D x| ≤ L) (x : ℝ) :
    |generator ε d G D x| ≤ 3*ε^(19*d) ∧
    |deriv (generator ε d G D) x| ≤ 8*(L*w)*ε^(16*d) := by
  let r := ε^d
  let s := ε^(19*d)
  have hr : 0 < r := pow_pos he _
  have hs : 0 < s := pow_pos he _
  let I := fun t => floorInv r (D t)
  let raw := fun t => G t * I t
  have di := ((floorInv_smooth r).differentiable (by norm_num) (D x)).hasDerivAt.comp x
    ((hD.differentiable (by norm_num) x).hasDerivAt)
  have draw := ((hg.smooth.differentiable (by norm_num) x).hasDerivAt).mul di
  have dcap := ((cap_smooth s).differentiable (by norm_num) (raw x)).hasDerivAt.comp x draw
  have invB := floorInv_bounds hr (D x)
  have capB := cap_bounds hs (raw x)
  refine ⟨capB.1, ?_⟩
  change |deriv (cap s ∘ raw) x| ≤ _
  rw [dcap.deriv, abs_mul]
  have ha : |deriv G x * I x| ≤ (L*w*ε^(17*d))*(2/r) := by
    rw [abs_mul]
    have := hg.mass_nonneg
    exact mul_le_mul (hg.field x) invB.1 (abs_nonneg _) (by positivity)
  have hb : |G x * (deriv (floorInv r) (D x) * deriv D x)| ≤
      (w*ε^(19*d))*((2/r^2)*L) := by
    rw [abs_mul, abs_mul]
    have := hg.mass_nonneg
    gcongr
    · exact hg.value x
    · exact invB.2
    · exact gap x
  have hpow : ε^(17*d) ≤ ε^(16*d) := pow_le_pow_of_le_one he.le small (by omega)
  have hA : ε^(17*d) * r⁻¹ = ε^(16*d) := by
    simpa only [show 16*d+d=17*d by omega] using cancel_floor he (16*d) d
  have hB : ε^(19*d) * (r^2)⁻¹ = ε^(17*d) := by
    dsimp [r]; rw [← pow_mul]
    simpa only [show 17*d+d*2=19*d by omega] using cancel_floor he (17*d) (d*2)
  calc
    _ ≤ 2 * ((L*w*ε^(17*d))*(2/r) + (w*ε^(19*d))*((2/r^2)*L)) := by
      apply mul_le_mul capB.2 _ (abs_nonneg _) (by norm_num)
      exact (abs_add_le _ _).trans (add_le_add ha hb)
    _ = 4*(L*w)*(ε^(17*d)*r⁻¹ + ε^(19*d)*(r^2)⁻¹) := by ring
    _ ≤ _ := by rw [hA, hB]; nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hL hg.mass_nonneg)]

/-- One induction step, for arbitrary orders and depth. The two powers of
ε saved on the undifferentiated base pay the generator's floor when the
derivative enters its numerator. -/
theorem Response.attach {ε L v w : ℝ} {b d : ℕ} {B G : ℝ → ℝ}
    (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L) (ratio : d ≤ 2*b)
    (hb : Response ε L b v B) (hg : Response ε L d w G)
    (D : ℝ → ℝ) (hD : ContDiff ℝ 1 D) (gap : ∀ x, |deriv D x| ≤ L) :
    Response ε L (b+d) (v*(3+8*w)) (fun x => B x * generator ε d G D x) := by
  have hv := hb.mass_nonneg
  have hw := hg.mass_nonneg
  have sm : ContDiff ℝ 1 (generator ε d G D) :=
    (cap_smooth _).comp (hg.smooth.mul ((floorInv_smooth _).comp hD))
  refine ⟨by positivity, hb.smooth.mul sm, ?_, ?_⟩
  · intro x
    have ha := (generator_bounds he small hL hg D hD gap x).1
    rw [abs_mul]
    calc
      _ ≤ (v*ε^(19*b))*(3*ε^(19*d)) := mul_le_mul (hb.value x) ha (abs_nonneg _) (by positivity)
      _ = (v*3)*ε^(19*(b+d)) := by rw [Nat.mul_add, pow_add]; ring
      _ ≤ _ := by gcongr; nlinarith
  · intro x
    obtain ⟨ha, hd⟩ := generator_bounds he small hL hg D hD gap x
    rw [deriv_fun_mul (hb.smooth.differentiable (by norm_num) x) (sm.differentiable (by norm_num) x)]
    have price₁ : ε^(17*b+19*d) ≤ ε^(17*(b+d)) :=
      pow_le_pow_of_le_one he.le small (by omega)
    have price₂ : ε^(19*b+16*d) ≤ ε^(17*(b+d)) :=
      pow_le_pow_of_le_one he.le small (by omega)
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (L*v*ε^(17*b))*(3*ε^(19*d)) + (v*ε^(19*b))*(8*(L*w)*ε^(16*d)) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hb.field x) ha (abs_nonneg _) (by positivity))
          (mul_le_mul (hb.value x) hd (abs_nonneg _) (by positivity))
      _ = (3*L*v)*ε^(17*b+19*d) + (8*L*v*w)*ε^(19*b+16*d) := by simp only [pow_add]; ring
      _ ≤ (3*L*v)*ε^(17*(b+d)) + (8*L*v*w)*ε^(17*(b+d)) := by gcongr
      _ = _ := by ring

/-- The first band containing shifted divisors. Its generator degrees are
at most six, and the smooth quadratic gaps have coordinate slope at most
three at sufficiently small coupling. -/
theorem step_four_word_response {ι : Type*} [DecidableEq ι] (edges : Finset ι)
    (D : ι → ℝ → ℝ) (x a w ε : ℝ) (n : ℕ) (band : n = 8 ∨ n = 10 ∨ n = 12)
    (count : edges.card < n) (he : 0 < ε) (small : ε ≤ 1)
    (amp : |a| ≤ w * (ε^20)^n)
    (hd : ∀ i ∈ edges, DifferentiableAt ℝ (D i) x)
    (hs : ∀ i ∈ edges, |deriv (D i) x| ≤ 3) :
    |deriv (fun t => a * ∏ i ∈ edges, floorInv (ε^6) (D i t)) x| ≤
      67584 * w * ε^(14*n) := by
  have hr : 0 < ε^6 := by positivity
  have hbase : 1 ≤ 2 / ε^6 := by
    rw [le_div_iff₀ hr]
    have : ε^6 ≤ 1 := pow_le_one₀ he.le small
    linarith
  have hn : edges.card - 1 ≤ n - 2 := by omega
  have hm : (edges.card : ℝ) ≤ 11 := by exact_mod_cast (by omega : edges.card ≤ 11)
  have hw : 0 ≤ w := nonneg_of_mul_nonneg_left ((abs_nonneg a).trans amp) (by positivity)
  calc
    _ ≤ _ := word_deriv_le_of_slope edges D x a hr hd hs
    _ ≤ (w * (ε^20)^n) * (11 * ((2/ε^6)^(n-2) * (2*3/(ε^6)^2))) := by gcongr
    _ ≤ _ := by
      rcases band with rfl | rfl | rfl <;> norm_num <;> field_simp <;>
        nlinarith [mul_nonneg hw (pow_nonneg he.le 160), mul_nonneg hw (pow_nonneg he.le 200)]

/-- Sum any finite installation prefix, with no dependence on its depth.
At degree `n`, `A n` lists the increments whose spin support meets the
chosen site. `U` can be the supremum of the field derivative over all
labels and fields. Distance is measured to the resampled field site. -/
theorem spatial_response_of_anchored_mass {ι : Type*} (A : ℕ → Finset ι)
    (U w : ℕ → ι → ℝ) (N B dist : ℕ) {ε L C : ℝ}
    (he : 0 ≤ ε) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (mass : ∀ n, ∑ a ∈ A n, w n a ≤ C^n)
    (hw : ∀ n, ∀ a ∈ A n, 0 ≤ w n a)
    (field : ∀ n, ∀ a ∈ A n, U n a ≤ L * w n a * ε^(17*n))
    (locality : ∀ n, ∀ a ∈ A n, B*n < dist → U n a = 0)
    (small : C * 2^B * ε^17 < 1) :
    (2:ℝ)^dist * (∑ k ∈ Finset.range N, ∑ a ∈ A (k+1), U (k+1) a) ≤
      L * (C * 2^B * ε^17) / (1 - C * 2^B * ε^17) := by
  let r := C * 2^B * ε^17
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have perOrder (n : ℕ) : (2:ℝ)^dist * (∑ a ∈ A n, U n a) ≤ L * r^n := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ a ∈ A n, ((2:ℝ)^(B*n) * L * ε^(17*n)) * w n a := by
        apply Finset.sum_le_sum
        intro a ha
        have := hw n a ha
        by_cases h : dist ≤ B*n
        · calc
            _ ≤ (2:ℝ)^(B*n) * (L * w n a * ε^(17*n)) :=
              (mul_le_mul_of_nonneg_left (field n a ha) (by positivity)).trans
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity))
            _ = _ := by ring
        · rw [locality n a ha (lt_of_not_ge h), mul_zero]; positivity
      _ = ((2:ℝ)^(B*n) * L * ε^(17*n)) * (∑ a ∈ A n, w n a) := (Finset.mul_sum ..).symm
      _ ≤ ((2:ℝ)^(B*n) * L * ε^(17*n)) * C^n :=
        mul_le_mul_of_nonneg_left (mass n) (by positivity)
      _ = L * r^n := by simp only [r, mul_pow, pow_mul]; ring
  have geom := summable_geometric_of_lt_one hr small
  have hs := (geom.mul_right (L*r)).sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range N, L*r^(k+1) := Finset.sum_le_sum fun k _ => perOrder _
    _ = ∑ k ∈ Finset.range N, r^k*(L*r) := by apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
    _ ≤ _ := hs
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hr small]; change _ = L*r/(1-r); ring

/-- Field response of one spectator difference on a common passing branch.
Both the gap difference and its field derivative carry the dependence on
the spectator. No segment between the two gaps has to pass its floor. -/
theorem spectator_inverse_response (D E : ℝ → ℝ) (x : ℝ) {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableAt ℝ D x) (he : DifferentiableAt ℝ E x)
    (pd : r ≤ |D x|) (pe : r ≤ |E x|) :
    |deriv (fun t => (D t)⁻¹ - (E t)⁻¹) x| ≤
      |deriv D x - deriv E x| / r^2 + 2 * |deriv E x| * |D x - E x| / r^3 := by
  have dn := abs_pos.mp (hr.trans_le pd)
  have en := abs_pos.mp (hr.trans_le pe)
  let d := (D x)⁻¹
  let e := (E x)⁻¹
  have bd : |d| ≤ r⁻¹ := by simpa only [d, abs_inv] using inv_anti₀ hr pd
  have be : |e| ≤ r⁻¹ := by simpa only [e, abs_inv] using inv_anti₀ hr pe
  have diff : |e-d| ≤ |D x-E x| * r⁻¹^2 := by
    rw [show e-d = (D x-E x)*d*e by dsimp [d,e]; field_simp, abs_mul, abs_mul, sq]
    calc
      _ ≤ (|D x-E x| * r⁻¹)*r⁻¹ := by gcongr
      _ = _ := by ring
  have sum : |e+d| ≤ 2*r⁻¹ := (abs_add_le ..).trans (by linarith)
  have derivative := (hd.hasDerivAt.inv dn).sub (he.hasDerivAt.inv en)
  have eq : deriv (fun t => (D t)⁻¹ - (E t)⁻¹) x =
      -(deriv D x - deriv E x)*d^2 + deriv E x*(e-d)*(e+d) := by
    calc
      _ = -(deriv D x)/(D x)^2 - (-(deriv E x)/(E x)^2) := derivative.deriv
      _ = _ := by dsimp [d,e]; ring
  rw [eq]
  calc
    _ ≤ _ := abs_add_le _ _
    _ = |deriv D x - deriv E x| * |d|^2 + |deriv E x| * |e-d| * |e+d| := by
      simp only [abs_mul, abs_neg, abs_pow]
    _ ≤ |deriv D x - deriv E x| * (r⁻¹)^2 +
        |deriv E x| * (|D x-E x| * (r⁻¹)^2) * (2*r⁻¹) := by gcongr
    _ = _ := by ring

end ImbrieModel.GraphFloorResponse
