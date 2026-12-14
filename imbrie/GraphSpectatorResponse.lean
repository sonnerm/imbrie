import imbrie.GraphRecursiveResponse

/-! # Charging a spectator change through an extended generator

Two label rows have the same numerator and different installed gaps.
The bounds vanish with the gap difference and its field derivative,
including on portions of the fiber where the reciprocal or the cap
differs from its physical value.
-/

noncomputable section
namespace ImbrieModel.GraphFloorResponse

theorem cutoff_sub (f : ℝ → ℝ) (smooth : ContDiff ℝ 1 f) {K : ℝ}
    (bound : ∀ x, |deriv f x| ≤ K) (x y : ℝ) : |f x-f y| ≤ K*|x-y| := by
  simpa only [Real.norm_eq_abs] using (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => smooth.differentiable (by norm_num) z) (fun z _ => bound z)
    (Set.mem_univ y) (Set.mem_univ x)

theorem cutoff_field_sub (f : ℝ → ℝ) (smooth : ContDiff ℝ 1 f) {K H : ℝ}
    (bound : ∀ x, |deriv f x| ≤ K) (slope : ∀ x y, |deriv f x-deriv f y| ≤ H*|x-y|)
    (D E : ℝ → ℝ) (x : ℝ) (hd : DifferentiableAt ℝ D x) (he : DifferentiableAt ℝ E x) :
    |deriv (f ∘ D) x - deriv (f ∘ E) x| ≤
      K*|deriv D x - deriv E x| + H*|D x-E x| * |deriv E x| := by
  rw [deriv_comp x (smooth.differentiable (by norm_num) _) hd,
    deriv_comp x (smooth.differentiable (by norm_num) _) he]
  rw [show deriv f (D x)*deriv D x - deriv f (E x)*deriv E x =
    deriv f (D x)*(deriv D x-deriv E x) + (deriv f (D x)-deriv f (E x))*deriv E x by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  gcongr
  · apply bound
  · apply slope

/-- The previous installed interaction bridging a gap in the visited sites
enters through Δ and Δ' below. The other coefficients depend only on the
orders, the numerator, and the slope of one incoming divisor. -/
theorem generator_spectator_response {ε : ℝ} (pos : 0 < ε) (d : ℕ)
    (G D E : ℝ → ℝ) (x : ℝ) (hg : DifferentiableAt ℝ G x)
    (hd : DifferentiableAt ℝ D x) (he : DifferentiableAt ℝ E x) :
    let r := ε^d
    let s := ε^(19*d)
    let Δ := |D x - E x|
    let Δ' := |deriv D x - deriv E x|
    let I := (2/r^2)*Δ
    let J := (2/r^2)*Δ' + (8/r^3)*Δ*|deriv E x|
    let Q := |deriv G x| * (2/r) + |G x| * ((2/r^2)*|deriv E x|)
    |generator ε d G D x - generator ε d G E x| ≤ 2*(|G x| * I) ∧
    |deriv (generator ε d G D) x - deriv (generator ε d G E) x| ≤
      2*(|deriv G x| * I + |G x| * J) + (4/s)*(|G x| * I)*Q := by
  intro r s Δ Δ' I J Q
  have hr : 0 < r := pow_pos pos _
  have hs : 0 < s := pow_pos pos _
  let R := floorInv r
  let raw (D : ℝ → ℝ) (t : ℝ) := G t * R (D t)
  have dv := cutoff_sub R (floorInv_smooth _) (fun u => (floorInv_bounds hr u).2) (D x) (E x)
  have dd := cutoff_field_sub R (floorInv_smooth _) (fun u => (floorInv_bounds hr u).2)
    (floorInv_deriv_sub hr) D E x hd he
  have prod (F : ℝ → ℝ) (hF : DifferentiableAt ℝ F x) :
      HasDerivAt (raw F) (deriv G x * R (F x) + G x * deriv (R ∘ F) x) x :=
    hg.hasDerivAt.mul (((floorInv_smooth r).differentiable (by norm_num) _).comp x hF).hasDerivAt
  have diff : |raw D x - raw E x| ≤ |G x| * I := by
    change |G x*R (D x)-G x*R (E x)| ≤ _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left dv (abs_nonneg _)
  have fieldDiff : |deriv (raw D) x - deriv (raw E) x| ≤ |deriv G x| * I + |G x| * J := by
    rw [(prod D hd).deriv, (prod E he).deriv, add_sub_add_comm, ← mul_sub, ← mul_sub]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left dv (abs_nonneg _)) (mul_le_mul_of_nonneg_left dd (abs_nonneg _))
  have field : |deriv (raw E) x| ≤ Q := by
    rw [(prod E he).deriv, deriv_comp x ((floorInv_smooth r).differentiable (by norm_num) _) he]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul, Q]
    gcongr
    · exact (floorInv_bounds hr _).1
    · exact (floorInv_bounds hr _).2
  have val := cutoff_sub (cap s) (cap_smooth _) (fun u => (cap_bounds hs u).2) (raw D x) (raw E x)
  have resp := cutoff_field_sub (cap s) (cap_smooth _) (fun u => (cap_bounds hs u).2)
    (cap_deriv_sub hs) (raw D) (raw E) x (prod _ hd).differentiableAt (prod _ he).differentiableAt
  refine ⟨val.trans (mul_le_mul_of_nonneg_left diff (by norm_num)), resp.trans ?_⟩
  have I0 : 0 ≤ I := by dsimp [I, Δ]; positivity
  gcongr

/-- The quadratic bridge has enough powers of ε to pay one additional
order, in both norms, throughout the band with divisor degrees at most
six. The numerator is the same on both spectator rows. -/
theorem quadratic_bridge_gain {ε w : ℝ} (pos : 0 < ε) (small : ε ≤ 1) {d : ℕ} (band : d ≤ 6)
    {G D E : ℝ → ℝ} (hg : Response ε 3 d w G) (hd : ContDiff ℝ 1 D) (he : ContDiff ℝ 1 E)
    (slope : ∀ x, |deriv E x| ≤ 3) (changeD : ∀ x, |D x-E x| ≤ 12*ε^39)
    (changeField : ∀ x, |deriv D x-deriv E x| ≤ 32*ε^38) :
    Response ε 3 (d+1) (512*w*(1+w)) (fun x => generator ε d G D x - generator ε d G E x) := by
  let r := ε^d
  let s := ε^(19*d)
  let t := ε^(17*d)
  have hr : 0 < r := pow_pos pos _
  have hs : 0 < s := pow_pos pos _
  have ht : 0 < t := pow_pos pos _
  have hw := hg.mass_nonneg
  have r1 : r ≤ 1 := pow_le_one₀ pos.le small
  have st : s = t*r^2 := by
    dsimp [s,t,r]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have smooth (F : ℝ → ℝ) (hf : ContDiff ℝ 1 F) : ContDiff ℝ 1 (generator ε d G F) :=
    (cap_smooth _).comp (hg.smooth.mul ((floorInv_smooth _).comp hf))
  have powers (a b : ℕ) (degree : b+d*a ≤ 39) : ε^39 ≤ r^a * ε^b := by
    dsimp [r]; rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one pos.le small (by omega)
  have gvalue (x : ℝ) : |generator ε d G D x - generator ε d G E x| ≤
      48*w*s*ε^19 ∧ |deriv (generator ε d G D) x - deriv (generator ε d G E) x| ≤
      (848*w+1152*w^2)*t*ε^17 := by
    have result := generator_spectator_response pos d G D E x
      (hg.smooth.differentiable (by norm_num) x) (hd.differentiable (by norm_num) x)
      (he.differentiable (by norm_num) x)
    let I := (2/r^2)*|D x-E x|
    let J := (2/r^2)*|deriv D x-deriv E x| + (8/r^3)*|D x-E x| * |deriv E x|
    let Q := |deriv G x| * (2/r) + |G x| * ((2/r^2)*|deriv E x|)
    have i0 : 0 ≤ I := by dsimp [I]; positivity
    have j0 : 0 ≤ J := by dsimp [J]; positivity
    have q0 : 0 ≤ Q := by dsimp [Q]; positivity
    have ib : I ≤ 24*ε^19 ∧ I ≤ 24*r*ε^17 := by
      have bound := mul_le_mul_of_nonneg_left (changeD x) (by positivity : 0 ≤ 2/r^2)
      constructor
      · apply bound.trans
        have h := powers 2 19 (by omega)
        field_simp; nlinarith
      · apply bound.trans
        have h : ε^22 ≤ r^3 := by
          dsimp [r]; rw [← pow_mul]; exact pow_le_pow_of_le_one pos.le small (by omega)
        field_simp; nlinarith
    have gb : |G x| ≤ w*s := hg.value x
    have gf : |deriv G x| ≤ 3*w*t := hg.field x
    have j : s*J ≤ 352*t*ε^17 := by
      have h₁ := changeField x
      have h₂ := (changeD x).trans (mul_le_mul_of_nonneg_left (powers 1 17 (by omega)) (by norm_num))
      have h₃ : ε^38 ≤ ε^17 := pow_le_pow_of_le_one pos.le small (by decide)
      dsimp [J]
      calc
        _ ≤ s*((2/r^2)*(32*ε^17) + (8/r^3)*(12*(r*ε^17))*3) := by
          gcongr
          · linarith
          · simpa using h₂
          · exact slope x
        _ = _ := by rw [st]; field_simp; ring
    have q : Q ≤ 12*w*t/r := by
      calc
        _ ≤ (3*w*t)*(2/r) + (w*s)*((2/r^2)*3) := by dsimp [Q]; gcongr; exact slope x
        _ = 6*w*t/r + 6*w*t := by rw [st]; field_simp; ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left r1 hw
          field_simp; linarith
    constructor
    · refine result.1.trans ?_
      change 2*(|G x| * I) ≤ _
      exact (mul_le_mul_of_nonneg_left (mul_le_mul gb ib.1 i0 (by positivity)) (by norm_num)).trans_eq (by ring)
    · apply result.2.trans
      change 2*(|deriv G x| * I + |G x| * J) + (4/s)*(|G x| * I)*Q ≤ _
      have i17 : I ≤ 24*ε^17 := ib.1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one pos.le small (by decide)) (by norm_num))
      have wj : |G x| * J ≤ w*(352*t*ε^17) := by
        calc
          _ ≤ (w*s)*J := mul_le_mul_of_nonneg_right gb j0
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left j hw
      calc
        _ ≤ 2*((3*w*t)*(24*ε^17) + w*(352*t*ε^17)) +
            (4/s)*((w*s)*(24*r*ε^17))*(12*w*t/r) := by gcongr; exact ib.2
        _ = _ := by field_simp; ring
  refine ⟨by positivity, (smooth _ hd).sub (smooth _ he), ?_, ?_⟩
  · intro x
    apply (gvalue x).1.trans
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    change 48*w*s*ε^19 ≤ 512*w*(1+w)*(s*ε^19)
    nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ s*ε^19 by positivity),
      show 0 ≤ w*s*ε^19 by positivity]
  · intro x
    rw [deriv_fun_sub ((smooth _ hd).differentiable (by norm_num) x) ((smooth _ he).differentiable (by norm_num) x)]
    apply (gvalue x).2.trans
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    change (848*w+1152*w^2)*t*ε^17 ≤ 3*(512*w*(1+w))*(t*ε^17)
    nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ t*ε^17 by positivity),
      show 0 ≤ w*t*ε^17 by positivity]

end ImbrieModel.GraphFloorResponse
