import imbrie.GraphSpectatorResponse

/-! # Spectator response with a common mass-dependent amplitude cap -/

noncomputable section
namespace ImbrieModel.GraphFloorResponse

/-- Both rows of the same class use one deterministic mass. The physical
acceptance test still uses the original threshold s. -/
def massCapRatio (w r s : ℝ) (G D : ℝ → ℝ) (x : ℝ) :=
  cap ((1+w)*s) (G x * floorInv r (D x))

theorem massCapRatio_agrees {w r s : ℝ} (hw : 0 ≤ w) (hr : 0 < r) (hs : 0 < s)
    (G D : ℝ → ℝ) (x : ℝ) (floor : r ≤ |D x|) (pass : |G x/D x| ≤ s) :
    massCapRatio w r s G D x = G x/D x := by
  rw [massCapRatio, floorInv_eq hr floor, ← div_eq_mul_inv]
  exact cap_eq (by positivity) (pass.trans (by nlinarith [mul_nonneg hw hs.le]))

/-- Absolute changes of the two numerators are bounded by w*g and w*g'.
The output value and field bounds are linear in the common mass w, also
when both the numerator and divisor change. -/
theorem massCapRatio_change {w r s h g g' L : ℝ} (hw : 0 ≤ w) (hr : 0 < r) (hs : 0 < s)
    (h0 : 0 ≤ h) (g0 : 0 ≤ g) (L0 : 0 ≤ L)
    (G H D E : ℝ → ℝ) (x : ℝ) (dg : DifferentiableAt ℝ G x) (dh : DifferentiableAt ℝ H x)
    (dd : DifferentiableAt ℝ D x) (de : DifferentiableAt ℝ E x)
    (amp : |H x| ≤ w*s) (field : |deriv H x| ≤ w*h)
    (num : |G x-H x| ≤ w*g) (num' : |deriv G x-deriv H x| ≤ w*g')
    (slopeD : |deriv D x| ≤ L) (slopeE : |deriv E x| ≤ L) :
    let I := (2/r^2)*|D x-E x|
    let J := (2/r^2)*|deriv D x-deriv E x| + (8/r^3)*|D x-E x| * L
    let P := g*(2/r) + s*I
    let T := g'*(2/r) + h*I + g*((2/r^2)*L) + s*J
    let Q := h*(2/r) + s*((2/r^2)*L)
    |massCapRatio w r s G D x - massCapRatio w r s H E x| ≤ 2*w*P ∧
    |deriv (massCapRatio w r s G D) x - deriv (massCapRatio w r s H E) x| ≤
      w*(2*T + (4/s)*P*Q) := by
  intro I J P T Q
  let K := (1+w)*s
  have hK : 0 < K := by dsimp [K]; positivity
  let R := floorInv r
  let u := fun t => G t * R (D t)
  let v := fun t => H t * R (E t)
  have dR (F : ℝ → ℝ) (dF : DifferentiableAt ℝ F x) :=
    ((floorInv_smooth r).differentiable (by norm_num) (F x)).comp x dF
  have du := dg.hasDerivAt.mul (dR D dd).hasDerivAt
  have dv := dh.hasDerivAt.mul (dR E de).hasDerivAt
  have rd := cutoff_sub R (floorInv_smooth _) (fun z => (floorInv_bounds hr z).2) (D x) (E x)
  have rd' : |deriv (R ∘ D) x - deriv (R ∘ E) x| ≤ J := by
    apply (cutoff_field_sub R (floorInv_smooth _) (fun z => (floorInv_bounds hr z).2)
      (floorInv_deriv_sub hr) D E x dd de).trans
    dsimp [J]; gcongr
  have rfield (F : ℝ → ℝ) (df : DifferentiableAt ℝ F x) (sl : |deriv F x| ≤ L) :
      |deriv (R ∘ F) x| ≤ (2/r^2)*L := by
    rw [deriv_comp x ((floorInv_smooth r).differentiable (by norm_num) _) df, abs_mul]
    exact mul_le_mul (floorInv_bounds hr _).2 sl (abs_nonneg _) (by positivity)
  have product {a b c d A B C D' : ℝ} (ac : |a-c| ≤ A) (cc : |c| ≤ C)
      (bd : |b-d| ≤ B) (bb : |b| ≤ D') : |a*b-c*d| ≤ A*D' + C*B := by
    rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ac bb (abs_nonneg _) ((abs_nonneg _).trans ac))
      (mul_le_mul cc bd (abs_nonneg _) ((abs_nonneg _).trans cc))
  have raw : |u x-v x| ≤ w*P :=
    (product num amp rd (floorInv_bounds hr (D x)).1).trans_eq (by dsimp [P,I]; ring)
  have raw' : |deriv u x-deriv v x| ≤ w*T := by
    rw [show deriv u x = _ from du.deriv, show deriv v x = _ from dv.deriv, add_sub_add_comm]
    refine (abs_add_le ..).trans ((add_le_add
      (product num' field rd (floorInv_bounds hr (D x)).1)
      (product num amp rd' (rfield D dd slopeD))).trans_eq ?_)
    dsimp [T,I]; ring
  have old' : |deriv v x| ≤ w*Q := by
    rw [show deriv v x = _ from dv.deriv]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul field (floorInv_bounds hr _).1 (abs_nonneg _) (by positivity))
      (mul_le_mul amp (rfield E de slopeE) (abs_nonneg _) (by positivity))).trans_eq (by dsimp [Q]; ring)
  have val := cutoff_sub (cap K) (cap_smooth _) (fun z => (cap_bounds hK z).2) (u x) (v x)
  have out := cutoff_field_sub (cap K) (cap_smooth _) (fun z => (cap_bounds hK z).2)
    (cap_deriv_sub hK) u v x du.differentiableAt dv.differentiableAt
  refine ⟨val.trans ((mul_le_mul_of_nonneg_left raw (by norm_num)).trans_eq (by ring)), out.trans ?_⟩
  have p0 : 0 ≤ P := by dsimp [P,I]; positivity
  have q0 : 0 ≤ Q := by dsimp [Q]; positivity
  calc
    _ ≤ 2*(w*T) + (4/K)*(w*P)*(w*Q) := by gcongr
    _ = 2*(w*T) + (4/s)*P*Q*w*(w/(1+w)) := by
      dsimp [K]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ 2*(w*T) + (4/s)*P*Q*w*1 := by
      gcongr
      exact (div_le_one (by linarith)).mpr (by linarith)
    _ = _ := by ring

/-- Rescaling a numerator implements the common cap with the existing generator. -/
theorem massCapRatio_rescale (ε w : ℝ) (d : ℕ) (G D : ℝ → ℝ) (x : ℝ) :
    massCapRatio w (ε^d) (ε^(19*d)) G D x =
      (1+w)*generator ε d (fun t => (1+w)⁻¹ * G t) D x := by
  unfold massCapRatio generator cap
  have ratio : G x * floorInv (ε^d) (D x) / ((1+w)*ε^(19*d)) =
      (1+w)⁻¹ * G x * floorInv (ε^d) (D x) / ε^(19*d) := by
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  rw [ratio]; ring

/-- A quadratic-size spectator change earns an order for an unchanged
numerator of any degree when an earlier test permits the fixed floor ε².
The common cap retains the actual numerator's degree. -/
theorem quadratic_gain_fixed_floor {ε w : ℝ} {d : ℕ} {G D E : ℝ → ℝ}
    (he : 0 < ε) (small : ε ≤ 1) (hg : Response ε 3 d w G)
    (hd : ContDiff ℝ 1 D) (hE : ContDiff ℝ 1 E)
    (ld : ∀ x, |deriv D x| ≤ 3) (le_ : ∀ x, |deriv E x| ≤ 3)
    (shift : ∀ x, |D x-E x| ≤ 12*ε^39)
    (field : ∀ x, |deriv D x-deriv E x| ≤ 32*ε^38) :
    Response ε 3 (d+1) (2000*w) (fun x =>
      massCapRatio w (ε^2) (ε^(19*d)) G D x - massCapRatio w (ε^2) (ε^(19*d)) G E x) := by
  let s := ε^(19*d)
  let t := ε^(17*d)
  let r := ε^2
  have hw := hg.mass_nonneg
  have hs : 0 < s := pow_pos he _
  have ht : 0 < t := pow_pos he _
  have hr : 0 < r := pow_pos he _
  have st : s ≤ t := pow_le_pow_of_le_one he.le small (by omega)
  have sm (F : ℝ → ℝ) (hf : ContDiff ℝ 1 F) : ContDiff ℝ 1 (massCapRatio w r s G F) :=
    (cap_smooth _).comp (hg.smooth.mul ((floorInv_smooth _).comp hf))
  have lower (i j : ℕ) (h : i ≤ j) : ε^j ≤ ε^i := pow_le_pow_of_le_one he.le small h
  have est (x : ℝ) :
      |massCapRatio w r s G D x - massCapRatio w r s G E x| ≤ 48*w*s*ε^35 ∧
      |deriv (massCapRatio w r s G D) x - deriv (massCapRatio w r s G E) x| ≤ 2000*w*t*ε^31 := by
    have dg := hg.smooth.differentiable (by norm_num) x
    have res := massCapRatio_change (h := 3*t) (g := 0) (g' := 0) hw hr hs
      (by positivity) le_rfl (by norm_num : (0:ℝ) ≤ 3) G G D E x dg dg
      (hd.differentiable (by norm_num) x) (hE.differentiable (by norm_num) x)
      (hg.value x) ((hg.field x).trans_eq (by dsimp [t]; ring)) (by simp) (by simp) (ld x) (le_ x)
    let I := (2/r^2)*|D x-E x|
    let J := (2/r^2)*|deriv D x-deriv E x| + (8/r^3)*|D x-E x| * 3
    let Q := 3*t*(2/r)+s*((2/r^2)*3)
    have I0 : 0 ≤ I := by dsimp [I]; positivity
    have J0 : 0 ≤ J := by dsimp [J]; positivity
    have Q0 : 0 ≤ Q := by dsimp [Q]; positivity
    have i : I ≤ 24*ε^35 := (mul_le_mul_of_nonneg_left (shift x) (by positivity : 0 ≤ 2/r^2)).trans_eq
      (by dsimp [r]; field_simp; ring)
    have j : J ≤ 352*ε^33 := by
      calc
        _ ≤ (2/r^2)*(32*ε^38)+(8/r^3)*(12*ε^39)*3 := by
          dsimp [J]; gcongr
          · exact field x
          · exact shift x
        _ = 64*ε^34+288*ε^33 := by dsimp [r]; field_simp; ring
        _ ≤ _ := by linarith [lower 33 34 (by decide)]
    have q : Q ≤ 12*t/r^2 := by
      have rr : r ≤ 1 := pow_le_one₀ he.le small
      calc
        _ ≤ 3*t*(2/r)+t*((2/r^2)*3) := by dsimp [Q]; gcongr
        _ ≤ _ := by field_simp; nlinarith [mul_le_mul_of_nonneg_left rr ht.le]
    simp only [zero_mul, zero_add, add_zero] at res
    constructor
    · exact res.1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i hs.le)
        (by positivity : 0 ≤ 2*w)).trans_eq (by ring))
    · apply res.2.trans
      change w*(2*(3*t*I+s*J)+(4/s)*(s*I)*Q) ≤ _
      rw [show (4/s)*(s*I) = 4*I by field_simp]
      calc
        _ ≤ w*(2*(3*t*(24*ε^35)+t*(352*ε^33))+4*(24*ε^35)*(12*t/r^2)) := by gcongr
        _ = w*t*(144*ε^35+704*ε^33+1152*ε^31) := by dsimp [r]; field_simp; ring
        _ ≤ _ := by
          rw [show 2000*w*t*ε^31 = w*t*(2000*ε^31) by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [lower 31 35 (by decide), lower 31 33 (by decide)]
  refine ⟨by positivity, (sm D hd).sub (sm E hE), ?_, ?_⟩
  · intro x
    rw [Nat.mul_add, Nat.mul_one, pow_add]
    exact (est x).1.trans (by change 48*w*s*ε^35 ≤ 2000*w*(s*ε^19)
                              nlinarith [mul_le_mul_of_nonneg_left (lower 19 35 (by decide))
                                (by positivity : 0 ≤ 48*w*s), show 0 ≤ w*s*ε^19 by positivity])
  · intro x
    rw [deriv_fun_sub ((sm D hd).differentiable (by norm_num) x) ((sm E hE).differentiable (by norm_num) x),
      Nat.mul_add, Nat.mul_one, pow_add]
    exact (est x).2.trans (by change 2000*w*t*ε^31 ≤ 3*(2000*w)*(t*ε^17)
                              nlinarith [mul_le_mul_of_nonneg_left (lower 17 31 (by decide))
                                (by positivity : 0 ≤ 2000*w*t), show 0 ≤ w*t*ε^17 by positivity])

end ImbrieModel.GraphFloorResponse
