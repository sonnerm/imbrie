import imbrie.ext.bounded_mbl.ActiveGapMultiplier

/-! # Dimension-free secants of the exact dressed inverse -/

noncomputable section
open Matrix BoundedMBL
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FullVolumeResponse

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private theorem gap_mul_generator (e : n → ℝ) (V : Matrix n n ℂ) (i j : n)
    (gap : V i j ≠ 0 → e i-e j ≠ 0) :
    ((e i-e j:ℝ):ℂ)*swGenerator e V i j = V i j := by
  by_cases z : V i j = 0
  · simp [swGenerator,z]
  · have nz : ((e i-e j:ℝ):ℂ) ≠ 0 := by exact_mod_cast gap z
    simp only [swGenerator,of_apply,Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ nz,one_mul]

/-- When both inverse equations use the same enabled transitions, their
difference is one more canonical inverse. The drift diagonal need only
describe the change of gap on entries of the second source. -/
theorem active_inverse_identity (e f b : n → ℝ) (V W : Matrix n n ℂ)
    (eNe : ∀ i j, V i j ≠ 0 ∨ W i j ≠ 0 → e i-e j ≠ 0)
    (fNe : ∀ i j, W i j ≠ 0 → f i-f j ≠ 0)
    (drift : ∀ i j, W i j ≠ 0 → (e i-e j)-(f i-f j) = b i-b j) :
    let B := swGenerator f W
    let D := diagonal fun i => (b i:ℂ)
    swGenerator e V-B = swGenerator e (V-W-(D*B-B*D)) := by
  intro B D
  let A := swGenerator e V
  let C := V-W-(D*B-B*D)
  have mulA (i j : n) : ((e i-e j:ℝ):ℂ)*A i j = V i j :=
    gap_mul_generator e V i j fun h => eNe i j (Or.inl h)
  have mulB (i j : n) : ((f i-f j:ℝ):ℂ)*B i j = W i j :=
    gap_mul_generator f W i j (fNe i j)
  have zeroB (i j : n) (h : W i j = 0) : B i j = 0 := by simp [B,swGenerator,h]
  have mulC (i j : n) : ((e i-e j:ℝ):ℂ)*(A-B) i j = C i j := by
    have prod : ((e i-e j:ℝ):ℂ)*B i j =
        ((f i-f j:ℝ):ℂ)*B i j + (((b i-b j:ℝ):ℂ)*B i j) := by
      by_cases h : W i j = 0
      · simp only [zeroB i j h,mul_zero,add_zero]
      · have z : ((e i-e j:ℝ):ℂ) =
            ((f i-f j:ℝ):ℂ)+((b i-b j:ℝ):ℂ) := by
          exact_mod_cast sub_eq_iff_eq_add'.mp (drift i j h)
        rw [z,add_mul]
    rw [Matrix.sub_apply,mul_sub,mulA,prod,mulB]
    simp only [C,D,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Complex.ofReal_sub]
    ring
  change A-B = swGenerator e C
  ext i j
  by_cases gap : e i-e j = 0
  · have v : V i j = 0 := by by_contra nz; exact eNe i j (Or.inl nz) gap
    have w : W i j = 0 := by by_contra nz; exact eNe i j (Or.inr nz) gap
    simp [A,B,C,D,swGenerator,v,w,Matrix.diagonal_mul,Matrix.mul_diagonal]
  · have nz : ((e i-e j:ℝ):ℂ) ≠ 0 := by exact_mod_cast gap
    simp only [swGenerator,of_apply,Complex.ofReal_inv,← mulC,← mul_assoc,
      inv_mul_cancel₀ nz,one_mul]

/-- A dimension-free secant of the exact inverse on its active entries.
The correcting diagonal can omit every spectator contribution that
cancels from the gaps of the second source. -/
theorem active_inverse_secant (e f b : n → ℝ) (V W : Matrix n n ℂ)
    {g a : ℝ} (hg : 0 < g) (a0 : 0 ≤ a) (driftSize : ∀ i, |b i| ≤ a)
    (eGap : ∀ i j, V i j ≠ 0 ∨ W i j ≠ 0 → g ≤ |e i-e j|)
    (fGap : ∀ i j, W i j ≠ 0 → g ≤ |f i-f j|)
    (drift : ∀ i j, W i j ≠ 0 → (e i-e j)-(f i-f j) = b i-b j) :
    ‖swGenerator e V-swGenerator f W‖ ≤
      (18/g)*‖V-W‖+(648/g^2)*a*‖W‖ := by
  let B := swGenerator f W
  let D : Matrix n n ℂ := diagonal fun i => (b i:ℂ)
  let C := V-W-(D*B-B*D)
  have bBound : ‖B‖ ≤ (18/g)*‖W‖ := swGenerator_active_bound f W hg fGap
  have dBound : ‖D‖ ≤ a := by
    dsimp only [D]
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg a0).mpr fun i => by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using driftSize i
  have live (i j : n) (nz : C i j ≠ 0) : V i j ≠ 0 ∨ W i j ≠ 0 := by
    by_contra! z
    exact nz (by simp [C,D,B,swGenerator,z.1,z.2,Matrix.diagonal_mul,Matrix.mul_diagonal])
  have change : swGenerator e V-B = swGenerator e C :=
    active_inverse_identity e f b V W
      (fun i j h => abs_pos.mp (hg.trans_le (eGap i j h)))
      (fun i j h => abs_pos.mp (hg.trans_le (fGap i j h))) drift
  have comm : ‖D*B-B*D‖ ≤ 2*a*‖B‖ := by
    calc
      _ ≤ ‖D‖*‖B‖+‖B‖*‖D‖ :=
        (norm_sub_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
      _ ≤ a*‖B‖+‖B‖*a :=
        add_le_add (mul_le_mul_of_nonneg_right dBound (norm_nonneg _))
          (mul_le_mul_of_nonneg_left dBound (norm_nonneg _))
      _ = _ := by ring
  rw [change]
  calc
    _ ≤ (18/g)*‖C‖ := swGenerator_active_bound e C hg fun i j h => eGap i j (live i j h)
    _ ≤ (18/g)*(‖V-W‖+2*a*((18/g)*‖W‖)) := by
      refine mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add le_rfl ?_))
        (by positivity)
      exact comm.trans (mul_le_mul_of_nonneg_left bBound (by positivity))
    _ = _ := by field_simp; ring

omit [Fintype n] [DecidableEq n] in
theorem inverse_iterate_enabled (e : n → ℝ) (V : Matrix n n ℂ) {p : n → n → Prop}
    (enabled : ∀ i j, V i j ≠ 0 → p i j) (m : ℕ) :
    ∀ i j, ((swGenerator e)^[m] V) i j ≠ 0 → p i j := by
  induction m with
  | zero => exact enabled
  | succ m ih =>
    intro i j live
    apply ih i j
    intro dead
    exact live (by simp [Function.iterate_succ_apply',swGenerator,dead])

/-- Applying the same exact inverse repeatedly does not enlarge its set
of enabled transitions. Consequently the same floor can price each power. -/
theorem inverse_iterate_bound (e : n → ℝ) (V : Matrix n n ℂ) {p : n → n → Prop}
    {g : ℝ} (hg : 0 < g) (floor : ∀ i j, p i j → g ≤ |e i-e j|)
    (enabled : ∀ i j, V i j ≠ 0 → p i j) (m : ℕ) :
    ‖(swGenerator e)^[m] V‖ ≤ (18/g)^m*‖V‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ (18/g)*‖(swGenerator e)^[m] V‖ :=
        swGenerator_active_bound _ _ hg fun i j nz =>
          floor i j (inverse_iterate_enabled e V enabled m i j nz)
      _ ≤ (18/g)*((18/g)^m*‖V‖) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- The difference of the inverse powers costs one base-resolvent
variation in each possible position, with no matrix dimension factor. -/
theorem inverse_iterate_secant (e f b : n → ℝ) (V W : Matrix n n ℂ)
    {p : n → n → Prop} {g a : ℝ} (hg : 0 < g) (a0 : 0 ≤ a)
    (driftSize : ∀ i, |b i| ≤ a)
    (eFloor : ∀ i j, p i j → g ≤ |e i-e j|)
    (fFloor : ∀ i j, p i j → g ≤ |f i-f j|)
    (drift : ∀ i j, p i j → (e i-e j)-(f i-f j) = b i-b j)
    (enV : ∀ i j, V i j ≠ 0 → p i j)
    (enW : ∀ i j, W i j ≠ 0 → p i j) (m : ℕ) :
    ‖(swGenerator e)^[m] V-(swGenerator f)^[m] W‖ ≤
      (18/g)^m*(‖V-W‖+2*(m:ℝ)*(18/g)*a*‖W‖) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let M := 18/g
    let U := (swGenerator e)^[m] V
    let Z := (swGenerator f)^[m] W
    have liveU := inverse_iterate_enabled e V enV m
    have liveZ := inverse_iterate_enabled f W enW m
    have sec := active_inverse_secant e f b U Z hg a0 driftSize
      (fun i j h => eFloor i j (h.elim (liveU i j) (liveZ i j)))
      (fun i j h => fFloor i j (liveZ i j h)) (fun i j h => drift i j (liveZ i j h))
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change ‖swGenerator e U-swGenerator f Z‖ ≤ M^(m+1)*(‖V-W‖+2*((m+1:ℕ):ℝ)*M*a*‖W‖)
    have invCost : 648/g^2 = 2*M^2 := by dsimp only [M]; rw [div_pow]; ring
    have zb := inverse_iterate_bound f W hg fFloor enW m
    calc
      _ ≤ M*‖U-Z‖+(2*M^2)*a*‖Z‖ := by rw [← invCost]; exact sec
      _ ≤ M*(M^m*(‖V-W‖+2*(m:ℝ)*M*a*‖W‖))+(2*M^2)*a*(M^m*‖W‖) :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
          (mul_le_mul_of_nonneg_left zb (by positivity))
      _ = _ := by rw [pow_succ]; push_cast; ring

end ImbrieModel.Multiscale.FullVolumeResponse
