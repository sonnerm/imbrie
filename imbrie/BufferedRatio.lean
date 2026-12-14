import imbrie.ext.bounded_mbl.SmoothHop
import imbrie.ext.bounded_mbl.SpectatorGenerator
import imbrie.ScaleWindow

/-! # Buffered division of a varying matrix element by a varying gap

The accepted and deferred matrices sum to the original label, including in
the transition band. All three entrywise secants hold for arbitrary endpoint
gaps. A spatial support statement requires local gap data; the vanishing
statement here concerns the size of the gap at the matrix entry.
-/

noncomputable section
open MBL Matrix BoundedMBL MeasureTheory
open scoped ENNReal
namespace ImbrieModel.Multiscale.BufferedRatio

/-- The fraction of the entry passed to the commutator equation. -/
def fraction (g d : ℝ) := d * softInverse g d

theorem fraction_neg (g d : ℝ) : fraction g (-d) = fraction g d := by
  simp [fraction,softInverse_neg]

theorem fraction_zero {g d : ℝ} (hg : 0 < g) (h : |d| ≤ g) : fraction g d = 0 := by
  simp [fraction,softInverse_zero hg h]

theorem fraction_one {g d : ℝ} (hg : 0 < g) (h : 2*g ≤ |d|) : fraction g d = 1 := by
  have ne : d ≠ 0 := by rintro rfl; simp only [abs_zero] at h; linarith
  simp [fraction,softInverse_eq_inv hg h,ne]

theorem fraction_mem {g : ℝ} (hg : 0 < g) (d : ℝ) : 0 ≤ fraction g d ∧ fraction g d ≤ 1 := by
  have pos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ fraction g x := by
    apply mul_nonneg hx
    change 0 ≤ min 1 (max 0 (x/g-1)) / max g x - min 1 (max 0 (-x/g-1)) / max g (-x)
    have h : -x/g-1 ≤ 0 := by have := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hg.le; linarith
    rw [max_eq_left h,min_eq_right zero_le_one,zero_div,sub_zero]
    positivity
  refine ⟨?_,(le_abs_self _).trans ?_⟩
  · rcases le_total 0 d with hd | hd
    · exact pos d hd
    · simpa only [fraction_neg] using pos (-d) (neg_nonneg.mpr hd)
  · simpa only [fraction,abs_mul] using (softInverse_bounds hg d).2

theorem fraction_lip {g : ℝ} (hg : 0 < g) (x y : ℝ) :
    |fraction g x-fraction g y| ≤ (9/g)*|x-y| := by
  have near (a b : ℝ) (ha : |a| ≤ 2*g) :
      |fraction g a-fraction g b| ≤ (9/g)*|a-b| := by
    rw [show fraction g a - fraction g b =
        a*(softInverse g a-softInverse g b)+(a-b)*softInverse g b by unfold fraction; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have u := mul_le_mul ha (softInverse_lip hg a b) (abs_nonneg _) (by positivity)
    have v := mul_le_mul_of_nonneg_left (softInverse_bounds hg b).1 (abs_nonneg (a-b))
    exact (add_le_add u v).trans_eq (by field_simp; ring)
  by_cases hx : |x| ≤ 2*g
  · exact near x y hx
  by_cases hy : |y| ≤ 2*g
  · simpa only [abs_sub_comm y x,abs_sub_comm (fraction g y) (fraction g x)] using near y x hy
  rw [fraction_one hg (le_of_not_ge hx),fraction_one hg (le_of_not_ge hy),sub_self,abs_zero]
  positivity

variable {n : Type*}

def passing (g : ℝ) (E : n → ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun s u => (fraction g (E s-E u) : ℂ)*H s u

def retained (g : ℝ) (E : n → ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  H-passing g E H

def generator (g : ℝ) (E : n → ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun s u => (softInverse g (E s-E u) : ℂ)*H s u

theorem split (g : ℝ) (E : n → ℝ) (H : Matrix n n ℂ) :
    passing g E H + retained g E H = H := by unfold retained; abel

theorem passing_zero {g : ℝ} (hg : 0 < g) (E : n → ℝ) (H : Matrix n n ℂ) (s u : n)
    (h : |E s-E u| ≤ g) : passing g E H s u = 0 := by simp [passing,fraction_zero hg h]

theorem retained_zero {g : ℝ} (hg : 0 < g) (E : n → ℝ) (H : Matrix n n ℂ) (s u : n)
    (h : 2*g ≤ |E s-E u|) : retained g E H s u = 0 := by
  simp [retained,passing,fraction_one hg h]

theorem passing_hermitian (g : ℝ) (E : n → ℝ) {H : Matrix n n ℂ} (herm : H.IsHermitian) :
    (passing g E H).IsHermitian := by
  ext s u
  simp only [conjTranspose_apply,passing,Matrix.of_apply,star_mul,herm.apply]
  rw [show E u-E s = -(E s-E u) by ring,fraction_neg,mul_comm]
  simp

theorem retained_hermitian (g : ℝ) (E : n → ℝ) {H : Matrix n n ℂ} (herm : H.IsHermitian) :
    (retained g E H).IsHermitian := herm.sub (passing_hermitian g E herm)

theorem generator_eq_sw {g : ℝ} (hg : 0 < g) (E : n → ℝ) (H : Matrix n n ℂ) :
    generator g E H = swGenerator E (passing g E H) := by
  ext s u
  by_cases hz : E s-E u = 0
  · simp [generator,swGenerator,passing,fraction,hz,softInverse_zero hg (by simpa using hg.le : |(0:ℝ)| ≤ g)]
  · simp only [generator,swGenerator,passing,Matrix.of_apply,fraction,Complex.ofReal_mul]
    rw [← mul_assoc,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ hz,Complex.ofReal_one,one_mul]

theorem skew {g : ℝ} (hg : 0 < g) (E : n → ℝ) {H : Matrix n n ℂ} (herm : H.IsHermitian) :
    star (generator g E H) = -generator g E H := by
  rw [generator_eq_sw hg]; exact swGenerator_skew _ (passing_hermitian g E herm)

theorem cancel [Fintype n] [DecidableEq n] (g : ℝ) (E : n → ℝ) (H : Matrix n n ℂ) :
    let D := diagonal fun i => (E i : ℂ)
    generator g E H * D - D * generator g E H = -passing g E H := by
  ext s u
  simp only [Matrix.sub_apply,mul_diagonal,diagonal_mul,generator,passing,Matrix.of_apply,
    Matrix.neg_apply,fraction,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem passing_ratio {g a : ℝ} (hg : 0 < g) (E : n → ℝ) (H : Matrix n n ℂ)
    (s u : n) (amplitude : ‖H s u‖ ≤ a*g) :
    ‖passing g E H s u‖ ≤ a * |E s-E u| := by
  have h := mul_le_mul (softInverse_bounds hg (E s-E u)).1 amplitude (norm_nonneg _) (by positivity)
  have h' : |softInverse g (E s-E u)| * ‖H s u‖ ≤ a := h.trans_eq (by field_simp)
  simp only [passing,Matrix.of_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,fraction]
  calc _ = |E s-E u| * (|softInverse g (E s-E u)| * ‖H s u‖) := by ring
       _ ≤ |E s-E u| * a := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
       _ = _ := mul_comm ..

private theorem multiplier_secant (f : ℝ → ℝ) (x y A B : ℝ) (z w : ℂ)
    (size : |f x| ≤ A) (lip : |f x-f y| ≤ B*|x-y|) :
    ‖(f x:ℂ)*z-(f y:ℂ)*w‖ ≤ A*‖z-w‖ + B*|x-y| * ‖w‖ := by
  rw [show (f x:ℂ)*z-(f y:ℂ)*w = (f x:ℂ)*(z-w)+((f x-f y:ℝ):ℂ)*w by push_cast; ring]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right size (norm_nonneg _)) (mul_le_mul_of_nonneg_right lip (norm_nonneg _))

theorem generator_secant {g : ℝ} (hg : 0 < g) (E F : n → ℝ) (H J : Matrix n n ℂ) (s u : n) :
    ‖generator g E H s u-generator g F J s u‖ ≤
      (1/g)*‖H s u-J s u‖+(4/g^2)*|(E s-E u)-(F s-F u)| * ‖J s u‖ :=
  multiplier_secant _ _ _ _ _ _ _ (softInverse_bounds hg _).1 (softInverse_lip hg _ _)

theorem passing_secant {g : ℝ} (hg : 0 < g) (E F : n → ℝ) (H J : Matrix n n ℂ) (s u : n) :
    ‖passing g E H s u-passing g F J s u‖ ≤
      ‖H s u-J s u‖+(9/g)*|(E s-E u)-(F s-F u)| * ‖J s u‖ := by
  simp only [passing,Matrix.of_apply]
  simpa only [one_mul] using multiplier_secant (fraction g) (E s-E u) (F s-F u) 1 (9/g) (H s u) (J s u)
    (by rw [abs_of_nonneg (fraction_mem hg _).1]; exact (fraction_mem hg _).2) (fraction_lip hg _ _)

theorem retained_secant {g : ℝ} (hg : 0 < g) (E F : n → ℝ) (H J : Matrix n n ℂ) (s u : n) :
    ‖retained g E H s u-retained g F J s u‖ ≤
      ‖H s u-J s u‖+(9/g)*|(E s-E u)-(F s-F u)| * ‖J s u‖ := by
  have form (K : n → ℝ) (V : Matrix n n ℂ) : retained g K V s u =
      ((1-fraction g (K s-K u):ℝ):ℂ)*V s u := by simp [retained,passing,sub_mul]
  rw [form,form]
  simpa only [one_mul] using multiplier_secant (fun d => 1-fraction g d) (E s-E u) (F s-F u) 1 (9/g) (H s u) (J s u)
    (by rw [abs_of_nonneg (sub_nonneg.mpr (fraction_mem hg _).2)]; linarith [(fraction_mem hg (E s-E u)).1])
    (by simp only [sub_sub_sub_cancel_left,abs_sub_comm (fraction g (F s-F u))]; exact fraction_lip hg _ _)

private theorem local_multiplier {L : ℕ} (W : Finset (Fin L)) (E : Config L → ℝ)
    {H : Op L} (supp : MFI.SupportedOn W H) (f : ℝ → ℝ)
    (frozen : ∀ s u, H s u ≠ 0 → E s-E u = E (splice W s 0)-E (splice W u 0)) :
    MFI.SupportedOn W (Matrix.of fun s u => (f (E s-E u):ℂ)*H s u) := by
  have eq : (Matrix.of fun s u => (f (E s-E u):ℂ)*H s u) =
      Matrix.of fun s u => (f (E (splice W s 0)-E (splice W u 0)):ℂ)*H s u := by
    ext s u
    by_cases z : H s u = 0
    · simp [z]
    · simp only [Matrix.of_apply,frozen s u z]
  rw [eq]
  intro k hk P
  ext s t
  have freeze (v : Config L) (b : Fin 2) : splice W (Function.update v k b) 0 = splice W v 0 :=
    MFI.splice_update W hk v 0 b
  have hv := congrFun (congrFun (supp k hk P).eq s) t
  rw [MFI.siteOp_mul_apply,MFI.mul_siteOp_apply] at hv ⊢
  simp only [Matrix.of_apply,freeze]
  let c : ℂ := f (E (splice W s 0)-E (splice W t 0))
  change (∑ b, P (s k) b*(c*H (Function.update s k b) t)) = ∑ b, (c*H s (Function.update t k b))*P b (t k)
  simpa only [Finset.mul_sum,mul_left_comm c,mul_assoc] using congrArg (c*·) hv

/-- Locality is needed only for the gaps on nonzero entries of the input.
Under this condition both split labels and their generator keep their window. -/
theorem supported {L : ℕ} (g : ℝ) (W : Finset (Fin L)) (E : Config L → ℝ)
    {H : Op L} (supp : MFI.SupportedOn W H)
    (frozen : ∀ s u, H s u ≠ 0 → E s-E u = E (splice W s 0)-E (splice W u 0)) :
    MFI.SupportedOn W (passing g E H) ∧ MFI.SupportedOn W (retained g E H) ∧
      MFI.SupportedOn W (generator g E H) := by
  have hp := local_multiplier W E supp (fraction g) frozen
  exact ⟨hp,fun j hj P => (supp j hj P).sub_right (hp j hj P),local_multiplier W E supp (softInverse g) frozen⟩

/-- For a prescribed physical entry, entering the retained part costs a
gap window of width twice the buffering scale. -/
theorem law_retained_entry {P γ t} {p : Prices t} {o L k} {g : ℝ} (hg : 0 < g)
    (scale : ScaleClass P γ t p o L k) (H : ImbrieModel.Disorder → Op L)
    (s u : Config L) (i : Fin L) (hit : s i ≠ u i)
    (clear : MeasurableSet {ω | Clear (scale.paid ω) i}) :
    law P {ω | Clear (scale.paid ω) i ∧ retained g (scale.energy ω) (H ω) s u ≠ 0} ≤
      (2*(P.densityBound:ℝ≥0∞))*ENNReal.ofReal (2*g) := by
  apply le_trans (measure_mono ?_) (scale.law_clear_gap_window_le s u i hit clear 0 (2*g))
  rintro ω ⟨cl,ne⟩
  refine ⟨cl,?_⟩
  rw [sub_zero]
  exact lt_of_not_ge fun h => ne (retained_zero hg _ _ _ _ h)

end ImbrieModel.Multiscale.BufferedRatio
