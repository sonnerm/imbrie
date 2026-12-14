import imbrie.ext.bounded_rg.GenerationReturn

/-! A finite generation with any ordering of distinct or repeated masks.
A size budget keeps the off-diagonal entries small over the whole list.
One bare gap then suffices for a second-order bound at the return. -/

open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal
noncomputable section
namespace BoundedRG.Jacobi
open BoundedMBL
variable {L : ℕ} {H : Op L}
namespace SweepState

theorem diagonal_formula (hh : H.IsHermitian) (g : ℝ) (m : Mask L) (S : SweepState H) (s : Config L) :
    let X := S.matrix
    let v := (X s (m.swap s)).re
    let d := pivotGap X s (m.swap s)
    let θ := generationAngle m g X s
    ((visit hh g m S).matrix s s).re-(X s s).re=v*Real.sin (2*θ)-d*Real.sin θ^2 := by
  intro X v d θ
  rw [visit_matrix]
  change ((pairRows m.swap _*X*star (pairRows m.swap _)) s s).re-_=_
  have symm : (X (m.swap s) s).re=v := by
    simpa only [v,Complex.star_def,Complex.conj_re] using congrArg Complex.re
      ((isHermitian_inEigenbasis (U := S.frame) hh).apply s (m.swap s))
  simp only [mul_star_pairRows,pairRows_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,zero_mul,sub_zero,symm,← show (X s (m.swap s)).re=v from rfl]
  change (_ : ℝ) = _
  dsimp only [d,pivotGap,θ]
  rw [Real.sin_two_mul]
  linear_combination (X s s).re * Real.sin_sq_add_cos_sq (generationAngle m g X s)

theorem diagonal_change (hh : H.IsHermitian) {g : ℝ} (hg : 0<g) (m : Mask L)
    (S : SweepState H) (s : Config L) :
    |((visit hh g m S).matrix s s).re-(S.matrix s s).re| ≤
      3*(|(S.matrix s (m.swap s)).re|/g)*|(S.matrix s (m.swap s)).re| := by
  let X := S.matrix
  let v := (X s (m.swap s)).re
  let d := pivotGap X s (m.swap s)
  let θ := generationAngle m g X s
  have maxpos : 0 < max g |d| := hg.trans_le (le_max_left ..)
  have cap : |θ| * max g |d| ≤ |v| := (le_div_iff₀ maxpos).mp (planeAngle_bound_max hg ..)
  have ds : |d| * |Real.sin θ| ≤ |v| :=
    (mul_le_mul (le_max_right ..) Real.abs_sin_le_abs (abs_nonneg _) maxpos.le).trans
      ((mul_comm ..).le.trans cap)
  have sb : |Real.sin θ| ≤ |v|/g := Real.abs_sin_le_abs.trans (planeAngle_bound hg ..)
  have eq := diagonal_formula hh g m S s
  change |((visit hh g m S).matrix s s).re-(X s s).re| ≤ 3*(|v|/g)*|v|
  rw [eq]
  apply (abs_sub ..).trans
  have sine : |Real.sin (2*θ)| ≤ 2*(|v|/g) :=
    Real.abs_sin_le_abs.trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
                                  exact mul_le_mul_of_nonneg_left (planeAngle_bound hg ..) (by norm_num))
  rw [abs_mul,abs_mul,abs_pow,pow_two,← mul_assoc |d|]
  exact (add_le_add (mul_le_mul_of_nonneg_left sine (abs_nonneg _))
    (mul_le_mul ds sb (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

theorem visit_growth (hh : H.IsHermitian) {g C : ℝ} (hg : 0<g) (m : Mask L)
    (S : SweepState H) (c0 : 0≤C) (weak : C≤g) (bd : entryBound S.matrix C) :
    let q := 3*(C/g)*C
    (∀ s t, s≠t → |((visit hh g m S).matrix s t).re| ≤ |(S.matrix s t).re|+q) ∧
      ∀ s, |((visit hh g m S).matrix s s).re-(S.matrix s s).re| ≤ q := by
  intro q
  let u := C/g
  have u0 : 0≤u := div_nonneg c0 hg.le
  have u1 : u≤1 := (div_le_one hg).mpr weak
  have theta j : |Real.sin (generationAngle m g S.matrix j)| ≤ u :=
    Real.abs_sin_le_abs.trans ((planeAngle_bound hg ..).trans (div_le_div_of_nonneg_right
      (bd j _ (Ne.symm (m.moved j))) hg.le))
  constructor
  · intro s t st
    by_cases eq : m.swap s=t
    · subst t
      have es := (generation_residual m hg S.matrix (isHermitian_inEigenbasis hh) S.realH s).2
      rw [← visit_matrix hh g m S] at es
      have nz := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 4*(S.matrix s (m.swap s)).re^4).trans es)
        (by positivity)
      have q0 : 0≤q := by dsimp [q]; positivity
      nlinarith only [nz,q0,abs_nonneg ((S.matrix s (m.swap s)).re),
        abs_nonneg (((visit hh g m S).matrix s (m.swap s)).re),
        sq_abs (((visit hh g m S).matrix s (m.swap s)).re),sq_abs ((S.matrix s (m.swap s)).re)]
    · refine (regenerated_entry hh g m S s t).trans (add_le_add le_rfl ?_)
      have other : s≠m.swap t := fun e => eq ((congrArg m.swap e).trans (m.inv t))
      have a := mul_le_mul (theta s) (bd _ _ eq) (abs_nonneg _) u0
      have b := mul_le_mul (theta t) (bd _ _ other) (abs_nonneg _) u0
      have p := (mul_le_mul (theta s) (theta t) (abs_nonneg _) u0).trans (mul_le_of_le_one_right u0 u1)
      have c := mul_le_mul p (bd _ _ (m.inv.injective.ne st)) (abs_nonneg _) u0
      dsimp only [regeneration,q]
      dsimp only [u] at a b c
      linarith only [a,b,c]
  · intro s
    have v := bd s _ (Ne.symm (m.moved s))
    exact (diagonal_change hh hg m S s).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right v hg.le) (by norm_num))
      v (abs_nonneg _) (by positivity))

/-- Advance an amplitude and diagonal-error envelope through an entire
list of masks. The margin reserves the cost of every remaining visit. -/
theorem sweep_budget (hh : H.IsHermitian) {g C : ℝ} (hg : 0<g) (c0 : 0≤C) (weak : C≤g)
    (ms : List (Mask L)) (S : SweepState H) {A : ℝ} (bd : entryBound S.matrix A)
    (margin : A+ms.length*(3*(C/g)*C) ≤ C) :
    let X := (sweep hh g ms S).matrix
    let b := ms.length*(3*(C/g)*C)
    (∀ s t,s≠t → |(X s t).re| ≤ |(S.matrix s t).re|+b) ∧
      ∀ s, |(X s s).re-(S.matrix s s).re| ≤ b := by
  let q := 3*(C/g)*C
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  induction ms generalizing S A with
  | nil => simp [sweep]
  | cons m ms ih =>
    have len : (((m::ms).length:ℕ):ℝ)=ms.length+1 := by simp
    rw [len,add_mul,one_mul] at margin ⊢
    have ac : A≤C := by linarith only [margin,mul_nonneg (Nat.cast_nonneg ms.length) q0,q0]
    have step := visit_growth hh hg m S c0 weak (fun s t ne => (bd s t ne).trans ac)
    have remain := ih (visit hh g m S) (A := A+q)
      (fun s t ne => (step.1 s t ne).trans (add_le_add (bd s t ne) le_rfl)) (by linarith only [margin])
    constructor
    · intro s t ne
      exact (remain.1 s t ne).trans (by linarith only [step.1 s t ne])
    · intro s
      exact (abs_sub_le _ (((visit hh g m S).matrix s s).re) _).trans
        ((add_le_add (remain.2 s) (step.2 s)).trans_eq (by ring))

/-- One spatial generation into the next, with arbitrary prescribed lists
before and after the first visit. Only the starting gap of the target row
is tested. The number of intervening masks enters the returned angle. -/
theorem generation_return_bound (hh : H.IsHermitian) {B g : ℝ} (hg : 0<g) (b0 : 0≤B)
    (pre between : List (Mask L)) (m : Mask L) (S : SweepState H) (s : Config L)
    (bd : entryBound S.matrix B) (budget : 12*((pre.length:ℝ)+1+between.length)*B ≤ g)
    (far : 2*g ≤ |pivotGap S.matrix s (m.swap s)|) :
    let P := sweep hh g pre S
    let X := visit hh g m P
    let Y := sweep hh g between X
    |generationAngle m g Y.matrix s| ≤ 12*between.length*(B/g)^2 := by
  intro P X Y
  let C := 2*B
  let q := 3*(C/g)*C
  have c0 : 0≤C := by dsimp [C]; positivity
  have q0 : 0≤q := by dsimp [q]; positivity
  have weak : C≤g := by
    dsimp [C]
    nlinarith only [budget,b0,mul_nonneg (Nat.cast_nonneg pre.length) b0,
      mul_nonneg (Nat.cast_nonneg between.length) b0]
  have margin : B+((pre.length:ℝ)+1+between.length)*q ≤ C := by
    have h := mul_le_mul_of_nonneg_right budget (div_nonneg b0 hg.le)
    dsimp only [q,C]
    rw [mul_div_cancel₀ _ hg.ne'] at h
    calc
      _ = B+12*((pre.length:ℝ)+1+between.length)*B*(B/g) := by ring
      _ ≤ _ := by linarith only [h]
  have mp : B+pre.length*q ≤ C := by linarith only [margin,q0,mul_nonneg (Nat.cast_nonneg between.length) q0]
  have p := sweep_budget hh hg c0 weak pre S bd mp
  have pbound : entryBound P.matrix (B+pre.length*q) := fun a b ne =>
    (p.1 a b ne).trans (add_le_add (bd a b ne) le_rfl)
  let t := m.swap s
  have shift : |pivotGap S.matrix s t| ≤ |pivotGap P.matrix s t|+2*(pre.length*q) := by
    have e : pivotGap S.matrix s t=pivotGap P.matrix s t-
        (((P.matrix s s).re-(S.matrix s s).re)-((P.matrix t t).re-(S.matrix t t).re)) := by
      dsimp only [pivotGap]; ring
    rw [e]
    exact (abs_sub ..).trans ((add_le_add le_rfl (abs_sub ..)).trans
      (by linarith only [p.2 s,p.2 t]))
  have before : g ≤ |pivotGap P.matrix s t| := by
    change B+pre.length*q≤2*B at mp
    change 2*B≤g at weak
    linarith only [shift,far,mp,weak]
  have zero : X.matrix s t=0 := by
    rw [show X.matrix=(visit hh g m P).matrix from rfl,visit_matrix]
    exact (generation_residual m hg P.matrix _ P.realH s).1 before
  have step := visit_growth hh hg m P c0 weak (fun a b ne => (pbound a b ne).trans mp)
  have xb : entryBound X.matrix (B+pre.length*q+q) := fun a b ne =>
    (step.1 a b ne).trans (add_le_add (pbound a b ne) le_rfl)
  have rem := sweep_budget hh hg c0 weak between X xb (by linarith only [margin])
  have endb := rem.1 s t (Ne.symm (m.moved s))
  rw [zero,Complex.zero_re,abs_zero,zero_add] at endb
  exact (planeAngle_bound hg ..).trans ((div_le_div_of_nonneg_right endb hg.le).trans_eq
    (by dsimp only [q,C]; ring))

end SweepState

/-- A bare-field probability bound for a full prescribed segment containing
a visit and a return. Lists may include every mask elsewhere in the volume. -/
theorem law_generation_return (J Δ : ℝ) (o : ℕ) (pre between : List (Mask L)) (m : Mask L)
    (s : Config L) {g : ℝ} (hg : 0<g)
    (budget : 12*((pre.length:ℝ)+1+between.length)*(6*|J|) ≤ g) :
    let hh ω := boxHam_isHermitian J Δ ω o L
    let init ω := SweepState.run (hh ω) (chain_real J Δ (fun j => ω (o+j))) g 0
    let P ω := SweepState.sweep (hh ω) g pre (init ω)
    let Y ω := SweepState.sweep (hh ω) g between (SweepState.visit (hh ω) g m (P ω))
    law {ω | 12*between.length*((6*|J|)/g)^2 < |generationAngle m g (Y ω).matrix s|} ≤
      ENNReal.ofReal g := by
  intro hh init P Y
  have h := law_bare_mask_window J Δ o m s (δ := 2*g) (by positivity)
  rw [show 2*g/2=g by ring] at h
  apply (measure_mono ?_).trans h
  rintro ω big
  by_contra outside
  have far : 2*g ≤ |pivotGap (boxHam J Δ ω o L) s (m.swap s)| := (lt_of_not_ge outside).le
  have ini : (init ω).matrix=boxHam J Δ ω o L := by simp [init,SweepState.run,SweepState.matrix,inEigenbasis]
  exact big.not_ge (SweepState.generation_return_bound (hh ω) hg (by positivity) pre between m (init ω) s
    (by rw [ini]; exact physical_entryBound J Δ ω o L) budget (by rwa [ini]))

end BoundedRG.Jacobi
