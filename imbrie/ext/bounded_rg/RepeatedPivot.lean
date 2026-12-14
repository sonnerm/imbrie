import imbrie.ext.bounded_rg.Angles

/-! Consecutive returns to a prescribed pair in the regularized XXZ sweep.
An off-resonant first gap controls the whole sequence on that pair. -/

open MBL MBL.Imbrie MBL.LightCone Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section
namespace BoundedRG
open BoundedMBL
variable {L : ℕ}

private theorem cubic_trig (x : ℝ) : |x*Real.cos x-Real.sin x| ≤ |x|^3 := by
  let I := Set.Icc (-|x|) |x|
  let f (u : ℝ) := u*Real.cos u-Real.sin u
  have der (u : ℝ) : HasDerivAt f (-(u*Real.sin u)) u := by
    have h := ((hasDerivAt_id u).mul (Real.hasDerivAt_cos u)).sub (Real.hasDerivAt_sin u)
    convert h using 1
    · rfl
    · simp
  have bd (u : ℝ) (hu : u ∈ I) : ‖-(u*Real.sin u)‖ ≤ |x|^2 := by
    have h : |u| ≤ |x| := abs_le.mpr hu
    rw [norm_neg,Real.norm_eq_abs,abs_mul,sq]
    exact mul_le_mul h (Real.abs_sin_le_abs.trans h) (abs_nonneg _) (abs_nonneg _)
  have mz : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have mx : x ∈ I := abs_le.mp (le_refl |x|)
  have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (der u).hasDerivWithinAt) bd mz mx
  simpa [f,Real.norm_eq_abs,pow_succ] using h

def pivotGap (H : Op L) (s t : Config L) := (H s s).re-(H t t).re
def pivotHop (H : Op L) (s t : Config L) := 2*(H s t).re

theorem pivot_step (H : Op L) (herm : H.IsHermitian) (p : Config L → Config L)
    (inv : Function.Involutive p) (s : Config L) (ne : p s ≠ s) (g : ℝ) :
    let t := p s
    let d := pivotGap H s t
    let b := pivotHop H s t
    let x := 2*angle H p g s
    let X := hopSweep (fun _ => p) (fun _ => g) H 1
    pivotGap X s t=d*Real.cos x+b*Real.sin x ∧
      pivotHop X s t=b*Real.cos x-d*Real.sin x := by
  let θ := angle H p g
  have symm : (H (p s) s).re=(H s (p s)).re := by
    simpa only [Complex.star_def,Complex.conj_re] using congrArg Complex.re (herm.apply s (p s))
  have odd : θ (p s) = -θ s := by
    simp only [θ,angle,inv s,ne,Ne.symm ne,ite_false,symm,
      show (H (p s) (p s)).re-(H s s).re= -((H s s).re-(H (p s) (p s)).re) by ring,
      softInverse_neg,mul_neg]
  let X := pairRows p θ * H * star (pairRows p θ)
  have ent (u v : Config L) : (X u v).re =
      (Real.cos (θ u)*(H u v).re+Real.sin (θ u)*(H (p u) v).re)*Real.cos (θ v)+
      (Real.cos (θ u)*(H u (p v)).re+Real.sin (θ u)*(H (p u) (p v)).re)*Real.sin (θ v) := by
    simp only [X,mul_star_pairRows,pairRows_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  change pivotGap X s (p s)=pivotGap H s (p s)*Real.cos (2*θ s)+pivotHop H s (p s)*Real.sin (2*θ s) ∧
    pivotHop X s (p s)=pivotHop H s (p s)*Real.cos (2*θ s)-pivotGap H s (p s)*Real.sin (2*θ s)
  simp only [pivotGap,pivotHop,ent,inv s,odd,symm,Real.cos_neg,Real.sin_neg,Real.cos_two_mul',
    Real.sin_two_mul]
  constructor <;> ring

private theorem pivot_contract {d b D B x : ℝ} (hd : 0 < |d|) (ratio : x=b/d) (small : |x| ≤ 1)
    (dg : D=d*Real.cos x+b*Real.sin x) (hp : B=b*Real.cos x-d*Real.sin x) :
    |d| ≤ |D| ∧ |B/D| ≤ |x|^3 ∧ |B| ≤ |d| * |x|^3 := by
  have xb := (eq_div_iff (abs_pos.mp hd)).mp ratio
  have err : |B| ≤ |d| * |x|^3 := by
    rw [hp,← xb,show x*d*Real.cos x-d*Real.sin x=d*(x*Real.cos x-Real.sin x) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_left (cubic_trig x) (abs_nonneg _)
  have small3 : |x|^3 ≤ |x| := by
    calc _ = |x| * |x|^2 := by ring
         _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) small) (abs_nonneg _)
         _ = _ := mul_one _
  have shrink : |B| ≤ |b| := err.trans ((mul_le_mul_of_nonneg_left small3 hd.le).trans_eq
    (by rw [← abs_mul,mul_comm,xb]))
  have sqInv : D^2+B^2=d^2+b^2 := by
    rw [dg,hp]
    linear_combination (d^2+b^2)*Real.sin_sq_add_cos_sq x
  have ds : |d| ≤ |D| := by
    have sqB := pow_le_pow_left₀ (abs_nonneg B) shrink 2
    rw [sq_abs,sq_abs] at sqB
    nlinarith only [sqB,sqInv,sq_abs d,sq_abs D,abs_nonneg d,abs_nonneg D]
  refine ⟨ds,?_,err⟩
  rw [abs_div,div_le_iff₀ (hd.trans_le ds),mul_comm]
  exact err.trans (mul_le_mul_of_nonneg_right ds (by positivity))

/-- On the off-resonant event, the ratio of twice the running hopping to
the running diagonal gap cubes at every return. All matrix entries come
from the full conjugated Hamiltonian. -/
theorem repeated_pivot (H : Op L) (herm : H.IsHermitian) (p : Config L → Config L)
    (inv : Function.Involutive p) (s : Config L) (ne : p s ≠ s) (g : ℕ → ℝ)
    {δ q : ℝ} (hδ : 0 < δ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (cut : ∀ j, 0 < g j ∧ 2*g j ≤ δ)
    (gap : δ ≤ |(H s s).re-(H (p s) (p s)).re|)
    (amp : |2*(H s (p s)).re| ≤ q*δ) (n : ℕ) :
    let X := hopSweep (fun _ => p) g H n
    δ ≤ |(X s s).re-(X (p s) (p s)).re| ∧ |2*angle X p (g n) s| ≤ q^(3^n) := by
  let X := hopSweep (fun _ => p) g H
  let d j := pivotGap (X j) s (p s)
  let b j := pivotHop (X j) s (p s)
  have ang (j : ℕ) (dj : δ ≤ |d j|) : 2*angle (X j) p (g j) s=b j/d j := by
    simp only [angle,ne,ite_false,← show d j=(X j s s).re-(X j (p s) (p s)).re from rfl,
      softInverse_eq_inv (cut j).1 ((cut j).2.trans dj)]
    dsimp only [b,pivotHop]
    ring
  have bound (j : ℕ) : δ ≤ |d j| ∧ |b j/d j| ≤ q^(3^j) := by
    induction j with
    | zero =>
      refine ⟨gap,?_⟩
      have dg : δ ≤ |d 0| := gap
      rw [abs_div,div_le_iff₀ (hδ.trans_le dg),pow_zero,pow_one]
      exact amp.trans (mul_le_mul_of_nonneg_left gap hq)
    | succ j ih =>
      obtain ⟨V,hV,_⟩ := hopSweep_frame (fun _ => p) g H herm j fun _ _ => inv
      have hj : (X j).IsHermitian := by rw [show X j=inEigenbasis V H from hV]; exact isHermitian_inEigenbasis herm
      have e := pivot_step (X j) hj p inv s ne (g j)
      let x := 2*angle (X j) p (g j) s
      change d (j+1)=d j*Real.cos x+b j*Real.sin x ∧ b (j+1)=b j*Real.cos x-d j*Real.sin x at e
      have small : |x| ≤ q^(3^j) := by rw [show x=b j/d j from ang j ih.1]; exact ih.2
      have step := pivot_contract (hδ.trans_le ih.1) (ang j ih.1)
        (small.trans (pow_le_one₀ hq hq1)) e.1 e.2
      refine ⟨ih.1.trans step.1,step.2.1.trans ((pow_le_pow_left₀ (abs_nonneg x) small 3).trans_eq ?_)⟩
      rw [← pow_mul,pow_succ 3 j]
  exact ⟨(bound n).1,(congrArg abs (ang n (bound n).1)).le.trans (bound n).2⟩

/-- Between two visits the intervening gates may be arbitrary. Their
effect is measured only on the tested gap and its real hopping. -/
theorem interleaved_pivot (H K : Op L) (herm : H.IsHermitian) (p : Config L → Config L)
    (inv : Function.Involutive p) (s : Config L) (ne : p s ≠ s) {g g' a e : ℝ}
    (hg : 0 < g) (hg' : 0 < g') (he : e < 1)
    (cut : 2*g ≤ |pivotGap H s (p s)|) (small : |2*angle H p g s| ≤ 1)
    (hopChange : let X := hopSweep (fun _ => p) (fun _ => g) H 1
      |pivotHop K s (p s)-pivotHop X s (p s)| ≤ a*|pivotGap H s (p s)|)
    (gapChange : let X := hopSweep (fun _ => p) (fun _ => g) H 1
      |pivotGap K s (p s)-pivotGap X s (p s)| ≤ e*|pivotGap H s (p s)|) :
    (1-e)*|pivotGap H s (p s)| ≤ |pivotGap K s (p s)| ∧
    |2*angle K p g' s| ≤ (|2*angle H p g s|^3+a)/(1-e) := by
  let d := pivotGap H s (p s)
  let b := pivotHop H s (p s)
  let x := 2*angle H p g s
  let X := hopSweep (fun _ => p) (fun _ => g) H 1
  let dk := pivotGap K s (p s)
  let bk := pivotHop K s (p s)
  have hd : 0 < |d| := lt_of_lt_of_le (by linarith : 0 < 2*g) cut
  have ratio : x=b/d := by
    change 2*((if p s=s then 0 else (H s (p s)).re)*softInverse g d)=b/d
    rw [ite_eq_right ne,softInverse_eq_inv hg cut]
    dsimp only [b,pivotHop]; ring
  have exactStep := pivot_step H herm p inv s ne g
  have est := pivot_contract hd ratio small exactStep.1 exactStep.2
  have dg : (1-e)*|d| ≤ |dk| := by
    have tr := abs_sub_le (pivotGap X s (p s)) dk 0
    rw [sub_zero,sub_zero,abs_sub_comm] at tr
    linarith only [tr,gapChange,est.1]
  have bb : |bk| ≤ (|x|^3+a)*|d| := by
    have tr := abs_sub_le bk (pivotHop X s (p s)) 0
    rw [sub_zero,sub_zero] at tr
    linarith only [tr,hopChange,est.2.2]
  have w : |2*angle K p g' s| * |dk| ≤ |bk| := by
    change |2*((if p s=s then 0 else (K s (p s)).re)*softInverse g' dk)| * |dk| ≤ _
    rw [ite_eq_right ne,← mul_assoc,abs_mul,mul_assoc,mul_comm |softInverse g' dk|]
    exact mul_le_of_le_one_right (abs_nonneg _) (softInverse_bounds hg' dk).2
  refine ⟨dg,(le_div_iff₀ (sub_pos.mpr he)).mpr ?_⟩
  apply (mul_le_mul_iff_left₀ hd).mp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left dg (abs_nonneg _)).trans (w.trans bb)

/-- A finite or infinite sequence of visits with intervening rotations.
Quadratically small regeneration of the real hopping and a fractional gap
change suffice for doubly exponential decay in the visit index. -/
theorem interleaved_pivots_square (H : ℕ → Op L) (herm : ∀ n,(H n).IsHermitian)
    (p : Config L → Config L) (inv : Function.Involutive p) (s : Config L) (ne : p s ≠ s)
    (g : ℕ → ℝ) (hg : ∀ n,0 < g n) {q : ℝ} (hq : 0 ≤ q) (half : q ≤ 1/2)
    (start : |2*angle (H 0) p (g 0) s| ≤ q)
    (cut : ∀ j,2*g j ≤ |pivotGap (H j) s (p s)|)
    (hop : ∀ j, let X := hopSweep (fun _ => p) (fun _ => g j) (H j) 1
      |pivotHop (H (j+1)) s (p s)-pivotHop X s (p s)| ≤
        ((q^(2^j))^2/4)*|pivotGap (H j) s (p s)|)
    (gap : ∀ j, let X := hopSweep (fun _ => p) (fun _ => g j) (H j) 1
      |pivotGap (H (j+1)) s (p s)-pivotGap X s (p s)| ≤ (1/4)*|pivotGap (H j) s (p s)|)
    (n : ℕ) : |2*angle (H n) p (g n) s| ≤ q^(2^n) := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    let u := q^(2^n)
    have uq : u ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq (show q ≤ 1 by linarith)
        (show 1 ≤ 2^n from Nat.one_le_two_pow)
    have us : u ≤ 1/2 := uq.trans half
    have step := interleaved_pivot (H n) (H (n+1)) (herm n) p inv s ne (hg n) (hg (n+1))
      (by norm_num : (1/4:ℝ)<1) (cut n) (ih.trans (by change u ≤ 1; linarith)) (hop n) (gap n)
    have cube := pow_le_pow_left₀ (abs_nonneg _) ih 3
    change _ ≤ u^3 at cube
    have num : (|2*angle (H n) p (g n) s|^3+u^2/4)/(1-1/4) ≤ u^2 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<1-1/4)]
      nlinarith only [cube,mul_le_mul_of_nonneg_right us (sq_nonneg u)]
    exact step.2.trans (num.trans_eq (by dsimp only [u]; rw [← pow_mul,pow_succ 2 n]))

/-- With uniform bounded fields, one bare XXZ resonance event covers every
return angle on a prescribed active exchange. The bound is uniform in
volume and in the number of repeated rotations. -/
theorem law_repeated_bond (J Δ : ℝ) (o : ℕ) (a b : Fin L) (ab : a<b)
    (s : Config L) (active : s a ≠ s b) (g : ℕ → ℝ) {δ q : ℝ}
    (hδ : 0 < δ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (cut : ∀ j, 0 < g j ∧ 2*g j ≤ δ)
    (small : 4*|J| ≤ q*δ) :
    let p (u : Config L) := u ∘ Equiv.swap a b
    law {ω | ∃ n : ℕ, q^(3^n) < |2*angle (hopSweep (fun _ => p) g (boxHam J Δ ω o L) n) p (g n) s|} ≤
      ENNReal.ofReal (δ/2) := by
  intro p
  have inv : Function.Involutive p := by intro u; funext i; simp [p]
  have ne : p s ≠ s := by
    intro eq
    exact active (by simpa [p] using (congrFun eq a).symm)
  have outside : b ∉ Finset.Iic a := by simpa using (not_le_of_gt ab)
  have charge : blockCharge (Finset.Iic a) s ≠ blockCharge (Finset.Iic a) (p s) := by
    have h := crossing_charge_abs (Finset.Iic a) a b (Finset.mem_Iic.mpr le_rfl) outside s active
    intro eq
    change blockCharge (Finset.Iic a) s=blockCharge (Finset.Iic a) (s ∘ Equiv.swap a b) at eq
    simp [eq] at h
  let gap ω := sweepGap (fun _ => p) g J Δ o 0 s (p s) ω
  apply (measure_mono (t := {ω | |gap ω| ≤ δ}) ?_).trans
  · have law0 := law_crossing_bond_gap (fun _ => a) (fun _ => b) g J Δ o 0 {a}
      (fun j hj => (Nat.not_lt_zero j hj).elim) a b (Finset.mem_singleton_self a)
      (by simpa using (ne_of_gt ab : b ≠ a)) s active 0 δ hδ.le
    simpa only [gap,p,Finset.card_singleton,Nat.cast_one,one_mul,sub_zero] using law0
  · rintro ω ⟨n,hn⟩
    by_contra! far
    have bound := prefix_transfer_bound J Δ ω o (fun _ => p) g a 0
      (fun _ _ => inv) (fun j hj => (Nat.not_lt_zero j hj).elim) s (p s) charge
    change ‖boxHam J Δ ω o L s (p s)‖ ≤ 2*|J| at bound
    have amt : |2*(boxHam J Δ ω o L s (p s)).re| ≤ q*δ := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [small,(Complex.abs_re_le_norm _).trans bound]
    exact hn.not_ge (repeated_pivot _ (boxHam_isHermitian J Δ ω o L) p inv s ne g hδ hq hq1 cut
      (le_of_lt (show δ < |gap ω| from lt_of_not_ge far)) amt n).2

end BoundedRG
