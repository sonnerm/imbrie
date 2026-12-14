import imbrie.ext.bounded_mbl.OrderRange

/-! # Perturbative order retained after exact supportwise Lie summation -/

open MBL Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Interaction
universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- A tag is a lower bound on order. Real tags permit a nonintegral
support-per-order bound after adding a collar. The last field bounds
the absolute site mass with both the spatial and the order weights. -/
structure DegreeBudget (V : Interaction L ι) (d : ι → ℝ) (p s μ θ b : ℝ) : Prop where
  floor : ∀ x, V.term x ≠ 0 → p ≤ d x
  range : ∀ x, V.term x ≠ 0 → ((V.region x).card : ℝ) ≤ s*d x
  mass : ∀ i, (∑ x, if i ∈ V.region x then Real.exp (θ*d x)*V.weight μ x else 0) ≤ b

/-- Spend part of the order weight on a spatial lift and withdraw the
remaining amount at the minimum order of the physical terms. -/
theorem DegreeBudget.withdraw {V : Interaction L ι} {d : ι → ℝ} {p s μ θ b η ℓ : ℝ}
    (v : DegreeBudget V d p s μ θ b) (hp : 0≤p) (hη : 0≤η) (hℓ : 0≤ℓ)
    (room : η+ℓ*s≤θ) : V.Bounded (μ+ℓ) (Real.exp (-η*p)*b) := by
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_left (v.mass i) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hit : i∈V.region x
  · simp only [hit,ite_true]
    by_cases z : V.term x=0
    · simp [weight,z]
    have order := v.floor x z
    have range := mul_le_mul_of_nonneg_left (v.range x z) hℓ
    have cap := mul_le_mul_of_nonneg_right room (hp.trans order)
    simp only [weight]
    rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    linarith only [range,cap,mul_le_mul_of_nonneg_left order hη]
  · simp [hit]

/-- Deferring supports of size at least R raises their minimum order to R/s
while keeping both weighted radii and the original site mass. -/
theorem DegreeBudget.long {V : Interaction L ι} {d : ι → ℝ} {p s μ θ b : ℝ}
    (v : DegreeBudget V d p s μ θ b) (hs : 0<s) (R : ℕ) :
    DegreeBudget (V.long R) d (max p (R/s)) s μ θ b := by
  have active (x) (nz : (V.long R).term x ≠ 0) : R ≤ (V.region x).card ∧ V.term x ≠ 0 := by
    by_cases large : R ≤ (V.region x).card <;> simp [Interaction.long,select,large] at nz ⊢
    exact nz
  refine ⟨fun x nz => ?_,fun x nz => v.range x (active x nz).2,fun i => ?_⟩
  · obtain ⟨large,src⟩ := active x nz
    exact max_le (v.floor x src) ((div_le_iff₀' hs).mpr
      ((Nat.cast_le.mpr large).trans (v.range x src)))
  · refine (Finset.sum_le_sum fun x _ => ?_).trans (v.mass i)
    by_cases hit : i∈V.region x <;> by_cases large : R≤(V.region x).card <;>
      simp [Interaction.long,select,weight,hit,large]
    positivity

/-- Long terms can pay an exponentially small gap fee at the same spatial
exponent that is used for the active interaction. -/
theorem DegreeBudget.long_bounded {V : Interaction L ι} {d : ι → ℝ} {p s μ θ b : ℝ}
    (v : DegreeBudget V d p s μ θ b) (hp : 0≤p) (hs : 0<s) (ht : 0≤θ) (R : ℕ) :
    (V.long R).Bounded μ (Real.exp (-θ*max p (R/s))*b) := by
  simpa using (v.long hs R).withdraw (hp.trans (le_max_left ..)) ht (le_refl 0) (by simp)

/-- Recover a single resummed tag from two bounds on the *same* interaction.
The new tag preserves both the minimum order and the cost of its support. -/
theorem degreeBudget_of_two_bounds (V : Interaction L ι) {p s μ θ b : ℝ}
    (hs : 0<s) (low : V.Bounded μ (Real.exp (-θ*p)*b))
    (high : V.Bounded (μ+θ/s) b) :
    DegreeBudget V (fun x => max p ((V.region x).card/s)) p s μ θ (2*b) := by
  refine ⟨fun x _ => le_max_left ..,fun x _ => ?_,?_⟩
  · exact (div_le_iff₀' hs).mp (le_max_right p ((V.region x).card/s))
  intro i
  have sum : (∑ x, if i∈V.region x then Real.exp (θ*max p ((V.region x).card/s))*V.weight μ x else 0) ≤
      Real.exp (θ*p)*(∑ x, if i∈V.region x then V.weight μ x else 0) +
      (∑ x, if i∈V.region x then V.weight (μ+θ/s) x else 0) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases hit : i∈V.region x
    · simp only [hit,ite_true]
      rcases le_total p ((V.region x).card/s) with h|h
      · rw [max_eq_right h]
        have eq : Real.exp (θ*((V.region x).card/s))*V.weight μ x = V.weight (μ+θ/s) x := by
          unfold weight
          rw [← mul_assoc,← Real.exp_add]
          congr 2
          ring
        rw [eq]
        exact le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (weight_nonneg ..))
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (weight_nonneg ..)
    · simp [hit]
  apply sum.trans
  refine (add_le_add (mul_le_mul_of_nonneg_left (low i) (Real.exp_pos _).le) (high i)).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add,show θ*p+ -θ*p=0 by ring,Real.exp_zero]; ring

/-- The infinite Lie tail has minimum order q+N*p in the original physical
interaction. The spatial exponent μ survives the step. The finite sum of
the spent order weights controls how often this operation can be repeated. -/
theorem DegreeBudget.lieTail {A : Interaction L ι} {V : Interaction L κ} {d : ι → ℝ} {e : κ → ℝ}
    {p r s μ θ θ' a b ℓ : ℝ} (ga : DegreeBudget A d p s μ θ a) (vb : DegreeBudget V e r s μ θ b)
    (hp : 0≤p) (hr : 0≤r) (hs : 0<s) (hm : 0≤μ) (ht : 0≤θ') (hℓ : 0<ℓ)
    (ha : 0≤a) (hb : 0≤b) (room : θ'+ℓ*s≤θ)
    (N : ℕ) (c : ℕ → ℝ) (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹)
    (ne : ∀ j, (V.region j).Nonempty) (small : 4*Real.exp 1*a/ℓ<1) :
    let q := 4*Real.exp 1*a/ℓ
    DegreeBudget (Interaction.lieTail A V (fromOrder N c))
      (fun S => max (r+N*p) (S.card/s)) (r+N*p) s μ θ' (2*(b*q^N/(1-q))) := by
  intro q
  have q0 : 0≤q := by dsimp [q]; positivity
  let t := Real.exp (-θ'*p)
  have tp : 0<t := Real.exp_pos _
  have t1 : t≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have rat : q*t≤q := mul_le_of_le_one_right q0 t1
  have qlt : q*t<1 := rat.trans_lt small
  have price (y : ℝ) : 4*Real.exp 1*y/(μ+ℓ-μ) = 4*Real.exp 1*y/ℓ := by ring
  have al := ga.withdraw hp ht hℓ.le room
  have bl := vb.withdraw hr ht hℓ.le room
  have low := lieTail_bounded_fromOrder A V N c co ne hm (show μ<μ+ℓ by linarith)
    (mul_nonneg tp.le ha) (mul_nonneg (Real.exp_pos _).le hb) al bl
    (by rw [price]; change 4*Real.exp 1*(t*a)/ℓ < 1; convert qlt using 1; dsimp [q]; ring)
  have same : 4*Real.exp 1*(Real.exp (-θ'*p)*a)/(μ+ℓ-μ) = q*t := by dsimp [t,q]; ring
  dsimp only at low
  rw [same] at low
  let h := θ'/s
  have h0 : 0≤h := div_nonneg ht hs.le
  have highroom : 0+(h+ℓ)*s≤θ := by
    dsimp only [h]; rw [zero_add,add_mul,div_mul_cancel₀ _ hs.ne']; exact room
  have ah := ga.withdraw hp le_rfl (add_nonneg h0 hℓ.le) highroom
  have bh := vb.withdraw hr le_rfl (add_nonneg h0 hℓ.le) highroom
  simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,← add_assoc] at ah bh
  have upper := lieTail_bounded_fromOrder A V N c co ne (add_nonneg hm h0)
    (show μ+h<μ+h+ℓ by linarith) ha hb ah bh (by simpa only [add_sub_cancel_left] using small)
  dsimp only at upper
  rw [add_sub_cancel_left] at upper
  apply degreeBudget_of_two_bounds _ hs _ upper
  intro i
  refine (low i).trans ?_
  have prod : Real.exp (-θ'*r)*b*(q*t)^N =
      Real.exp (-θ'*(r+N*p))*(b*q^N) := by
    rw [mul_pow,show t^N=Real.exp ((N:ℝ)*(-θ'*p)) from (Real.exp_nat_mul ..).symm]
    rw [show -θ'*(r+N*p)= -θ'*r+N*(-θ'*p) by ring,Real.exp_add]; ring
  rw [prod,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact div_le_div_of_nonneg_left (mul_nonneg hb (pow_nonneg q0 _)) (sub_pos.mpr small) (by linarith)

end BoundedMBL.Interaction
