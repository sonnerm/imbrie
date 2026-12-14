import imbrie.PrefixInventorySeries

/-! Inventory carried through the degree selection, inverse, and the entire fresh series. -/
noncomputable section
open MBL
open scoped Classical
namespace ImbrieModel.Prefix.Inventory
open Birth.Stage (Cutoff Numerics)
variable {L N : ℕ}

def bank (s : State L N) (δ B : ℝ) : Prop :=
  ∀ d i, inv (s.diagonal ++ s.regular) d i ≤ δ*B^d

def chosen (s : State L N) (j : ℕ) := s.regular.filter (select j)
def offSeeds (s : State L N) (j : ℕ) := (chosen s j).map offPart
def ordinarySeeds (s : State L N) (j : ℕ) :=
  (s.diagonal ++ (chosen s j).map diagonalPart) ++ s.regular.filter fun x => !select j x

structure Conditions (χ : Cutoff) (n : Numerics) (mask : ℤ → Bool) (ω : Disorder) (C : ℝ) : Prop where
  positiveThreshold : 0 < n.τ0
  positiveEpsilon : 0 < n.ε
  hard : ∀ z, mask z = true → n.τ0 ≤ |transverse ω z|
  amplitude : ∀ z, |transverse ω z| ≤ 1
  nonneg : 0 ≤ C
  profile : ∀ u, |χ.χ u| ≤ C

theorem Conditions.positive {χ n mask ω C} (h : Conditions χ n mask ω C) : 0 < δstar n :=
  mul_pos h.positiveThreshold (Real.rpow_pos_of_pos h.positiveEpsilon _)

theorem inv_pinch (xs : List (Regular L)) (p : Regular L → ℝ) (hp : ∀ x, |p x| ≤ 1) (d : ℕ) (i : ℤ) :
    inv (xs.map fun x => scale (p x) x) d i ≤ inv xs d i := by
  have h := inv_map xs (fun x => scale (p x) x) 1 (fun _ => rfl) (fun _ => rfl)
    (fun x _ => (amp_scale _ _).trans (mul_le_mul_of_nonneg_right (hp x) (amp_nonneg x))) d i
  simpa using h

structure InputBound (gs : List (Generator L)) (off ordinary : List (Regular L)) (j : ℕ) (C δ B : ℝ) : Prop where
  grade : ∀ g ∈ gs, g.degree = j
  genShort : ∀ g ∈ gs, Short g
  offShort : ∀ x ∈ off, Short x
  ordinaryShort : ∀ x ∈ ordinary, Short x
  genInv : ∀ i, inv gs j i ≤ C*B^j
  offInv : ∀ d i, inv off d i ≤ δ*B^d
  ordinaryInv : ∀ d i, inv ordinary d i ≤ (3*δ)*B^d

theorem input_bound {χ n mask ω C} (h : Conditions χ n mask ω C) (o : ℤ) (s : State L N) (j : ℕ)
    {B : ℝ} (bd : bank s (δstar n) B)
    (diag : ∀ x ∈ s.diagonal, Good mask o x) (reg : ∀ x ∈ s.regular, Good mask o x) :
    InputBound (generators χ n ω o j s) (offSeeds s j) (ordinarySeeds s j) j C (δstar n) B := by
  have chosenGood : ∀ x ∈ chosen s j, Good mask o x := fun x hx => reg x (List.mem_filter.mp hx).1
  have offGood : ∀ x ∈ offSeeds s j, Good mask o x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact chosenGood y hy
  have V d i : inv s.regular d i ≤ δstar n*B^d := by
    have hb := bd d i
    rw [inv_append] at hb
    linarith [inv_nonneg s.diagonal d i]
  have sel d i := (inv_filter s.regular (select j) d i).trans (V d i)
  have O d i : inv (offSeeds s j) d i ≤ δstar n*B^d := by
    apply (inv_pinch (chosen s j) (fun x => if x.flip = 0 then 0 else 1) (by intro x; split <;> norm_num) d i).trans
    exact sel d i
  refine ⟨?_,?_,fun x hx => (offGood x hx).1,?_,?_,O,?_⟩
  · intro g hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    change x.degree = j
    simpa [select] using (List.mem_filter.mp hx).2
  · intro g hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    exact (offGood p hp).1
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact (diag x hx).1
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact (chosenGood y hy).1
    · exact (reg x (List.mem_filter.mp hx).1).1
  · intro i
    apply (inv_map (offSeeds s j) (invert χ n ω o) (C/δstar n) (fun _ => rfl) (fun _ => rfl)
      (fun x hx => amp_invert χ n ω o x h.nonneg h.profile h.positive
        (cutoff_lower n (offGood x hx).2 h.hard h.positiveEpsilon)) j i).trans
    apply (mul_le_mul_of_nonneg_left (O j i) (div_nonneg h.nonneg h.positive.le)).trans_eq
    field_simp [h.positive.ne']
  · intro d i
    have hd := bd d i
    rw [inv_append] at hd
    have a := inv_pinch (chosen s j) (fun x => if x.flip = 0 then 1 else 0) (by intro x; split <;> norm_num) d i
    have b := inv_filter s.regular (fun x => !select j x) d i
    have e := sel d i
    simp only [ordinarySeeds,inv_append]
    change inv ((chosen s j).map diagonalPart) d i ≤ inv (chosen s j) d i at a
    change inv (chosen s j) d i ≤ _ at e
    linarith [V d i,inv_nonneg s.regular d i]

def growth (C : ℝ) := 8 * Real.exp (12*C)

theorem fresh_inventory {gs : List (Generator L)} {off ordinary : List (Regular L)} {j C δ B}
    (h : InputBound gs off ordinary j C δ B) (c0 : 0 ≤ C) (δ0 : 0 ≤ δ) (b0 : 0 ≤ B)
    (N d : ℕ) (i : ℤ) : inv (finiteWords N (correction gs off ordinary)) d i ≤
      Real.exp (rate C d) * (4*δ*B^d) := by
  let p (m : ℕ) := (m:ℝ) / (m+1).factorial
  let f (m : ℕ) := (m.factorial : ℝ)⁻¹
  have hp (m : ℕ) : |p m| ≤ (m.factorial : ℝ)⁻¹ := by
    dsimp [p]
    rw [abs_of_nonneg (by positivity),Nat.factorial_succ,Nat.cast_mul,inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    nlinarith [show 0 ≤ (m.factorial : ℝ) by positivity]
  have P := series_inventory gs off j c0 b0 δ0 h.grade h.genShort h.offShort h.genInv h.offInv p hp N d i
  have F := series_inventory gs ordinary j c0 b0 (mul_nonneg (by norm_num) δ0) h.grade h.genShort
    h.ordinaryShort h.genInv h.ordinaryInv f (fun _ => (abs_of_nonneg (by positivity)).le) N d i
  rw [inv_finiteWords]
  simp only [correction,inv_append,Finset.sum_add_distrib]
  apply (add_le_add P F).trans_eq
  ring

theorem advance_inventory {χ n mask ω C} (h : Conditions χ n mask ω C) (o : ℤ) (s : State L N)
    (j : ℕ) {B : ℝ} (b0 : 0 ≤ B) (bd : bank s (δstar n) B)
    (diag : ∀ x ∈ s.diagonal, Good mask o x) (reg : ∀ x ∈ s.regular, Good mask o x) :
    bank (advance χ n ω o j s) (δstar n) (growth C * B) := by
  have inp := input_bound h o s j bd diag reg
  intro d i
  by_cases hd : d = 0
  · subst d
    rw [inv_vanish _ _ _ (fun x _ => x.positive.ne')]
    simp [h.positive.le]
  · have D : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    have E : Real.exp (rate C d) ≤ (Real.exp (12*C))^d := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      unfold rate
      nlinarith [mul_nonneg (sub_nonneg.mpr D) h.nonneg]
    have a := inp.ordinaryInv d i
    have f := fresh_inventory inp h.nonneg h.positive.le b0 N d i
    let gs := generators χ n ω o j s
    let fr := finiteWords N (correction gs (offSeeds s j) (ordinarySeeds s j))
    change inv (_ ++ (_ ++ fr)) d i ≤ _
    rw [← List.append_assoc,inv_append]
    change inv (ordinarySeeds s j) d i + inv fr d i ≤ _
    have one : 1 ≤ (Real.exp (12*C))^d := one_le_pow₀ (Real.one_le_exp (by linarith [h.nonneg]))
    have eight : (8:ℝ) ≤ 8^d := by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 8 by norm_num) (Nat.one_le_iff_ne_zero.mpr hd)
    have v0 := mul_nonneg h.positive.le (pow_nonneg b0 d)
    calc _ ≤ (3*δstar n)*B^d + Real.exp (rate C d)*(4*δstar n*B^d) := add_le_add a f
         _ ≤ 8 * (Real.exp (12*C))^d * (δstar n*B^d) := by
           nlinarith [mul_nonneg (sub_nonneg.mpr E) v0, mul_nonneg (sub_nonneg.mpr one) v0]
         _ ≤ 8^d * (Real.exp (12*C))^d * (δstar n*B^d) := by gcongr
         _ = δstar n*(growth C * B)^d := by simp only [growth,mul_pow]; ring

end ImbrieModel.Prefix.Inventory
