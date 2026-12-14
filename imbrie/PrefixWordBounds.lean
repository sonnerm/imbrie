import imbrie.PrefixWords

/-! Absolute convergence before summing the words of equal depth. -/
noncomputable section
open MBL Matrix BoundedMBL.Interaction
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Prefix
variable {L : ℕ}

def mass {b : Bool} (xs : List (Term L b)) : ℝ := (xs.map fun x => ‖x.value‖).sum

theorem mass_nonneg {b : Bool} (xs : List (Term L b)) : 0 ≤ mass xs :=
  List.sum_nonneg fun x hx => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx; exact norm_nonneg _

theorem children_mass (g : Generator L) (xs : List (Regular L)) :
    mass (children g xs) ≤ (2 * ‖g.value‖) * mass xs := by
  induction xs with
  | nil => simp [mass,children]
  | cons x xs ih =>
    have hb : ‖(bracket g x).value‖ ≤ (2*‖g.value‖)*‖x.value‖ := by
      rw [bracket_value,ad_apply]
      linarith [norm_sub_le (g.value*x.value) (x.value*g.value),norm_mul_le g.value x.value,
        norm_mul_le x.value g.value, mul_comm ‖x.value‖ ‖g.value‖]
    change mass ((if Joins g.visit x.visit then [bracket g x] else []) ++ children g xs) ≤
      (2*‖g.value‖) * (‖x.value‖ + mass xs)
    rw [mul_add]
    split
    · exact add_le_add hb ih
    · exact ih.trans (le_add_of_nonneg_left (by positivity))

theorem layer_mass (gs : List (Generator L)) (xs : List (Regular L)) (k : ℕ) :
    mass (layer gs xs k) ≤ (2 * mass gs)^k * mass xs := by
  have attach (ys : List (Regular L)) (G : List (Generator L)) :
      mass (G.flatMap fun g => children g ys) ≤ (2 * mass G) * mass ys := by
    induction G with
    | nil => simp [mass]
    | cons g G ih =>
      rw [List.flatMap_cons]
      have eq (a b : List (Regular L)) : mass (a++b) = mass a + mass b := by simp [mass]
      rw [eq]
      change _ ≤ (2*(‖g.value‖+mass G))*mass ys
      linarith [children_mass g ys]
  induction k with
  | zero => simp [layer]
  | succ k ih =>
    apply (attach (layer gs xs k) gs).trans
    rw [pow_succ']
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left ih (mul_nonneg (show 0 ≤ (2 : ℝ) by norm_num) (mass_nonneg gs))

theorem mass_scaled (c : ℝ) (xs : List (Regular L)) :
    mass (xs.map (scale c)) = |c| * mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    change ‖(scale c x).value‖ + mass (xs.map _) = |c| * (‖x.value‖ + mass xs)
    rw [scale_value,norm_smul,Complex.norm_real,Real.norm_eq_abs,ih,mul_add]

/-- The common dominating sequence works for full, principal, and integral transport. -/
theorem absolute_layers (gs : List (Generator L)) (xs : List (Regular L)) (c : ℕ → ℝ)
    (hc : ∀ k, |c k| ≤ (k.factorial : ℝ)⁻¹) :
    Summable fun k => mass ((layer gs xs k).map (scale (c k))) := by
  apply Summable.of_nonneg_of_le (fun _ => mass_nonneg _) _
    ((Real.summable_pow_div_factorial (2*mass gs)).mul_right (mass xs))
  intro k
  rw [mass_scaled]
  calc |c k| * mass (layer gs xs k) ≤ (k.factorial : ℝ)⁻¹ * ((2*mass gs)^k * mass xs) :=
         mul_le_mul (hc k) (layer_mass gs xs k) (mass_nonneg _) (by positivity)
       _ = _ := by ring

theorem absolute_principal (gs : List (Generator L)) (xs : List (Regular L)) :
    Summable fun k => mass ((layer gs xs k).map (scale ((k : ℝ)/(k+1).factorial))) := by
  apply absolute_layers
  intro k
  rw [abs_of_nonneg (by positivity),Nat.factorial_succ,Nat.cast_mul,inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast
  nlinarith [show 0 ≤ (k.factorial : ℝ) by positivity]

theorem absolute_integral (gs : List (Generator L)) (xs : List (Regular L)) :
    Summable fun k => mass ((layer gs xs k).map (scale ((k+1).factorial : ℝ)⁻¹)) := by
  apply absolute_layers
  intro k
  rw [abs_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))

theorem absolute_full (gs : List (Generator L)) (xs : List (Regular L)) :
    Summable fun k => mass ((layer gs xs k).map (scale (k.factorial : ℝ)⁻¹)) :=
  absolute_layers _ _ _ fun _ => (abs_of_nonneg (by positivity)).le

end ImbrieModel.Prefix
