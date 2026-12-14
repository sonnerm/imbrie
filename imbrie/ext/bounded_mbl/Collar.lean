import Mathlib

/-!
# The exponent of a binary resonance tree

The gap allowed at a merge is measured in units of its smaller child.
This is a geometric condition on an individual tree.
-/

noncomputable section
namespace BoundedMBL

/-- Exponent at which two equal children have the same total cost as their hull. -/
def collarExponent (κ : ℝ) : ℝ := Real.log 2 / Real.log (2 + κ)

theorem collarExponent_pos {κ : ℝ} (hκ : 0 ≤ κ) : 0 < collarExponent κ :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by linarith))

theorem collarExponent_le_one {κ : ℝ} (hκ : 0 ≤ κ) : collarExponent κ ≤ 1 := by
  apply (div_le_one (Real.log_pos (by linarith : 1 < 2 + κ))).mpr
  exact Real.log_le_log (by norm_num) (by linarith)

theorem collarExponent_equal_children {κ : ℝ} (hκ : 0 ≤ κ) :
    (2 + κ) ^ collarExponent κ = 2 := by
  rw [Real.rpow_def_of_pos (by linarith), collarExponent,
    mul_comm (Real.log (2+κ)), div_mul_cancel₀ _ (Real.log_pos (by linarith : 1 < 2+κ)).ne',
    Real.exp_log (by norm_num)]

/-- Every exponent below one lies below the geometric threshold for sufficiently
small positive collars. -/
theorem eventually_lt_collarExponent {β : ℝ} (hβ : β < 1) :
    ∀ᶠ κ in nhds (0 : ℝ), β < collarExponent κ := by
  have hlog : Real.log (2 + (0 : ℝ)) ≠ 0 := by
    rw [add_zero]
    exact (Real.log_pos (by norm_num)).ne'
  have hc : ContinuousAt collarExponent 0 := by
    unfold collarExponent
    have hsum : ContinuousAt (fun x : ℝ => 2+x) 0 := continuousAt_const.add continuousAt_id
    have hden : ContinuousAt (fun x : ℝ => Real.log (2+x)) 0 := hsum.log (by norm_num)
    exact continuousAt_const.div hden hlog
  have hzero : collarExponent 0 = 1 := by
    simp [collarExponent, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  exact hc.tendsto.eventually_const_lt (hzero.symm ▸ hβ)

private theorem collar_bound_ordered {κ a b : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hab : a ≤ b) :
    (a + b + κ*a) ^ collarExponent κ ≤ a ^ collarExponent κ + b ^ collarExponent κ := by
  let p := collarExponent κ
  let c := (1+κ)*a
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : 0 < p := collarExponent_pos hκ
  have hp1 : p ≤ 1 := collarExponent_le_one hκ
  have hd (x : ℝ) (hx : a ≤ x) : HasDerivAt (fun y : ℝ => (y+c)^p-y^p)
      (p*(x+c)^(p-1) - p*x^(p-1)) x := by
    have hx0 : 0 < x := ha.trans_le hx
    have hxc : 0 < x+c := by linarith
    have h := ((hasDerivAt_id x).add_const c).rpow_const (p := p) (Or.inl hxc.ne')
    simpa [Pi.sub_def] using h.sub (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx0.ne'))
  have hanti : AntitoneOn (fun x : ℝ => (x+c)^p-x^p) (Set.Ici a) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx0 : 0 < x := ha.trans_le (interior_subset hx : x ∈ Set.Ici a)
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)) hp.le)
  have hm := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hab) hab
  change (b+c)^p - b^p ≤ (a+c)^p-a^p at hm
  rw [show a+c = (2+κ)*a by dsimp [c]; ring, Real.mul_rpow (by linarith) ha.le,
    show (2+κ)^p = 2 from collarExponent_equal_children hκ] at hm
  change (a+b+κ*a)^p ≤ a^p+b^p
  rw [show a+b+κ*a = b+c by dsimp [c]; ring]
  linarith

/-- A collar proportional to the smaller block preserves the power-cost inequality
also for unequal children. Equality for equal children makes the exponent sharp. -/
theorem collar_merge_bound {κ a b g : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (hb : 0 < b)
    (hg : 0 ≤ g) (hgap : g ≤ κ * min a b) :
    (a+b+g) ^ collarExponent κ ≤ a ^ collarExponent κ + b ^ collarExponent κ := by
  refine (Real.rpow_le_rpow (by positivity) (show a+b+g ≤ a+b+κ*min a b by linarith) (collarExponent_pos hκ).le).trans ?_
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact collar_bound_ordered hκ ha hab
  · rw [min_eq_right hba, add_comm a b, add_comm (a ^ _) (b ^ _)]
    exact collar_bound_ordered hκ hb hba

/-- A finite fusion history with unit leaves. `span` counts physical length and
`cost` counts the leaves charged by a probability estimate. -/
inductive CollarTree (κ : ℝ) : ℝ → ℕ → Prop
  | site : CollarTree κ 1 1
  | merge {a b : ℝ} {m n : ℕ} (left : CollarTree κ a m) (right : CollarTree κ b n)
      (g : ℝ) (hg : 0 ≤ g) (hgap : g ≤ κ * min a b) : CollarTree κ (a+b+g) (m+n)

theorem CollarTree.cost_bound {κ span : ℝ} {cost : ℕ} (tree : CollarTree κ span cost)
    (hκ : 0 ≤ κ) : span ^ collarExponent κ ≤ cost := by
  suffices h : 0 < span ∧ span ^ collarExponent κ ≤ cost from h.2
  induction tree with
  | site => simp
  | merge left right g hg hgap hl hr =>
    exact ⟨by linarith [hl.1, hr.1], (collar_merge_bound hκ hl.1 hr.1 hg hgap).trans
      (by push_cast; exact add_le_add hl.2 hr.2)⟩

/-- With a collar proportional to the larger child, adjoining a singleton can break
the power-cost inequality at any positive exponent. -/
theorem large_collar_breaks_power {κ p : ℝ} (hκ : 0 < κ) (hp : 0 < p) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ)^p + 1 < ((n : ℝ) + 1 + κ*n)^p := by
  let c := (1+κ)^p - 1
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_rpow (by linarith) hp)
  obtain ⟨n, hn⟩ := exists_nat_gt ((1/c)^(1/p))
  have hn0 : 0 < (n : ℝ) := (Real.rpow_pos_of_pos (by positivity) _).trans hn
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity : 0 ≤ 1/c) _) hn hp
  rw [← Real.rpow_mul (by positivity : 0 ≤ 1/c), one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
  have hprod : 1 < c * (n : ℝ)^p := by
    simpa only [mul_comm] using (div_lt_iff₀ hc).mp hpow
  refine ⟨n, by exact_mod_cast (show 0 < (n : ℝ) from hn0), ?_⟩
  calc
    _ < (1+κ)^p * (n : ℝ)^p := by dsimp [c] at hprod; linarith
    _ = ((1+κ)*n)^p := (Real.mul_rpow (by linarith) hn0.le).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) hp.le

end BoundedMBL
