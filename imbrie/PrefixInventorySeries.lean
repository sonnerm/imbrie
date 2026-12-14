import imbrie.PrefixInventoryAttach

noncomputable section
open MBL
open scoped Classical
namespace ImbrieModel.Prefix.Inventory
variable {L : ℕ} {b b' : Bool}

theorem inv_cons (x : Term L b) (xs : List (Term L b)) (d : ℕ) (i : ℤ) :
    inv (x::xs) d i = atSite d i x + inv xs d i := by simp only [inv_tally]; rfl

theorem inv_filter (xs : List (Term L b)) (f : Term L b → Bool) (d : ℕ) (i : ℤ) :
    inv (xs.filter f) d i ≤ inv xs d i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : f x <;> simp [e,inv_cons] <;> linarith [site_nonneg d i x]

theorem inv_map (xs : List (Term L b)) (f : Term L b → Term L b') (c : ℝ)
    (hd : ∀ x, (f x).degree = x.degree) (hv : ∀ x, (f x).visit = x.visit)
    (ha : ∀ x ∈ xs, amp (f x) ≤ c*amp x) (d : ℕ) (i : ℤ) :
    inv (xs.map f) d i ≤ c*inv xs d i := by
  induction xs with
  | nil => simp [inv]
  | cons x xs ih =>
    rw [List.map_cons,inv_cons,inv_cons,mul_add]
    apply add_le_add _ (ih fun y hy => ha y (by simp [hy]))
    by_cases h : x.degree = d ∧ x.visit.Mem i
    · simpa [atSite,hd,hv,h] using ha x (by simp)
    · simp [atSite,hd,hv,h]

theorem inv_scaled (xs : List (Regular L)) (c : ℝ) (d : ℕ) (i : ℤ) :
    inv (xs.map (scale c)) d i ≤ |c| * inv xs d i :=
  inv_map xs (scale c) |c| (fun _ => rfl) (fun _ => rfl) (fun x _ => amp_scale c x) d i

theorem inv_vanish (xs : List (Term L b)) (d : ℕ) (i : ℤ) (h : ∀ x ∈ xs, x.degree ≠ d) :
    inv xs d i = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [inv_cons,atSite,h x (by simp),ih fun y hy => h y (by simp [hy])]

def rate (C : ℝ) (d : ℕ) := 4*(2*(d:ℝ)+1)*C

theorem short_layer (gs : List (Generator L)) (xs : List (Regular L))
    (hg : ∀ g ∈ gs, Short g) (hx : ∀ x ∈ xs, Short x) (k : ℕ) :
    ∀ y ∈ layer gs xs k, Short y := by
  have X : ∀ x ∈ xs, Good (fun _ => true) 0 x := fun x h => ⟨hx _ h,x.visit.lo,⟨le_rfl,by simp [Birth.Geometry.Ival.hi]⟩,rfl⟩
  exact fun y hy => (good_layer hg X k y hy).1

theorem layer_inventory (gs : List (Generator L)) (xs : List (Regular L)) (j : ℕ)
    {C B X : ℝ} (c0 : 0 ≤ C) (b0 : 0 ≤ B) (x0 : 0 ≤ X)
    (gd : ∀ g ∈ gs, g.degree = j) (sg : ∀ g ∈ gs, Short g) (sx : ∀ x ∈ xs, Short x)
    (G : ∀ i, inv gs j i ≤ C*B^j) (V : ∀ d i, inv xs d i ≤ X*B^d) (k d : ℕ) (i : ℤ) :
    inv (layer gs xs k) d i ≤ (rate C d)^k * (X*B^d) := by
  induction k generalizing d i with
  | zero => simpa [layer] using V d i
  | succ k ih =>
    have r0 (q : ℕ) : 0 ≤ rate C q := by unfold rate; positivity
    by_cases low : d < j
    · rw [inv_vanish]
      · positivity [r0 d]
      · intro x hx eq
        have h := layer_floor gs xs j (fun g hg => (gd g hg).ge) (k+1) x hx
        rw [Nat.succ_mul] at h
        omega
    · have h := attach_bound gs (layer gs xs k) j d i gd sg (short_layer gs xs sg sx k) G
          (ih (d-j))
      apply h.trans
      have step : rate C (d-j) ≤ rate C d := by
        unfold rate
        apply mul_le_mul_of_nonneg_right _ c0
        have ht : ((d-j : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d j
        linarith
      have p := pow_le_pow_left₀ (r0 _) step k
      have factor : B^j * B^(d-j) = B^d := by rw [← pow_add]; congr 1; omega
      calc _ ≤ (4*(2*(d:ℝ)+1))*(C*B^j)*((rate C d)^k*(X*B^(d-j))) := by gcongr
           _ = (rate C d)^(k+1)*(X*B^d) := by rw [pow_succ,← factor]; unfold rate; ring

theorem inv_finiteWords (N : ℕ) (f : ℕ → List (Regular L)) (d : ℕ) (i : ℤ) :
    inv (finiteWords N f) d i = ∑ k ∈ Finset.range N, inv (f k) d i := by
  induction N with
  | zero => simp [finiteWords,inv]
  | succ k ih => simp [finiteWords,List.range_succ,Finset.sum_range_succ,inv_append,← ih,finiteWords]

/-- The depth sum is bounded uniformly in the horizon, also for any larger fresh-series cutoff. -/
theorem series_inventory (gs : List (Generator L)) (xs : List (Regular L)) (j : ℕ)
    {C B X : ℝ} (c0 : 0 ≤ C) (b0 : 0 ≤ B) (x0 : 0 ≤ X)
    (gd : ∀ g ∈ gs, g.degree = j) (sg : ∀ g ∈ gs, Short g) (sx : ∀ x ∈ xs, Short x)
    (G : ∀ i, inv gs j i ≤ C*B^j) (V : ∀ d i, inv xs d i ≤ X*B^d)
    (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ (m.factorial : ℝ)⁻¹) (N d : ℕ) (i : ℤ) :
    (∑ k ∈ Finset.range N, inv ((layer gs xs (k+1)).map (scale (c (k+1)))) d i) ≤
      Real.exp (rate C d) * (X*B^d) := by
  let r := rate C d
  have r0 : 0 ≤ r := by dsimp [r,rate]; positivity
  have point (k : ℕ) :
      inv ((layer gs xs (k+1)).map (scale (c (k+1)))) d i ≤
        (r^(k+1)/((k+1).factorial : ℝ)) * (X*B^d) := by
    apply (inv_scaled ..).trans
    have h := mul_le_mul (hc (k+1)) (layer_inventory gs xs j c0 b0 x0 gd sg sx G V (k+1) d i)
      (inv_nonneg ..) (by positivity)
    apply h.trans_eq
    dsimp [r]
    ring
  apply (Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => point k).trans
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg x0 (pow_nonneg b0 _))
  apply le_trans _ (Real.sum_le_exp_of_nonneg r0 (N+1))
  rw [Finset.sum_range_succ']
  simp

end ImbrieModel.Prefix.Inventory
