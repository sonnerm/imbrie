import imbrie.GraphPhysicalClasses

/-! # Value and field response with separate exponents

The class words of the old run bound a row of degree `n` by `ε^(19n)` and its
field slope by `ε^(17n)`. In the interval-graded run the degree of a new key
exceeds the sum of its constituents' degrees by the hole charge, and nothing
in a product of constituents pays for the hole. This file keeps the two
exponents free.

* `HResp ε L a φ w f`: `|f| ≤ w·ε^a` and `|f'| ≤ L·w·ε^φ` on the whole line.
* `HResp.attach`: multiplying by an extended generator of degree `d` whose
  numerator has exponents `(aG, φG)` adds `19d` to the value exponent, because
  the cap is at `ε^(19d)` whatever the numerator is, and gives any field
  exponent `φ'` with `φ' ≤ φ + 19d` and `φ' + d ≤ a + φG`.
* `RowResp ε L m f`: the invariant for a row of degree `m`, namely
  `HResp ε L (4m) ⌈m/2⌉ 22^(m-1) f`.
* `grouped_resp`: a multiset key with seed of degree `m ≥ c₀` and `p` children
  of degrees in `[c₀, 2c₀]`, all satisfying `RowResp`, has exponents
  `4(n + 3c₀p)` and `⌈(n + 3c₀p)/2⌉`, with `n` the sum of the degrees. So the
  invariant survives a hole charge of up to `3c₀` per child.
-/

noncomputable section
open MBL Finset
namespace ImbrieModel.GraphRotation.IntervalGraded.HoleSlope
open GraphPhysicalClasses GraphFloorResponse
attribute [local instance] Classical.propDecidable

/-- Bounds along one longitudinal fiber with independent value and field exponents. -/
structure HResp (ε L : ℝ) (a φ : ℕ) (w : ℝ) (f : ℝ → ℝ) : Prop where
  mass_nonneg : 0 ≤ w
  smooth : ContDiff ℝ 1 f
  value : ∀ x, |f x| ≤ w * ε^a
  field : ∀ x, |deriv f x| ≤ L*w * ε^φ

theorem HResp.zero {ε L w : ℝ} (a φ : ℕ) (he : 0 ≤ ε) (hL : 0 ≤ L) (hw : 0 ≤ w) :
    HResp ε L a φ w (fun _ => 0) where
  mass_nonneg := hw
  smooth := contDiff_const
  value _ := by rw [abs_zero]; positivity
  field _ := by rw [deriv_const, abs_zero]; positivity

theorem HResp.const {ε L w c : ℝ} {a : ℕ} (φ : ℕ) (he : 0 ≤ ε) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hc : |c| ≤ w*ε^a) : HResp ε L a φ w (fun _ => c) where
  mass_nonneg := hw
  smooth := contDiff_const
  value _ := hc
  field _ := by rw [deriv_const, abs_zero]; positivity

theorem HResp.weaken {ε L w w' : ℝ} {a a' φ φ' : ℕ} {f : ℝ → ℝ} (h : HResp ε L a φ w f)
    (he : 0 ≤ ε) (small : ε ≤ 1) (hL : 0 ≤ L) (ha : a' ≤ a) (hφ : φ' ≤ φ) (hw : w ≤ w') :
    HResp ε L a' φ' w' f where
  mass_nonneg := h.mass_nonneg.trans hw
  smooth := h.smooth
  value x := (h.value x).trans (mul_le_mul hw (pow_le_pow_of_le_one he small ha)
    (by positivity) (h.mass_nonneg.trans hw))
  field x := (h.field x).trans (mul_le_mul (mul_le_mul_of_nonneg_left hw hL)
    (pow_le_pow_of_le_one he small hφ) (by positivity)
    (mul_nonneg hL (h.mass_nonneg.trans hw)))

theorem HResp.add {ε L w v : ℝ} {a φ : ℕ} {f g : ℝ → ℝ}
    (hf : HResp ε L a φ w f) (hg : HResp ε L a φ v g) :
    HResp ε L a φ (w+v) (fun x => f x + g x) where
  mass_nonneg := add_nonneg hf.mass_nonneg hg.mass_nonneg
  smooth := hf.smooth.add hg.smooth
  value x := (abs_add_le _ _).trans ((add_le_add (hf.value x) (hg.value x)).trans_eq (by ring))
  field x := by
    rw [deriv_fun_add (hf.smooth.differentiable (by norm_num) x)
      (hg.smooth.differentiable (by norm_num) x)]
    exact (abs_add_le _ _).trans ((add_le_add (hf.field x) (hg.field x)).trans_eq (by ring))

theorem HResp.scale {ε L w : ℝ} {a φ : ℕ} {f : ℝ → ℝ} (hf : HResp ε L a φ w f) (c : ℝ) :
    HResp ε L a φ (|c| * w) (fun x => c*f x) where
  mass_nonneg := mul_nonneg (abs_nonneg _) hf.mass_nonneg
  smooth := contDiff_const.mul hf.smooth
  value x := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf.value x) (abs_nonneg _)).trans_eq (by ring)
  field x := by
    rw [deriv_const_mul_field, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf.field x) (abs_nonneg _)).trans_eq (by ring)

theorem HResp.sum {ι : Type*} (S : Finset ι) {ε L : ℝ} {a φ : ℕ} (he : 0 ≤ ε) (hL : 0 ≤ L)
    (f : ι → ℝ → ℝ) (w : ι → ℝ) (h : ∀ j ∈ S, HResp ε L a φ (w j) (f j)) :
    HResp ε L a φ (∑ j ∈ S, w j) (fun x => ∑ j ∈ S, f j x) := by
  induction S using Finset.induction_on with
  | empty => simpa using HResp.zero a φ he hL le_rfl
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

/-- The extended generator keeps its cap `3·ε^(19d)`. Its slope costs one floor
on the slope of the numerator, provided the value exponent of the numerator
exceeds its field exponent by `d`. -/
theorem generator_bounds {ε L w : ℝ} {d a φ : ℕ} {G : ℝ → ℝ}
    (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L) (hg : HResp ε L a φ w G) (hφ : φ + d ≤ a)
    (D : ℝ → ℝ) (hD : ContDiff ℝ 1 D) (gap : ∀ x, |deriv D x| ≤ L) (x : ℝ) :
    |generator ε d G D x| ≤ 3*ε^(19*d) ∧
    |deriv (generator ε d G D) x| ≤ 8*(L*w)*(ε^φ/ε^d) := by
  let r := ε^d
  let s := ε^(19*d)
  have hr : 0 < r := pow_pos he _
  have hs : 0 < s := pow_pos he _
  have hw := hg.mass_nonneg
  let I := fun t => floorInv r (D t)
  let raw := fun t => G t * I t
  have di := ((floorInv_smooth r).differentiable (by norm_num) (D x)).hasDerivAt.comp x
    ((hD.differentiable (by norm_num) x).hasDerivAt)
  have draw := ((hg.smooth.differentiable (by norm_num) x).hasDerivAt).mul di
  have dcap := ((cap_smooth s).differentiable (by norm_num) (raw x)).hasDerivAt.comp x draw
  have invB := floorInv_bounds hr (D x)
  have capB := cap_bounds hs (raw x)
  refine ⟨capB.1, ?_⟩
  change |deriv (cap s ∘ raw) x| ≤ _
  rw [dcap.deriv, abs_mul]
  have ha : |deriv G x * I x| ≤ (L*w*ε^φ)*(2/r) := by
    rw [abs_mul]
    exact mul_le_mul (hg.field x) invB.1 (abs_nonneg _) (by positivity)
  have hpow : ε^a ≤ ε^φ * r := by
    change ε^a ≤ ε^φ * ε^d
    rw [← pow_add]
    exact pow_le_pow_of_le_one he.le small hφ
  have hb : |G x * (deriv (floorInv r) (D x) * deriv D x)| ≤
      (w*(ε^φ*r))*((2/r^2)*L) := by
    rw [abs_mul, abs_mul]
    have hv := (hg.value x).trans (mul_le_mul_of_nonneg_left hpow hw)
    exact mul_le_mul hv (mul_le_mul invB.2 (gap x) (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)
  calc
    _ ≤ 2 * ((L*w*ε^φ)*(2/r) + (w*(ε^φ*r))*((2/r^2)*L)) := by
      apply mul_le_mul capB.2 _ (abs_nonneg _) (by norm_num)
      exact (abs_add_le _ _).trans (add_le_add ha hb)
    _ = 8*(L*w)*(ε^φ/r) := by field_simp; ring

/-- One attachment with free exponents. -/
theorem HResp.attach {ε L v w : ℝ} {a φ aG φG d φ' : ℕ} {B G : ℝ → ℝ}
    (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L)
    (hb : HResp ε L a φ v B) (hg : HResp ε L aG φG w G) (hG : φG + d ≤ aG)
    (h₁ : φ' ≤ φ + 19*d) (h₂ : φ' + d ≤ a + φG)
    (D : ℝ → ℝ) (hD : ContDiff ℝ 1 D) (gap : ∀ x, |deriv D x| ≤ L) :
    HResp ε L (a+19*d) φ' (v*(3+8*w)) (fun x => B x * generator ε d G D x) := by
  have hv := hb.mass_nonneg
  have hw := hg.mass_nonneg
  have sm : ContDiff ℝ 1 (generator ε d G D) :=
    (cap_smooth _).comp (hg.smooth.mul ((floorInv_smooth _).comp hD))
  refine ⟨by positivity, hb.smooth.mul sm, ?_, ?_⟩
  · intro x
    have ha := (generator_bounds he small hL hg hG D hD gap x).1
    rw [abs_mul]
    calc
      _ ≤ (v*ε^a)*(3*ε^(19*d)) := mul_le_mul (hb.value x) ha (abs_nonneg _) (by positivity)
      _ = (v*3)*ε^(a+19*d) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg hv hw]
  · intro x
    obtain ⟨ha, hd⟩ := generator_bounds he small hL hg hG D hD gap x
    rw [deriv_fun_mul (hb.smooth.differentiable (by norm_num) x)
      (sm.differentiable (by norm_num) x)]
    have price₁ : ε^(φ+19*d) ≤ ε^φ' := pow_le_pow_of_le_one he.le small h₁
    have price₂ : ε^a * (ε^φG/ε^d) ≤ ε^φ' := by
      rw [← mul_div_assoc, ← pow_add, div_le_iff₀ (pow_pos he d), ← pow_add]
      exact pow_le_pow_of_le_one he.le small h₂
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (L*v*ε^φ)*(3*ε^(19*d)) + (v*ε^a)*(8*(L*w)*(ε^φG/ε^d)) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hb.field x) ha (abs_nonneg _) (by positivity))
          (mul_le_mul (hb.value x) hd (abs_nonneg _) (by positivity))
      _ = (3*L*v)*ε^(φ+19*d) + (8*L*v*w)*(ε^a*(ε^φG/ε^d)) := by rw [pow_add]; ring
      _ ≤ (3*L*v)*ε^φ' + (8*L*v*w)*ε^φ' := by gcongr
      _ = _ := by ring

/-- The invariant of a row of degree `m`, hole charge included: value
`22^(m-1)·ε^(4m)` and field slope `L·22^(m-1)·ε^⌈m/2⌉`. -/
abbrev RowResp (ε L : ℝ) (m : ℕ) (f : ℝ → ℝ) : Prop :=
  HResp ε L (4*m) ((m+1)/2) (22^(m-1)) f

section Words

variable {σ : Type*} [AddCommGroup σ]

/-- One placement of the children around the seed. Every child adds its degree
and `3c₀` further sites to the field exponent. -/
theorem product_resp {ε L : ℝ} (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L)
    (b : σ) (B : σ → ℝ → ℝ) (m c₀ : ℕ) (pos : 1 ≤ c₀) (hm : c₀ ≤ m)
    (seed : ∀ s, RowResp ε L m (B s)) (l : List (Child σ))
    (children : ∀ a ∈ l, c₀ ≤ a.degree ∧ a.degree ≤ 2*c₀ ∧
      ∀ s, (ContDiff ℝ 1 (a.gap s) ∧ ∀ x, |deriv (a.gap s) x| ≤ L) ∧
        RowResp ε L a.degree (a.numerator s))
    (bits : Fin l.length → Bool) (s : σ) :
    c₀*l.length ≤ (l.map Child.degree).sum ∧
    HResp ε L (4*m+19*(l.map Child.degree).sum)
      ((m+(l.map Child.degree).sum+3*(c₀*l.length)+1)/2)
      (22^(m+(l.map Child.degree).sum-1)/2^l.length) (Child.product ε b B l bits s) := by
  induction l generalizing s with
  | nil =>
    refine ⟨by simp, ?_⟩
    simpa [Child.product] using seed s
  | cons a l ih =>
    obtain ⟨lo, hi, child⟩ := children a List.mem_cons_self
    have tail := ih (fun c hc => children c (List.mem_cons_of_mem _ hc)) (Fin.tail bits)
    have count := (tail s).1
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    generalize (l.map Child.degree).sum = S at tail count ⊢
    generalize c₀*l.length = q at tail count ⊢
    have step (u v : σ) : HResp ε L (4*m+19*(a.degree+S)) ((m+(a.degree+S)+3*(q+c₀)+1)/2)
        (22^(m+(a.degree+S)-1)/2^(l.length+1))
        (fun x => Child.product ε b B l (Fin.tail bits) u x * a.gen ε v x) := by
      have att := HResp.attach (d := a.degree) (φ' := (m+(a.degree+S)+3*(q+c₀)+1)/2)
        he small hL (tail u).2 (child v).2 (by omega) (by omega) (by omega)
        (a.gap v) (child v).1.1 (child v).1.2
      refine att.weaken he.le small hL (by omega) le_rfl ?_
      have gc : 1 ≤ (22:ℝ)^(a.degree-1) := one_le_pow₀ (by norm_num)
      have exp : m+(a.degree+S)-1 = (m+S-1)+(a.degree-1)+1 := by omega
      calc
        (22^(m+S-1)/2^l.length : ℝ)*(3+8*22^(a.degree-1)) ≤
            (22^(m+S-1)/2^l.length)*(11*22^(a.degree-1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        _ = 22^(m+(a.degree+S)-1)/2^(l.length+1) := by
          rw [exp, pow_succ, pow_add, pow_succ]; field_simp; ring
    refine ⟨by omega, ?_⟩
    simp only [Child.product]
    split
    · exact step (s+a.flip) s
    · exact step s (s+Child.outputFlip b l)

private theorem sign_abs (p : ℕ) (bits : Fin p → Bool) : |Child.sign p bits| = 1 := by
  induction p with
  | zero => norm_num [Child.sign]
  | succ p ih =>
    simp only [Child.sign, abs_mul, ih, mul_one]
    split <;> norm_num

/-- All placements of one ordered list of children. -/
theorem rowSum_resp {ε L : ℝ} (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L)
    (b : σ) (B : σ → ℝ → ℝ) (m c₀ : ℕ) (pos : 1 ≤ c₀) (hm : c₀ ≤ m)
    (seed : ∀ s, RowResp ε L m (B s)) (l : List (Child σ))
    (children : ∀ a ∈ l, c₀ ≤ a.degree ∧ a.degree ≤ 2*c₀ ∧
      ∀ s, (ContDiff ℝ 1 (a.gap s) ∧ ∀ x, |deriv (a.gap s) x| ≤ L) ∧
        RowResp ε L a.degree (a.numerator s)) (s : σ) :
    HResp ε L (4*m+19*(l.map Child.degree).sum)
      ((m+(l.map Child.degree).sum+3*(c₀*l.length)+1)/2)
      (22^(m+(l.map Child.degree).sum-1)) (Child.rowSum ε b B l s) := by
  have h := HResp.sum Finset.univ he.le hL
    (fun bits x => Child.sign l.length bits * Child.product ε b B l bits s x)
    (fun bits => |Child.sign l.length bits| * (22^(m+(l.map Child.degree).sum-1)/2^l.length))
    (fun bits _ => ((product_resp he small hL b B m c₀ pos hm seed l children bits s).2).scale _)
  have eq : Child.rowSum ε b B l s =
      fun x => ∑ bits, Child.sign l.length bits * Child.product ε b B l bits s x := rfl
  rw [eq]
  refine h.weaken he.le small hL le_rfl le_rfl (le_of_eq ?_)
  simp only [sign_abs, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end Words

private theorem unpack_length {ι κ : Type} (p : ℕ) (w : BoundedMBL.Interaction.Word ι κ p) :
    (unpack p w).2.length = p := by
  induction p with
  | zero => rfl
  | succ p ih => obtain ⟨a,v⟩ := w; exact congrArg Nat.succ (ih v)

/-- **The whole key before its hole charge.** With `n` the sum of the degrees
of the seed and the `p` children, the class has the row invariant at every
degree up to `n + 3c₀p`. -/
theorem grouped_resp {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {σ : Type*} [AddCommGroup σ] {ε L : ℝ} (he : 0 < ε) (small : ε ≤ 1) (hL : 0 ≤ L)
    (p : ℕ) (c : κ × Multiset ι) (kids : ι → Child σ) (b : σ) (B : σ → ℝ → ℝ)
    (m c₀ : ℕ) (pos : 1 ≤ c₀) (hm : c₀ ≤ m) (seed : ∀ s, RowResp ε L m (B s))
    (children : ∀ i ∈ c.2, c₀ ≤ (kids i).degree ∧ (kids i).degree ≤ 2*c₀ ∧
      ∀ s, (ContDiff ℝ 1 ((kids i).gap s) ∧ ∀ x, |deriv ((kids i).gap s) x| ≤ L) ∧
        RowResp ε L (kids i).degree ((kids i).numerator s))
    (α : ℝ) (coef : |α| * p.factorial ≤ 1) (s : σ) (M : ℕ)
    (hM : M ≤ m+(c.2.map (fun i => (kids i).degree)).sum + 3*(c₀*p))
    (hM' : m+(c.2.map (fun i => (kids i).degree)).sum ≤ M) :
    RowResp ε L M
      (fun x => ∑ w : orderings p c, α * Child.rowSum ε b B ((unpack p w.val).2.map kids) s x) := by
  let l (w : orderings p c) := (unpack p w.val).2.map kids
  have len (w : orderings p c) : (l w).length = p := by simp [l, unpack_length]
  have labels (w : orderings p c) : ((unpack p w.val).2 : Multiset ι) = c.2 :=
    congrArg Prod.snd (Finset.mem_filter.mp w.property).2
  have degree (w : orderings p c) : ((l w).map Child.degree).sum =
      (c.2.map (fun i => (kids i).degree)).sum := by
    rw [← labels w]; simp [l, List.map_map, Function.comp_def]
  have kidsOf (w : orderings p c) : ∀ a ∈ l w, c₀ ≤ a.degree ∧ a.degree ≤ 2*c₀ ∧
      ∀ s, (ContDiff ℝ 1 (a.gap s) ∧ ∀ x, |deriv (a.gap s) x| ≤ L) ∧
        RowResp ε L a.degree (a.numerator s) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact children j (labels w ▸ (show j ∈ ((unpack p w.val).2 : Multiset ι) from hj))
  generalize (c.2.map (fun i => (kids i).degree)).sum = S at degree hM hM'
  have each (w : orderings p c) : HResp ε L (4*m+19*S) ((m+S+3*(c₀*p)+1)/2) (22^(m+S-1))
      (Child.rowSum ε b B (l w) s) := by
    have h := rowSum_resp he small hL b B m c₀ pos hm seed (l w) (kidsOf w) s
    rwa [degree w, len w] at h
  have total := HResp.sum Finset.univ he.le hL
    (fun (w : orderings p c) x => α * Child.rowSum ε b B (l w) s x)
    (fun _ => |α| * 22^(m+S-1)) (fun w _ => (each w).scale α)
  rcases isEmpty_or_nonempty (orderings p c) with none | ⟨⟨w⟩⟩
  · have zero : (fun x => ∑ w : orderings p c, α *
        Child.rowSum ε b B ((unpack p w.val).2.map kids) s x) = fun _ => 0 := by
      funext x
      exact Finset.sum_eq_zero fun w _ => (none.false w).elim
    rw [zero]
    exact HResp.zero _ _ he.le hL (by positivity)
  · have count := (product_resp he small hL b B m c₀ pos hm seed (l w) (kidsOf w)
      (fun _ => true) s).1
    rw [degree w, len w] at count
    refine total.weaken he.le small hL (by omega) (by omega) ?_
    have card : ((orderings p c).card : ℝ) ≤ p.factorial := by
      exact_mod_cast orderings_card p c
    have one : (1:ℝ) ≤ 22 := by norm_num
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    calc
      _ = (|α| * (orderings p c).card) * 22^(m+S-1) := by ring
      _ ≤ 1 * 22^(m+S-1) := by
        gcongr
        exact (mul_le_mul_of_nonneg_left card (abs_nonneg α)).trans coef
      _ ≤ 22^(M-1) := by
        rw [one_mul]
        exact pow_le_pow_right₀ one (by omega)

end ImbrieModel.GraphRotation.IntervalGraded.HoleSlope
