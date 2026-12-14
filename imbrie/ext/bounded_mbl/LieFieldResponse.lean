import imbrie.ext.bounded_mbl.ScaleResponse

/-! # One marked field in a nonlinear commutator expansion -/

open MBL Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Interaction
universe u
variable {L : ℕ} {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- Difference on a fixed list of physical supports. -/
def difference (A B : Interaction L ι) (reg : A.region=B.region) : Interaction L ι where
  region := A.region
  term j := A.term j-B.term j
  supported j k out P := (A.supported j k out P).sub_right (B.supported j k (reg ▸ out) P)

omit [Fintype ι] [Fintype κ] in
theorem nested_regions {A B : Interaction L ι} {V W : Interaction L κ}
    (ab : A.region=B.region) (vw : V.region=W.region) (n : ℕ) :
    (nested A V n).region=(nested B W n).region := by
  induction n with
  | zero => exact vw
  | succ n ih => funext p; exact congrArg₂ (· ∪ ·) (congrFun ab p.1) (congrFun ih p.2)

private theorem bounded_bracket_difference (A B : Interaction L ι) (V W : Interaction L κ)
    (ab : A.region=B.region) (vw : V.region=W.region) {μ ν a b d f : ℝ}
    (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (hb : 0≤b) (hd : 0≤d) (hf : 0≤f)
    (gen : A.Bounded μ a) (src : W.Bounded μ b)
    (dg : (difference A B ab).Bounded μ d) (ds : (difference V W vw).Bounded μ f) :
    (difference (A.bracket V) (B.bracket W) (funext fun p => congrArg₂ (· ∪ ·) (congrFun ab p.1) (congrFun vw p.2))).Bounded ν (4*a*f/(μ-ν)+4*d*b/(μ-ν)) := by
  intro i
  refine le_trans ?_ (add_le_add (bounded_bracket hν h gen ds ha hf i) (bounded_bracket hν h dg src hd hb i))
  rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; rintro ⟨x,y⟩ _
  simp only [bracket,difference,weight,← congrFun vw y]
  by_cases hit : i∈A.region x ∪ V.region y
  case neg => simp only [hit,ite_false,add_zero,le_refl]
  simp only [hit,ite_true]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  convert norm_add_le (A.term x*(V.term y-W.term y)-(V.term y-W.term y)*A.term x)
    ((A.term x-B.term x)*W.term y-W.term y*(A.term x-B.term x)) using 2
  noncomm_ring

private theorem grid (A B : Interaction L ι) (V : Interaction L κ)
    (ab : A.region=B.region) {ν δ a b t : ℝ} (hν : 0≤ν) (hδ : 0<δ)
    (ha : 0≤a) (hb : 0≤b) (ht : 0≤t) (n : ℕ)
    (ga : A.Bounded (ν+n*δ) a) (gb : B.Bounded (ν+n*δ) a)
    (dg : (difference A B ab).Bounded (ν+n*δ) (t*a)) (hv : V.Bounded (ν+n*δ) b) :
    (nested B V n).Bounded ν ((4*a/δ)^n*b) ∧
    (difference (nested A V n) (nested B V n) (nested_regions ab rfl n)).Bounded ν
      (n*t*((4*a/δ)^n*b)) := by
  induction n generalizing ν with
  | zero =>
    constructor
    · change @Bounded L κ (wordFintype (ι := ι) (κ := κ) 0) V ν _
      rw [show wordFintype (ι := ι) (κ := κ) 0=(inferInstance : Fintype κ) from Subsingleton.elim ..]
      simpa using hv
    · intro i; simp [difference,nested,weight]
  | succ n ih =>
    have top : ν+((n+1:ℕ):ℝ)*δ=(ν+δ)+n*δ := by push_cast; ring
    rw [top] at ga gb dg hv
    have low : ν+δ ≤ (ν+δ)+n*δ := le_add_of_nonneg_right (by positivity)
    obtain ⟨prev,change⟩ := ih (by linarith : 0≤ν+δ) ga gb dg hv
    have nb : 0≤(4*a/δ)^n*b := by positivity
    have ndf : 0≤(n:ℝ)*t*((4*a/δ)^n*b) := by positivity
    have small := bounded_bracket hν (by linarith : ν<ν+δ) (gb.weaken low) prev ha nb
    have dif := bounded_bracket_difference A B (nested A V n) (nested B V n) ab (nested_regions ab rfl n)
      hν (by linarith : ν<ν+δ) ha nb (mul_nonneg ht ha) ndf
      (ga.weaken low) prev (dg.weaken low) change
    rw [show wordFintype (ι := ι) (κ := κ) (n+1) = (inferInstance : Fintype (ι × Word ι κ n)) from Subsingleton.elim ..]
    constructor
    · rw [show (4*a/δ)^(n+1)*b=4*a*((4*a/δ)^n*b)/(ν+δ-ν) by rw [pow_succ]; ring]
      exact small
    · rw [show ((n+1:ℕ):ℝ)*t*((4*a/δ)^(n+1)*b)=
          4*a*(n*t*((4*a/δ)^n*b))/(ν+δ-ν)+4*(t*a)*((4*a/δ)^n*b)/(ν+δ-ν) by rw [pow_succ]; push_cast; ring]
      exact dif

omit [Fintype ι] [Fintype κ] in
/-- A changed generator term touches the marked site. Every nested term
that changes then contains that site, at every order. -/
theorem nested_unchanged {A B : Interaction L ι} (V : Interaction L κ)
    (i : Fin L) (off : ∀ j, i∉A.region j → A.term j=B.term j) (n : ℕ) :
    ∀ w, i∉(nested A V n).region w → (nested A V n).term w=(nested B V n).term w := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rintro ⟨j,w⟩ out
    have hl : i∉A.region j := fun h => out (Finset.mem_union_left _ h)
    have hr : i∉(nested A V n).region w := fun h => out (Finset.mem_union_right _ h)
    simp only [nested,bracket,off j hl,ih w hr]

/-- The sum over *all* changed words has no volume factor. The bound carries
one insertion of the generator difference, at any of the n positions. -/
theorem marked_coefficient_le (A B : Interaction L ι) (V : Interaction L κ) (ab : A.region=B.region)
    {μ ν a b t : ℝ} (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (hb : 0≤b) (ht : 0≤t)
    (ga : A.Bounded μ a) (gb : B.Bounded μ a) (dg : (difference A B ab).Bounded μ (t*a))
    (hv : V.Bounded μ b) (i : Fin L) (off : ∀ j, i∉A.region j → A.term j=B.term j) (n : ℕ) :
    (∑ w, (difference (nested A V n) (nested B V n) (nested_regions ab rfl n)).weight ν w) / n.factorial ≤
      n*t*b*(4*Real.exp 1*a/(μ-ν))^n := by
  let D := difference (nested A V n) (nested B V n) (nested_regions ab rfl n)
  have atSite : (∑ w, D.weight ν w)=siteMass D ν i := by
    apply Finset.sum_congr rfl; intro w _
    by_cases hi : i∈(nested A V n).region w
    · simp [D,difference,hi]
    · simp [D,difference,weight,hi,nested_unchanged V i off n w hi]
  change (∑ w, D.weight ν w) / _ ≤ _
  rw [atSite]
  by_cases zn : n=0
  · subst n; simp [siteMass,D,difference,nested,weight]
  have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zn
  let δ := (μ-ν)/n
  have hd : 0<δ := div_pos (sub_pos.mpr h) hn
  have eq : ν+n*δ=μ := by dsimp [δ]; field_simp; ring
  have bd := (grid A B V ab hν hd ha hb ht n (eq ▸ ga) (eq ▸ gb) (eq ▸ dg) (eq ▸ hv)).2 i
  apply (div_le_div_of_nonneg_right bd (by positivity : 0≤(n.factorial:ℝ))).trans
  have fact := Real.pow_div_factorial_le_exp (n:ℝ) hn.le n
  rw [show Real.exp (n:ℝ)=(Real.exp 1)^n by simpa only [mul_one] using Real.exp_nat_mul 1 n] at fact
  have coef : 4*a/δ=(4*a/(μ-ν))*n := by dsimp [δ]; field_simp
  calc
    _ = (n*t*b*(4*a/(μ-ν))^n)*((n:ℝ)^n/n.factorial) := by rw [coef,mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left fact (by positivity : 0≤n*t*b*(4*a/(μ-ν))^n)).trans_eq
      (by rw [mul_assoc,← mul_pow]; congr 2; ring)

/-- Grouping words on equal supports can decrease their total weighted mass. -/
theorem sum_piece_weight (D : Interaction L ι) (ν : ℝ) :
    (∑ S : Finset (Fin L), Real.exp (ν*S.card)*‖D.piece S‖) ≤ ∑ w, D.weight ν w := by
  calc
    _ ≤ ∑ S : Finset (Fin L), ∑ w, if D.region w=S then D.weight ν w else 0 := by
      apply Finset.sum_le_sum; intro S _
      apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le).trans
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro w _
      by_cases eq : D.region w=S <;> simp [eq,weight]
    _ = _ := by rw [Finset.sum_comm]; simp

theorem piece_difference (A B : Interaction L ι) (reg : A.region=B.region) (S : Finset (Fin L)) :
    (difference A B reg).piece S=A.piece S-B.piece S := by
  rw [piece,piece,piece,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro w _
  by_cases eq : A.region w=S <;> simp [difference,← reg,eq]

/-- A convergent expansion on common supports inherits the sum of the
order-by-order bounds. The sum over supports is taken before the limit. -/
theorem sum_response_of_hasSum {P Q : ℕ → Finset (Fin L) → Op L}
    {X Y : Finset (Fin L) → Op L} {ν : ℝ} {f : ℕ → ℝ} {b : ℝ}
    (hx : ∀ S, HasSum (fun n => P n S) (X S)) (hy : ∀ S, HasSum (fun n => Q n S) (Y S))
    (hs : HasSum f b) (mass : ∀ n, (∑ S, Real.exp (ν*S.card)*‖P n S-Q n S‖)≤f n) :
    (∑ S, Real.exp (ν*S.card)*‖X S-Y S‖)≤b := by
  classical
  let w (S : Finset (Fin L)) := Real.exp (ν*S.card)
  have each (S : Finset (Fin L)) : Filter.Tendsto
      (fun n : ℕ => w S*‖∑ k ∈ Finset.range n, (P k S-Q k S)‖) Filter.atTop
      (nhds (w S*‖X S-Y S‖)) :=
    (((hx S).sub (hy S)).tendsto_sum_nat.norm.const_mul _)
  apply le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun S _ => each S) hs.tendsto_sum_nat
  apply Filter.Eventually.of_forall; intro n
  calc
    _ ≤ ∑ S, ∑ k ∈ Finset.range n, w S*‖P k S-Q k S‖ := by
      apply Finset.sum_le_sum; intro S _; rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le
    _ ≤ _ := by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun k _ => mass k

theorem piece_scaled (c : ℝ) (V : Interaction L ι) (S : Finset (Fin L)) :
    (scaled c V).piece S = (c:ℂ) • V.piece S := by
  simp only [piece,Finset.smul_sum]; apply Finset.sum_congr rfl; intro w _
  by_cases eq : V.region w=S <;> simp [scaled,eq]

/-- Exact summed secant for one family of nested commutators with
coefficients bounded by 1/n!. Both first-sweep families meet this bound. -/
theorem marked_series_le (A B : Interaction L ι) (V : Interaction L κ) (ab : A.region=B.region)
    {μ ν a b t : ℝ} (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (hb : 0≤b) (ht : 0≤t)
    (ga : A.Bounded μ a) (gb : B.Bounded μ a) (dg : (difference A B ab).Bounded μ (t*a))
    (hv : V.Bounded μ b) (i : Fin L) (off : ∀ j, i∉A.region j → A.term j=B.term j)
    (c : ℕ → ℝ) (coef : ∀ n, |c n|≤(n.factorial:ℝ)⁻¹)
    {X Y : Finset (Fin L) → Op L}
    (sx : ∀ S, HasSum (fun n => (scaled (c n) (nested A V n)).piece S) (X S))
    (sy : ∀ S, HasSum (fun n => (scaled (c n) (nested B V n)).piece S) (Y S))
    (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    (∑ S, Real.exp (ν*S.card)*‖X S-Y S‖)≤(t*b)*(q/(1-q)^2) := by
  intro q
  have qnn : 0≤q := by dsimp [q]; positivity
  have ser := (hasSum_coe_mul_geometric_of_norm_lt_one (r := q)
    (by simpa [Real.norm_eq_abs,abs_of_nonneg qnn] using small)).mul_left (t*b)
  apply sum_response_of_hasSum sx sy ser
  intro n
  let D := difference (nested A V n) (nested B V n) (nested_regions ab rfl n)
  have bd := marked_coefficient_le A B V ab hν h ha hb ht ga gb dg hv i off n
  calc
    _ = |c n| *(∑ S, Real.exp (ν*S.card)*‖D.piece S‖) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _
      rw [piece_scaled,piece_scaled,← smul_sub,← piece_difference _ _ (nested_regions ab rfl n),norm_smul]
      simp only [Complex.norm_real,Real.norm_eq_abs,D]; ring
    _ ≤ (n.factorial:ℝ)⁻¹*(∑ w, D.weight ν w) := mul_le_mul (coef n) (sum_piece_weight D ν) (by positivity) (by positivity)
    _ ≤ _ := by rw [← div_eq_inv_mul]; exact bd.trans_eq (by ring)

end BoundedMBL.Interaction
