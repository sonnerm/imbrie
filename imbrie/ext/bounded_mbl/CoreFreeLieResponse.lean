import imbrie.ext.bounded_mbl.SecondLieResponse
import imbrie.ext.bounded_mbl.CoreFreeResponse

/-! # A summable change of the generator in the full Lie tail -/

open MBL Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Interaction
open Multiscale

variable {L : ℕ} {ι κ χ : Type} [Fintype ι] [Fintype κ] [Fintype χ]

private theorem totalMass_mono (V : Interaction L ι) {μ ν : ℝ} (h : ν≤μ) :
    V.totalMass ν≤V.totalMass μ := Finset.sum_le_sum fun x _ => V.weight_mono h x

private theorem bracket_mass_comm (A : Interaction L ι) (V : Interaction L κ) (ν : ℝ) :
    (A.bracket V).totalMass ν=(V.bracket A).totalMass ν := by
  simp only [totalMass,Fintype.sum_prod_type,weight,bracket]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.union_comm,norm_sub_rev]

private theorem bracket_delta_total (A B : Interaction L ι) (V W : Interaction L κ)
    (ab : A.region=B.region) (vw : V.region=W.region) {μ ν a b : ℝ}
    (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (hb : 0≤b) (ga : A.Bounded μ a) (src : W.Bounded μ b) :
    (difference (A.bracket V) (B.bracket W)
      (funext fun p => congrArg₂ (· ∪ ·) (congrFun ab p.1) (congrFun vw p.2))).totalMass ν ≤
      (4*a/(μ-ν))*(difference V W vw).totalMass μ+(4*b/(μ-ν))*(difference A B ab).totalMass μ := by
  have left := bracket_total_bound A (difference V W vw) hν h ha ga
  have right := bracket_total_bound W (difference A B ab) hν h hb src
  rw [bracket_mass_comm] at right
  refine le_trans ?_ (add_le_add left right)
  rw [totalMass,totalMass,totalMass,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  rintro ⟨x,y⟩ _
  simp only [bracket,difference,weight,← congrFun vw y]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  convert norm_add_le (A.term x*(V.term y-W.term y)-(V.term y-W.term y)*A.term x)
    ((A.term x-B.term x)*W.term y-W.term y*(A.term x-B.term x)) using 2
  noncomm_ring

private theorem marked_total_grid (A B : Interaction L ι) (V : Interaction L κ)
    (ab : A.region=B.region) {ν δ a b t : ℝ} (hν : 0≤ν) (hδ : 0<δ)
    (ha : 0≤a) (hb : 0≤b) (n : ℕ)
    (ga : A.Bounded (ν+n*δ) a) (gb : B.Bounded (ν+n*δ) a)
    (dg : (difference A B ab).totalMass (ν+n*δ) ≤ t*a) (hv : V.Bounded (ν+n*δ) b) :
    (nested B V n).Bounded ν ((4*a/δ)^n*b) ∧
    (difference (nested A V n) (nested B V n) (nested_regions ab rfl n)).totalMass ν ≤
      n*t*((4*a/δ)^n*b) := by
  induction n generalizing ν with
  | zero =>
    constructor
    · change @Bounded L κ (wordFintype (ι := ι) (κ := κ) 0) V ν _
      rw [show wordFintype (ι := ι) (κ := κ) 0=(inferInstance : Fintype κ) from Subsingleton.elim ..]
      simpa using hv
    · simp [totalMass,difference,nested,weight]
  | succ n ih =>
    have top : ν+((n+1:ℕ):ℝ)*δ=(ν+δ)+n*δ := by push_cast; ring
    rw [top] at ga gb dg hv
    have low : ν+δ ≤ (ν+δ)+n*δ := le_add_of_nonneg_right (by positivity)
    obtain ⟨prev,change⟩ := ih (by linarith : 0≤ν+δ) ga gb dg hv
    have nb : 0≤(4*a/δ)^n*b := by positivity
    have small := bounded_bracket hν (by linarith : ν<ν+δ) (gb.weaken low) prev ha nb
    have dif := bracket_delta_total A B (nested A V n) (nested B V n) ab (nested_regions ab rfl n)
      hν (by linarith : ν<ν+δ) ha nb (ga.weaken low) prev
    rw [show ν+δ-ν=δ by ring] at small dif
    rw [show wordFintype (ι := ι) (κ := κ) (n+1)=(inferInstance : Fintype (ι × Word ι κ n)) from Subsingleton.elim ..]
    constructor
    · exact (show 4*a*((4*a/δ)^n*b)/δ=(4*a/δ)^(n+1)*b by rw [pow_succ]; ring) ▸ small
    · have dd := (totalMass_mono (difference A B ab) low).trans dg
      exact dif.trans ((add_le_add (mul_le_mul_of_nonneg_left change (by positivity))
        (mul_le_mul_of_nonneg_left dd (by positivity))).trans_eq (by rw [pow_succ]; push_cast; ring))

private theorem marked_total_coefficient (A B : Interaction L ι) (V : Interaction L κ) (ab : A.region=B.region)
    {μ ν a b t : ℝ} (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (hb : 0≤b) (ht : 0≤t)
    (ga : A.Bounded μ a) (gb : B.Bounded μ a) (dg : (difference A B ab).totalMass μ ≤ t*a)
    (hv : V.Bounded μ b) (n : ℕ) :
    (difference (nested A V n) (nested B V n) (nested_regions ab rfl n)).totalMass ν / n.factorial ≤
      n*t*b*(4*Real.exp 1*a/(μ-ν))^n := by
  by_cases zn : n=0
  · subst n
    rw [show wordFintype (ι := ι) (κ := κ) 0=(inferInstance : Fintype κ) from Subsingleton.elim ..]
    simp [totalMass,difference,nested,weight]
  have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zn
  let δ := (μ-ν)/n
  have hd : 0<δ := div_pos (sub_pos.mpr h) hn
  have eq : ν+n*δ=μ := by dsimp [δ]; field_simp; ring
  have bd := (marked_total_grid A B V ab hν hd ha hb n (eq ▸ ga) (eq ▸ gb) (eq ▸ dg) (eq ▸ hv)).2
  apply (div_le_div_of_nonneg_right bd (by positivity : 0≤(n.factorial:ℝ))).trans
  have fact := Real.pow_div_factorial_le_exp (n:ℝ) hn.le n
  rw [show Real.exp (n:ℝ)=(Real.exp 1)^n by simpa only [mul_one] using Real.exp_nat_mul 1 n] at fact
  have coef : 4*a/δ=(4*a/(μ-ν))*n := by dsimp [δ]; field_simp
  calc
    _ = (n*t*b*(4*a/(μ-ν))^n)*((n:ℝ)^n/n.factorial) := by rw [coef,mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left fact (by positivity : 0≤n*t*b*(4*a/(μ-ν))^n)).trans_eq
      (by rw [mul_assoc,← mul_pow]; congr 2; ring)

/-- A changed generator may have summable tails at arbitrarily distant sites.
The full series charges the global mass once for each possible insertion. -/
theorem lieTail_summable_generator_response (A B : Interaction L ι) (V : Interaction L κ) (W : Interaction L χ)
    (ab : A.region=B.region) {μ ν a b t : ℝ} (hν : 0≤ν) (h : ν<μ)
    (ha : 0≤a) (hb : 0≤b) (ht : 0≤t) (ga : A.Bounded μ a) (gb : B.Bounded μ a)
    (dg : (difference A B ab).totalMass μ ≤ t*a) (hv : V.Bounded μ b)
    (small : 4*Real.exp 1*a/(μ-ν)<1) (c : ℕ → ℝ) (c0 : c 0=0)
    (coef : ∀ n, |c n|≤(n.factorial:ℝ)⁻¹) :
    let q := 4*Real.exp 1*a/(μ-ν)
    responseMass ν (lieTail A V c) (lieTail B W c) ≤ (t*b)*(q/(1-q)^2)+responseMass μ V W*q/(1-q) := by
  intro q
  have qnn : 0≤q := by dsimp [q]; positivity
  have series := (hasSum_coe_mul_geometric_of_norm_lt_one (r := q)
    (by simpa [Real.norm_eq_abs,abs_of_nonneg qnn] using small)).mul_left (t*b)
  have gen : responseMass ν (lieTail A V c) (lieTail B V c) ≤ (t*b)*(q/(1-q)^2) := by
    simp only [responseMass,lieTail_piece]
    apply sum_response_of_hasSum (lieTail_piece_hasSum A V hν h ha ga small c coef)
      (lieTail_piece_hasSum B V hν h ha gb small c coef) series
    intro n
    let D := difference (nested A V n) (nested B V n) (nested_regions ab rfl n)
    have bd := marked_total_coefficient A B V ab hν h ha hb ht ga gb dg hv n
    calc
      _ = |c n| *(∑ S, Real.exp (ν*S.card)*‖D.piece S‖) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _
        rw [piece_scaled,piece_scaled,← smul_sub,← piece_difference _ _ (nested_regions ab rfl n),norm_smul]
        simp only [Complex.norm_real,Real.norm_eq_abs,D]; ring
      _ ≤ (n.factorial:ℝ)⁻¹*D.totalMass ν := mul_le_mul (coef n) (sum_piece_weight D ν) (by positivity) (by positivity)
      _ ≤ _ := by rw [← div_eq_inv_mul]; exact bd.trans_eq (by ring)
  have src := lieTail_source_response B V W hν h ha gb small c c0 coef
  apply le_trans _ (add_le_add gen src)
  simp only [responseMass,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro S _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub ..) (Real.exp_pos _).le

private theorem bracket_piece_swap (A : Interaction L ι) (V : Interaction L κ) (S : Region L) :
    (A.bracket V).piece S = -(V.bracket A).piece S := by
  classical
  simp only [piece,Fintype.sum_prod_type,bracket,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  by_cases eq : A.region x ∪ V.region y=S <;> simp [Finset.union_comm (V.region y) (A.region x),eq]

/-- Regrouping generator terms on their physical supports commutes with every
Lie coefficient, including those in the exact infinite tail. -/
theorem lieTail_bySupport_generator (A : Interaction L ι) (V : Interaction L κ) (c : ℕ → ℝ) :
    lieTail A.bySupport V c=lieTail A V c := by
  have group (S : Region L) : A.bySupport.piece S=A.piece S := by
    change (∑ K, if K=S then A.piece K else 0)=_
    simp
  have same (n : ℕ) (S : Region L) : (nested A.bySupport V n).piece S=(nested A V n).piece S := by
    induction n generalizing S with
    | zero =>
      rw [show wordFintype (ι := Region L) (κ := κ) 0=(inferInstance : Fintype κ) from Subsingleton.elim ..,
        show wordFintype (ι := ι) (κ := κ) 0=(inferInstance : Fintype κ) from Subsingleton.elim ..]
      rfl
    | succ n ih =>
      rw [show wordFintype (ι := Region L) (κ := κ) (n+1)=
        (inferInstance : Fintype (Region L × Word (Region L) κ n)) from Subsingleton.elim ..,
        show wordFintype (ι := ι) (κ := κ) (n+1)=(inferInstance : Fintype (ι × Word ι κ n)) from Subsingleton.elim ..]
      change (A.bySupport.bracket (nested A.bySupport V n)).piece S=(A.bracket (nested A V n)).piece S
      calc
        _ = (A.bySupport.bracket (nested A V n)).piece S := by simp only [bracket_piece_source,ih]
        _ = _ := by rw [bracket_piece_swap A.bySupport,bracket_piece_swap A]; simp only [bracket_piece_source,group]
  unfold lieTail
  congr 1
  funext S
  exact tsum_congr fun n => by rw [piece_scaled,piece_scaled,same]

/-- Joint secant of the physical Lie tails using precisely the grouped
generator response supplied by the graded rotation. Both interaction lists
can change between the two field values. -/
theorem lieTail_response_of_responseMass {σ : Type} [Fintype σ]
    (A : Interaction L ι) (B : Interaction L σ) (V : Interaction L κ) (W : Interaction L χ)
    {μ ν a b t : ℝ} (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (hb : 0≤b) (ht : 0≤t)
    (ga : A.Bounded μ a) (gb : B.Bounded μ a) (dg : responseMass μ A B≤t*a)
    (hv : V.Bounded μ b) (small : 4*Real.exp 1*a/(μ-ν)<1)
    (c : ℕ → ℝ) (c0 : c 0=0) (coef : ∀ n, |c n|≤(n.factorial:ℝ)⁻¹) :
    let q := 4*Real.exp 1*a/(μ-ν)
    responseMass ν (lieTail A V c) (lieTail B W c) ≤ (t*b)*(q/(1-q)^2)+responseMass μ V W*q/(1-q) := by
  simpa only [lieTail_bySupport_generator] using lieTail_summable_generator_response
    A.bySupport B.bySupport V W rfl hν h ha hb ht (bySupport_bounded ga) (bySupport_bounded gb)
    dg hv small c c0 coef

private theorem append_response {σ : Type} [Fintype σ] (A : Interaction L ι) (B : Interaction L κ)
    (V : Interaction L χ) (W : Interaction L σ) (ν : ℝ) :
    responseMass ν (A.append V) (B.append W) ≤ responseMass ν A B + responseMass ν V W := by
  have pieceEq {α β : Type} [Fintype α] [Fintype β] (P : Interaction L α) (Q : Interaction L β) (S : Region L) :
      (P.append Q).piece S=P.piece S+Q.piece S := by
    simp [piece,append,Fintype.sum_sum_type]
    rfl
  simp only [responseMass,pieceEq,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  rw [← mul_add,add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.exp_pos _).le

/-- The secant of the actual retained interaction plus the two exact Lie
tails appearing in the core-free step. At a resampled field, all three
response masses on the right can be paid using slopes times the field change. -/
theorem graded_remainder_response {σ α β : Type} [Fintype σ] [Fintype α] [Fintype β]
    (A : Interaction L ι) (B : Interaction L σ) (V : Interaction L κ) (W : Interaction L χ)
    (E : Interaction L α) (F : Interaction L β)
    {μ ν a b e t : ℝ} (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (hb : 0≤b) (he : 0≤e) (ht : 0≤t)
    (ga : A.Bounded μ a) (gb : B.Bounded μ a) (dg : responseMass μ A B≤t*a)
    (src : V.Bounded μ b) (kept : E.Bounded μ e) (small : 4*Real.exp 1*a/(μ-ν)<1) :
    let q := 4*Real.exp 1*a/(μ-ν)
    responseMass ν (E.append ((lieTail A V elimCoeff).append (lieTail A E transportCoeff)))
      (F.append ((lieTail B W elimCoeff).append (lieTail B F transportCoeff))) ≤
      responseMass ν E F + t*(b+e)*(q/(1-q)^2) +
        (responseMass μ V W+responseMass μ E F)*(q/(1-q)) := by
  intro q
  have v := lieTail_response_of_responseMass A B V W hν h ha hb ht ga gb dg src small
    elimCoeff (by norm_num [elimCoeff]) (fun n => by simpa only [abs_of_nonneg (elimCoeff_bounds n).1] using (elimCoeff_bounds n).2)
  have k := lieTail_response_of_responseMass A B E F hν h ha he ht ga gb dg kept small
    transportCoeff (by simp [transportCoeff]) (fun n => by simpa only [abs_of_nonneg (transportCoeff_bounds n).1] using (transportCoeff_bounds n).2)
  refine (append_response E F _ _ ν).trans ((add_le_add le_rfl ((append_response _ _ _ _ ν).trans
    (add_le_add v k))).trans_eq ?_)
  dsimp [q]
  ring

end BoundedMBL.Interaction
