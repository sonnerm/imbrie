import imbrie.ext.bounded_mbl.LieTailInteraction
import imbrie.ext.bounded_mbl.WeightTransport

/-! # Grouped response of a nonlinear Lie tail with a moving source -/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.Interaction
open Multiscale
variable {L : ℕ} {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/-- The bracket acts linearly on each physical support component of its source. -/
theorem bracket_piece_source (A : Interaction L ι) (V : Interaction L κ) (S : Region L) :
    (A.bracket V).piece S = ∑ j, ∑ K : Region L, if A.region j ∪ K=S then
      A.term j*V.piece K-V.piece K*A.term j else 0 := by
  classical
  rw [piece,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _
  calc
    _ = ∑ k, ∑ K : Region L, if V.region k=K then
        (if A.region j ∪ K=S then A.term j*V.term k-V.term k*A.term j else 0) else 0 := by
      simp [bracket]; apply Finset.sum_congr rfl; intro k _; by_cases e : A.region j ∪ V.region k=S <;> simp [e]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro K _
      by_cases hit : A.region j ∪ K=S
      · simp only [hit,ite_true,piece,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _
        by_cases eq : V.region k=K <;> simp [eq]
      · simp [hit]

private theorem word_zero (ι κ : Type) [Fintype ι] [Fintype κ] :
    wordFintype (ι := ι) (κ := κ) 0 = (inferInstance : Fintype κ) := Subsingleton.elim ..
private theorem word_succ (ι κ : Type) [Fintype ι] [Fintype κ] (n : ℕ) :
    wordFintype (ι := ι) (κ := κ) (n+1) = (inferInstance : Fintype (ι × Word ι κ n)) := Subsingleton.elim ..

private theorem grouped_piece (V : Interaction L κ) (S : Region L) : V.bySupport.piece S=V.piece S := by
  change (∑ K, if K=S then V.piece K else 0)=_
  simp

/-- Canonical physical differences commute with every nested bracket order,
even if the original source labels and regions differ. -/
theorem nested_source_piece_difference (A : Interaction L ι) (V : Interaction L κ) (W : Interaction L τ)
    (n : ℕ) (S : Region L) :
    (nested A (difference V.bySupport W.bySupport rfl) n).piece S =
      (nested A V n).piece S-(nested A W n).piece S := by
  induction n generalizing S with
  | zero =>
    rw [word_zero ι (Region L),word_zero ι κ,word_zero ι τ]
    change (difference V.bySupport W.bySupport rfl).piece S=V.piece S-W.piece S
    exact (piece_difference V.bySupport W.bySupport rfl S).trans (congrArg₂ (· - ·) (grouped_piece V S) (grouped_piece W S))
  | succ n ih =>
    rw [word_succ ι (Region L),word_succ ι κ,word_succ ι τ]
    change (A.bracket (nested A (difference V.bySupport W.bySupport rfl) n)).piece S =
      (A.bracket (nested A V n)).piece S-(A.bracket (nested A W n)).piece S
    simp only [bracket_piece_source,ih,mul_sub,sub_mul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro K _
    split_ifs <;> abel

/-- A globally summable source loses one spatial weight in one bracket,
uniformly in the volume. Only the generator needs a sitewise bound. -/
theorem bracket_total_bound (A : Interaction L ι) (V : Interaction L κ) {μ ν a : ℝ}
    (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (ga : A.Bounded μ a) :
    (A.bracket V).totalMass ν ≤ (4*a/(μ-ν))*V.totalMass μ := by
  rw [totalMass,Fintype.sum_prod_type,Finset.sum_comm,totalMass,Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  calc
    _ ≤ ∑ j, (2*V.weight ν k)*(if Disjoint (V.region k) (A.region j) then 0 else A.weight ν j) := by
      apply Finset.sum_le_sum; intro j _
      by_cases dis : Disjoint (V.region k) (A.region j)
      · have eq := (commute_supported_disjoint (A.supported j) (V.supported k) dis.symm).eq
        simp [bracket,weight,dis,eq]
      · simpa only [dis,ite_false] using (bracket_weight_le A V hν j k).trans_eq (by ring)
    _ ≤ (2*V.weight ν k)*((V.region k).card*a) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (touch_sum (ga.weaken h.le) _) (by positivity [V.weight_nonneg ν k])
    _ ≤ _ := by
      have one := mul_le_mul_of_nonneg_right (card_weight h V k) ha
      have zero : 0≤(V.weight μ k/(μ-ν))*a := by positivity [V.weight_nonneg μ k]
      linarith only [show (2*V.weight ν k)*((V.region k).card*a) ≤
        2*(V.weight μ k/(μ-ν)*a) by linarith only [one],zero,show
        4*a/(μ-ν)*V.weight μ k=4*(V.weight μ k/(μ-ν)*a) by ring]

private theorem total_grid (A : Interaction L ι) (V : Interaction L κ) {ν δ a : ℝ}
    (hν : 0≤ν) (hδ : 0<δ) (ha : 0≤a) (n : ℕ) (ga : A.Bounded (ν+n*δ) a) :
    (nested A V n).totalMass ν ≤ (4*a/δ)^n*V.totalMass (ν+n*δ) := by
  induction n generalizing ν with
  | zero => rw [word_zero ι κ]; simp [nested]; exact le_rfl
  | succ n ih =>
    have top : ν+((n+1:ℕ):ℝ)*δ=(ν+δ)+n*δ := by push_cast; ring
    rw [top] at ga ⊢
    have prev := ih (by linarith : 0≤ν+δ) ga
    have br := bracket_total_bound A (nested A V n) hν (by linarith : ν<ν+δ) ha
      (ga.weaken (le_add_of_nonneg_right (by positivity)))
    rw [show ν+δ-ν=δ by ring] at br
    rw [word_succ ι κ]
    exact br.trans ((mul_le_mul_of_nonneg_left prev (by positivity : 0≤4*a/δ)).trans_eq (by rw [pow_succ]; ring))

theorem nested_total_coefficient (A : Interaction L ι) (V : Interaction L κ) {μ ν a : ℝ}
    (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (ga : A.Bounded μ a) (n : ℕ) :
    (nested A V n).totalMass ν/n.factorial ≤ V.totalMass μ*(4*Real.exp 1*a/(μ-ν))^n := by
  by_cases zn : n=0
  · subst n; rw [word_zero ι κ]; simp only [nested,Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,mul_one]
    exact Finset.sum_le_sum fun k _ => V.weight_mono h.le k
  have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zn
  let δ := (μ-ν)/n
  have hd : 0<δ := div_pos (sub_pos.mpr h) hn
  have eq : ν+n*δ=μ := by dsimp [δ]; field_simp; ring
  have bd := total_grid A V hν hd ha n (eq ▸ ga)
  rw [eq] at bd
  apply (div_le_div_of_nonneg_right bd (by positivity : 0≤(n.factorial:ℝ))).trans
  have fact := Real.pow_div_factorial_le_exp (n:ℝ) hn.le n
  rw [show Real.exp (n:ℝ)=(Real.exp 1)^n by simpa only [mul_one] using Real.exp_nat_mul 1 n] at fact
  have coef : 4*a/δ=(4*a/(μ-ν))*n := by dsimp [δ]; field_simp
  calc
    _ = (V.totalMass μ*(4*a/(μ-ν))^n)*((n:ℝ)^n/n.factorial) := by rw [coef,mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left fact (by positivity [totalMass_nonneg V μ] :
      0≤V.totalMass μ*(4*a/(μ-ν))^n)).trans_eq (by rw [mul_assoc,← mul_pow]; congr 2; ring)

/-- Absolute convergence of each canonical term also covers empty labels
and arbitrary finite source decompositions. -/
theorem lieTail_piece_hasSum (A : Interaction L ι) (V : Interaction L κ)
    {μ ν a : ℝ} (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (ga : A.Bounded μ a)
    (small : 4*Real.exp 1*a/(μ-ν)<1) (c : ℕ → ℝ) (coef : ∀ n, |c n|≤(n.factorial:ℝ)⁻¹)
    (S : Region L) :
    HasSum (fun n => (scaled (c n) (nested A V n)).piece S) ((lieTail A V c).term S) := by
  let q := 4*Real.exp 1*a/(μ-ν)
  have nn : 0≤q := by dsimp [q]; positivity
  have series := (summable_geometric_of_lt_one nn small).mul_left (V.totalMass μ)
  apply Summable.hasSum
  apply series.of_norm_bounded
  intro n
  let N := nested A V n
  have part : ‖N.piece S‖ ≤ N.totalMass ν := by
    apply (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity : 0≤ν*S.card))).trans
    apply (Finset.single_le_sum (f := fun K : Region L => Real.exp (ν*K.card)*‖N.piece K‖)
      (fun _ _ => by positivity) (Finset.mem_univ S)).trans
    exact sum_piece_weight N ν
  rw [piece_scaled,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (coef n) part (norm_nonneg _) (by positivity)).trans
    (by rw [← div_eq_inv_mul]; exact nested_total_coefficient A V hν h ha ga n)

/-- The sum over changed source pieces costs the geometric tail beginning
at order one. This factor is proportional to the generator strength. -/
theorem lieTail_source_response (A : Interaction L ι) (V : Interaction L κ) (W : Interaction L τ)
    {μ ν a : ℝ} (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (ga : A.Bounded μ a)
    (small : 4*Real.exp 1*a/(μ-ν)<1) (c : ℕ → ℝ) (c0 : c 0=0)
    (coef : ∀ n, |c n|≤(n.factorial:ℝ)⁻¹) :
    let q := 4*Real.exp 1*a/(μ-ν)
    responseMass ν (lieTail A V c) (lieTail A W c) ≤ responseMass μ V W*q/(1-q) := by
  classical
  intro q
  let D := difference V.bySupport W.bySupport rfl
  let b := responseMass μ V W
  have mass : D.totalMass μ=b := rfl
  have nn : 0≤q := by dsimp [q]; positivity
  let f := fun n : ℕ => if n=0 then (0:ℝ) else b*q^n
  have hs : HasSum f (b*q/(1-q)) := by
    apply (hasSum_nat_add_iff' 1).mp
    convert (hasSum_geometric_of_lt_one nn small).mul_left (b*q) using 1
    · funext n
      simp [f,pow_succ]; ring
    · simp [f,div_eq_mul_inv]
  simp only [responseMass,lieTail_piece]
  apply sum_response_of_hasSum (lieTail_piece_hasSum A V hν h ha ga small c coef)
    (lieTail_piece_hasSum A W hν h ha ga small c coef) hs
  intro n
  by_cases z : n=0
  · subst n; simp [f,c0,piece_scaled]
  let N := nested A D n
  calc
    _ = |c n| *(∑ S : Region L, Real.exp (ν*S.card)*‖N.piece S‖) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _
      rw [piece_scaled,piece_scaled,← smul_sub,← nested_source_piece_difference A V W n S,norm_smul]
      simp only [Complex.norm_real,Real.norm_eq_abs,N,D]; ring
    _ ≤ (n.factorial:ℝ)⁻¹*N.totalMass ν := mul_le_mul (coef n) (sum_piece_weight N ν) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← div_eq_inv_mul]
      simpa only [mass,f,z,ite_false] using nested_total_coefficient A D hν h ha ga n

/-- Simultaneous generator and source response of the canonical Lie tail.
The source may change support labels, while a changed generator term contains i. -/
theorem lieTail_joint_response (A B : Interaction L ι) (V : Interaction L κ) (W : Interaction L τ)
    (ab : A.region=B.region) {μ ν a b t : ℝ} (hν : 0≤ν) (h : ν<μ)
    (ha : 0≤a) (hb : 0≤b) (ht : 0≤t) (ga : A.Bounded μ a) (gb : B.Bounded μ a)
    (dg : (difference A B ab).Bounded μ (t*a)) (hv : V.Bounded μ b)
    (i : Fin L) (off : ∀ j, i∉A.region j → A.term j=B.term j)
    (small : 4*Real.exp 1*a/(μ-ν)<1) (c : ℕ → ℝ) (c0 : c 0=0)
    (coef : ∀ n, |c n|≤(n.factorial:ℝ)⁻¹) :
    let q := 4*Real.exp 1*a/(μ-ν)
    responseMass ν (lieTail A V c) (lieTail B W c) ≤ (t*b)*(q/(1-q)^2)+responseMass μ V W*q/(1-q) := by
  intro q
  have marked := marked_series_le A B V ab hν h ha hb ht ga gb dg hv i off c coef
    (lieTail_piece_hasSum A V hν h ha ga small c coef) (lieTail_piece_hasSum B V hν h ha gb small c coef) small
  have src := lieTail_source_response B V W hν h ha gb small c c0 coef
  apply le_trans _ (add_le_add marked src)
  simp only [responseMass,lieTail_piece,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro S _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub ..) (Real.exp_pos _).le

/-- Regrouping source labels leaves the canonical Lie tail unchanged at every support. -/
theorem lieTail_bySupport_source (A : Interaction L ι) (V : Interaction L κ) (c : ℕ → ℝ) :
    lieTail A V.bySupport c=lieTail A V c := by
  have same (n : ℕ) (S : Region L) : (nested A V.bySupport n).piece S=(nested A V n).piece S := by
    induction n generalizing S with
    | zero =>
      rw [word_zero ι (Region L),word_zero ι κ]
      exact grouped_piece V S
    | succ n ih =>
      rw [word_succ ι (Region L),word_succ ι κ]
      change (A.bracket (nested A V.bySupport n)).piece S=(A.bracket (nested A V n)).piece S
      simp only [bracket_piece_source,ih]
  unfold lieTail
  congr 1; funext S
  exact tsum_congr fun n => by rw [piece_scaled,piece_scaled,same]

end BoundedMBL.Interaction

namespace BoundedMBL.Multiscale
open Interaction
variable {L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A field-responsive source and a marked generator induce a measurable,
field-responsive nonlinear tail, including across changes of source support. -/
theorem RemainderResponse.lieTail {H : Disorder → Hulls L} {V : Disorder → Interaction L κ}
    {μ ν a b d e : ℝ} (src : RemainderResponse H V μ e)
    (A : Disorder → Interaction L ι) (reg : ∀ x y, (A x).region=(A y).region)
    (meas : ∀ j s t, Measurable fun ω => (A ω).term j s t)
    (hν : 0≤ν) (h : ν<μ) (ha : 0≤a) (hb : 0≤b) (hd : 0≤d)
    (ga : ∀ ω, (A ω).Bounded μ a) (hv : ∀ ω, (V ω).Bounded μ b)
    (changeGen : ∀ (i : Fin L) (ω : Disorder) (x y : ℝ),
      let u := fun z => Function.update ω i.val z
      (∀ I ∈ H (u x), ¬NearHull i I) → (∀ I ∈ H (u y), ¬NearHull i I) →
      (difference (A (u x)) (A (u y)) (reg _ _)).Bounded μ ((d*(|x-y|/2))*a) ∧
        ∀ j, i ∉ (A (u x)).region j → (A (u x)).term j=(A (u y)).term j)
    (small : 4*Real.exp 1*a/(μ-ν)<1) (c : ℕ → ℝ) (c0 : c 0=0)
    (coef : ∀ n, |c n|≤(n.factorial:ℝ)⁻¹) :
    let q := 4*Real.exp 1*a/(μ-ν)
    RemainderResponse H (fun ω => Interaction.lieTail (A ω) (V ω) c) ν
      ((d*b)*(q/(1-q)^2)+e*q/(1-q)) := by
  intro q
  constructor
  · exact fun j S => MeasurableSet.const (j=S)
  · intro j s t
    have m := lieTail_measurable A (fun ω => (V ω).bySupport) c (fun ω => reg ω 0) (fun _ => rfl)
      meas src.bySupport.term_measurable
      (fun ω => lieTail_piece_hasSum (A ω) (V ω).bySupport hν h ha (ga ω) small c coef) j s t
    simpa only [lieTail_bySupport_source] using m
  · intro i ω x y; dsimp only; intro hx hy
    let u := fun z => Function.update ω i.val z
    obtain ⟨dif,off⟩ := changeGen i ω x y hx hy
    have sec := lieTail_joint_response (A (u x)) (A (u y)) (V (u x)) (V (u y)) (reg _ _)
      hν h ha hb (by positivity : 0≤d*(|x-y|/2)) (ga _) (ga _) dif (hv _) i off small c c0 coef
    have v := src.secant i ω x y hx hy
    have nn : 0≤q := by dsimp [q]; positivity
    apply sec.trans
    calc
      _ ≤ (d*(|x-y|/2)*b)*(q/(1-q)^2)+(e*(|x-y|/2))*q/(1-q) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right v nn) (sub_nonneg.mpr small.le))
      _ = _ := by ring

end BoundedMBL.Multiscale
