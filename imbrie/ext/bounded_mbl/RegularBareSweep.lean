import imbrie.ext.bounded_mbl.BareFieldGenerator
import imbrie.ext.bounded_mbl.LieTailInteraction

/-! # A measurable simultaneous sweep and its full one-field response -/

open MBL Matrix MeasureTheory MBL.Imbrie NormedSpace
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ}

def afterZero (n : ℕ) : ℝ := if n=0 then 0 else ((n+1).factorial : ℝ)⁻¹

theorem afterZero_bounds (n : ℕ) : 0≤afterZero n ∧ afterZero n≤(n.factorial:ℝ)⁻¹ := by
  unfold afterZero
  split_ifs
  · exact ⟨le_rfl,by positivity⟩
  · exact ⟨by positivity,inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))⟩

local instance : NormedAlgebra ℚ (Op L) := NormedAlgebra.restrictScalars ℚ ℂ (Op L)

def sweepUnitary (J Δ g : ℝ) (ω : Disorder) : Frame L :=
  ⟨exp (fieldGenerator J Δ g ω).total,exp_mem_unitary_of_mem_skewAdjoint (fieldGenerator_skew ..)⟩

def sweepTail (J Δ g : ℝ) (ω : Disorder) :=
  let A := fieldGenerator (L := L) J Δ g ω
  (lieTail A (hopping J L) elimCoeff).append (lieTail A (failedSource J (failedMask J Δ g L ω)) afterZero)

theorem sweepUnitary_measurable (J Δ g : ℝ) (s t : Config L) :
    Measurable fun ω => (sweepUnitary (L := L) J Δ g ω).val s t := by
  let X (ω : Disorder) := (fieldGenerator (L := L) J Δ g ω).total
  have mt (u v : Config L) : Measurable (fun ω => X ω u v) := by
    simp only [X,total,Matrix.sum_apply]
    exact Finset.measurable_sum _ fun j _ => fieldGenerator_measurable J Δ g j u v
  have powers (n : ℕ) : ∀ u v : Config L, Measurable (fun ω => (X ω^n) u v) := by
    induction n with
    | zero => intro u v; simp [measurable_const]
    | succ n ih =>
      intro u v; simp only [pow_succ,Matrix.mul_apply]
      exact Finset.measurable_sum _ fun j _ => (ih u j).mul (mt j v)
  let P (n : ℕ) (ω : Disorder) := ((n.factorial:ℂ)⁻¹ • X ω^n : Op L)
  apply measurable_of_tendsto_metrizable (f := fun n ω => ∑ k ∈ Finset.range n, P k ω s t)
  · exact fun n => Finset.measurable_sum _ fun k _ => measurable_const.mul (powers k s t)
  · apply tendsto_pi_nhds.mpr; intro ω
    have sum := exp_series_hasSum_exp' (𝕂 := ℂ) (X ω)
    have cont := ((continuous_apply_apply s t).tendsto _).comp sum.tendsto_sum_nat
    change Filter.Tendsto (fun n => (∑ k ∈ Finset.range n, P k ω) s t) _ _ at cont
    change Filter.Tendsto _ _ (nhds (exp (X ω) s t))
    simpa only [Matrix.sum_apply] using cont

private theorem failedSource_regions (J : ℝ) (F F' : Region L) :
    (failedSource J F).region=(failedSource J F').region :=
  (show (failedSource J F).region=(fun j => ball j 1) from rfl).trans
    (show (fun j => ball j 1)=(failedSource J F').region from rfl)

/-- The slope and the quadratic size use explicit constants, independent
of length and Ising coupling. The historical hull family may change as long
as the passing masks agree on its clear two-endpoint fibers. -/
theorem regular_bare_sweep_at {J Δ g ν : ℝ} (hν : 0≤ν) (hν4 : ν<4) (hg : 0<g) (small : 1056*|J|≤g)
    (H : Disorder → Hulls L)
    (agree : ∀ i : Fin L, ∀ ω x y,
      (∀ I ∈ H (Function.update ω i.val x), ¬NearHull i I) →
      (∀ I ∈ H (Function.update ω i.val y), ¬NearHull i I) →
      failedMask J Δ g L (Function.update ω i.val x)=failedMask J Δ g L (Function.update ω i.val y))
    (hc : 4*Real.exp 1*generatorCost J g/(4-ν)<1) :
    let b := 6*Real.exp (4*3)*|J|
    let q := 4*Real.exp 1*generatorCost J g/(4-ν)
    let R := sweepTail (L := L) J Δ g
    (∀ ω, inEigenbasis (sweepUnitary J Δ g ω) (boxHam J Δ ω 0 L)=
      boxHam 0 Δ ω 0 L+(failedSource J (failedMask J Δ g L ω)).total+(R ω).total) ∧
    (∀ ω, (R ω).Intervals ∧ (R ω).Bounded ν (2*(b*q/(1-q)))) ∧
    RemainderResponse H R ν ((8/(g/8))*b*(q/(1-q)^2)) := by
  classical
  intro b q R
  let A := fieldGenerator (L := L) J Δ g
  let V := hopping J L
  let K := fun ω => failedSource J (failedMask J Δ g L ω)
  have ha : 0≤generatorCost J g := by unfold generatorCost; positivity
  have hv := hopping_bounded J L (by norm_num : (0:ℝ)≤4)
  have ga := @fieldGenerator_bound L J Δ g hg small
  have hb : 0≤b := by dsimp [b]; positivity
  have ai (ω) : (A ω).Intervals := intervals_of_balls id (fun _ => 5) (fun _ => rfl)
  have vi : V.Intervals := intervals_of_balls id (fun _ => 1) (fun _ => rfl)
  have vn (j : Fin L) : (V.region j).Nonempty := ⟨j,by simp [V,hopping,ball]⟩
  have ki (ω) : (K ω).Intervals := intervals_select vi _
  have kv (ω) : (K ω).Bounded 4 b := bounded_select _ hv
  have one (ω) := lieTail_cert (A ω) V elimCoeff (by norm_num [elimCoeff]) elimCoeff_bounds vn (ai ω) vi
    hν hν4 ha hb (ga ω) hv hc
  have two (ω) := lieTail_cert (A ω) (K ω) afterZero (by simp [afterZero]) afterZero_bounds vn (ai ω) (ki ω)
    hν hν4 ha hb (ga ω) (kv ω) hc
  have km (j : Fin L) (s t : Config L) : Measurable fun ω => (K ω).term j s t :=
    fun T _ => measurable_mask_property J Δ g (fun F => (failedSource J F).term j s t ∈ T)
  refine ⟨?_,?_,?_⟩
  · intro ω
    let D := boxHam 0 Δ ω 0 L
    have eq := hasSum_elimination (A ω) V (K ω) D (fieldGenerator_cancel hg small ω)
    have keep : HasSum (fun n : ℕ => if n=0 then (K ω).total else 0) (K ω).total := hasSum_ite_eq 0 _
    have seeds := (((one ω).2.2.1.add (two ω).2.2.1).add keep)
    have id := eq.unique (seeds.congr_fun (fun n => by
      simp only [scaled_total]
      by_cases zero : n=0
      · subst n
        have z : (nested (A ω) (K ω) 0).total=(K ω).total := by simpa using (ad_pow_total (A ω) (K ω) 0).symm
        simp [afterZero,elimCoeff,z]
      · simp [afterZero,zero]))
    change exp (A ω).total*boxHam J Δ ω 0 L*star (exp (A ω).total)=_
    rw [star_exp,fieldGenerator_skew,boxHam_eq_zero_add_hopping J Δ]
    change exp (A ω).total*(D+V.total)*exp (-(A ω).total)=D+(K ω).total+_
    change _ = D+(K ω).total+((lieTail (A ω) V elimCoeff).append (lieTail (A ω) (K ω) afterZero)).total
    rw [append_total]
    calc
      _ = (exp (A ω).total*(D+V.total)*exp (-(A ω).total)-D)+D := by abel
      _ = _ := by rw [id]; abel
  · intro ω
    exact ⟨intervals_append (one ω).1 (two ω).1,fun i =>
      ((bounded_append (one ω).2.1 (two ω).2.1) i).trans_eq (by dsimp [b,q]; ring)⟩
  · let slope := (4/(g/8))*b*(q/(1-q)^2)
    have family (W : Disorder → Interaction L (Fin L)) (c : ℕ → ℝ)
        (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹)
        (reg : ∀ ω, (W ω).region=(W 0).region) (wm : ∀ j s t, Measurable fun ω => (W ω).term j s t)
        (wf : ∀ ω, (W ω).Bounded 4 b)
        (stable : ∀ ω ω', failedMask J Δ g L ω=failedMask J Δ g L ω' → W ω=W ω')
        (conv : ∀ ω S, HasSum (fun n => (scaled (c n) (nested (A ω) (W ω) n)).piece S)
          ((lieTail (A ω) (W ω) c).term S)) :
        RemainderResponse H (fun ω => lieTail (A ω) (W ω) c) ν slope := by
      constructor
      · exact fun j S => MeasurableSet.const (j=S)
      · exact lieTail_measurable A W c (fun ω => fieldGenerator_same_region J Δ g ω 0) reg (fieldGenerator_measurable J Δ g) wm conv
      · intro i ω x y; dsimp only; intro hx hy
        let u := fun z => Function.update ω i.val z
        have mask := agree i ω x y hx hy
        have src : W (u y)=W (u x) := (stable _ _ mask).symm
        obtain ⟨dif,off⟩ := fieldGenerator_response hg small i ω x y mask
        have sy := conv (u y)
        rw [src] at sy
        have resp := marked_series_le (A (u x)) (A (u y)) (W (u x)) (fieldGenerator_same_region J Δ g _ _) hν
          hν4 ha hb (by positivity) (ga _) (ga _) dif (wf _) i (fun j hj => off j hj) c
          (fun n => by simpa [abs_of_nonneg (co n).1] using (co n).2) (conv (u x)) sy hc
        change responseMass ν (lieTail (A (u x)) (W (u x)) c) (lieTail (A (u y)) (W (u y)) c) ≤ _
        rw [src]
        simp only [responseMass,lieTail_piece]
        exact resp.trans_eq (by dsimp [slope,b,q,u]; ring)
    have hr := family (fun _ => V) elimCoeff elimCoeff_bounds (fun _ => rfl) (fun _ _ _ => measurable_const)
      (fun _ => hv) (fun _ _ _ => rfl) (fun ω => (one ω).2.2.2)
    have hk := family K afterZero afterZero_bounds (fun _ => failedSource_regions J _ _) km kv
      (fun _ _ eq => congrArg (failedSource J) eq) (fun ω => (two ω).2.2.2)
    exact hr.append hk (by dsimp [slope]; apply le_of_eq; ring)

/-- Weight-one specialization of the simultaneous sweep. -/
theorem regular_bare_sweep {J Δ g : ℝ} (hg : 0<g) (small : 1056*|J|≤g)
    (H : Disorder → Hulls L)
    (agree : ∀ i : Fin L, ∀ ω x y,
      (∀ I ∈ H (Function.update ω i.val x), ¬NearHull i I) →
      (∀ I ∈ H (Function.update ω i.val y), ¬NearHull i I) →
      failedMask J Δ g L (Function.update ω i.val x)=failedMask J Δ g L (Function.update ω i.val y))
    (hc : 4*Real.exp 1*generatorCost J g/(4-1)<1) :
    let b := 6*Real.exp (4*3)*|J|
    let q := 4*Real.exp 1*generatorCost J g/(4-1)
    let R := sweepTail (L := L) J Δ g
    (∀ ω, inEigenbasis (sweepUnitary J Δ g ω) (boxHam J Δ ω 0 L)=
      boxHam 0 Δ ω 0 L+(failedSource J (failedMask J Δ g L ω)).total+(R ω).total) ∧
    (∀ ω, (R ω).Intervals ∧ (R ω).Bounded 1 (2*(b*q/(1-q)))) ∧
    RemainderResponse H R 1 ((8/(g/8))*b*(q/(1-q)^2)) :=
  regular_bare_sweep_at (by norm_num) (by norm_num) hg small H agree hc

/-- One positive hopping interval bounds both the strength and the slope by
K|J|² while meeting any prescribed small generator budget. -/
theorem regular_bare_start {g η : ℝ} (hg : 0<g) (hη : 0<η) :
    ∃ j K : ℝ, 0<j ∧ 0<K ∧ ∀ J Δ : ℝ, |J|≤j → ∀ L,
      (∀ ω, (fieldGenerator (L := L) J Δ g ω).Bounded 4 η) ∧
      (∀ ω, inEigenbasis (sweepUnitary J Δ g ω) (boxHam J Δ ω 0 L)=
        boxHam 0 Δ ω 0 L+(failedSource J (failedMask J Δ g L ω)).total+(sweepTail J Δ g ω).total) ∧
      (∀ ω, (sweepTail (L := L) J Δ g ω).Intervals ∧ (sweepTail (L := L) J Δ g ω).Bounded 1 (K*|J|^2)) ∧
      ∀ H : Disorder → Hulls L, (∀ i : Fin L, ∀ ω x y,
        (∀ I ∈ H (Function.update ω i.val x), ¬NearHull i I) →
        (∀ I ∈ H (Function.update ω i.val y), ¬NearHull i I) →
        failedMask J Δ g L (Function.update ω i.val x)=failedMask J Δ g L (Function.update ω i.val y)) →
        RemainderResponse H (sweepTail J Δ g) 1 (K*|J|^2) := by
  let a := generatorCost 1 g
  let b := 6*Real.exp (4*3)
  let k := 4*Real.exp 1*a/(4-1)
  let K := max (4*b*k) ((32/(g/8))*b*k)
  have ap : 0<a := by unfold a generatorCost; positivity
  have bp : 0<b := by unfold b; positivity
  have kp : 0<k := by dsimp [k]; positivity
  refine ⟨min (g/1056) (min (η/a) (1/(2*k))),K,lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    (show 0<4*b*k by positivity).trans_le (le_max_left ..),?_⟩
  intro J Δ sm L
  have sm' := sm.trans (min_le_right ..)
  have cut : 1056*|J|≤g := by linarith only [sm.trans (min_le_left ..)]
  have cost : generatorCost J g=a*|J| := by dsimp [a,generatorCost]; rw [abs_one]; ring
  have eq : 4*Real.exp 1*generatorCost J g/(4-1)=k*|J| := by rw [cost]; dsimp [k]; ring
  have qa : k*|J|≤1/2 := by linarith only [(le_div_iff₀ (show 0<2*k by positivity)).mp (sm'.trans (min_le_right ..))]
  have small : 4*Real.exp 1*generatorCost J g/(4-1)<1 := by rw [eq]; linarith
  have qnn : 0≤k*|J| := by positivity
  have gt : 0<1-k*|J| := by linarith
  have size : 2*(b*|J| *(k*|J|)/(1-k*|J|))≤K*|J|^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg |J|))
    rw [← mul_div_assoc,div_le_iff₀ gt]
    have nn : 0≤4*b*k*|J|^2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left qa nn]
  have slope : 8/(g/8)*(b*|J|)*((k*|J|)/(1-k*|J|)^2)≤K*|J|^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg |J|))
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos gt)]
    have den := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (show (1:ℝ)/2≤1-k*|J| by linarith) 2
    have major := mul_le_mul_of_nonneg_left den (by positivity : 0≤(32/(g/8))*b*k*|J|^2)
    apply le_trans _ major; apply le_of_eq; ring
  have raw := regular_bare_sweep hg cut (fun ω => firstFootprints (failedMask J Δ g L ω))
    (failedMask_eq_on_clear J Δ g) small
  refine ⟨fun ω i => ((fieldGenerator_bound hg cut ω) i).trans ?_,raw.1,fun ω => ⟨(raw.2.1 ω).1,fun i =>
    ((raw.2.1 ω).2 i).trans (by simpa only [eq,b] using size)⟩,?_⟩
  · rw [cost,mul_comm]; exact (le_div_iff₀ ap).mp (sm'.trans (min_le_left ..))
  · intro H agree
    have h := (regular_bare_sweep hg cut H agree small).2.2
    exact ⟨h.region_measurable,h.term_measurable,fun i ω x y hx hy =>
      (h.secant i ω x y hx hy).trans (mul_le_mul_of_nonneg_right (by simpa only [eq,b] using slope) (by positivity))⟩


end BoundedMBL
