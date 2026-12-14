import imbrie.InstalledWindows

/-! # Fractional-moment prices for paths in the installed first-scale diagonal -/

open MBL MeasureTheory ProbabilityTheory
open BoundedMBL.BareJointGaps
open scoped ENNReal

noncomputable section
namespace ImbrieModel.Multiscale

private theorem lintegral_le_of_pivot_fibers (P : DisorderLaw) (S : Finset ℤ)
    (f : Disorder → ℝ≥0∞) (mf : Measurable f) (b : ℝ≥0∞)
    (fib : ∀ ω : Disorder, (∫⁻ x : S → ℝ, f (JointWindow.replacePivots S ω x)
      ∂Measure.pi (fun j : S => P.marginal (j.val,0))) ≤ b) :
    (∫⁻ ω, f ω ∂law P) ≤ b := by
  let Outside := {j : ℤ // j ∉ S} → ℝ
  let ν := streamLaw P 0
  let μ := Measure.pi fun j : S => P.marginal (j.val,0)
  let extF (h : Stream) : Outside := fun j => h j
  let intF (h : Stream) := S.restrict h
  let ν' := Measure.infinitePi fun j : {z : ℤ // z ∉ S} => P.marginal (j.val,0)
  have split : MeasurePreserving (fun h : Stream => (extF h,intF h)) ν (ν'.prod μ) := by
    have ind : IndepFun extF intF ν := iIndepFun.indepFun_set
      ((S : Set ℤ)ᶜ) (S : Set ℤ) disjoint_compl_left
      (iIndepFun_infinitePi (P := fun j : ℤ => P.marginal (j,0)) (X := fun _ x => x) (by fun_prop))
      (by intro i; exact measurable_pi_apply i)
    have eo : Measurable extF := by dsimp [extF]; fun_prop
    have ei : Measurable intF := Measurable.of_eval fun j => measurable_pi_apply j.val
    refine ⟨eo.prodMk ei, ?_⟩
    rw [ind.map_prod_eq_prod_map_map eo.aemeasurable ei.aemeasurable]
    exact congrArg₂ Measure.prod
      (Measure.infinitePi_map_restrict' (fun j : ℤ => P.marginal (j,0)) (I := (S : Set ℤ)ᶜ))
      (Measure.infinitePi_map_restrict (fun j : ℤ => P.marginal (j,0)) (I := S))
  rw [law, lintegral_prod_symm' f mf]
  refine (lintegral_mono (g := fun _ => b) ?_).trans_eq (by simp)
  intro y
  let freeze (w : Outside) : Disorder := (fun j => if h : j ∈ S then 0 else w ⟨j,h⟩, y)
  let join (p : Outside × (S → ℝ)) := JointWindow.replacePivots S (freeze p.1) p.2
  have mjoin : Measurable join := by
    apply Measurable.prodMk _ measurable_const
    apply Measurable.of_eval; intro j
    by_cases h : j ∈ S
    · simp only [Function.updateFinset, h, dite_true]; fun_prop
    · simp only [freeze, Function.updateFinset, h, dite_false]; fun_prop
  have back (h : Stream) : join (extF h,intF h) = (h,y) := by
    refine Prod.ext ?_ rfl
    funext j
    by_cases mem : j ∈ S <;> simp [join, JointWindow.replacePivots, Function.updateFinset, freeze,
      extF, intF, Finset.restrict, mem]
  change (∫⁻ h : Stream, f (h,y) ∂ν) ≤ b
  simp_rw [← back]
  change (∫⁻ h : Stream, (f ∘ join) (extF h,intF h) ∂ν) ≤ _
  rw [split.lintegral_comp (mf.comp mjoin), lintegral_prod _ (mf.comp mjoin).aemeasurable]
  exact (lintegral_mono (g := fun _ => b) fun h => fib (freeze h)).trans_eq (by simp [ν'])

variable {L : ℕ} {ι : Type*} [Fintype ι]

def installedGap (γ ε : ℝ) (o : ℤ) (s u : ι → Config L) (center : ι → ℝ)
    (ω : Disorder) (i : ι) :=
  firstInstalledEnergy γ ε o ω (s i) - firstInstalledEnergy γ ε o ω (u i) - center i

omit [Fintype ι] in
private theorem measurable_installedGap (γ ε : ℝ) (o : ℤ) (s u : ι → Config L)
    (center : ι → ℝ) (i : ι) : Measurable (fun ω => installedGap γ ε o s u center ω i) :=
  ((measurable_firstInstalledEnergy γ ε o (s i)).sub
    (measurable_firstInstalledEnergy γ ε o (u i))).sub_const _

/-- The actual scale-one diagonal has the bare rank-fraction moment on its
clear fibers. The fixed pair labels can differ on spectator sites as well. -/
theorem law_firstInstalled_rank_moment (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (S : Finset ℤ)
    (s u : ι → Config L) (center : ι → ℝ) {b τ : ℝ}
    (rank : RankFraction (fun i j => (JointWindow.rows o s u S i j : ℝ)) b)
    (hb : 0 ≤ b) (hτ : 0 < τ) (small : τ < 1) :
    (∫⁻ ω in clearPivots ε o L S, ∏ i, ENNReal.ofReal
      ((|installedGap γ ε o s u center ω i|⁻¹) ^ (b*τ)) ∂law P) ≤
      (2 * (P.densityBound : ℝ≥0∞)) ^ S.card *
        (2 * max 1 (ENNReal.ofReal (((1/2 : ℝ)^τ)/(1-τ)))) ^ Fintype.card ι := by
  classical
  let F := clearPivots ε o L S
  let M (ω : Disorder) := ∏ i, ENNReal.ofReal
    ((|installedGap γ ε o s u center ω i|⁻¹) ^ (b*τ))
  have mM : Measurable M := Finset.measurable_prod _ fun i _ =>
    (((measurable_installedGap γ ε o s u center i).abs.inv).pow_const _).ennreal_ofReal
  have mF := measurable_clearPivots ε o L S
  change (∫⁻ ω in F, M ω ∂law P) ≤ _
  rw [← lintegral_indicator mF]
  refine lintegral_le_of_pivot_fibers P S _ (mM.indicator mF) _ fun ω => ?_
  let T := {x : S → ℝ | JointWindow.replacePivots S ω x ∈ F}
  by_cases empty : T = ∅
  · have vanish (x : S → ℝ) : JointWindow.replacePivots S ω x ∉ F := by
      intro h
      have : x ∈ T := h
      rw [empty] at this
      exact this
    have eq (x : S → ℝ) : F.indicator M (JointWindow.replacePivots S ω x) = 0 :=
      Set.indicator_of_notMem (vanish x) _
    change (∫⁻ x : S → ℝ, F.indicator M (JointWindow.replacePivots S ω x) ∂_) ≤ _
    simp only [eq, lintegral_zero, zero_le]
  obtain ⟨y, cy⟩ := Set.nonempty_iff_ne_empty.mpr empty
  let c (i : ι) := installedGap γ ε o s u center (JointWindow.replacePivots S ω y) i / 2 -
    ∑ j : S, (JointWindow.rows o s u S i j : ℝ)*y j
  let a (x : S → ℝ) (i : ι) := c i + ∑ j : S, (JointWindow.rows o s u S i j : ℝ)*x j
  have affine (x : S → ℝ) (cx : x ∈ T) (i : ι) :
      installedGap γ ε o s u center (JointWindow.replacePivots S ω x) i = 2*a x i := by
    have correction := congrFun (firstInstalled_joint_correction γ ε o S s u ω x y cx cy) i
    dsimp only [JointWindow.correction] at correction
    have bare := JointWindow.bare_fiber_difference o (s i) (u i) S ω x y
    dsimp only at bare
    simp only [a, c, installedGap, JointWindow.rows]
    linarith only [correction, bare]
  let G (x : S → ℝ) := ∏ i, ENNReal.ofReal (((2*|a x i|)⁻¹)^(b*τ))
  refine (lintegral_mono (g := G) fun x => ?_).trans ?_
  · by_cases cx : x ∈ T
    · rw [Set.indicator_of_mem (show JointWindow.replacePivots S ω x ∈ F from cx)]
      dsimp only [G, M]
      simp_rw [affine x cx, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact le_rfl
    · rw [Set.indicator_of_notMem (show JointWindow.replacePivots S ω x ∉ F from cx)]
      exact zero_le
  have cmp := finite_marginals_le_uniform P (fun j : S => (j.val,0))
  rw [Fintype.card_coe] at cmp
  refine (lintegral_mono' cmp (fun _ => le_rfl)).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul_right
    (rank_fraction_moment (JointWindow.rows o s u S) c rank hb hτ small) _

def rankMomentCost (P : DisorderLaw) (S : Finset ℤ) (n : ℕ) (τ : ℝ) : ℝ≥0∞ :=
  (2 * (P.densityBound : ℝ≥0∞)) ^ S.card *
    (2 * max 1 (ENNReal.ofReal (((1/2 : ℝ)^τ)/(1-τ)))) ^ n

/-- A product of nonzero installed gaps can be small even when no prescribed
rectangle contains it. The inverse-gap moment controls the whole event. -/
theorem law_firstInstalled_product_window (P : DisorderLaw) (γ ε : ℝ) (o : ℤ) (S : Finset ℤ)
    (s u : ι → Config L) (center : ι → ℝ) {b τ r : ℝ}
    (rank : RankFraction (fun i j => (JointWindow.rows o s u S i j : ℝ)) b)
    (hb : 0 < b) (hτ : 0 < τ) (small : τ < 1) (hr : 0 < r) :
    law P (clearPivots ε o L S ∩ {ω |
      0 < ∏ i, |installedGap γ ε o s u center ω i| ∧
      (∏ i, |installedGap γ ε o s u center ω i|) ≤ r}) ≤
        rankMomentCost P S (Fintype.card ι) τ * ENNReal.ofReal (r^(b*τ)) := by
  let F := clearPivots ε o L S
  let Q (ω : Disorder) := ∏ i, |installedGap γ ε o s u center ω i|
  let M (ω : Disorder) := ∏ i, ENNReal.ofReal
    ((|installedGap γ ε o s u center ω i|⁻¹) ^ (b*τ))
  let A := F ∩ {ω | 0 < Q ω ∧ Q ω ≤ r}
  have measQ : Measurable Q := Finset.measurable_prod _ fun i _ =>
    (measurable_installedGap γ ε o s u center i).abs
  have measF := measurable_clearPivots ε o L S
  have measA : MeasurableSet A :=
    measF.inter ((measurableSet_lt measurable_const measQ).inter
      (measurableSet_le measQ measurable_const))
  have σ : 0 < b*τ := mul_pos hb hτ
  let c := ENNReal.ofReal ((r⁻¹)^(b*τ))
  let z := ENNReal.ofReal (r^(b*τ))
  have on_event (ω) (hit : ω ∈ A) : c ≤ M ω := by
    change ω ∈ F ∧ 0 < Q ω ∧ Q ω ≤ r at hit
    have inv := inv_anti₀ hit.2.1 hit.2.2
    change _ ≤ ∏ i, ENNReal.ofReal ((|installedGap γ ε o s u center ω i|⁻¹)^(b*τ))
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      Real.finsetProd_rpow _ _ (fun _ _ => by positivity), Finset.prod_inv_distrib]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) inv σ.le)
  have moment := law_firstInstalled_rank_moment P γ ε o S s u center rank hb.le hτ small
  change (∫⁻ ω in F, M ω ∂law P) ≤ rankMomentCost P S (Fintype.card ι) τ at moment
  have mass : law P A * c ≤ rankMomentCost P S (Fintype.card ι) τ := by
    rw [← lintegral_indicator measF] at moment
    refine le_trans ?_ moment
    rw [mul_comm, ← lintegral_indicator_const measA]
    apply lintegral_mono
    intro ω
    by_cases hit : ω ∈ A
    · rw [Set.indicator_of_mem hit, Set.indicator_of_mem hit.1]
      exact on_event ω hit
    · rw [Set.indicator_of_notMem hit]
      exact zero_le
  have cancel : c*z = 1 := by
    dsimp [c,z]
    rw [← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow (by positivity) hr.le, inv_mul_cancel₀ hr.ne', Real.one_rpow, ENNReal.ofReal_one]
  change law P A ≤ rankMomentCost P S (Fintype.card ι) τ * z
  calc
    _ = (law P A * c) * z := by rw [mul_assoc, cancel, mul_one]
    _ ≤ _ := mul_le_mul_left mass _

omit [Fintype ι] in
/-- A positive rank fraction forces every tested row to be nonzero. The
zero-radius installed rectangle therefore removes each exact pole on the
clear fiber. -/
theorem law_firstInstalled_clear_pole_zero (P : DisorderLaw) (γ ε : ℝ) (o : ℤ)
    (S : Finset ℤ) (s u : ι → Config L) (center : ι → ℝ) {b : ℝ}
    (rank : RankFraction (fun i j => (JointWindow.rows o s u S i j : ℝ)) b)
    (hb : 0 < b) (i : ι) :
    law P (clearPivots ε o L S ∩ {ω | installedGap γ ε o s u center ω i = 0}) = 0 := by
  classical
  obtain ⟨B, sub, onto, fraction⟩ := rank {i}
  have positive : 0 < (B.card : ℝ) := by
    simp only [Finset.card_singleton, Nat.cast_one, mul_one] at fraction
    exact hb.trans_le fraction
  obtain ⟨j, hj⟩ : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast positive)
  have ji : j = i := Finset.mem_singleton.mp (sub hj)
  have hB : i ∈ B := ji ▸ hj
  have single :
      Function.Surjective (BoundedMBL.PerturbedRankWindow.row
        (JointWindow.rows o (fun _ : Unit => s i) (fun _ : Unit => u i) S)) := by
    intro v
    obtain ⟨x, hx⟩ := onto (fun _ => v ())
    refine ⟨x, funext fun j => ?_⟩
    cases j
    exact congrFun hx ⟨i,hB⟩
  apply le_antisymm _ zero_le
  have window := law_firstInstalled_rectangle P γ ε o S (fun _ : Unit => s i)
    (fun _ : Unit => u i) (fun _ => center i) (fun _ => 0) (fun _ => le_rfl) single
  simpa [installedGap, abs_nonpos_iff] using window

/-- Product-window price with exact poles included. The positive-rank
hypothesis makes the clear pole event null for every factor. -/
theorem law_firstInstalled_product_window_all (P : DisorderLaw) (γ ε : ℝ) (o : ℤ)
    (S : Finset ℤ) (s u : ι → Config L) (center : ι → ℝ) {b τ r : ℝ}
    (rank : RankFraction (fun i j => (JointWindow.rows o s u S i j : ℝ)) b)
    (hb : 0 < b) (hτ : 0 < τ) (small : τ < 1) (hr : 0 < r) :
    law P (clearPivots ε o L S ∩ {ω |
      (∏ i, |installedGap γ ε o s u center ω i|) ≤ r}) ≤
        rankMomentCost P S (Fintype.card ι) τ * ENNReal.ofReal (r^(b*τ)) := by
  let F := clearPivots ε o L S
  let Q (ω : Disorder) := ∏ i, |installedGap γ ε o s u center ω i|
  let E (i : ι) := F ∩ {ω | installedGap γ ε o s u center ω i = 0}
  have sub : F ∩ {ω | Q ω ≤ r} ⊆ (F ∩ {ω | 0 < Q ω ∧ Q ω ≤ r}) ∪ ⋃ i, E i := by
    intro ω ⟨clear, hit⟩
    by_cases pole : ∃ i, installedGap γ ε o s u center ω i = 0
    · obtain ⟨i, hi⟩ := pole
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, clear, hi⟩)
    · have pos : 0 < Q ω := Finset.prod_pos fun i _ => abs_pos.mpr (fun eq => pole ⟨i,eq⟩)
      exact Or.inl ⟨clear, pos, hit⟩
  have poles : law P (⋃ i, E i) = 0 := by
    refine le_antisymm ((measure_iUnion_fintype_le _ _).trans ?_) zero_le
    refine (Finset.sum_le_sum (g := fun _ : ι => (0 : ℝ≥0∞)) (fun i _ => ?_)).trans_eq (by simp)
    exact (law_firstInstalled_clear_pole_zero P γ ε o S s u center rank hb i).le
  refine (measure_mono sub).trans ((measure_union_le ..).trans ?_)
  rw [poles, add_zero]
  exact law_firstInstalled_product_window P γ ε o S s u center rank hb hτ small hr

/-- One prescribed path of matrix denominators. Its tested pivot set may be
strictly smaller than the union of spin flips across the path. -/
structure InstalledRankPath (L : ℕ) where
  degree : ℕ
  length : ℕ
  pivots : Finset ℤ
  left : Fin length → Config L
  right : Fin length → Config L
  center : Fin length → ℝ

def InstalledRankPath.smallProduct {L : ℕ} (path : InstalledRankPath L)
    (γ ε : ℝ) (o : ℤ) (width : ℝ) : Set Disorder :=
  clearPivots ε o L path.pivots ∩ {ω |
    (∏ i, |installedGap γ ε o path.left path.right path.center ω i|) ≤
      Real.exp (-width*path.degree)}

/-- A finite menu of clear paths has a graded price. The independent
rank fraction is paid inside each path before taking the union. The tested
product threshold is `exp(-width*degree)`; e.g. a path numerator bound
`exp(-a*t*degree)` and ratio threshold `exp(-b*t*degree)` give width
`(a-b)*t`. Exact poles are null on the clear event by positive rank. -/
theorem law_firstInstalled_path_menu_graded {κ : Type*} (P : DisorderLaw) (γ ε : ℝ) (o : ℤ)
    (menu : Finset κ) (path : κ → InstalledRankPath L) (d : ℕ)
    {b τ width costRate labelRate K N : ℝ}
    (hb : 0 < b) (hτ : 0 < τ) (small : τ < 1) (hK : 0 ≤ K)
    (hlabel : 0 ≤ labelRate) (leftover : labelRate < b*τ*width-costRate)
    (rank : ∀ h ∈ menu, RankFraction (fun i j =>
      (JointWindow.rows o (path h).left (path h).right (path h).pivots i j : ℝ)) b)
    (degree : ∀ h ∈ menu, d ≤ (path h).degree)
    (cost : ∀ h ∈ menu, rankMomentCost P (path h).pivots (path h).length τ ≤
      ENNReal.ofReal (K * Real.exp (costRate*(path h).degree)))
    (count : (menu.card : ℝ) ≤ N * Real.exp (labelRate*d)) :
    law P (⋃ h ∈ menu, (path h).smallProduct γ ε o width) ≤
      ENNReal.ofReal (N*K*Real.exp (-((b*τ*width-costRate)-labelRate)*d)) := by
  let c := b*τ*width-costRate
  have c0 : 0 ≤ c := hlabel.trans (le_of_lt leftover)
  have each (h : κ) (mem : h ∈ menu) :
      law P ((path h).smallProduct γ ε o width) ≤ ENNReal.ofReal (K*Real.exp (-c*d)) := by
    let p := path h
    have pLaw := law_firstInstalled_product_window_all P γ ε o p.pivots
      p.left p.right p.center (rank h mem) hb hτ small (Real.exp_pos (-width*p.degree))
    rw [Fintype.card_fin] at pLaw
    change law P (p.smallProduct γ ε o width) ≤ _
    refine pLaw.trans ((mul_le_mul_left (cost h mem) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have degree' : (d:ℝ) ≤ p.degree := by exact_mod_cast degree h mem
    have eq : K * Real.exp (costRate*p.degree)*Real.exp ((-width*p.degree)*(b*τ)) =
        K*Real.exp (-c*p.degree) := by
      rw [mul_assoc, ← Real.exp_add]
      dsimp [c]
      congr 2
      ring
    change K * Real.exp (costRate*p.degree)*Real.exp ((-width*p.degree)*(b*τ)) ≤ _
    rw [eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left degree' c0])) hK
  refine (measure_biUnion_finset_le ..).trans ?_
  calc
    _ ≤ ∑ _h ∈ menu, ENNReal.ofReal (K*Real.exp (-c*d)) :=
      Finset.sum_le_sum fun h hh => each h hh
    _ = ENNReal.ofReal ((menu.card : ℝ)*(K*Real.exp (-c*d))) := by
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (show (0 : ℝ) ≤ (menu.card : ℝ) by positivity),
        ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq ?_
      calc
        _ = N*K*(Real.exp (labelRate*d)*Real.exp (-c*d)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Direct strict ratio-failure specialization. The menu has a uniform
numerator envelope and counts all prescribed paths touching the anchor.
Only tests on the clear event for their selected pivot sets are included. -/
theorem law_firstInstalled_rank_ratio_menu {κ : Type*} (P : DisorderLaw) (γ ε : ℝ) (o : ℤ)
    (menu : Finset κ) (path : κ → InstalledRankPath L) (num : κ → Disorder → ℂ) (d : ℕ)
    {b τ a ratio t costRate labelRate K N : ℝ}
    (hb : 0 < b) (hτ : 0 < τ) (small : τ < 1) (hK : 0 ≤ K) (hlabel : 0 ≤ labelRate)
    (leftover : labelRate < b*τ*((a-ratio)*t)-costRate)
    (rank : ∀ h ∈ menu, RankFraction (fun i j =>
      (JointWindow.rows o (path h).left (path h).right (path h).pivots i j : ℝ)) b)
    (degree : ∀ h ∈ menu, d ≤ (path h).degree)
    (cost : ∀ h ∈ menu, rankMomentCost P (path h).pivots (path h).length τ ≤
      ENNReal.ofReal (K * Real.exp (costRate*(path h).degree)))
    (count : (menu.card : ℝ) ≤ N * Real.exp (labelRate*d))
    (amp : ∀ᵐ ω ∂law P, ∀ h ∈ menu, ‖num h ω‖ ≤ Real.exp (-a*t*(path h).degree)) :
    law P {ω | ∃ h ∈ menu, ω ∈ clearPivots ε o L (path h).pivots ∧
      Real.exp (-ratio*t*(path h).degree) *
        (∏ i, |installedGap γ ε o (path h).left (path h).right (path h).center ω i|) <
          ‖num h ω‖} ≤
      ENNReal.ofReal (N*K*Real.exp (-((b*τ*((a-ratio)*t)-costRate)-labelRate)*d)) := by
  refine (measure_mono_ae ?_).trans
    (law_firstInstalled_path_menu_graded P γ ε o menu path d hb hτ small hK hlabel
      leftover rank degree cost count)
  filter_upwards [amp] with ω hω
  rintro ⟨h, mem, clear, hit⟩
  refine Set.mem_iUnion₂.mpr ⟨h, mem, clear, ?_⟩
  let n := (path h).degree
  let Q := ∏ i, |installedGap γ ε o (path h).left (path h).right (path h).center ω i|
  change Q ≤ Real.exp (-((a-ratio)*t)*n)
  apply le_of_lt
  rw [← show Real.exp (-a*t*n)/Real.exp (-ratio*t*n) = Real.exp (-((a-ratio)*t)*n) by
    rw [← Real.exp_sub]
    congr 1
    ring]
  apply (lt_div_iff₀ (Real.exp_pos _)).mpr
  rw [mul_comm]
  exact hit.trans_le (hω h mem)

end ImbrieModel.Multiscale
