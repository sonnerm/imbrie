import imbrie.ext.bounded_mbl.DressedDisjointRankLaw

/-! # Joint inverse moments from hereditary rectangle bounds -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BoundedMBL.DressedWindowMoment

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- A bound on every subfamily of coordinate windows on the same event. The
empty family charges the event itself at most B. -/
def RectangleBound (μ : Measure Ω) (g : ι → Ω → ℝ) (F : Set Ω) (B K : ℝ≥0∞) (S : Finset ι) :=
  ∀ T⊆S, ∀ r : ι → ℝ, μ (F ∩ {ω | ∀ i∈T, |g i ω|≤r i}) ≤ B*∏ i∈T, (K*ENNReal.ofReal (r i))

def factor (σ : ℝ) := ENNReal.ofReal ((2:ℝ)^σ)

/-- A dyadic integration constant per tested row. -/
def cost (K : ℝ≥0∞) (σ : ℝ) := 1+K*factor σ*(1-factor σ*ENNReal.ofReal (1/2))⁻¹

theorem cost_ne_top {K : ℝ≥0∞} (hk : K≠⊤) {σ : ℝ} (small : σ<1) : cost K σ ≠ ⊤ := by
  have size : (2:ℝ)^σ<2 := by simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) small
  have less : factor σ*ENNReal.ofReal (1/2)<1 := by
    rw [factor,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr (by linarith)
  unfold cost
  exact ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.mul_ne_top (ENNReal.mul_ne_top hk ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt less)))⟩

private theorem pow_rpow (u : ℝ) (hu : 0≤u) (n : ℕ) (σ : ℝ) : (u^n)^σ=(u^σ)^n := by
  rw [← Real.rpow_natCast_mul hu,mul_comm,Real.rpow_mul_natCast hu]

omit [MeasurableSpace Ω] in
private theorem dyadic (g : Ω → ℝ) (σ : ℝ) (hs : 0<σ) (ω : Ω) :
    ENNReal.ofReal ((|g ω|⁻¹)^σ) ≤ 1+∑' n : ℕ,
      {w | |g w|≤(1/2:ℝ)^n}.indicator (fun _ => (factor σ)^(n+1)) ω := by
  by_cases zero : g ω=0
  · simp [zero,Real.zero_rpow hs.ne']
  have pos := abs_pos.mpr zero
  by_cases big : 1≤|g ω|
  · have h := Real.rpow_le_rpow (inv_nonneg.mpr pos.le) (inv_le_one_of_one_le₀ big) hs.le
    exact (ENNReal.ofReal_le_ofReal h).trans (by simp)
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near_of_lt_one pos (le_of_not_ge big) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  apply le_trans _ (le_add_left (ENNReal.le_tsum n))
  rw [Set.indicator_of_mem (show ω∈{w | |g w|≤(1/2:ℝ)^n} from hi),factor,← ENNReal.ofReal_pow (by positivity),
    ← pow_rpow _ (by norm_num)]
  apply ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (inv_nonneg.mpr pos.le) _ hs.le)
  simpa using inv_anti₀ (by positivity : 0<(1/2:ℝ)^(n+1)) lo.le

theorem joint_moment (μ : Measure Ω) (g : ι → Ω → ℝ) (mg : ∀ i, Measurable (g i)) (S : Finset ι)
    (F : Set Ω) (B K : ℝ≥0∞) (bill : RectangleBound μ g F B K S) {σ : ℝ} (hs : 0<σ) (_small : σ<1) :
    (∫⁻ ω in F, ∏ i∈S, ENNReal.ofReal ((|g i ω|⁻¹)^σ) ∂μ) ≤ B*(cost K σ)^S.card := by
  classical
  induction S using Finset.induction_on generalizing F B with
  | empty =>
    simpa using bill ∅ (by simp) (fun _ => 0)
  | @insert a S ha ih =>
    let Y (ω : Ω) := ∏ i∈S, ENNReal.ofReal ((|g i ω|⁻¹)^σ)
    have my : Measurable Y := Finset.measurable_prod _ fun i _ => (((mg i).abs.inv).pow_const σ).ennreal_ofReal
    let D (n : ℕ) := {ω | |g a ω|≤(1/2:ℝ)^n}
    have md (n) : MeasurableSet (D n) := measurableSet_le (mg a).abs measurable_const
    let Z (n : ℕ) := (D n).indicator (fun ω => (factor σ)^(n+1)*Y ω)
    have mz n : Measurable (Z n) := (measurable_const.mul my).indicator (md n)
    have old : ∫⁻ ω in F, Y ω ∂μ ≤ B*cost K σ^S.card :=
      ih F B (fun T ht => bill _ (ht.trans (Finset.subset_insert ..)))
    have cut (n) : RectangleBound μ g (D n ∩ F) (B*(K*ENNReal.ofReal ((1/2:ℝ)^n))) K S := by
      intro T sub r
      have absent : a∉T := fun h => ha (sub h)
      let w := Function.update r a ((1/2:ℝ)^n)
      have inc : (D n ∩ F) ∩ {ω | ∀ i∈T, |g i ω|≤r i} ⊆ F ∩ {ω | ∀ i∈insert a T, |g i ω|≤w i} := by
        rintro ω ⟨⟨hit,inside⟩,win⟩
        refine ⟨inside,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with eq | mem
        · subst j; simpa [w,D] using hit
        · have ne : j≠a := fun e => absent (e ▸ mem)
          simpa only [w,Function.update_of_ne ne] using win j mem
      apply (measure_mono inc).trans ((bill _ (Finset.insert_subset_insert a sub) w).trans_eq _)
      rw [Finset.prod_insert absent]
      simp only [w,Function.update_self, mul_assoc]
      congr 3
      apply Finset.prod_congr rfl
      intro j hj
      have ne : j≠a := fun e => absent (e ▸ hj)
      simp only [Function.update_of_ne ne]
    let H := ENNReal.ofReal (1/2)
    have each (n : ℕ) : (∫⁻ ω in F, Z n ω ∂μ) ≤
        (B*cost K σ^S.card*K*factor σ)*(factor σ*H)^n := by
      rw [show Z n=(D n).indicator _ from rfl,setLIntegral_indicator (md n),lintegral_const_mul _ my]
      refine (mul_le_mul_right (ih _ _ (cut n)) _).trans_eq ?_
      rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2),pow_succ,mul_pow]
      dsimp [H]; ac_rfl
    have point (ω : Ω) : ENNReal.ofReal ((|g a ω|⁻¹)^σ)*Y ω ≤ Y ω+∑' n, Z n ω := by
      apply (mul_le_mul_left (dyadic (g a) σ hs ω) (Y ω)).trans_eq
      rw [add_mul,one_mul,← ENNReal.tsum_mul_right]
      congr 1
      apply tsum_congr
      intro n
      change (D n).indicator _ ω*Y ω=(D n).indicator _ ω
      by_cases mem : ω∈D n
      · simp only [Set.indicator_of_mem mem]
      · simp only [Set.indicator_of_notMem mem,zero_mul]
    rw [Finset.card_insert_of_notMem ha,pow_succ]
    simp only [Finset.prod_insert ha]
    apply (lintegral_mono point).trans
    rw [lintegral_add_left my,lintegral_tsum fun n => (mz n).aemeasurable]
    apply (add_le_add old (ENNReal.tsum_le_tsum each)).trans_eq
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,cost]
    dsimp only [H]
    ring


open MBL Multiscale SupportRankResponse

/-- Signed centered gap of the actual diagonal after the simultaneous first sweep. -/
def sweepGap {L n : ℕ} (J Δ x : ℝ) (s t : Fin n → Config L) (center : Fin n → ℝ)
    (a : Fin n) (ω : Disorder) : ℝ :=
  ((PhysicalRatioLookahead.rotated J Δ x ω) (s a) (s a)).re-
    ((PhysicalRatioLookahead.rotated J Δ x ω) (t a) (t a)).re-center a

theorem sweepGap_measurable {L n : ℕ} (J Δ x : ℝ) (s t : Fin n → Config L)
    (center : Fin n → ℝ) (a : Fin n) : Measurable (sweepGap J Δ x s t center a) := by
  have ham (u v : Config L) : Measurable fun ω => boxHam J Δ ω 0 L u v := by
    unfold boxHam chainHam
    simp only [Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.measurable_sum _ fun _ _ =>
      ((Complex.measurable_ofReal.comp (measurable_pi_apply _)).mul measurable_const).add measurable_const
  have rot (u v : Config L) : Measurable fun ω => (PhysicalRatioLookahead.rotated J Δ x ω u v).re := by
    apply Complex.measurable_re.comp
    simp only [PhysicalRatioLookahead.rotated,MBL.Imbrie.inEigenbasis,Matrix.mul_apply,
      Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
    exact Finset.measurable_sum _ fun j _ =>
      (Finset.measurable_sum _ fun i _ => (sweepUnitary_measurable J Δ x u i).mul (ham i j)).mul
        (Complex.continuous_conj.measurable.comp (sweepUnitary_measurable J Δ x v j))
  exact ((rot (s a) (s a)).sub (rot (t a) (t a))).sub measurable_const

/-- Joint inverse moments of physical post-sweep gaps on the common event that
all pivots are clear. Dropping rows preserves disjoint flips and pivot spacing.
The prior may read every field outside the pivot set. -/
theorem physical_separated_moment :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ}, 0<x → x≤δ → |J|=x^2 →
    ∀ (Δ : ℝ) (L n : ℕ) (s t : Fin n → Config L)
      (p : Fin n → Fin L) (center : Fin n → ℝ),
    (∀ j a b, s a j≠t a j → s b j≠t b j → a=b) →
    (∀ a b, a≠b → (p a).val+12 < (p b).val ∨ (p b).val+12 < (p a).val) →
    (∀ a, s a (p a)≠t a (p a)) →
    ∀ A : Set Disorder, MeasurableSet A →
    (∀ ω ω' : Disorder, (∀ j, (∀ a, (p a).val≠j) → ω j=ω' j) → (ω∈A ↔ ω'∈A)) →
    ∀ {σ : ℝ}, 0<σ → σ<1 →
    let F := A ∩ {ω | ∀ a, ∀ I∈PhysicalRatioLookahead.hulls J Δ x ω, ¬NearHull (p a) I}
    (∫⁻ ω in F, ∏ a, ENNReal.ofReal ((|sweepGap J Δ x s t center a ω|⁻¹)^σ) ∂law) ≤
      law A*(cost 1 σ)^n := by
  classical
  obtain ⟨d,K,hd,hK,windows⟩ := physical_sweep_separated_windows_law
  refine ⟨min d (min 1 (1/K)),lt_min hd (lt_min zero_lt_one (by positivity)),?_⟩
  intro J x hx sm hop Δ L n s t p center sep spaced flip A mA prior σ hs small F
  have s₁ := sm.trans (min_le_left ..)
  have s₂ := sm.trans (min_le_right ..)
  have cap : K*|J|≤1 := by
    have v := (le_div_iff₀ hK).mp (s₂.trans (min_le_right ..))
    rw [hop]; exact (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_right (s₂.trans (min_le_left ..)) hx.le] : x^2≤x) hK.le).trans (by linarith)
  apply le_trans (joint_moment law _ (sweepGap_measurable J Δ x s t center) Finset.univ F (law A) 1 _ hs small) (by simp)
  intro T _ r
  let eT := T.orderEmbOfFin rfl
  let pp := fun j => p (eT j)
  have fresh (ω v) : fiber pp ω v∈A ↔ ω∈A := by
    apply prior
    intro j outside
    have none : ¬∃ a, (pp a).val=j := fun ⟨a,h⟩ => outside (eT a) h
    simp [fiber,none]
  have w := windows hx s₁ hop Δ L T.card (fun j => s (eT j))
    (fun j => t (eT j)) (fun j a b ha hb => eT.injective (sep j _ _ ha hb)) pp
    (fun a b ne => spaced _ _ (fun eq => ne (eT.injective eq))) (fun a => flip (eT a)) A mA fresh
    (fun j => center (eT j)) (fun j => r (eT j))
  apply le_trans (measure_mono ?_) (w.trans ?_)
  · intro ω h
    exact ⟨h.1.1,fun j => h.1.2 (eT j),fun j => h.2 (eT j) (T.orderEmbOfFin_mem rfl j)⟩
  have price : ENNReal.ofReal ((2-K*|J|)⁻¹)≤1 := by
    simpa using ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by linarith : 1≤2-K*|J|))
  have prod : (∏ j, ENNReal.ofReal (r (eT j)))=∏ a∈T, ENNReal.ofReal (r a) := by
    conv_rhs => rw [← T.map_orderEmbOfFin_univ rfl]
    rw [Finset.prod_map]; rfl
  simp only [one_mul]
  rw [prod]
  exact mul_le_mul_right (le_trans (mul_le_mul_left (pow_le_one₀ (bot_le) price) _) (by simp)) _


/-- Hölder on the common restricted measure. No independence of colors is
assumed. Empty colors are allowed and the prior factor is paid only once. -/
theorem colored_moment {n m : ℕ} (μ : Measure Ω) (F : Set Ω) (g : Fin n → Ω → ℝ)
    (mg : ∀ i, Measurable (g i)) (color : Fin n → Fin (m+1)) (B C : ℝ≥0∞) {σ : ℝ} (_hs : 0<σ)
    (group : ∀ j, (∫⁻ ω in F, ∏ i ∈ Finset.univ.filter (fun i => color i=j),
        ENNReal.ofReal ((|g i ω|⁻¹)^(((m+1:ℕ):ℝ)*σ)) ∂μ) ≤
      B*C^(Finset.univ.filter (fun i => color i=j)).card) :
    (∫⁻ ω in F, ∏ i, ENNReal.ofReal ((|g i ω|⁻¹)^σ) ∂μ) ≤ B*(C^(((m+1:ℕ):ℝ)⁻¹))^n := by
  classical
  let q := (((m+1:ℕ):ℝ)⁻¹)
  let T (j) := Finset.univ.filter (fun i => color i=j)
  let u := ((m+1:ℕ):ℝ)*σ
  let X (i) (ω : Ω) := ENNReal.ofReal ((|g i ω|⁻¹)^u)
  let Y (j) (ω : Ω) := ∏ i∈T j, X i ω
  have hq : 0≤q := by dsimp [q]; positivity
  have mq : ((m+1:ℕ):ℝ)*q=1 := by dsimp [q]; exact mul_inv_cancel₀ (by positivity)
  have uq : u*q=σ := by dsimp [u]; linear_combination σ*mq
  have my (j) : Measurable (Y j) := Finset.measurable_prod _ fun i _ => (((mg i).abs.inv).pow_const u).ennreal_ofReal
  have point (ω) : (∏ i, ENNReal.ofReal ((|g i ω|⁻¹)^σ))=∏ j, Y j ω^q := by
    simp only [Y,← ENNReal.prod_rpow_of_nonneg hq]
    rw [show (∏ j, ∏ i∈T j, X i ω^q)=∏ i, X i ω^q from Finset.prod_fiberwise _ color _]
    apply Finset.prod_congr rfl; intro i _
    dsimp only [X]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) hq,
      ← Real.rpow_mul (by positivity),uq]
  simp_rw [point]
  apply (ENNReal.lintegral_prod_norm_pow_le _ (fun j _ => (my j).aemeasurable)
    (p:=fun _ => q) (by simpa [nsmul_eq_mul] using mq) (fun _ _ => hq)).trans
  apply (Finset.prod_le_prod (fun j _ => ENNReal.rpow_le_rpow (group j) hq)).trans_eq
  change (∏ j, (B*C^(T j).card)^q)=B*(C^q)^n
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  have eq : (B^q)^(m+1)=B := by rw [← ENNReal.rpow_mul_natCast,mul_comm,mq,ENNReal.rpow_one]
  rw [eq,ENNReal.prod_rpow_of_nonneg hq,Finset.prod_pow_eq_pow_sum,← ENNReal.rpow_natCast_mul]
  have count : ∑ j,(T j).card=n := by
    simpa [T] using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin (m+1))) color
  rw [count,mul_comm (n:ℝ),ENNReal.rpow_mul_natCast]



/-- For arbitrary distinct physical pivots the thirteen residue classes yield
one uniform inverse-gap moment for all disjoint flip sets, at exponent σ<1/13. -/
theorem physical_dense_moment :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ}, 0<x → x≤δ → |J|=x^2 →
    ∀ (Δ : ℝ) (L n : ℕ) (s t : Fin n → Config L)
      (p : Fin n → Fin L) (center : Fin n → ℝ),
    (∀ j a b, s a j≠t a j → s b j≠t b j → a=b) → Function.Injective p →
    (∀ a, s a (p a)≠t a (p a)) →
    ∀ A : Set Disorder, MeasurableSet A →
    (∀ ω ω' : Disorder, (∀ j, (∀ a, (p a).val≠j) → ω j=ω' j) → (ω∈A ↔ ω'∈A)) →
    ∀ {σ : ℝ}, 0<σ → σ<1/13 →
    let F := A ∩ {ω | ∀ a, ∀ I∈PhysicalRatioLookahead.hulls J Δ x ω, ¬NearHull (p a) I}
    (∫⁻ ω in F, ∏ a, ENNReal.ofReal ((|sweepGap J Δ x s t center a ω|⁻¹)^σ) ∂law) ≤
      law A*((cost 1 (13*σ))^((13:ℝ)⁻¹))^n := by
  classical
  obtain ⟨δ,hd,sepLaw⟩ := physical_separated_moment
  refine ⟨δ,hd,?_⟩
  intro J x hx sm hop Δ L n s t p center sep inj flip A mA prior σ hs small F
  let color (a : Fin n) : Fin 13 := ⟨(p a).val%13,Nat.mod_lt _ (by decide)⟩
  apply colored_moment (m:=12) law F _ (sweepGap_measurable J Δ x s t center) color _ _ hs
  intro j
  let T := Finset.univ.filter fun a => color a=j
  let e := T.orderEmbOfFin rfl
  let pp (a) := p (e a)
  have spaced (a b : Fin T.card) (ne : a≠b) :
      (pp a).val+12 < (pp b).val ∨ (pp b).val+12 < (pp a).val := by
    have c (v : Fin T.card) : color (e v)=j := (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl v)).2
    have mod : (pp a).val ≡ (pp b).val [MOD 13] := congrArg Fin.val ((c a).trans (c b).symm)
    have diff : (pp a).val≠(pp b).val := fun eq => ne (e.injective (inj (Fin.ext eq)))
    rcases lt_or_gt_of_ne diff with h | h
    · have := Nat.le_of_dvd (by omega : 0 < (pp b).val-(pp a).val) mod.dvd'; omega
    · have := Nat.le_of_dvd (by omega : 0 < (pp a).val-(pp b).val) mod.symm.dvd'; omega
  have est := sepLaw hx sm hop Δ L T.card (fun a => s (e a)) (fun a => t (e a)) pp
    (fun a => center (e a)) (fun j a b ha hb => e.injective (sep j _ _ ha hb)) spaced
    (fun a => flip (e a)) A mA (fun ω ω' h => prior ω ω' (fun k out => h k (fun a => out (e a))))
    (σ:=13*σ) (by positivity) (by linarith)
  let Z (a : Fin n) (ω : Disorder) := ENNReal.ofReal ((|sweepGap J Δ x s t center a ω|⁻¹)^(13*σ))
  change (∫⁻ ω in F, ∏ a∈T, Z a ω ∂law)≤law A*cost 1 (13*σ)^T.card
  have reindex ω : (∏ a∈T,Z a ω)=∏ a, Z (e a) ω := by
    conv_lhs => rw [← T.map_orderEmbOfFin_univ rfl]
    rw [Finset.prod_map]; rfl
  simp_rw [reindex]
  exact (lintegral_mono_set (fun ω h => ⟨h.1,fun a => h.2 (e a)⟩ :
    F ⊆ A ∩ {ω | ∀ a, ∀ I∈PhysicalRatioLookahead.hulls J Δ x ω, ¬NearHull (pp a) I})).trans est

end BoundedMBL.DressedWindowMoment
