import imbrie.ext.bounded_mbl.CanonicalSecondRotation
import imbrie.ext.bounded_mbl.SecondGeneratorResponse
import imbrie.ext.bounded_mbl.SecondInputResponse
import imbrie.ext.bounded_mbl.SecondSelectedResponse
import imbrie.ext.bounded_mbl.SecondLieResponse

/-! # Outgoing regularity for the physical second rotation -/

open MBL Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL
open Multiscale Interaction
variable {L : ℕ} {ι : Type} [Fintype ι]

private theorem response_lower {H : Disorder → Hulls L} {V : Disorder → Interaction L ι}
    {μ ν k : ℝ} (v : RemainderResponse H V μ k) (le : ν≤μ) : RemainderResponse H V ν k where
  region_measurable := v.region_measurable
  term_measurable := v.term_measurable
  secant := by
    intro i ω x y; dsimp only; intro hx hy
    apply le_trans _ (v.secant i ω x y hx hy)
    apply Finset.sum_le_sum; intro S _
    gcongr

private theorem response_diag {H : Disorder → Hulls L} {V : Disorder → Interaction L ι}
    {μ k : ℝ} (v : RemainderResponse H V μ k) : RemainderResponse H (fun ω => (V ω).diagPart) μ k where
  region_measurable := v.region_measurable
  term_measurable := by
    intro j s t
    by_cases eq : s=t
    · subst t
      simpa [diagPart,realDiag,Function.comp_def] using Complex.measurable_ofReal.comp
        (Complex.measurable_re.comp (v.term_measurable j s s))
    · simp [diagPart,realDiag,diagonal_apply_ne _ eq,measurable_const]
  secant := by
    intro i ω x y; dsimp only; intro hx hy
    have eq (A : Interaction L ι) (S : Region L) : A.diagPart.piece S=realDiag (A.piece S) := by
      let B := A.select fun j => A.region j=S
      change _ = realDiag B.total
      rw [← B.diagPart_total]; apply Finset.sum_congr rfl; intro j _
      by_cases e : A.region j=S <;> simp [B,select,diagPart,e,realDiag]
    apply le_trans _ (v.secant i ω x y hx hy)
    apply Finset.sum_le_sum; intro S _
    rw [eq,eq]; apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have sub (X Y : Op L) : realDiag (X-Y)=realDiag X-realDiag Y := by
      simp only [realDiag,Matrix.sub_apply,Complex.sub_re,Complex.ofReal_sub,← diagonal_sub]
    rw [← sub]; exact norm_realDiag _

private def fieldCost (g h : ℝ) := 47*Real.exp (3*47)*
  secondGeneratorResponseCost h (generatorCost 1 g*(6*Real.exp (4*3))) (quadraticRowSlope g)

private def fixedGenBudget : ℝ := 1/(8*Real.exp 1)

private theorem fixedGen_pos : 0<fixedGenBudget := by unfold fixedGenBudget; positivity

private theorem fixed_ratio : 4*Real.exp 1*fixedGenBudget/(2-1)=1/2 := by
  unfold fixedGenBudget; field_simp; ring

set_option maxHeartbeats 700000 in
/-- At weight two the generator consumes precisely half the available geometric
ratio. All clear generator variations are bounded by a multiple of the squared hopping. -/
private theorem second_lie_family {H : Disorder → Hulls L} {J Δ g h b d t : ℝ}
    (hg : 0<g) (hp : 0<h) (hd : h≤g) (cut : 1056*|J|≤g) (fit : secondComparisonLoss 11 J≤h/8)
    (old : ∀ ω, firstFootprints (failedMask J Δ g L ω)⊆H ω)
    (paid : ∀ ω, secondBoxCores (failedMask J Δ g L ω) (secondBoxMask J Δ h L 27 ω) 28⊆H ω)
    (A : Disorder → Interaction L (Fin L))
    (ga : ∀ ω, (A ω).Bounded 2 fixedGenBudget)
    (V : Disorder → Interaction L ι) (hv : ∀ ω, (V ω).Bounded 2 b) (hb : 0≤b)
    (src : RemainderResponse H V 2 (t*|J|^2)) (c : ℕ → ℝ) (z : c 0=0)
    (co : ∀ n, 0≤c n ∧ c n≤(n.factorial:ℝ)⁻¹)
    (genEq : A=fun ω => secondGenerator (failedMask J Δ g L ω) J Δ g h ω)
    (dc : d=2*fieldCost g h/fixedGenBudget) :
    RemainderResponse H (fun ω => lieTail (A ω) (V ω) c) 1 ((2*d*b+t)*|J|^2) := by
  subst A
  have cp : 0≤fieldCost g h := by dsimp [fieldCost,secondGeneratorResponseCost,quadraticRowSlope,generatorCost]; positivity
  have dp : 0≤d := by rw [dc]; positivity [fixedGen_pos]
  have reg (x y : Disorder) : (secondGenerator (failedMask J Δ g L x) J Δ g h x).region=
      (secondGenerator (failedMask J Δ g L y) J Δ g h y).region := rfl
  apply (src.lieTail _ reg (secondGenerator_measurable J Δ g h) (by norm_num : (0:ℝ)≤1)
    (by norm_num : (1:ℝ)<2) fixedGen_pos.le hb (by positivity : 0≤d*|J|^2) ga hv ?_
    (by rw [fixed_ratio]; norm_num) c z (fun n => by simpa only [abs_of_nonneg (co n).1] using (co n).2)).weaken
  · rw [fixed_ratio]; apply le_of_eq; ring
  · intro i ω x y; dsimp only; intro hx hy
    obtain ⟨dg,off⟩ := secondGenerator_response hg hp hd cut fit 28 (by decide) i ω x y
      (fun I hI => hx I (old _ hI)) (fun I hI => hy I (old _ hI))
      (fun I hI => hx I (paid _ hI)) (fun I hI => hy I (paid _ hI))
    refine ⟨?_,off⟩
    intro j
    apply ((dg.weaken (by norm_num : (2:ℝ)≤3)) j).trans_eq
    change fieldCost g h*|J|^2*|x-y|=_
    rw [dc]; field_simp [fixedGen_pos.ne']

set_option maxHeartbeats 1000000 in
/-- Both outgoing interactions admit one field-response slope of order
|J|², with constants independent of volume, anisotropy and paid history. -/
theorem second_error_regular {g h : ℝ} (hg : 0<g) (hp : 0<h) (hd : h≤g) :
    ∃ j k : ℝ, 0<j ∧ 0<k ∧ ∀ J Δ : ℝ, |J|≤j → ∀ L (H : Disorder → Hulls L),
      (∀ ω, firstFootprints (failedMask J Δ g L ω)⊆H ω) →
      (∀ ω, secondBoxCores (failedMask J Δ g L ω) (secondBoxMask J Δ h L 27 ω) 28⊆H ω) →
      let F := failedMask J Δ g L
      let Q := fun ω => secondSource (F ω) J Δ g ω
      let K := fun ω => islandReserved (F ω) J Δ ω
      let B := fun ω => secondRejected (Q ω) J Δ h ω 11
      RemainderResponse H (fun ω => secondCubicError (F ω) J Δ g h ω) 1 (k*|J|^2) ∧
        RemainderResponse H (fun ω => ((K ω).append (B ω)).bySupport) 1 (k*|J|^2) := by
  classical
  obtain ⟨j,b,c,t,hj,bp,cp,tp,input⟩ := physical_second_inputs hg hp
  obtain ⟨j₀,k₀,hj₀,hk₀,cubic⟩ := secondCubic_response_uniform hg
  let d := 2*fieldCost g h/fixedGenBudget
  let u := 2*Real.exp (2*23)*quadraticRowSlope g
  let v := 4*Real.exp (2*23)*quadraticRowSlope g
  let bs := ((c+b)+2*b)+t
  let vs := (0+u)+v+k₀
  let err := k₀+(2*d*(2*b)+v)+(2*d*bs+vs)
  have un : 0≤u := by dsimp [u,quadraticRowSlope,generatorCost]; positivity
  have vn : 0≤v := by dsimp [v,quadraticRowSlope,generatorCost]; positivity
  refine ⟨min j (min j₀ (g/1056)),1+max err v,lt_min hj (lt_min hj₀ (by positivity)),
    by linarith only [le_max_right err v,vn],?_⟩
  intro J Δ sm L H old paid F Q K B
  have small := le_trans sm (min_le_left ..)
  have s₀ := (le_trans sm (min_le_right ..)).trans (min_le_left ..)
  have cut : 1056*|J|≤g := by
    have sc := (le_trans sm (min_le_right ..)).trans (min_le_right ..)
    linarith
  obtain ⟨zle,fit,half,atSample⟩ := input J Δ small
  let E := fun ω => dimerTransport (F ω) J Δ ω (sweepCubic J Δ g ω)
  let P := fun ω => secondPassingSource (F ω) J Δ g h ω
  let A := fun ω => secondGenerator (F ω) J Δ g h ω
  let T := fun ω => secondKept (F ω) J Δ g h ω
  have z2 : |J|^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr zle) (by positivity : 0≤1+|J|)]
  have z3 : |J|^3≤1 := by rw [pow_succ]; exact (mul_le_mul z2 zle (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have ga (ω) : (A ω).Bounded 2 fixedGenBudget := by
    obtain ⟨qb,_⟩ := atSample L ω
    have gb := (secondGenerator_bounded (F ω) J Δ g ω hp (by positivity) fit qb).weaken (by norm_num : (2:ℝ)≤3)
    intro i; apply (gb i).trans
    have eq : secondGeneratorCost h (b*|J|^2)=secondGeneratorCost h b*|J|^2 := by unfold secondGeneratorCost; ring
    rw [eq,fixedGenBudget]; apply (le_div_iff₀ (by positivity)).mpr
    linarith only [half]
  have vb (ω) : (P ω).Bounded 2 (2*b) := by
    have qb := (atSample L ω).1
    have bound := (bounded_select (secondPass J Δ h ω 11) ((Q ω).offPart_bound qb)).weaken (by norm_num : (2:ℝ)≤3)
    intro i; exact (bound i).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right bp.le z2) (by norm_num))
  have tb (ω) : (T ω).Bounded 2 bs := by
    obtain ⟨qb,_,kb,_,eb,_⟩ := atSample L ω
    have bound := secondKept_bounded (F ω) J Δ g h ω qb kb eb
    intro i; apply (bound i).trans
    dsimp [bs]; linarith only [mul_le_of_le_one_right cp.le zle, mul_le_of_le_one_right bp.le z2, mul_le_of_le_one_right tp.le z3]
  have qresp : RemainderResponse H Q 2 (u*|J|^2) := secondSource_response hg cut (by norm_num) H old
  obtain ⟨pr,br⟩ := selected_second_response hg cut hd (by norm_num : (0:ℝ)≤2) H old paid
  have kr : RemainderResponse H K 2 0 := secondReserved_response J Δ g 2 H old
  have er : RemainderResponse H E 2 (k₀*|J|^2) := cubic J Δ s₀ L H old
  have tr : RemainderResponse H T 2 (vs*|J|^2) := by
    apply ((kr.append (response_diag qresp) le_rfl).append br le_rfl).append er
    dsimp [vs,v]; apply le_of_eq; ring
  have pr' : RemainderResponse H P 2 (v*|J|^2) := pr
  have l₁ := second_lie_family hg hp hd cut fit old paid A ga P vb (by positivity) pr'
    elimCoeff (by norm_num [elimCoeff]) elimCoeff_bounds rfl (d := d) rfl
  have l₂ := second_lie_family hg hp hd cut fit old paid A ga T tb (by dsimp [bs]; positivity) tr
    transportCoeff (by simp [transportCoeff]) transportCoeff_bounds rfl (d := d) rfl
  constructor
  · have out : RemainderResponse H (fun ω => secondCubicError (F ω) J Δ g h ω) 1 (err*|J|^2) := by
      apply RemainderResponse.bySupport
      apply ((response_lower er (by norm_num : (1:ℝ)≤2)).append l₁ le_rfl).append l₂
      dsimp [err]; apply le_of_eq; ring
    exact out.weaken (mul_le_mul_of_nonneg_right (by linarith only [le_max_left err v]) (sq_nonneg _))
  · apply RemainderResponse.bySupport
    apply (response_lower kr (by norm_num : (1:ℝ)≤2)).append (response_lower br (by norm_num : (1:ℝ)≤2))
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (by change v≤_; linarith only [le_max_right err v]) (sq_nonneg _)

end BoundedMBL
