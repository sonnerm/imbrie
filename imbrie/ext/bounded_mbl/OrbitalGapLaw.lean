import imbrie.ext.bounded_mbl.OrbitalGapComparison
import imbrie.ext.bounded_mbl.FieldTranslation
import imbrie.ext.bounded_mbl.PhysicalCut

/-! # The first interacting gap at arbitrary density in the free orbital frame -/

open MBL MeasureTheory
open scoped ENNReal
noncomputable section
namespace BoundedMBL.FreeRotation

variable {n : ℕ}

private def aligned (s : Config (n+1)) (e : Fin n) : ℤ :=
  if s e.castSucc=s e.succ then 1 else 0

private theorem sign_pair (s : Config (n+1)) (e : Fin n) :
    spinSign (s e.castSucc)*spinSign (s e.succ)=2*(aligned s e : ℝ)-1 := by
  unfold aligned
  generalize s e.castSucc=a, s e.succ=b
  fin_cases a <;> fin_cases b <;> norm_num [spinSign]

private theorem bare_eq (Δ : ℝ) (ω : Disorder) (s : Config (n+1)) :
    bareOrbitalEnergy Δ ω s=(∑ k,ω k.val*spinSign (s k))+
      Δ*∑ e : Fin n,spinSign (s e.castSucc)*spinSign (s e.succ) := by
  unfold bareOrbitalEnergy pairEnergy
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [barePair,add_mul,Finset.sum_add_distrib,ite_and,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.ite_sum_zero]
  ring

private theorem bare_centers (Δ : ℝ) (ω : Disorder) (S : Finset (Fin (n+1))) (s t : Config (n+1))
    (same : ∀ k,k∉S → s k=t k) :
    ∃ m : ℤ, |m|≤2*(S.card:ℤ) ∧ bareOrbitalEnergy Δ ω s-bareOrbitalEnergy Δ ω t=
      (∑ k,ω k.val*(spinSign (s k)-spinSign (t k))) + 2*Δ*m := by
  let m := ∑ e : Fin n,(aligned s e-aligned t e)
  refine ⟨m,?_,?_⟩
  · let I (k : Fin (n+1)) : ℤ := if k∈S then 1 else 0
    have each (e : Fin n) : |aligned s e-aligned t e| ≤ I e.castSucc+I e.succ := by
      by_cases l : e.castSucc∈S <;> by_cases r : e.succ∈S
      all_goals simp only [I,l,r,ite_true,ite_false]
      · unfold aligned; split_ifs <;> norm_num
      · unfold aligned; split_ifs <;> norm_num
      · unfold aligned; split_ifs <;> norm_num
      · simp [aligned,same _ l,same _ r]
    have side (p : Fin n ↪ Fin (n+1)) : ∑ e,I (p e) ≤ (S.card:ℤ) := by
      rw [← Finset.sum_map]
      calc
        _ ≤ ∑ k,I k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => by dsimp [I]; split <;> norm_num)
        _ = _ := by simp [I,Finset.sum_ite_mem]
    have l : ∑ e : Fin n,I e.castSucc ≤ (S.card:ℤ) := side Fin.castSuccEmb
    have r : ∑ e : Fin n,I e.succ ≤ (S.card:ℤ) := side (Fin.succEmb n)
    have h := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (s := Finset.univ) fun e _ => each e)
    rw [Finset.sum_add_distrib] at h
    dsimp only [m]; linarith
  · rw [bare_eq,bare_eq,show ∀ a b c d : ℝ,a+b-(c+d)=(a-c)+(b-d) by intros;ring]
    simp only [← Finset.sum_sub_distrib,← mul_sub,sign_pair]
    dsimp only [m]
    push_cast
    rw [Finset.mul_sum,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    ring

/-- Expected diagonal drift per changed site at the first orbital rotation. -/
def orbitalDrift (J Δ : ℝ) :=
  (4+36*|Δ|)*(32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)+4*|J|

private theorem guard_integrable (J Δ : ℝ) (x : Fin (n+1)) :
    Integrable (fun ω => gapGuard J Δ ω x) law :=
  ((((siteLeak_integrable J x).const_mul 2).add (integrable_const _)).const_mul 2).add
    ((hartreeGuard_integrable J x).const_mul _)

private theorem mean_guard (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (x : Fin (n+1)) :
    (∫ ω,gapGuard J Δ ω x ∂law) ≤ orbitalDrift J Δ := by
  unfold gapGuard orbitalDrift
  have l : Integrable (fun ω => 2*(2*siteLeak J ω x+2*|J|)) law := (((siteLeak_integrable J x).const_mul 2).add (integrable_const _)).const_mul 2
  have r : Integrable (fun ω => 2*|Δ| * hartreeGuard J ω x) law := (hartreeGuard_integrable J x).const_mul _
  rw [integral_add l r,integral_const_mul,integral_const_mul,integral_add ((siteLeak_integrable J x).const_mul 2) (integrable_const (2*|J|)),integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  linarith only [mean_siteLeak J hJ small x,mul_le_mul_of_nonneg_left (mean_hartreeGuard J hJ small x) (abs_nonneg Δ)]

private theorem field_window (a : Fin (n+1) → ℝ) (x : Fin (n+1)) (pivot : |a x|=2)
    (c w : ℝ) (hw : 0≤w) :
    law {ω | |(∑ k,ω k.val*a k)-c|≤w} ≤ ENNReal.ofReal (w/2) := by
  have sec (ω : Disorder) (h : ℝ) : (∑ k,shiftFields {x.val} h ω k.val*a k)=(∑ k,ω k.val*a k)+a x*h := by
    have each (k : Fin (n+1)) : shiftFields {x.val} h ω k.val*a k =
        ω k.val*a k+(if k=x then a x*h else 0) := by
      by_cases eq : k=x
      · subst k; simp [shiftFields]; ring
      · simp [shiftFields,eq,Fin.val_ne_of_ne eq]
    simp only [each,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have nz : a x≠0 := by intro eq; simp [eq] at pivot
  simpa only [Finset.card_singleton,Nat.cast_one,one_mul,pivot] using law_window_of_block_secant
    {x.val} (fun ω => ∑ k,ω k.val*a k) (by fun_prop) nz sec c w hw

/-- For a prescribed oriented change of occupations, take the union over
all spectator configurations before taking probability. At most 4|S|+1
bare Ising shifts occur. No conditioning on a choice of orbital labels. -/
theorem spectator_gap_window (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (S : Finset (Fin (n+1))) (a : Fin (n+1) → ℝ)
    (x : Fin (n+1)) (pivot : |a x|=2) (c ε t : ℝ) (he : 0≤ε) (ht : 0<t) :
    law {ω | ∃ s u : Config (n+1), (∀ k,k∉S → s k=u k) ∧
      (∀ k,spinSign (s k)-spinSign (u k)=a k) ∧ |orbitalEnergyAt J Δ ω s-orbitalEnergyAt J Δ ω u-c|≤ε} ≤
    ENNReal.ofReal ((4*(S.card:ℝ)+1)*((ε+t)/2)+(S.card:ℝ)*orbitalDrift J Δ/t) := by
  classical
  let G (ω : Disorder) := ∑ k ∈ S,gapGuard J Δ ω k
  have gi : Integrable G law := integrable_finsetSum _ (fun k _ => guard_integrable J Δ k)
  have gn (ω) : 0≤G ω := Finset.sum_nonneg fun k _ => by
    dsimp only [gapGuard]
    have := siteLeak_nonneg J ω k
    have := hartreeGuard_nonneg J ω k
    positivity
  have mean : (∫ ω,G ω ∂law) ≤ S.card*orbitalDrift J Δ := by
    unfold G
    rw [integral_finsetSum _ (fun k _ => guard_integrable J Δ k)]
    simpa using Finset.sum_le_sum (s := S) (fun k _ => mean_guard J Δ hJ small k)
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ gn) gi t
  have cost : law {ω | t≤G ω} ≤ ENNReal.ofReal (S.card*orbitalDrift J Δ/t) := by
    rw [← ofReal_measureReal (μ := law)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ ht).mpr (by linarith only [mark.trans mean]))
  let M := Finset.Icc (-(2*(S.card:ℤ))) (2*(S.card:ℤ))
  let B (m : ℤ) := {ω : Disorder | |(∑ k,ω k.val*a k)-(c-2*Δ*m)|≤ε+t}
  have cover : {ω | ∃ s u : Config (n+1), (∀ k,k∉S → s k=u k) ∧
      (∀ k,spinSign (s k)-spinSign (u k)=a k) ∧ |orbitalEnergyAt J Δ ω s-orbitalEnergyAt J Δ ω u-c|≤ε}
      ≤ᵐ[law] (⋃ m ∈ M,B m) ∪ {ω | t≤G ω} := by
    filter_upwards [ae_fields_bounded] with ω hw
    rintro ⟨s,u,same,pattern,window⟩
    by_cases big : t≤G ω
    · exact Or.inr big
    · obtain ⟨m,hm,center⟩ := bare_centers Δ ω S s u same
      simp only [pattern] at center
      refine Or.inl (Set.mem_iUnion₂.mpr ⟨m,Finset.mem_Icc.mpr (abs_le.mp hm),?_⟩)
      have err := mask_gap_drift J Δ ω hw S s u same
      rw [center] at err
      change |(∑ k,ω k.val*a k)-(c-2*Δ*m)|≤ε+t
      change ¬ t≤∑ k ∈ S,gapGuard J Δ ω k at big
      rw [abs_le] at err window ⊢
      constructor <;> linarith only [err.1,err.2,window.1,window.2,not_le.mp big]
  have windows : law (⋃ m ∈ M,B m) ≤ ENNReal.ofReal ((4*(S.card:ℝ)+1)*((ε+t)/2)) := by
    have num : M.card=4*S.card+1 := by simp [M,Int.card_Icc]; omega
    refine (measure_biUnion_finset_le ..).trans ?_
    calc
      _ ≤ ∑ _m ∈ M,ENNReal.ofReal ((ε+t)/2) := Finset.sum_le_sum fun m _ => field_window a x pivot _ _ (by positivity)
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        simp [num,ENNReal.ofReal_add (by positivity : (0:ℝ)≤4*S.card) zero_le_one,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  refine (measure_mono_ae cover).trans ((measure_union_le ..).trans ((add_le_add windows cost).trans_eq ?_))
  rw [ENNReal.ofReal_add (by positivity) (by
    exact div_nonneg ((integral_nonneg gn).trans mean) ht.le)]

end BoundedMBL.FreeRotation
