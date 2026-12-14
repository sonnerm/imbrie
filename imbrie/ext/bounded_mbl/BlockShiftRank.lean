import imbrie.ext.bounded_mbl.GapRankFraction
import imbrie.ext.bounded_mbl.L1GapWindow
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Joint inverse gaps under simultaneous rigid shifts of repaired blocks

Enlarge the field cube before averaging. Every translate of the enlarged
cube by an allowed shift covers the original cube. The enlarged volume
is paid once for the whole family of gaps. No independence of the energies
within a block, or between incident transitions, is required. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BoundedMBL.BlockShiftRank

variable {ι τ κ : Type*} [Fintype ι] [Fintype τ] [Fintype κ]

private def cube (r : κ → ℝ) := univ.pi (fun j => Icc (-r j) (r j))

private theorem meascube (r : κ → ℝ) : MeasurableSet (cube r) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)

private theorem cube_volume (w : κ → ℝ) :
    volume (cube fun j => 1+w j) = (2:ℝ≥0∞)^Fintype.card κ*∏ j, ENNReal.ofReal (1+w j) := by
  rw [cube,volume_pi,Measure.pi_pi]
  simp only [Real.volume_Icc,show ∀ j,1+w j- -(1+w j)=2*(1+w j) by intro j; ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ]

/-- Integration over the original cube can be bounded by first averaging
over shifts on a wider box. A coordinate never moved has zero width cost. -/
theorem shift_average (v : (τ → ℝ) → κ → ℝ) (mv : Measurable v)
    (w : κ → ℝ) (size : ∀ᵐ h ∂Measure.pi (fun _ : τ => WeakLink.unif), ∀ j, |v h j|≤w j)
    (F : (κ → ℝ) → ℝ≥0∞) (mf : Measurable F) (B : ℝ≥0∞)
    (avg : ∀ y : κ → ℝ, (∫⁻ h, F (y+v h) ∂Measure.pi (fun _ : τ => WeakLink.unif)) ≤ B) :
    (∫⁻ y, F y ∂Measure.pi (fun _ : κ => WeakLink.unif)) ≤
      (∏ j, ENNReal.ofReal (1+w j))*B := by
  let U := Measure.pi (fun _ : τ => WeakLink.unif)
  let W := cube (fun j => 1+w j)
  let Q := cube (fun _ : κ => (1:ℝ))
  let a := ((2:ℝ≥0∞)⁻¹)^Fintype.card κ
  have compare (h : τ → ℝ) (ok : ∀ j, |v h j|≤w j) :
      (∫⁻ y in Q, F y) ≤ ∫⁻ y in W, F (y+v h) := by
    have sub : (fun y => y+v h) ⁻¹' Q ⊆ W := by
      intro y hy j _
      obtain ⟨l,r⟩ := hy j (mem_univ j)
      change -1≤y j+v h j at l
      change y j+v h j≤1 at r
      exact ⟨by linarith [(abs_le.mp (ok j)).2],by linarith [(abs_le.mp (ok j)).1]⟩
    have translate := (measurePreserving_add_right (volume : Measure (κ → ℝ)) (v h)).setLIntegral_comp_preimage
      (meascube (fun _ : κ => (1:ℝ))) mf
    exact translate.symm.le.trans (lintegral_mono_set sub)
  have bound : (∫⁻ y in Q, F y) ≤ ∫⁻ h, ∫⁻ y in W, F (y+v h) ∂volume ∂U := by
    simpa using (lintegral_mono_ae (μ:=U) (size.mono compare))
  have swap := lintegral_lintegral_swap (μ:=U) (ν:=(volume : Measure (κ → ℝ)).restrict W)
    (f:=fun h y => F (y+v h)) (mf.comp (measurable_snd.add (mv.comp measurable_fst))).aemeasurable
  rw [swap] at bound
  have cap := bound.trans (lintegral_mono (f:=fun y => ∫⁻ h, F (y+v h) ∂U) avg)
  rw [lintegral_const,Measure.restrict_apply_univ] at cap
  rw [uniform_pi_eq,lintegral_smul_measure]
  apply (mul_le_mul_right cap a).trans_eq
  rw [show W = cube (fun j => 1+w j) from rfl,cube_volume]
  calc
    _ = (((2:ℝ≥0∞)⁻¹)^Fintype.card κ*2^Fintype.card κ)*((∏ j, ENNReal.ofReal (1+w j))*B) := by dsimp [a]; ac_rfl
    _ = _ := by rw [← mul_pow,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_pow,one_mul]

/-- Joint moment on one shift fiber with arbitrary deterministic offsets. -/
theorem fiber_moment (A : Matrix ι τ ℤ) (g : (τ → ℝ) → ι → ℝ) (origin : ι → ℝ)
    {e b t : ℝ} (he : 0<e) (hb : 0≤b) (ht : 0<t) (small : t<1)
    (shift : ∀ h i, g h i=origin i+e*∑ j, (A i j:ℝ)*h j)
    (density : BareJointGaps.RankFraction (fun i j => (A i j:ℝ)) b) :
    (∫⁻ h, ∏ i, ENNReal.ofReal (((2*|g h i|)⁻¹)^(b*t)) ∂Measure.pi (fun _ : τ => WeakLink.unif)) ≤
      (ENNReal.ofReal ((e⁻¹)^(b*t))*(2*max 1 (ENNReal.ofReal (((1/2:ℝ)^t)/(1-t)))))^Fintype.card ι := by
  let c (i : ι) := origin i/e
  let f (i : ι) (h : τ → ℝ) := ((2*|c i+∑ j, (A i j:ℝ)*h j|)⁻¹)^(b*t)
  have mf (i) : Measurable (f i) := by dsimp [f]; fun_prop
  have row (h i) : ENNReal.ofReal (((2*|g h i|)⁻¹)^(b*t)) =
      ENNReal.ofReal ((e⁻¹)^(b*t))*ENNReal.ofReal (f i h) := by
    rw [shift,show origin i+e*∑ j, (A i j:ℝ)*h j = e*(c i+∑ j, (A i j:ℝ)*h j) by dsimp [c]; field_simp,
      abs_mul,abs_of_pos he,show 2*(e*|c i+∑ j, (A i j:ℝ)*h j|)=e*(2*|c i+∑ j, (A i j:ℝ)*h j|) by ring,
      mul_inv,Real.mul_rpow (inv_nonneg.mpr he.le) (by positivity),
      ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr he.le) _)]
  change (∫⁻ h, ∏ i, ENNReal.ofReal (((2*|g h i|)⁻¹)^(b*t))
    ∂Measure.pi (fun _ : τ => WeakLink.unif)) ≤ _
  simp only [row,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  rw [lintegral_const_mul _ (Finset.measurable_prod _ fun i _ => (mf i).ennreal_ofReal),mul_pow]
  exact mul_le_mul_right (BareJointGaps.rank_fraction_moment A c density hb ht small) _

/-- The half-gaps may depend nonlinearly on every relative field. Only their
response to the auxiliary block shifts is affine. A common shift radius e
pays e to the inverse power of the total moment order. -/
theorem rank_moment (v : (τ → ℝ) → κ → ℝ) (mv : Measurable v)
    (w : κ → ℝ) (size : ∀ᵐ h ∂Measure.pi (fun _ : τ => WeakLink.unif), ∀ j, |v h j|≤w j)
    (A : (κ → ℝ) → Matrix ι τ ℤ) (g : (κ → ℝ) → ι → ℝ) (mg : ∀ i, Measurable fun y => g y i)
    {e b t : ℝ} (he : 0<e) (hb : 0≤b) (ht : 0<t) (small : t<1)
    (shift : ∀ y h i, g (y+v h) i=g y i+e*∑ j, (A y i j:ℝ)*h j)
    (density : ∀ y, BareJointGaps.RankFraction (fun i j => (A y i j:ℝ)) b) :
    (∫⁻ y, ∏ i, ENNReal.ofReal (((2*|g y i|)⁻¹)^(b*t)) ∂Measure.pi (fun _ : κ => WeakLink.unif)) ≤
      (∏ j, ENNReal.ofReal (1+w j))*
        (ENNReal.ofReal ((e⁻¹)^(b*t))*(2*max 1 (ENNReal.ofReal (((1/2:ℝ)^t)/(1-t)))))^Fintype.card ι := by
  apply shift_average v mv w size _ (Finset.measurable_prod _ fun i _ =>
    (((mg i).abs.const_mul 2).inv.pow_const _).ennreal_ofReal)
  intro y
  exact fiber_moment (A y) _ (g y) he hb ht small (shift y) (density y)


/-- A sum of channels costs its total invariant weight on each shift
fiber. The rank requirement applies only to channels carrying weight. -/
theorem weighted_moment {η : Type*} [Fintype η]
    (v : (τ → ℝ) → κ → ℝ) (mv : Measurable v) (w : κ → ℝ)
    (size : ∀ᵐ h ∂Measure.pi (fun _ : τ => WeakLink.unif), ∀ j, |v h j|≤w j)
    (A : η → (κ → ℝ) → Matrix ι τ ℤ) (g : η → (κ → ℝ) → ι → ℝ)
    (mg : ∀ z i, Measurable fun y => g z y i) (W : η → (κ → ℝ) → ℝ≥0∞)
    (mW : ∀ z, Measurable (W z)) (invar : ∀ z y h, W z (y+v h)=W z y)
    (B : ℝ≥0∞) (budget : ∀ y, ∑ z, W z y≤B)
    {e b t : ℝ} (he : 0<e) (hb : 0≤b) (ht : 0<t) (small : t<1)
    (shift : ∀ z y h i, g z (y+v h) i=g z y i+e*∑ j, (A z y i j:ℝ)*h j)
    (density : ∀ z y, W z y≠0 → BareJointGaps.RankFraction (fun i j => (A z y i j:ℝ)) b) :
    (∫⁻ y, ∑ z, W z y*∏ i, ENNReal.ofReal (((2*|g z y i|)⁻¹)^(b*t))
        ∂Measure.pi (fun _ : κ => WeakLink.unif)) ≤
      (∏ j, ENNReal.ofReal (1+w j))*(B*
        (ENNReal.ofReal ((e⁻¹)^(b*t))*(2*max 1 (ENNReal.ofReal (((1/2:ℝ)^t)/(1-t)))))^Fintype.card ι) := by
  let ker z y := ∏ i, ENNReal.ofReal (((2*|g z y i|)⁻¹)^(b*t))
  have mk z : Measurable (ker z) := Finset.measurable_prod _ fun i _ =>
    (((mg z i).abs.const_mul 2).inv.pow_const _).ennreal_ofReal
  apply shift_average v mv w size _ (Finset.measurable_sum _ fun z _ => (mW z).mul (mk z))
  intro y
  change (∫⁻ h, ∑ z, W z (y+v h)*ker z (y+v h) ∂Measure.pi (fun _ : τ => WeakLink.unif)) ≤ _
  simp only [invar]
  have meas z : Measurable fun h => ker z (y+v h) := (mk z).comp (measurable_const.add mv)
  rw [lintegral_finsetSum Finset.univ (f:=fun z h => W z y*ker z (y+v h))
    (fun z _ => measurable_const.mul (meas z))]
  simp_rw [lintegral_const_mul _ (meas _)]
  refine le_trans ?_ (mul_le_mul_left (budget y) _)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : W z y=0
  · simp [hz]
  · exact mul_le_mul_right (fiber_moment (A z y) _ (g z y) he hb ht small (shift z y) (density z y hz)) _

end BoundedMBL.BlockShiftRank
