import imbrie.ext.bounded_mbl.BareJointGaps

/-! # Joint windows for perturbations small in the tested row coordinates -/

open Matrix MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BoundedMBL.PerturbedRankWindow

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

def row (A : Matrix ι τ ℤ) (x : τ → ℝ) (i : ι) := ∑ j, (A i j:ℝ)*x j

/-- Center each bare row image separately. A diameter bound therefore costs
only the half-width of its interval, even for disconnected clear sets. -/
theorem joint_diameter (A : Matrix ι τ ℤ) (rank : Function.Surjective (row A))
    (F : Set (τ → ℝ)) (d : ι → ℝ)
    (diam : ∀ x∈F, ∀ y∈F, ∀ i, |row A x i-row A y i|≤2*d i) :
    (Measure.pi fun _ : τ => WeakLink.unif) F ≤ ∏ i, ENNReal.ofReal (d i) := by
  classical
  rcases F.eq_empty_or_nonempty with empty | ⟨y,hy⟩
  · simp [empty]
  let image (i : ι) := (fun x => row A x i) '' F
  have ne (i) : (image i).Nonempty := ⟨_,y,hy,rfl⟩
  have below (i) : BddBelow (image i) := by
    refine ⟨row A y i-2*d i,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    linarith only [(abs_le.mp (diam y hy x hx i)).2]
  apply BareJointGaps.joint_window A (fun i => -(sInf (image i)+d i)) d rank F
  intro x hx i
  change |-(sInf (image i)+d i)+row A x i|≤d i
  have lo := csInf_le (below i) (show row A x i∈image i from ⟨x,hx,rfl⟩)
  have hi : row A x i-2*d i ≤ sInf (image i) := by
    apply le_csInf (ne i)
    rintro _ ⟨v,hv,rfl⟩
    linarith only [(abs_le.mp (diam x hx v hv i)).2]
  rw [abs_le]; constructor <;> linarith

/-- Sup norm of a change measured in units of the individual window radii. -/
def rowNorm (r : ι → ℝ) (u v : ι → ℝ) : ℝ := ‖fun i => (u i-v i)/r i‖

/-- A nonlinear joint window from contraction relative to the bare row map.
The secant is only required between members of the tested event. -/
theorem joint_window (A : Matrix ι τ ℤ) (rank : Function.Surjective (row A))
    (R : (τ → ℝ) → ι → ℝ) (c r : ι → ℝ) (hr : ∀ i, 0<r i) {ε : ℝ} (small : ε<1)
    (F : Set (τ → ℝ))
    (window : ∀ x∈F, ∀ i, |c i+row A x i+R x i|≤r i)
    (secant : ∀ x∈F, ∀ y∈F, rowNorm r (R x) (R y)≤ε*rowNorm r (row A x) (row A y)) :
    (Measure.pi fun _ : τ => WeakLink.unif) F ≤ ∏ i, ENNReal.ofReal (r i/(1-ε)) := by
  apply joint_diameter A rank
  intro x hx y hy
  let B : ι → ℝ := fun i => (row A x i-row A y i)/r i
  let D : ι → ℝ := fun i => (R x i-R y i)/r i
  have win : ‖B+D‖≤2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr
    intro i
    change |(row A x i-row A y i)/r i+(R x i-R y i)/r i|≤2
    rw [← add_div,abs_div,abs_of_pos (hr i),div_le_iff₀ (hr i)]
    have b := abs_sub (c i+row A x i+R x i) (c i+row A y i+R y i)
    rw [show (c i+row A x i+R x i)-(c i+row A y i+R y i)=
      (row A x i-row A y i)+(R x i-R y i) by ring] at b
    linarith only [b,window x hx i,window y hy i]
  have rel : ‖D‖≤ε*‖B‖ := secant x hx y hy
  have tri : ‖B‖≤‖B+D‖+‖D‖ := by simpa using norm_sub_le (B+D) D
  have denom : 0<1-ε := by linarith
  have size : ‖B‖≤2/(1-ε) := (le_div_iff₀ denom).mpr (by nlinarith only [win,rel,tri])
  intro i
  have h := (norm_le_pi_norm B i).trans size
  change |(row A x i-row A y i)/r i|≤_ at h
  rw [abs_div,abs_of_pos (hr i),div_le_iff₀ (hr i)] at h
  linarith only [show 2/(1-ε)*r i=2*(r i/(1-ε)) by ring,h]

/-- Frozen spectators may choose the correction, affine centers and the
tested event. The tested integer matrix can also vary between fibers. -/
theorem spectator_window {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Matrix ι τ ℤ) (R : Ω → (τ → ℝ) → ι → ℝ) (c : Ω → ι → ℝ)
    (r : ι → ℝ) (hr : ∀ i, 0<r i) {ε : ℝ} (small : ε<1)
    (F : Set (Ω × (τ → ℝ))) (meas : MeasurableSet F)
    (rank : ∀ᵐ z ∂μ, Function.Surjective (row (A z)))
    (window : ∀ᵐ z ∂μ, ∀ x, (z,x)∈F → ∀ i, |c z i+row (A z) x i+R z x i|≤r i)
    (secant : ∀ᵐ z ∂μ, ∀ x, (z,x)∈F → ∀ y, (z,y)∈F →
      rowNorm r (R z x) (R z y)≤ε*rowNorm r (row (A z) x) (row (A z) y)) :
    (μ.prod (Measure.pi fun _ : τ => WeakLink.unif)) F ≤ ∏ i, ENNReal.ofReal (r i/(1-ε)) := by
  rw [Measure.prod_apply meas]
  apply (lintegral_mono_ae _).trans_eq (by simp : ∫⁻ _ : Ω, ∏ i, ENNReal.ofReal (r i/(1-ε)) ∂μ = _)
  filter_upwards [rank,window,secant] with z rk win rel
  exact joint_window (A z) rk (R z) (c z) r hr small (Prod.mk z ⁻¹' F) win rel


private theorem rowNorm_const {h : ℝ} (hh : 0<h) (u v : ι → ℝ) :
    rowNorm (fun _ => h) u v=‖u-v‖/h := by
  have eq : (fun i => (u i-v i)/h)=h⁻¹ • (u-v) := by ext i; simp [div_eq_inv_mul]
  rw [rowNorm,eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hh,div_eq_inv_mul]

private theorem cell {r h z : ℝ} (hh : 0<h) (hit : |z|≤r) :
    ∃ j : Fin (⌊r/h⌋₊+1), |z-(-r+(2*(j.val:ℝ)+1)*h)|≤h := by
  let t := (z+r)/(2*h)
  have tn : 0≤t := div_nonneg (by linarith [(abs_le.mp hit).1]) (by positivity)
  have cap : t≤r/h := by
    dsimp [t]
    rw [div_le_div_iff₀ (by positivity) hh]
    nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp hit).2 hh.le]
  refine ⟨⟨⌊t⌋₊,Nat.lt_succ_of_le (Nat.floor_mono cap)⟩,?_⟩
  have low := (le_div_iff₀ (by positivity : 0<2*h)).mp (Nat.floor_le tn)
  have high := (div_lt_iff₀ (by positivity : 0<2*h)).mp (Nat.lt_floor_add_one t)
  rw [abs_le]; constructor <;> linarith

/-- A single isotropic sup-norm contraction controls every axis-parallel
rectangle, including degenerate rectangles. The limit of finite cubical
subdivisions removes the rounding loss from unequal side lengths. -/
theorem isotropic_rectangle (A : Matrix ι τ ℤ) (rank : Function.Surjective (row A))
    (R : (τ → ℝ) → ι → ℝ) (c r : ι → ℝ) (hr : ∀ i, 0≤r i) {ε : ℝ} (small : ε<1)
    (F : Set (τ → ℝ)) (window : ∀ x∈F, ∀ i, |c i+row A x i+R x i|≤r i)
    (secant : ∀ x∈F, ∀ y∈F, ‖R x-R y‖≤ε*‖row A x-row A y‖) :
    (Measure.pi fun _ : τ => WeakLink.unif) F ≤ ∏ i, ENNReal.ofReal (r i/(1-ε)) := by
  classical
  let μ := Measure.pi fun _ : τ => WeakLink.unif
  have grid (h : ℝ) (hh : 0<h) : μ F≤∏ i, ENNReal.ofReal ((r i+h)/(1-ε)) := by
    let N i := ⌊r i/h⌋₊+1
    let cellCenter (i : ι) (j : Fin (N i)) := -r i+(2*(j.val:ℝ)+1)*h
    let part (j : ∀ i, Fin (N i)) := {x∈F | ∀ i, |(c i-cellCenter i (j i))+row A x i+R x i|≤h}
    have cover : F ⊆ ⋃ j, part j := by
      intro x hx
      choose j hj using fun i => cell hh (window x hx i)
      refine Set.mem_iUnion.mpr ⟨j,hx,fun i => ?_⟩
      convert hj i using 2
      dsimp [cellCenter]; ring
    have piece (j) : μ (part j)≤∏ _ : ι, ENNReal.ofReal (h/(1-ε)) := by
      apply joint_window A rank R (fun i => c i-cellCenter i (j i)) _ (fun _ => hh) small
      · exact fun _ hx => hx.2
      · intro x hx y hy
        rw [rowNorm_const hh,rowNorm_const hh,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (secant x hx.1 y hy.1) hh.le
    calc
      μ F ≤ ∑ j, μ (part j) := (measure_mono cover).trans (measure_iUnion_fintype_le μ part)
      _ ≤ ∑ _ : ∀ i, Fin (N i), ∏ _ : ι, ENNReal.ofReal (h/(1-ε)) := Finset.sum_le_sum fun j _ => piece j
      _ = ∏ i, (N i:ℝ≥0∞)*ENNReal.ofReal (h/(1-ε)) := by
        simp [Fintype.card_pi,Finset.prod_mul_distrib]
      _ ≤ _ := by
        apply Finset.prod_le_prod
        intro i _
        rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by linarith)]
        have lo := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (hr i) hh.le))
        dsimp [N]; push_cast; linarith
  have den : 0<1-ε := by linarith
  have cont : Continuous (fun h : ℝ => ENNReal.ofReal (∏ i, (r i+h)/(1-ε))) := by
    apply ENNReal.continuous_ofReal.comp
    exact continuous_finsetProd _ fun _ _ => (continuous_const.add continuous_id).div_const _
  have limit := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => div_nonneg (hr i) den.le)]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa only [add_zero] using limit)
  apply Filter.eventually_of_mem self_mem_nhdsWithin
  intro h hh
  change μ F≤ENNReal.ofReal (∏ i, (r i+h)/(1-ε))
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => div_nonneg (add_nonneg (hr i) (le_of_lt hh)) den.le)]
  exact grid h hh

/-- All rectangles under one isotropic correction estimate per spectator fiber. -/
theorem spectator_rectangle {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Matrix ι τ ℤ) (R : Ω → (τ → ℝ) → ι → ℝ) (c : Ω → ι → ℝ)
    (r : ι → ℝ) (hr : ∀ i, 0≤r i) {ε : ℝ} (small : ε<1)
    (F : Set (Ω × (τ → ℝ))) (meas : MeasurableSet F)
    (rank : ∀ᵐ z ∂μ, Function.Surjective (row (A z)))
    (window : ∀ᵐ z ∂μ, ∀ x, (z,x)∈F → ∀ i, |c z i+row (A z) x i+R z x i|≤r i)
    (secant : ∀ᵐ z ∂μ, ∀ x, (z,x)∈F → ∀ y, (z,y)∈F →
      ‖R z x-R z y‖≤ε*‖row (A z) x-row (A z) y‖) :
    (μ.prod (Measure.pi fun _ : τ => WeakLink.unif)) F ≤ ∏ i, ENNReal.ofReal (r i/(1-ε)) := by
  rw [Measure.prod_apply meas]
  apply (lintegral_mono_ae _).trans_eq (by simp : ∫⁻ _ : Ω, ∏ i, ENNReal.ofReal (r i/(1-ε)) ∂μ = _)
  filter_upwards [rank,window,secant] with z rk win rel
  exact isotropic_rectangle (A z) rk (R z) (c z) r hr small (Prod.mk z ⁻¹' F) win rel

end BoundedMBL.PerturbedRankWindow
