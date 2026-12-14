import imbrie.SMPolar
import imbrie.SLPolar
import imbrie.SLRows

/-! # Polar decomposition of the cube in several blocks at once

`SLRows.MultiPolar` is proved (`multiPolar`), by iterating the one-block integral form
`SMPolar.lintegral_cube_le_radial` over the blocks. The integral form is

  `∫_cube f ≤ (∏ block sizes) ∫_cube ∫_{u ∈ (0,1]^ι} f (Φ u x) du dx`,

where `Φ u x` rescales block `v` of `x` to sup norm `u v` (`lintegral_cube_le_multi`).
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal

namespace ImbrieModel.SMMulti
open SLPolar SLRows SMPolar

variable {κ ι : Type*}

section norm
variable (S : Finset κ) (x : κ → ℝ)

theorem supN_nonneg : 0 ≤ supN S x := NNReal.coe_nonneg _

theorem abs_le_supN {k : κ} (hk : k ∈ S) : |x k| ≤ supN S x := by
  have h : ‖x k‖₊ ≤ S.sup fun k => ‖x k‖₊ := Finset.le_sup (f := fun k => ‖x k‖₊) hk
  have h' : ((‖x k‖₊ : ℝ≥0) : ℝ) ≤ supN S x := NNReal.coe_le_coe.2 h
  simpa using h'

theorem exists_abs_eq_supN (hS : S.Nonempty) : ∃ k ∈ S, |x k| = supN S x := by
  obtain ⟨k, hk, e⟩ := Finset.exists_mem_eq_sup S hS fun k => ‖x k‖₊
  refine ⟨k, hk, ?_⟩
  unfold supN
  rw [e]
  simp

theorem supN_congr {x y : κ → ℝ} (h : ∀ k ∈ S, x k = y k) : supN S x = supN S y := by
  unfold supN
  rw [Finset.sup_congr rfl fun k hk => by rw [h k hk]]

theorem supN_scale {x y : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ k ∈ S, y k = c * x k) :
    supN S y = c * supN S x := by
  unfold supN
  lift c to ℝ≥0 using hc
  rw [← NNReal.coe_mul, NNReal.mul_finset_sup]
  congr 1
  refine Finset.sup_congr rfl fun k hk => ?_
  rw [h k hk, nnnorm_mul]
  congr 1
  exact NNReal.eq (by simp)

theorem measurable_supN : Measurable fun x : κ → ℝ => supN S x := by
  classical
  unfold supN
  refine measurable_coe_nnreal_real.comp ?_
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.sup_insert]
    exact ((measurable_pi_apply a).nnnorm).sup ih

end norm

variable [Fintype κ] [DecidableEq ι]

/-- The coordinates of block `v`. -/
def blk (b : κ → Option ι) (v : ι) : Finset κ := Finset.univ.filter fun k => b k = some v

/-- Sup norm of block `v`. -/
def nrm (b : κ → Option ι) (v : ι) (x : κ → ℝ) : ℝ := supN (blk b v) x

/-- Rescale every block `v` of `x` to sup norm `u v`. -/
def Φ (b : κ → Option ι) (u : ι → ℝ) (x : κ → ℝ) : κ → ℝ :=
  dilB b (fun v => u v / nrm b v x) x

theorem mem_blk {b : κ → Option ι} {v : ι} {k : κ} : k ∈ blk b v ↔ b k = some v := by
  simp [blk]

theorem Φ_nrm (b : κ → Option ι) (x : κ → ℝ) : Φ b (fun v => nrm b v x) x = x := by
  funext k
  unfold Φ dilB
  cases hb : b k with
  | none => rfl
  | some v =>
    simp only
    by_cases h0 : nrm b v x = 0
    · have : |x k| ≤ 0 := h0 ▸ abs_le_supN (blk b v) x (mem_blk.2 hb)
      rw [abs_nonpos_iff.1 this, mul_zero]
    · rw [div_self h0, one_mul]

/-- `Φ u x` does not see `u v` where block `v` vanishes. -/
theorem Φ_congr (b : κ → Option ι) (x : κ → ℝ) {u u' : ι → ℝ}
    (h : ∀ v, nrm b v x ≠ 0 → u v = u' v) : Φ b u x = Φ b u' x := by
  funext k
  unfold Φ dilB
  cases hb : b k with
  | none => rfl
  | some v =>
    simp only
    by_cases h0 : nrm b v x = 0
    · rw [h0, div_zero, div_zero]
    · rw [h v h0]

theorem measurable_Φ (b : κ → Option ι) :
    Measurable fun p : (ι → ℝ) × (κ → ℝ) => Φ b p.1 p.2 := by
  refine measurable_pi_iff.2 fun k => ?_
  unfold Φ dilB
  cases hb : b k with
  | none => exact (measurable_pi_apply k).comp measurable_snd
  | some v =>
    exact ((((measurable_pi_apply v).comp measurable_fst).div
      ((measurable_supN (blk b v)).comp measurable_snd))).mul
      ((measurable_pi_apply k).comp measurable_snd)

variable [DecidableEq κ]

theorem nrm_dil_self (b : κ → Option ι) (v : ι) (x : κ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    nrm b v (dil (blk b v) c x) = c * nrm b v x :=
  supN_scale _ hc fun k hk => by simp [dil, hk]

theorem nrm_dil_other (b : κ → Option ι) {v v' : ι} (ne : v' ≠ v) (x : κ → ℝ) (c : ℝ) :
    nrm b v' (dil (blk b v) c x) = nrm b v' x :=
  supN_congr _ fun k hk => by
    have : k ∉ blk b v := fun h => ne (Option.some.inj ((mem_blk.1 hk).symm.trans (mem_blk.1 h)))
    simp [dil, this]

/-- Rescaling one block first does not change `Φ`. -/
theorem Φ_dil (b : κ → Option ι) (v : ι) (u : ι → ℝ) (x : κ → ℝ) {t : ℝ} (ht : 0 < t) :
    Φ b u (dil (blk b v) (t / nrm b v x) x) = Φ b u x := by
  have hc : 0 ≤ t / nrm b v x := div_nonneg ht.le (supN_nonneg _ _)
  funext k
  unfold Φ dilB
  cases hb : b k with
  | none =>
    have : k ∉ blk b v := fun h => by simp [mem_blk.1 h] at hb
    simp [dil, this]
  | some v' =>
    simp only
    by_cases e : v' = v
    · subst e
      rw [nrm_dil_self b v' x hc]
      have hk : k ∈ blk b v' := mem_blk.2 hb
      simp only [dil, hk, ite_true]
      by_cases h0 : nrm b v' x = 0
      · simp [h0]
      · have := ht.ne'
        field_simp
    · rw [nrm_dil_other b e]
      have : k ∉ blk b v := fun h => e (Option.some.inj (hb.symm.trans (mem_blk.1 h)))
      simp [dil, this]

/-- The unit cube of the coordinates. -/
def cube : Set (κ → ℝ) := univ.pi fun _ : κ => Icc (-1:ℝ) 1

/-- Lebesgue measure on `(0,1]`, for each block parameter. -/
def unit (_ : ι) : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

instance (i : ι) : SigmaFinite (unit i) := by unfold unit; infer_instance

/-- **Polar decomposition in the blocks of `T`, integral form.** -/
theorem lintegral_cube_le_marginal (b : κ → Option ι) (f : (κ → ℝ) → ℝ≥0∞)
    (hf : Measurable f) (T : Finset ι) (hT : ∀ v ∈ T, (blk b v).Nonempty) :
    ∫⁻ x in cube, f x ≤ (∏ v ∈ T, ((blk b v).card : ℝ≥0∞)) *
      ∫⁻ x in cube, (∫⋯∫⁻_T, (fun u => f (Φ b u x)) ∂unit) (fun v => nrm b v x) := by
  induction T using Finset.induction_on with
  | empty => simp [Φ_nrm]
  | insert v T hv ih =>
    have mg (x : κ → ℝ) : Measurable fun u : ι → ℝ => f (Φ b u x) :=
      hf.comp ((measurable_Φ b).comp measurable_prodMk_right)
    let FT (x : κ → ℝ) : ℝ≥0∞ :=
      (∫⋯∫⁻_T, (fun u => f (Φ b u x)) ∂unit) (fun v => nrm b v x)
    have mFT : Measurable FT := by
      simp only [FT, lmarginal]
      refine Measurable.lintegral_prod_right' (f := fun p : (κ → ℝ) × ((i : T) → ℝ) =>
        f (Φ b (Function.updateFinset (fun v => nrm b v p.1) T p.2) p.1)) ?_
      have h1 : Measurable fun p : (κ → ℝ) × ((i : T) → ℝ) =>
          Function.updateFinset (fun v => nrm b v p.1) T p.2 :=
        measurable_updateFinset'.comp (Measurable.prodMk
          (measurable_pi_iff.2 fun v => (measurable_supN (blk b v)).comp measurable_fst)
          measurable_snd)
      have h2 := (measurable_Φ b).comp (h1.prodMk measurable_fst)
      exact hf.comp h2
    have step (x : κ → ℝ) : ∀ t ∈ Ioc (0:ℝ) 1, FT (dil (blk b v) (t / nrm b v x) x) =
        (∫⋯∫⁻_T, (fun u => f (Φ b u x)) ∂unit) (Function.update (fun v => nrm b v x) v t) := by
      intro t ht
      simp only [FT, lmarginal]
      refine lintegral_congr fun z => ?_
      rw [Φ_dil b v _ x ht.1]
      congr 1
      refine Φ_congr b x fun v' h0 => ?_
      by_cases hv' : v' ∈ T
      · simp [Function.updateFinset, hv']
      · simp only [Function.updateFinset, hv', dite_false]
        by_cases e : v' = v
        · subst e
          have hc : 0 ≤ t / nrm b v' x := div_nonneg ht.1.le (supN_nonneg _ _)
          rw [Function.update_self, nrm_dil_self b v' x hc, div_mul_cancel₀ _ h0]
        · rw [Function.update_of_ne e, nrm_dil_other b e]
    calc ∫⁻ x in cube, f x
        ≤ (∏ v ∈ T, ((blk b v).card : ℝ≥0∞)) * ∫⁻ x in cube, FT x :=
          ih fun v' h => hT v' (Finset.mem_insert_of_mem h)
      _ ≤ (∏ v ∈ T, ((blk b v).card : ℝ≥0∞)) * ((blk b v).card *
            ∫⁻ x in cube, ∫⁻ t in Ioc (0:ℝ) 1, FT (dil (blk b v) (t / nrm b v x) x)) :=
          mul_le_mul_right (lintegral_cube_le_radial (blk b v)
            (hT v (Finset.mem_insert_self v T)) FT mFT) _
      _ = _ := by
          rw [Finset.prod_insert hv, ← mul_assoc, mul_comm (∏ v ∈ T, _)]
          congr 1
          refine lintegral_congr fun x => ?_
          rw [lmarginal_insert _ (mg x) hv]
          exact setLIntegral_congr_fun measurableSet_Ioc (step x)

/-- **Polar decomposition in all blocks, integral form.** -/
theorem lintegral_cube_le_multi [Fintype ι] (b : κ → Option ι) (f : (κ → ℝ) → ℝ≥0∞)
    (hf : Measurable f) (nonempty : ∀ v, ∃ k, b k = some v) :
    ∫⁻ x in cube, f x ≤ (∏ v, ((blk b v).card : ℝ≥0∞)) *
      ∫⁻ x in cube, ∫⁻ u in univ.pi fun _ : ι => Ioc (0:ℝ) 1, f (Φ b u x) := by
  refine (lintegral_cube_le_marginal b f hf Finset.univ fun v _ =>
    (nonempty v).imp fun k hk => mem_blk.2 hk).trans_eq ?_
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← lintegral_eq_lmarginal_univ, volume_pi, Measure.restrict_pi_pi]
  rfl

/-- **`SLRows.MultiPolar` holds.** -/
theorem multiPolar [Fintype ι] : MultiPolar κ ι := by
  intro b nonempty E mE W slice
  have key := lintegral_cube_le_multi b (E.indicator 1) (measurable_one.indicator mE) nonempty
  have mcube : MeasurableSet (cube : Set (κ → ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have lhs : ∫⁻ x in cube, E.indicator (1 : (κ → ℝ) → ℝ≥0∞) x =
      volume (E ∩ univ.pi fun _ : κ => Icc (-1:ℝ) 1) := by
    rw [lintegral_indicator_one mE, Measure.restrict_apply mE]
    rfl
  have null : ∀ᵐ x : κ → ℝ, ∀ v, nrm b v x ≠ 0 := by
    rw [ae_all_iff]
    intro v
    obtain ⟨k, hk⟩ := nonempty v
    have h0 : (volume : Measure (κ → ℝ)) {x | x k = 0} = 0 := by
      rw [volume_pi]
      exact Measure.pi_hyperplane _ k 0
    refine measure_mono_null (fun x hx => ?_) h0
    have hx' : nrm b v x = 0 := not_not.1 hx
    exact abs_nonpos_iff.1 (hx' ▸ abs_le_supN (blk b v) x (mem_blk.2 hk))
  have inner : ∀ᵐ x ∂(volume.restrict (cube : Set (κ → ℝ))),
      ∫⁻ u in univ.pi fun _ : ι => Ioc (0:ℝ) 1, E.indicator (1 : (κ → ℝ) → ℝ≥0∞) (Φ b u x) ≤
        W := by
    filter_upwards [ae_restrict_of_ae null, ae_restrict_mem mcube] with x hx hc
    have mset : MeasurableSet {u : ι → ℝ | Φ b u x ∈ E} :=
      ((measurable_Φ b).comp measurable_prodMk_right) mE
    have e : (fun u : ι → ℝ => E.indicator (1 : (κ → ℝ) → ℝ≥0∞) (Φ b u x)) =
        {u : ι → ℝ | Φ b u x ∈ E}.indicator 1 := by
      funext u
      simp [indicator]
    rw [e, lintegral_indicator_one mset, Measure.restrict_apply mset]
    let y : κ → ℝ := dilB b (fun v => (nrm b v x)⁻¹) x
    have same (u : ι → ℝ) : Φ b u x = dilB b u y := by
      funext k
      simp only [Φ, dilB, y]
      cases b k with
      | none => rfl
      | some v => simp only; ring
    have pos (v : ι) : 0 < nrm b v x := lt_of_le_of_ne (supN_nonneg _ _) (hx v).symm
    have yk (k : κ) (v : ι) (hk : b k = some v) : |y k| = |x k| / nrm b v x := by
      simp only [y, dilB, hk, abs_mul, abs_inv, abs_of_pos (pos v)]
      ring
    have unit : UnitOnB b y := by
      intro v
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [yk k v hk, div_le_one (pos v)]
        exact abs_le_supN _ _ (mem_blk.2 hk)
      · obtain ⟨k, hk, e⟩ := exists_abs_eq_supN (blk b v) x
          ((nonempty v).imp fun k hk => mem_blk.2 hk)
        exact ⟨k, mem_blk.1 hk, by rw [yk k v (mem_blk.1 hk), e]; exact div_self (hx v)⟩
    have small (k : κ) : |y k| ≤ 1 := by
      cases hb : b k with
      | none =>
        have : y k = x k := by simp [y, dilB, hb]
        rw [this]
        exact abs_le.2 (hc k (mem_univ k))
      | some v => exact (unit v).1 k hb
    refine (measure_mono fun u hu => ?_).trans (slice y unit small)
    exact ⟨fun v => hu.2 v (mem_univ v), same u ▸ hu.1⟩
  calc volume (E ∩ univ.pi fun _ : κ => Icc (-1:ℝ) 1)
      ≤ (∏ v, ((blk b v).card : ℝ≥0∞)) * ∫⁻ x in cube,
          ∫⁻ u in univ.pi fun _ : ι => Ioc (0:ℝ) 1, E.indicator (1 : (κ → ℝ) → ℝ≥0∞) (Φ b u x) :=
        lhs ▸ key
    _ ≤ (∏ v, ((blk b v).card : ℝ≥0∞)) * ∫⁻ _ in (cube : Set (κ → ℝ)), W :=
        mul_le_mul_right (lintegral_mono_ae inner) _
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, cube,
          volume_pi_pi]
        simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, blk]
        norm_num
        ring

end ImbrieModel.SMMulti
