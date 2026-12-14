import imbrie.ext.bounded_mbl.PinnedExcursion

/-! # Fractional moments of a pinned-sector return on matched shifts -/

open MBL Matrix MeasureTheory Set MBL.Imbrie
open scoped ENNReal
noncomputable section

namespace BoundedMBL

/-- Integrating the weak tail on a probability space gives the sharp
fractional-moment bound, including the case of zero tail cost. -/
theorem fractionalMoment_of_weakTail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (nonneg : ∀ x, 0 ≤ X x) (meas : AEMeasurable X μ)
    (A s : ℝ) (hA : 0 ≤ A) (hs : 0 < s) (hs' : s < 1)
    (tail : ∀ t > 0, μ {x | t ≤ X x} ≤ ENNReal.ofReal (A/t)) :
    (∫⁻ x, ENNReal.ofReal ((X x)^s) ∂μ) ≤ ENNReal.ofReal (A^s/(1-s)) := by
  let F t := μ {x | t ≤ (X x)^s}
  rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ fun x => Real.rpow_nonneg (nonneg x) s)
    (meas.pow_const s)]
  change (∫⁻ t in Ioi 0, F t) ≤ _
  have bound (t : ℝ) (ht : 0 < t) : F t ≤ ENNReal.ofReal (A*t^(-s⁻¹)) := by
    have pos := Real.rpow_pos_of_pos ht s⁻¹
    have event : {x | t ≤ (X x)^s} = {x | t^s⁻¹ ≤ X x} := by
      ext x
      exact (Real.rpow_inv_le_iff_of_pos ht.le (nonneg x) hs).symm
    dsimp only [F]
    rw [event,Real.rpow_neg ht.le,← div_eq_mul_inv]
    exact tail _ pos
  rcases hA.eq_or_lt with h | pos
  · subst A
    calc
      _ ≤ ∫⁻ _ : ℝ in Ioi 0, (0 : ℝ≥0∞) := setLIntegral_mono' measurableSet_Ioi fun t ht => by
        simpa using bound t ht
      _ = _ := by simp [hs.ne']
  let b := A^s
  have hb : 0 < b := Real.rpow_pos_of_pos pos s
  have exponent : -s⁻¹ < -1 := by
    rw [neg_lt_neg_iff,one_lt_inv₀ hs]
    exact hs'
  have small : (∫⁻ t in Ioc 0 b, F t) ≤ ENNReal.ofReal b := by
    calc
      _ ≤ ∫⁻ _ : ℝ in Ioc 0 b, (1 : ℝ≥0∞) := lintegral_mono fun _ => prob_le_one
      _ = _ := by simp [Real.volume_Ioc]
  have large : (∫⁻ t in Ioi b, F t) ≤ ENNReal.ofReal A *
      ENNReal.ofReal (-(b^(-s⁻¹+1))/(-s⁻¹+1)) := by
    calc
      _ ≤ ∫⁻ t : ℝ in Ioi b, ENNReal.ofReal A * ENNReal.ofReal (t^(-s⁻¹)) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht => by
          rw [← ENNReal.ofReal_mul pos.le]; exact bound t (hb.trans ht)
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt exponent hb)
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (hb.le.trans ht.le) _),
          integral_Ioi_rpow_of_lt exponent hb]
  have power : b^(-s⁻¹+1) = A⁻¹*b := by
    rw [Real.rpow_add hb, Real.rpow_one, Real.rpow_neg hb.le]
    simp [b,pos.le,hs.ne']
  calc
    _ ≤ (∫⁻ t in Ioc 0 b, F t) + ∫⁻ t in Ioi b, F t := by
      simpa only [Ioc_union_Ioi_eq_Ioi hb.le] using lintegral_union_le F (Ioc 0 b) (Ioi b)
    _ ≤ _ := add_le_add small large
    _ = _ := by
      rw [← ENNReal.ofReal_mul pos.le,← ENNReal.ofReal_add hb.le (by
        apply mul_nonneg pos.le
        rw [neg_div, ← div_neg]
        exact div_nonneg (Real.rpow_nonneg hb.le _) (by linarith))]
      congr 1
      rw [power]
      change b + A * (-(A⁻¹*b)/(-s⁻¹+1)) = b/(1-s)
      have den : -s⁻¹+1 = (s-1)/s := by field_simp; ring
      rw [den, div_div_eq_mul_div]
      field_simp [pos.ne', sub_ne_zero.mpr hs'.ne, sub_ne_zero.mpr hs'.ne']
      ring

/-- Two return factors can share the same shift. A pair of marginal weak
tails controls their product at orders below one half. -/
theorem fractionalMoment_product_of_weakTails {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    (nnX : ∀ x, 0 ≤ X x) (nnY : ∀ x, 0 ≤ Y x)
    (mX : AEMeasurable X μ) (mY : AEMeasurable Y μ)
    (A B σ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < σ) (small : 2*σ < 1)
    (tx : ∀ t > 0, μ {x | t ≤ X x} ≤ ENNReal.ofReal (A/t))
    (ty : ∀ t > 0, μ {x | t ≤ Y x} ≤ ENNReal.ofReal (B/t)) :
    (∫⁻ x, ENNReal.ofReal ((X x*Y x)^σ) ∂μ) ≤ ENNReal.ofReal ((A*B)^σ/(1-2*σ)) := by
  let f (Z : Ω → ℝ) (x : Ω) := ENNReal.ofReal ((Z x)^σ)
  let d := 1-2*σ
  have hd : 0 < d := sub_pos.mpr small
  have half (Z : Ω → ℝ) (nn : ∀ x, 0 ≤ Z x) (mz : AEMeasurable Z μ) (K : ℝ) (hk : 0 ≤ K)
      (tail : ∀ t > 0, μ {x | t ≤ Z x} ≤ ENNReal.ofReal (K/t)) :
      (∫⁻ x, (f Z x)^(2:ℝ) ∂μ)^(1/2:ℝ) ≤ ENNReal.ofReal (K^σ/d^(1/2:ℝ)) := by
    have sq (x) : (f Z x)^(2:ℝ) = ENNReal.ofReal ((Z x)^(2*σ)) := by
      dsimp only [f]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (nn x) _) (by norm_num),
        ← Real.rpow_mul (nn x), mul_comm]
    simp_rw [sq]
    apply (ENNReal.rpow_le_rpow (fractionalMoment_of_weakTail μ Z nn mz K (2*σ) hk
      (by positivity) small tail) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    change (ENNReal.ofReal (K^(2*σ)/d))^(1/2:ℝ) = _
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.div_rpow (Real.rpow_nonneg hk _) hd.le, ← Real.rpow_mul hk]
    ring_nf
  have product (x) : ENNReal.ofReal ((X x*Y x)^σ) = (f X*f Y) x := by
    simp [f, Real.mul_rpow (nnX x) (nnY x), ENNReal.ofReal_mul (Real.rpow_nonneg (nnX x) σ)]
  simp_rw [product]
  have conj : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  apply (ENNReal.lintegral_mul_le_Lp_mul_Lq μ conj (mX.pow_const σ).ennreal_ofReal
    (mY.pow_const σ).ennreal_ofReal).trans
  apply (mul_le_mul' (half X nnX mX A hA tx) (half Y nnY mY B hB ty)).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_comm,
    ← Real.mul_rpow hA hB, ← Real.rpow_add hd]
  norm_num [d]

namespace FrozenExterior

/-- Fractional moment of the actual restored-energy return, counted on the
matched shifts. The masked magnitude is required to be measurable. -/
theorem matched_pinned_excursion_moment {L : ℕ} {m : Type*} (i : Fin L) (c s : Config L) (opposite : c i ≠ s i)
    (a₀ : Inner (Finset.Iio i)) (b₀ : Inner (Finset.Ioi i)) (J Δ : ℝ) (ω : Disorder) (o : ℕ) :
    let A := Finset.Iio i
    let B := Finset.Ioi i
    let H := boxHam J Δ ω o L
    let embed := pieces A B c
    let left := centered A (fill B c b₀) a₀ H
    let right := H.submatrix (fun w => embed (a₀,w)) (fun w => embed (a₀,w))
    ∃ (U : unitaryGroup (Inner A) ℂ) (V : unitaryGroup (Inner B) ℂ) (p : Inner A → ℝ) (q : Inner B → ℝ),
      (∀ k,left *ᵥ U.val.col k=(p k:ℂ) • U.val.col k) ∧
      (∀ k,right *ᵥ V.val.col k=(q k:ℂ) • V.val.col k) ∧
      ∀ (T : Matrix m (Inner A × Inner B) ℂ) (a b : m) (G : Set ℝ)
        (W : ℝ → unitaryGroup (Config L) ℂ) (P : unitaryGroup (Config L) ℂ)
        (r : Config L) (σ : ℝ), 0 < σ → σ < 1 →
        let Hx x := boxHam J Δ (shiftFields (regionFields o {i}) x ω) o L
        let D x := inEigenbasis (W x) (Hx x)
        (∀ x∈G, (D x).IsDiag) →
        (∀ x∈G, 3/4 ≤ ‖((W x:Op L)*star (P:Op L)) s r‖^2) →
        (∀ x∈G, labelChargeMoment {i} (W x) s ≤ 1/16) →
        let M x := (Hx x).submatrix embed embed-(D x s s) • 1
        let X := G.indicator (fun x => ‖(T*(M x)⁻¹*Tᴴ) a b‖)
        AEMeasurable X WeakLink.unif →
        (∫⁻ x, ENNReal.ofReal ((X x)^σ) ∂WeakLink.unif) ≤
          ENNReal.ofReal ((8*probeCost p q U.val V.val T a b)^σ/(1-σ)) := by
  classical
  intro A B H embed left right
  obtain ⟨U,V,p,q,hl,hr,weak⟩ := matched_pinned_excursion (m := m) i c s opposite a₀ b₀ J Δ ω o
  refine ⟨U,V,p,q,hl,hr,?_⟩
  intro T a b G W P r σ hσ hσ' Hx D diag overlap moment M X meas
  have nn (x) : 0 ≤ X x := Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  apply fractionalMoment_of_weakTail WeakLink.unif X nn meas _ σ _ hσ hσ'
  · intro t ht
    apply (measure_mono _).trans (weak T a b G W P r t ht diag overlap moment)
    intro x hx
    change t ≤ X x at hx
    by_cases mem : x ∈ G
    · exact ⟨mem,Or.inr (by simpa only [X,Set.indicator_of_mem mem] using hx)⟩
    · simp only [X,Set.indicator_of_notMem mem] at hx
      exact (ht.not_ge hx).elim
  · unfold probeCost projectorCorrelator PoleLaw.residueMass
    positivity

end FrozenExterior
end BoundedMBL
