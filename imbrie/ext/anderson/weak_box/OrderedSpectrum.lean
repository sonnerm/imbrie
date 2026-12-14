import imbrie.ext.anderson.OneParticle

/-! The ordered-root and endpoint-normalization arguments below parallel
anderson/MeasurableSpectrum.lean. This version sorts the eigenvector columns explicitly
by increasing energy at each potential. -/

open Matrix Finset Polynomial MeasureTheory
noncomputable section
namespace AndersonTransfer
open Anderson

/-- Reorder the repository eigenbasis by increasing energy. -/
def energyOrder {L : ℕ} (v : Fin L → ℝ) := Tuple.sort (oneParticle_isHermitian v).eigenvalues

def orderedEnergy {L : ℕ} (v : Fin L → ℝ) (k : Fin L) : ℝ :=
  (oneParticle_isHermitian v).eigenvalues (energyOrder v k)

private def rootData {n : ℕ} (t : Fin n → ℝ) (z : ℕ) : ℝ := ∏ i, ((z : ℝ) - t i)

private theorem rootData_injOn (n : ℕ) :
    Set.InjOn (rootData (n := n)) {t | Monotone t} := by
  intro a ha b hb hab
  let P (t : Fin n → ℝ) := ∏ i, (X - C (t i))
  have hpoly : P a = P b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨z,rfl⟩
    simpa [P, rootData, Polynomial.eval_prod] using congrFun hab z
  have roots (t : Fin n → ℝ) : (P t).roots = (List.ofFn t : Multiset ℝ) := by
    unfold P
    rw [Polynomial.roots_prod]
    · simp [Fin.univ_val_map]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hp : (List.ofFn a).Perm (List.ofFn b) :=
    Quotient.exact ((roots a).symm.trans ((congrArg Polynomial.roots hpoly).trans (roots b)))
  exact List.ofFn_injective (hp.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr ha)
      (List.sortedLE_ofFn_iff.mpr hb))

private theorem measurable_ordered_roots {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (t : Ω → Fin n → ℝ) (hsort : ∀ ω, Monotone (t ω))
    (hdata : Measurable (fun ω => rootData (t ω))) : Measurable t := by
  let s : Set (Fin n → ℝ) := {a | Monotone a}
  have hs : MeasurableSet s := by
    change MeasurableSet {a : Fin n → ℝ | ∀ ⦃i j : Fin n⦄, i ≤ j → a i ≤ a j}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have hc : Continuous (rootData (n := n)) := by unfold rootData; fun_prop
  let f (ω : Ω) : s := ⟨t ω, hsort ω⟩
  have hem := ContinuousOn.measurableEmbedding hs hc.continuousOn (rootData_injOn n)
  have hf : Measurable f := hem.measurable_comp_iff.mp hdata
  exact measurable_subtype_coe.comp hf

private theorem rootData_orderedEnergy {L : ℕ} (v : Fin L → ℝ) (z : ℕ) :
    rootData (orderedEnergy v) z = ((z : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ) - oneParticle v).det := by
  let e := (oneParticle_isHermitian v).eigenvalues
  let u := (eigenbasis v).val
  have hdiag : oneParticle v = u * diagonal e * star u := (oneParticle_isHermitian v).spectral_theorem
  have hshift : (z : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ) - oneParticle v =
      u * ((z : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ) - diagonal e) * star u := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, (eigenbasis v).property.2, ← hdiag]
  have dshift : (z : ℝ) • (1 : Matrix (Fin L) (Fin L) ℝ) - diagonal e =
      diagonal (fun i => (z : ℝ) - e i) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hshift, dshift, Matrix.det_mul_right_comm, (eigenbasis v).property.2, one_mul,
    Matrix.det_diagonal]
  exact Equiv.prod_comp (energyOrder v) (fun i => (z : ℝ) - e i)

theorem measurable_orderedEnergy {L : ℕ} (k : Fin L) :
    Measurable (fun v : Fin L → ℝ => orderedEnergy v k) := by
  have h : Measurable (orderedEnergy (L := L)) := by
    apply measurable_ordered_roots _ (fun v => Tuple.monotone_sort _)
    apply measurable_pi_iff.mpr
    intro z
    change Measurable fun v : Fin L → ℝ => rootData (orderedEnergy v) z
    simp_rw [rootData_orderedEnergy]
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> by_cases hd : Nat.dist i.val j.val = 1 <;> simp [oneParticle, h, hd] <;> fun_prop
  exact (measurable_pi_apply k).comp h

private def endpointNormalized {L : ℕ} [NeZero L] (k : Fin L) (v : Fin L → ℝ) (x : Fin L) : ℝ :=
  (eigenbasis v).val x (energyOrder v k) / (eigenbasis v).val 0 (energyOrder v k)

private theorem endpointNormalized_spec {L : ℕ} [NeZero L] (k : Fin L) (v : Fin L → ℝ) :
    oneParticle v *ᵥ endpointNormalized k v =
      orderedEnergy v k • endpointNormalized k v ∧
    endpointNormalized k v 0 = 1 := by
  constructor
  · have hn : endpointNormalized k v = ((eigenbasis v).val 0 (energyOrder v k))⁻¹ • (eigenbasis v).val.col (energyOrder v k) := by
      funext x
      simp [endpointNormalized, div_eq_inv_mul]
    have he : oneParticle v *ᵥ (eigenbasis v).val.col (energyOrder v k) =
        orderedEnergy v k • (eigenbasis v).val.col (energyOrder v k) :=
      (oneParticle_isHermitian v).mulVec_eigenvectorBasis (energyOrder v k)
    rw [hn, Matrix.mulVec_smul, he, smul_comm]
  · exact div_self (eigenbasis_first_ne_zero v (energyOrder v k))

private theorem measurable_endpointNormalized {L : ℕ} [NeZero L] (k : Fin L) :
    Measurable (endpointNormalized k) := by
  let G : Set ((Fin L → ℝ) × (Fin L → ℝ)) := {z |
    oneParticle z.1 *ᵥ z.2 = orderedEnergy z.1 k • z.2 ∧ z.2 0 = 1}
  have mh : Measurable (fun z : (Fin L → ℝ) × (Fin L → ℝ) => oneParticle z.1 *ᵥ z.2) := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun z : (Fin L → ℝ) × (Fin L → ℝ) => ∑ j, oneParticle z.1 i j * z.2 j)
    apply Finset.measurable_sum
    intro j _
    change Measurable (fun z : (Fin L → ℝ) × (Fin L → ℝ) => oneParticle z.1 i j * z.2 j)
    by_cases h : i = j <;> by_cases hd : Nat.dist i.val j.val = 1 <;> simp [oneParticle, h, hd] <;> fun_prop
  have me : Measurable (fun z : (Fin L → ℝ) × (Fin L → ℝ) =>
      orderedEnergy z.1 k • z.2) :=
    ((measurable_orderedEnergy k).comp measurable_fst).smul measurable_snd
  have mG : MeasurableSet G := (measurableSet_eq_fun mh me).inter
    (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_snd) measurable_const)
  have hinj : Set.InjOn Prod.fst G := by
    rintro ⟨v,u⟩ hu ⟨v',w⟩ hw hv
    change v = v' at hv
    subst v'
    obtain ⟨hu₁, hu₂⟩ := hu
    obtain ⟨hw₁, hw₂⟩ := hw
    have hd : oneParticle v *ᵥ (u-w) = orderedEnergy v k • (u-w) := by
      rw [Matrix.mulVec_sub, hu₁, hw₁, smul_sub]
    change u 0 = 1 at hu₂
    change w 0 = 1 at hw₂
    have hz : (u-w) 0 = 0 := by change u 0 - w 0 = 0; rw [hu₂, hw₂, sub_self]
    rw [sub_eq_zero.mp (eigenvector_zero_of_first_zero v hd hz)]
  let f (v : Fin L → ℝ) : G := ⟨(v,endpointNormalized k v), endpointNormalized_spec k v⟩
  have emb := ContinuousOn.measurableEmbedding mG continuous_fst.continuousOn hinj
  have hf : Measurable f := emb.measurable_comp_iff.mp measurable_id
  exact measurable_snd.comp (measurable_subtype_coe.comp hf)

/-- The squared eigenvector amplitudes in the chosen spectral basis are Borel.
Endpoint normalization cancels the arbitrary sign of a real eigenvector. -/
theorem measurable_orderedWeight {L : ℕ} (k x : Fin L) :
    Measurable (fun v : Fin L → ℝ => ((eigenbasis v).val x (energyOrder v k))^2) := by
  let : NeZero L := ⟨by have := k.isLt; omega⟩
  have hsum (v : Fin L → ℝ) : (∑ y, (endpointNormalized k v y)^2) =
      1 / ((eigenbasis v).val 0 (energyOrder v k))^2 := by
    simp only [endpointNormalized, div_pow, ← Finset.sum_div]
    rw [show (∑ y, ((eigenbasis v).val y (energyOrder v k))^2) = 1 from (weightsOfBasis (eigenbasis v)).row (energyOrder v k)]
  have he (v : Fin L → ℝ) : ((eigenbasis v).val x (energyOrder v k))^2 =
      (endpointNormalized k v x)^2 / ∑ y, (endpointNormalized k v y)^2 := by
    rw [hsum]
    change _^2 = (_ / _)^2 / _
    field_simp [eigenbasis_first_ne_zero v (energyOrder v k)]
  simp_rw [he]
  have hm := measurable_endpointNormalized k
  exact (((measurable_pi_apply _).comp hm).pow_const 2).div (Finset.measurable_sum _ fun _ _ => ((measurable_pi_apply _).comp hm).pow_const 2)

end AndersonTransfer
