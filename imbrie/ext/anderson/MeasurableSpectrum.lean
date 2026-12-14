import imbrie.ext.anderson.OneParticle

/-! Measurability of the finite-volume Anderson eigenvalues under varying potential. -/

noncomputable section
open Matrix Finset Polynomial
namespace Anderson

private def rootData {n : ℕ} (t : Fin n → ℝ) (z : ℕ) : ℝ := ∏ i, ((z : ℝ) - t i)

private theorem rootData_injOn (n : ℕ) :
    Set.InjOn (rootData (n := n)) {t | Antitone t} := by
  intro a ha b hb hab
  let P (t : Fin n → ℝ) := ∏ i, (X - C (t i))
  have hpoly : P a = P b := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨z,rfl⟩
    simpa [P, rootData, Polynomial.eval_prod] using congrFun hab z
  have roots (t : Fin n → ℝ) : (P t).roots = (List.ofFn t : Multiset ℝ) := by
    rw [Polynomial.roots_prod]
    · simp [Fin.univ_val_map]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hp : (List.ofFn a).Perm (List.ofFn b) :=
    Quotient.exact ((roots a).symm.trans ((congrArg Polynomial.roots hpoly).trans (roots b)))
  exact List.ofFn_injective (hp.eq_of_pairwise' (Antitone.sortedGE_ofFn ha).pairwise
    (Antitone.sortedGE_ofFn hb).pairwise)

private theorem measurable_ordered_roots {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (t : Ω → Fin n → ℝ) (hsort : ∀ ω, Antitone (t ω))
    (hdata : Measurable (fun ω => rootData (t ω))) : Measurable t := by
  let s : Set (Fin n → ℝ) := {a | Antitone a}
  have hs : MeasurableSet s := by
    change MeasurableSet {a : Fin n → ℝ | ∀ ⦃i j : Fin n⦄, i ≤ j → a j ≤ a i}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have hc : Continuous (rootData (n := n)) := by unfold rootData; fun_prop
  let f (ω : Ω) : s := ⟨t ω, hsort ω⟩
  have hem := ContinuousOn.measurableEmbedding hs hc.continuousOn (rootData_injOn n)
  have hf : Measurable f := hem.measurable_comp_iff.mp hdata
  exact measurable_subtype_coe.comp hf

/-- The ordering fixed in Mathlib's finite-dimensional spectral theorem is
measurable, even across a change in the sorted orbital medians. -/
theorem measurable_eigenvalue {L : ℕ} (k : Fin L) :
    Measurable (fun v : Fin L → ℝ => (oneParticle_isHermitian v).eigenvalues k) := by
  let t (v : Fin L → ℝ) := (oneParticle_isHermitian v).eigenvalues₀
  have mt : Measurable t := by
    apply measurable_ordered_roots t (fun v => (oneParticle_isHermitian v).eigenvalues₀_antitone)
    apply measurable_pi_iff.mpr
    intro z
    let e : Fin (Fintype.card (Fin L)) ≃ Fin L := Fintype.equivOfCardEq (Fintype.card_fin _)
    have hprod (v : Fin L → ℝ) : rootData (t v) z = ((oneParticle v).charpoly.eval (z : ℝ)) := by
      rw [(oneParticle_isHermitian v).charpoly_eq, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, RCLike.ofReal_real_eq_id,
        id_eq]
      exact (Equiv.prod_comp e.symm (fun i => (z : ℝ) - t v i)).symm
    simp_rw [hprod, Matrix.eval_charpoly]
    apply Continuous.measurable
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simp [oneParticle, h] <;> fun_prop
  exact mt.eval

private def endpointNormalized {L : ℕ} [NeZero L] (k : Fin L) (v : Fin L → ℝ) (x : Fin L) : ℝ :=
  (eigenbasis v).val x k / (eigenbasis v).val 0 k

private theorem endpointNormalized_spec {L : ℕ} [NeZero L] (k : Fin L) (v : Fin L → ℝ) :
    oneParticle v *ᵥ endpointNormalized k v =
      (oneParticle_isHermitian v).eigenvalues k • endpointNormalized k v ∧
    endpointNormalized k v 0 = 1 := by
  constructor
  · have hn : endpointNormalized k v = ((eigenbasis v).val 0 k)⁻¹ • (eigenbasis v).val.col k := by
      funext x
      simp [endpointNormalized, div_eq_inv_mul]
    have he : oneParticle v *ᵥ (eigenbasis v).val.col k =
        (oneParticle_isHermitian v).eigenvalues k • (eigenbasis v).val.col k :=
      (oneParticle_isHermitian v).mulVec_eigenvectorBasis k
    rw [hn, Matrix.mulVec_smul, he, smul_comm]
  · exact div_self (eigenbasis_first_ne_zero v k)

private theorem measurable_endpointNormalized {L : ℕ} [NeZero L] (k : Fin L) :
    Measurable (endpointNormalized k) := by
  let G : Set ((Fin L → ℝ) × (Fin L → ℝ)) := {z |
    oneParticle z.1 *ᵥ z.2 = (oneParticle_isHermitian z.1).eigenvalues k • z.2 ∧ z.2 0 = 1}
  have mh : Measurable (fun z : (Fin L → ℝ) × (Fin L → ℝ) => oneParticle z.1 *ᵥ z.2) := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun z : (Fin L → ℝ) × (Fin L → ℝ) => ∑ j, oneParticle z.1 i j * z.2 j)
    apply Finset.measurable_fun_sum
    intro j _
    change Measurable (fun z : (Fin L → ℝ) × (Fin L → ℝ) => oneParticle z.1 i j * z.2 j)
    by_cases h : i = j <;> simp [oneParticle, h] <;> fun_prop
  have me : Measurable (fun z : (Fin L → ℝ) × (Fin L → ℝ) =>
      (oneParticle_isHermitian z.1).eigenvalues k • z.2) :=
    ((measurable_eigenvalue k).comp measurable_fst).smul measurable_snd
  have mG : MeasurableSet G := (measurableSet_eq_fun mh me).inter
    (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_snd) measurable_const)
  have hinj : Set.InjOn Prod.fst G := by
    rintro ⟨v,u⟩ hu ⟨v',w⟩ hw hv
    change v = v' at hv
    subst v'
    obtain ⟨hu₁, hu₂⟩ := hu
    obtain ⟨hw₁, hw₂⟩ := hw
    have hd : oneParticle v *ᵥ (u-w) = (oneParticle_isHermitian v).eigenvalues k • (u-w) := by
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
theorem measurable_eigenbasis_weight {L : ℕ} (k x : Fin L) :
    Measurable (fun v : Fin L → ℝ => (weightsOfBasis (eigenbasis v)).weight k x) := by
  let : NeZero L := ⟨by have := k.isLt; omega⟩
  have hsum (v : Fin L → ℝ) : (∑ y, (endpointNormalized k v y)^2) =
      1 / ((eigenbasis v).val 0 k)^2 := by
    simp only [endpointNormalized, div_pow, ← Finset.sum_div]
    rw [show (∑ y, ((eigenbasis v).val y k)^2) = 1 from (weightsOfBasis (eigenbasis v)).row k]
  have he (v : Fin L → ℝ) : (weightsOfBasis (eigenbasis v)).weight k x =
      (endpointNormalized k v x)^2 / ∑ y, (endpointNormalized k v y)^2 := by
    rw [hsum]
    change _^2 = (_ / _)^2 / _
    field_simp [eigenbasis_first_ne_zero v k]
  simp_rw [he]
  have hm := measurable_endpointNormalized k
  exact (hm.eval.pow_const 2).div (Finset.measurable_fun_sum _ fun _ _ => hm.eval.pow_const 2)

/-- A matrix entry of a simple-eigenvalue spectral projection is measurable. -/
theorem measurable_eigenbasis_product {L : ℕ} (k x y : Fin L) :
    Measurable (fun v : Fin L → ℝ => (eigenbasis v).val x k * (eigenbasis v).val y k) := by
  let : NeZero L := ⟨by have := k.isLt; omega⟩
  have he (v : Fin L → ℝ) : (eigenbasis v).val x k * (eigenbasis v).val y k =
      endpointNormalized k v x * endpointNormalized k v y *
        (weightsOfBasis (eigenbasis v)).weight k 0 := by
    change _ = (_ / _) * (_ / _) * _^2
    field_simp [eigenbasis_first_ne_zero v k]
  simp_rw [he]
  exact (((measurable_endpointNormalized k).eval).mul (measurable_endpointNormalized k).eval).mul
    (measurable_eigenbasis_weight k 0)

end Anderson
