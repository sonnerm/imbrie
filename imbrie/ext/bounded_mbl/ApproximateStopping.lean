import imbrie.ext.bounded_mbl.Quasi
import imbrie.ext.bounded_mbl.StoppingScale
import imbrie.ext.bounded_mbl.PhysicalElimination
import imbrie.ext.bounded_mbl.Free

/-! # Gap-free stopping for approximate localization -/

open MBL Matrix MeasureTheory Filter MBL.Imbrie MBL.LightCone
open scoped Topology ENNReal Matrix.Norms.L2Operator

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {H : (L : ℕ) → Ω → Op L}

namespace MBL

/-- The same diagonal approximation controls all dressed-Z commutators. -/
theorem PLAIOMWitness.commutator_bound (w : PLAIOMWitness μ H) (L : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i : Fin L,
      opNorm (H L ω * lbit (w.U L ω) i 2 - lbit (w.U L ω) i 2 * H L ω) ≤ 2*w.ε L := by
  filter_upwards [w.approx L] with ω h
  rw [MFI.opNorm_eq] at h
  intro i
  let U := w.U L ω
  let X := inEigenbasis U (H L ω)
  let D := w.D L ω
  let Z := siteOp i (pauli 2)
  have fixed : inEigenbasis U (lbit U i 2) = Z := (Unitary.conjStarAlgAut ℂ (Op L) U).apply_symm_apply _
  have c : Commute D Z := by
    rw [show D = Matrix.diagonal D.diag from (w.diagonal L ω).diagonal_diag.symm, show Z = _ from Anderson.siteOp_pauli_two i]
    apply Matrix.commute_diagonal
  rw [MFI.opNorm_eq, ← norm_inEigenbasis U, inEigenbasis_sub, inEigenbasis_mul, inEigenbasis_mul]
  change ‖X*inEigenbasis U (lbit U i 2)-inEigenbasis U (lbit U i 2)*X‖ ≤ _
  rw [fixed, show X*Z-Z*X = (X-D)*Z-Z*(X-D) by rw [sub_mul,mul_sub,c.eq]; abel]
  exact (norm_comm_le ..).trans ((mul_le_mul_of_nonneg_left (Anderson.norm_siteOp_pauli_le i 2)
    (mul_nonneg (by norm_num) (norm_nonneg (X-D)))).trans (by linarith only [h]))

/-- Exact conservation gives an approximate witness with error zero at all lengths. -/
def PLIOMWitness.toApproximate (w : PLIOMWitness μ H) : PLAIOMWitness μ H where
  ξ := w.ξ
  K := w.K
  α := w.α
  β := w.β
  ξ_pos := w.ξ_pos
  α_pos := w.α_pos
  β_pos := w.β_pos
  β_le_one := w.β_le_one
  U := w.U
  D := fun L ω => diagonal (inEigenbasis (w.U L ω) (H L ω)).diag
  diagonal := fun _ _ => isDiag_diagonal _
  ε := fun _ => 0
  ε_tendsto := tendsto_const_nhds
  approx := by
    intro L
    filter_upwards [w.conserved L] with ω h
    rw [MFI.opNorm_eq]
    have bound := BoundedMBL.frame_residual_le_spinDefect (H L ω) (w.U L ω)
    simpa [BoundedMBL.spinDefect, fun i => (h i).eq] using bound
  tail_bound := w.tail_bound

theorem IsPLIOMLocalized.approximate [IsProbabilityMeasure μ] {β : ℝ}
    (h : IsPLIOMLocalized μ H β) : IsPLAIOMLocalized μ H β := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.toApproximate, hw⟩

end MBL

namespace BoundedMBL

theorem paStatement_of_pStatement (h : PStatement) : PAStatement := by
  intro Δ ν C hν
  obtain ⟨J₀,pos,good⟩ := h Δ ν C hν
  refine ⟨J₀,pos,fun J small lla => ?_⟩
  obtain ⟨β,loc⟩ := good J small lla
  exact ⟨β,loc.approximate⟩

theorem isPLAIOMLocalized_free (J : ℝ) : IsPLAIOMLocalized law (hamiltonian J 0) 1 :=
  (isPLIOMLocalized_free J).approximate

theorem isPLAIOMLocalized_zero (Δ : ℝ) : IsPLAIOMLocalized law (hamiltonian 0 Δ) 1 :=
  (isLIOMLocalized_zero Δ).pliom.approximate

/-- Unrestricted diagonal terms, including scalars on the empty support, may
be absorbed into the diagonal output. Only sites touched by the remainder
contribute to the extensive error. -/
theorem diagonal_error_of_local_strength {L : ℕ} {ι : Type*} [Fintype ι]
    (D : Op L) (hd : D.IsDiag) (R : Interaction L ι) {a σ : ℝ}
    (hs : 0 ≤ σ) (bound : R.Bounded σ a) :
    ∃ D' : Op L, D'.IsDiag ∧ ‖D+R.total-D'‖ ≤ L*a := by
  classical
  let S := Finset.univ.filter fun k => (R.region k).Nonempty
  let scalar := ∑ k ∈ Finset.univ \ S, R.term k
  have diag : scalar.IsDiag := by
    intro s t ne
    rw [show scalar s t = ∑ k ∈ Finset.univ \ S, R.term k s t by simp [scalar,Matrix.sum_apply]]
    apply Finset.sum_eq_zero
    intro k hk
    have empty : R.region k = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun h => (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have loc := WeakLink.localize_eq_of_commute (R.term k) ∅ fun i _ Q =>
      (R.supported k i (by simp [empty]) Q).symm
    rw [← loc]
    simp [localize, show ¬∀ i, s i=t i from fun h => ne (funext h)]
  refine ⟨D+scalar,hd.add diag,?_⟩
  have split : (∑ k∈S,R.term k)+scalar=R.total := by
    rw [add_comm]; exact Finset.sum_sdiff (Finset.subset_univ S)
  rw [← split, show D+((∑ k∈S,R.term k)+scalar)-(D+scalar)=∑ k∈S,R.term k by abel]
  refine (norm_sum_le ..).trans ?_
  have h := Interaction.touching_norm hs bound (Finset.univ : Finset (Fin L))
  have cover : Finset.univ.filter (fun k => ¬Disjoint (R.region k) Finset.univ) = S := by
    apply Finset.ext
    intro k
    constructor
    · intro hk
      obtain ⟨j,hj,_⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj⟩
    · intro hk
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp (show k ∈ Finset.univ.filter (fun t => (R.region t).Nonempty) from hk)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.not_disjoint_iff.mpr ⟨j,hj,Finset.mem_univ _⟩⟩
  rw [cover] at h
  simpa only [Finset.card_univ,Fintype.card_fin] using h

private theorem stopping_diagonal {ι : ℕ → Type*} [∀ L, Fintype (ι L)]
    (U : (L : ℕ) → Ω → unitaryGroup (Config L) ℂ) (a : ℕ → ℝ) {σ : ℝ} (hs : 0 ≤ σ)
    (residual : ∀ L, ∀ᵐ ω ∂μ, ∃ (D : Op L) (R : Interaction L (ι L)), D.IsDiag ∧
      inEigenbasis (U L ω) (H L ω) = D+R.total ∧ R.Bounded σ (a L)) :
    ∃ D : (L : ℕ) → Ω → Op L, (∀ L ω, (D L ω).IsDiag) ∧
      ∀ L, ∀ᵐ ω ∂μ, opNorm (inEigenbasis (U L ω) (H L ω)-D L ω) ≤ L*a L := by
  classical
  let good (L : ℕ) (ω : Ω) (D : Op L) := D.IsDiag ∧
    ‖inEigenbasis (U L ω) (H L ω)-D‖ ≤ L*a L
  let D (L : ℕ) (ω : Ω) : Op L := if h : ∃ X, good L ω X then h.choose else 0
  refine ⟨D,?_,?_⟩
  · intro L ω
    by_cases h : ∃ X, good L ω X
    · simpa only [D,dite_eq_left h] using h.choose_spec.1
    · simp only [D,dite_eq_right h]; exact Matrix.isDiag_zero
  · intro L
    filter_upwards [residual L] with ω h
    obtain ⟨Z,R,hZ,eq,bound⟩ := h
    obtain ⟨Z',hz',close⟩ := diagonal_error_of_local_strength Z hZ R hs bound
    have hit : ∃ X, good L ω X := ⟨Z',hz',eq ▸ close⟩
    simpa only [D,dite_eq_left hit,MFI.opNorm_eq] using hit.choose_spec.2

/-- Stop at one accuracy per length. The residual representation is only
required almost surely, and its diagonal may depend on the sample. -/
theorem plaiom_of_local_strength [IsProbabilityMeasure μ] {ι : ℕ → Type*} [∀ L, Fintype (ι L)]
    (U : (L : ℕ) → Ω → unitaryGroup (Config L) ℂ) (a : ℕ → ℝ)
    {σ ξ K α β : ℝ} (hs : 0 ≤ σ) (hξ : 0 < ξ) (hα : 0 < α) (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (decay : Tendsto (fun L : ℕ => (L : ℝ)*a L) atTop (𝓝 0))
    (residual : ∀ L, ∀ᵐ ω ∂μ, ∃ (D : Op L) (R : Interaction L (ι L)), D.IsDiag ∧
      inEigenbasis (U L ω) (H L ω) = D+R.total ∧ R.Bounded σ (a L))
    (tails : ∀ L (i : Fin L) (M : ℝ), 0 < M →
      μ {ω | ∃ (s : Fin 3) (r : ℕ), M < Real.exp (((r : ℝ)/ξ)^β)*tail (U L ω) i s r}
        ≤ ENNReal.ofReal (K*M^(-α))) : IsPLAIOMLocalized μ H β := by
  obtain ⟨D,diag,close⟩ := stopping_diagonal U a hs residual
  exact ⟨{ ξ := ξ, K := K, α := α, β := β, ξ_pos := hξ, α_pos := hα, β_pos := hβ,
           β_le_one := hβ₁, U := U, D := D, ε := fun L => L*a L, ε_tendsto := decay,
           diagonal := diag, approx := close, tail_bound := tails },rfl⟩

/-- The quasi-polynomial Pauli tail law and a local remainder of strength
`a L` give a QLAIOM witness in the supplied frame with deterministic error `L*a L`. -/
theorem qlaiom_of_local_strength [IsProbabilityMeasure μ] {ι : ℕ → Type*} [∀ L, Fintype (ι L)]
    (U : (L : ℕ) → Ω → unitaryGroup (Config L) ℂ) (a : ℕ → ℝ)
    {σ κ K α : ℝ} (hs : 0 ≤ σ) (hκ : 0 < κ) (hα : 0 < α)
    (decay : Tendsto (fun L : ℕ => (L : ℝ)*a L) atTop (𝓝 0))
    (residual : ∀ L, ∀ᵐ ω ∂μ, ∃ (D : Op L) (R : Interaction L (ι L)), D.IsDiag ∧
      inEigenbasis (U L ω) (H L ω) = D+R.total ∧ R.Bounded σ (a L))
    (tails : ∀ L (i : Fin L) (M : ℝ), 0 < M →
      μ {ω | ∃ (s : Fin 3) (r : ℕ), M < quasiWeight κ r * tail (U L ω) i s r}
        ≤ ENNReal.ofReal (K*M^(-α))) : IsQLAIOMLocalized μ H := by
  obtain ⟨D,diag,close⟩ := stopping_diagonal U a hs residual
  exact ⟨{ κ := κ, K := K, α := α, κ_pos := hκ, α_pos := hα,
           U := U, D := D, diagonal := diag, ε := fun L => L*a L,
           ε_tendsto := decay, approx := close, tail_bound := tails }⟩

end BoundedMBL
