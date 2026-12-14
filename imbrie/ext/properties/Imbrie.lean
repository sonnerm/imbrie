import imbrie.ext.anderson.Majorana

/-!
Lemmas shared by the light-cone, transport and approximate-localization files: the eigenbasis
conjugation `MBL.Imbrie.inEigenbasis`, the inverse dressing tail `MBL.Imbrie.observableTail`, and
two facts about LIOM witnesses (`MBL.LIOMWitness.diagonalizes`,
`MBL.LIOMWitness.measure_tail_gt_exp_neg_le`).

They were written for the observable estimates of Imbrie, https://arxiv.org/abs/1403.7837. The
Imbrie localization predicates themselves are not on the branch `CurrentBest`: no chain is
proved to satisfy them. They are on `main`.
-/

open MeasureTheory Matrix

noncomputable section

namespace MBL.Imbrie

/-- With this convention, the rows of U are the bras of physical eigenstates. -/
def inEigenbasis {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) (A : Op L) : Op L :=
  (U : Op L) * A * star (U : Op L)

/-- The inverse dressing tail of a physical observable A. -/
def observableTail {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ)
    (i : Fin L) (A : Op L) (r : ℕ) : ℝ :=
  opNorm (inEigenbasis U A - localize (ball i r) (inEigenbasis U A))

@[simp] theorem observableTail_siteOp {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ)
    (i : Fin L) (a : Fin 3) (r : ℕ) :
    observableTail U i (siteOp i (pauli a)) r = tail (star U) i a r := by
  simp [observableTail, tail, inEigenbasis, lbit]

open scoped Matrix.Norms.L2Operator in
/-- The alignment error can be measured directly on the forward Z l-bit. -/
theorem spin_alignment_eq {L : ℕ} (U : Matrix.unitaryGroup (Config L) ℂ) (i : Fin L) :
    opNorm (inEigenbasis U (siteOp i (pauli 2)) - siteOp i (pauli 2)) =
      opNorm (siteOp i (pauli 2) - lbit U i 2) := by
  let e := Unitary.conjStarAlgAut ℂ (Op L) U
  have he : e (lbit U i 2) = siteOp i (pauli 2) := e.apply_symm_apply _
  change opNorm (e (siteOp i (pauli 2)) - siteOp i (pauli 2)) = _
  calc
    _ = opNorm (e (siteOp i (pauli 2) - lbit U i 2)) := by rw [map_sub, he]
    _ = _ := by
      change ‖(U : Op L) * _ * star (U : Op L)‖ = ‖siteOp i (pauli 2) - lbit U i 2‖
      rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- The product state labeled σ factorizes on two disjoint localized operators. -/
theorem factorize_localize {L : ℕ} {S T : Finset (Fin L)} (h : Disjoint S T)
    (A B : Op L) (σ : Config L) :
    (localize S A * localize T B) σ σ = localize S A σ σ * localize T B σ σ := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single σ]
  · intro τ _ hτσ
    by_cases hs : ∀ j, j ∉ S → σ j = τ j
    · have ht : ¬ ∀ j, j ∉ T → τ j = σ j := by
        intro ht
        apply hτσ
        funext j
        by_cases hj : j ∈ S
        · exact ht j (fun hj' => Finset.disjoint_left.mp h hj hj')
        · exact (hs j hj).symm
      simp [localize, ht]
    · simp [localize, hs]
  · simp

end MBL.Imbrie

namespace MBL

variable {Ω : Type*} [MeasurableSpace Ω]

open scoped Matrix.Norms.L2Operator in
/-- Exact conservation makes the chosen LIOM frame an eigenbasis, including in
degenerate eigenspaces. No spectral simplicity assumption is needed. -/
theorem LIOMWitness.diagonalizes {μ : Measure Ω} {H : (L : ℕ) → Ω → Op L}
    (w : LIOMWitness μ H) (L : ℕ) :
    ∀ᵐ ω ∂μ, (Imbrie.inEigenbasis (w.U L ω) (H L ω)).IsDiag := by
  filter_upwards [w.conserved L] with ω hc
  let U := w.U L ω
  let e := Unitary.conjStarAlgAut ℂ (Op L) U
  change (e (H L ω)).IsDiag
  intro σ τ hστ
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
    by_contra! heq
    exact hστ (funext heq)
  have hcomm : Commute (H L ω) (lbit U i 2) := hc i
  have h := hcomm.map e.toRingEquiv.toRingHom
  change Commute (e (H L ω)) (e (e.symm (siteOp i (pauli 2)))) at h
  rw [e.apply_symm_apply, Anderson.siteOp_pauli_two] at h
  have he := congrArg (fun A : Op L => A σ τ) h.eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  have hsign : Anderson.zsign (τ i) ≠ Anderson.zsign (σ i) := by
    generalize σ i = a, τ i = b at hi ⊢
    fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign] at *
  apply (mul_eq_zero.mp (show (e (H L ω)) σ τ *
      (Anderson.zsign (τ i) - Anderson.zsign (σ i)) = 0 by linear_combination he)).resolve_right
  exact sub_ne_zero.mpr hsign

/-- At half the spatial decay rate, the existing power law in the random
prefactor gives an exponential exceptional probability in radius, for all
three forward Pauli tails at the site simultaneously. -/
theorem LIOMWitness.measure_tail_gt_exp_neg_le {μ : Measure Ω} {H : (L : ℕ) → Ω → Op L}
    (w : LIOMWitness μ H) (L : ℕ) (i : Fin L) (r : ℕ) :
    μ {ω | ∃ a, Real.exp (-((r : ℝ) / (2 * w.ξ))) < tail (w.U L ω) i a r} ≤
      ENNReal.ofReal (w.K * Real.exp (-w.α * ((r : ℝ) / (2 * w.ξ)))) := by
  let t := (r : ℝ) / (2 * w.ξ)
  have hr : (r : ℝ) / w.ξ = t + t := by dsimp [t]; ring
  have h := w.tail_bound L i (Real.exp t) (Real.exp_pos _)
  rw [← Real.exp_mul, mul_comm t] at h
  apply le_trans (measure_mono ?_) h
  rintro ω ⟨a, ha⟩
  refine ⟨a, r, ?_⟩
  calc
    Real.exp t = Real.exp ((r : ℝ) / w.ξ) * Real.exp (-t) := by
      rw [← Real.exp_add, hr]
      ring_nf
    _ < _ := mul_lt_mul_of_pos_left ha (Real.exp_pos _)

end MBL
