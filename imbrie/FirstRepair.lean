import imbrie.PhysicalStep
import imbrie.SmallBlock
import imbrie.ext.bounded_mbl.HermitianScale

/-! # Repair of an isolated singleton in the first rotated Hamiltonian

The core receives the Hermitian correction labels that flip only the core
spin and read only its immediate neighbors. All other labels move through
the very same exact core frame.
-/

open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace ImbrieModel.FirstRepair

variable {L : ℕ} {ι : Type} [Fintype ι]

/-- A Hermitianized label can be diagonalized together with this core in
a single conditional two-state problem. -/
def Eligible (i : Fin L) (F : Interaction L ι) (x : ι) : Prop :=
  ControlledOn {i} (ball i 1) (F.hermitianPart.term x)

open scoped Classical in
def interior (i : Fin L) (F : Interaction L ι) : Interaction L ι :=
  F.hermitianPart.select (Eligible i F)

open scoped Classical in
def exterior (i : Fin L) (F : Interaction L ι) : Interaction L ι :=
  F.hermitianPart.select (fun x => ¬ Eligible i F x)

theorem interior_control (i : Fin L) (F : Interaction L ι) :
    ControlledOn {i} (ball i 1) (interior i F).total ∧ (interior i F).total.IsHermitian := by
  classical
  have each (x : ι) : ControlledOn {i} (ball i 1) ((interior i F).term x) ∧
      ((interior i F).term x).IsHermitian := by
    by_cases h : Eligible i F x
    · simp only [interior, Interaction.select, h, ite_true]
      exact ⟨h, F.hermitianPart_term x⟩
    · simp only [interior, Interaction.select, h, ite_false]
      exact ⟨⟨fun _ _ _ => rfl, fun _ _ _ => Commute.zero_right _⟩, Matrix.isHermitian_zero⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s t h
    simp only [Interaction.total, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun x _ => (each x).1.flips s t h
  · intro j hj P
    exact Commute.sum_right _ _ _ fun x _ => (each x).1.support j hj P
  · unfold Interaction.total Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun x _ => (each x).2.eq

private theorem hermitian_split (i : Fin L) (F : Interaction L ι) (hh : F.total.IsHermitian) :
    F.total = (interior i F).total + (exterior i F).total := by
  classical
  have h := Interaction.select_complement F.hermitianPart (Eligible i F)
  have sa : IsSelfAdjoint F.total := hh.star_eq
  rw [Interaction.hermitianPart_total, sa.coe_selfAdjointPart_apply ℝ] at h
  exact h

private theorem flip_sum_hermitian (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ) (T : Finset (Fin L)) :
    (∑ j ∈ T, flipTerm γ ω o j).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ => (flipTerm_isHermitian γ ω o j).eq

/-- Transverse fields on separated rejected sites are fixed term by term. -/
theorem fixed_exterior_flips (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ)
    (i : Fin L) (T : Finset (Fin L)) (sep : Disjoint T (ball i 1))
    (S : unitaryGroup (Config L) ℂ) (ctrl : ControlledOn {i} (ball i 1) S.val) :
    inEigenbasis S (∑ j ∈ T, flipTerm γ ω o j) = ∑ j ∈ T, flipTerm γ ω o j := by
  have comm : Commute S.val (∑ j ∈ T, flipTerm γ ω o j) := by
    apply Commute.sum_right
    intro j hj
    have far : j ∉ ball i 1 := fun h => Finset.disjoint_left.mp sep hj h
    exact (ctrl.support j far (pauli 0)).symm.smul_right _
  unfold inEigenbasis
  rw [comm.eq, Matrix.mul_assoc, show S.val * star S.val = 1 from Unitary.coe_mul_star_self S, mul_one]

/-- Repair a singleton after a common first rotation. Eligible correction
labels enter the exact diagonal. The remaining labels retain their strength
up to the radius-one support transport cost. -/
theorem repair_first_decomposition (γ : ℝ) (ω : ImbrieModel.Disorder) (o : ℤ)
    (i : Fin L) (T : Finset (Fin L)) (sep : Disjoint T (ball i 1))
    (W : unitaryGroup (Config L) ℂ) (F : Interaction L ι) {ν f : ℝ}
    (hn : 0 ≤ ν) (hf : 0 ≤ f) (ints : F.Intervals) (bound : F.Bounded ν f)
    (form : inEigenbasis W (boxHam γ ω o L) =
      bareDiagonal ω o L + flipTerm γ ω o i + (∑ j ∈ T, flipTerm γ ω o j) + F.total) :
    ∃ (S : unitaryGroup (Config L) ℂ) (G : Interaction L ι),
      ControlledOn {i} (ball i 1) S.val ∧
      let D := inEigenbasis S (bareDiagonal ω o L + flipTerm γ ω o i + (interior i F).total)
      D.IsDiag ∧ inEigenbasis (S * W) (boxHam γ ω o L) = D + (∑ j ∈ T, flipTerm γ ω o j) + G.total ∧
      (∀ x, G.term x = inEigenbasis S ((exterior i F).term x)) ∧
      G.Intervals ∧ G.Bounded ν (4 * Real.exp (3*ν) * f) := by
  classical
  have herm : F.total.IsHermitian := by
    rw [show F.total = inEigenbasis W (boxHam γ ω o L) -
        (bareDiagonal ω o L + flipTerm γ ω o i + ∑ j ∈ T, flipTerm γ ω o j) by rw [form]; abel]
    exact (isHermitian_inEigenbasis (boxHam_isHermitian γ ω o L)).sub
      (((bareDiagonal_isHermitian ω o L).add (flipTerm_isHermitian γ ω o i)).add
        (flip_sum_hermitian γ ω o T))
  have localI := interior_control i F
  obtain ⟨S, ctrl, diag⟩ := exists_bare_single_site_diagonalizer_with γ ω o i localI.1 localI.2
  have extB : (exterior i F).Bounded ν f := Interaction.bounded_select _ bound.hermitianPart
  obtain ⟨G, regions, terms, total, gb⟩ := conjugate_interaction_bound (exterior i F)
    (ball i 1) S ctrl.support hn extB
  have extInt : (exterior i F).Intervals := Interaction.intervals_select ints.hermitianPart _
  have gi := conjugate_interaction_intervals (ball i 1) S regions terms extInt (ball_interval i 1)
  refine ⟨S, G, ctrl, diag, ?_, terms, gi, ?_⟩
  · have comp : inEigenbasis (S * W) (boxHam γ ω o L) =
        inEigenbasis S (inEigenbasis W (boxHam γ ω o L)) := by
      simp only [inEigenbasis, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    rw [comp, form, hermitian_split i F herm, total]
    have add (A B : Op L) : inEigenbasis S (A + B) = inEigenbasis S A + inEigenbasis S B := by
      simp only [inEigenbasis, mul_add, add_mul]
    simp only [add, fixed_exterior_flips γ ω o i T sep S ctrl]
    abel
  · have count : ((ball i 1).card : ℝ) ≤ 3 := by exact_mod_cast MFI.card_ball_le i 1
    intro j
    refine (gb j).trans ?_
    have ex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left count hn)
    have coeff := mul_le_mul ex (show 1 + ((ball i 1).card : ℝ) ≤ 4 by linarith)
      (show 0 ≤ 1 + ((ball i 1).card : ℝ) by positivity) (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_right coeff hf).trans_eq (by
      rw [mul_comm ν 3, mul_comm (Real.exp _) 4])

/-- In the physical first frame at coupling exp(-t), any single isolated
resonant site absorbs its exact local correction. Other rejected flips stay
explicit. The remaining local mass is at most exp(-7t/5). -/
theorem first_repair_ae (P : DisorderLaw) (γ t : ℝ) (ht : 1000 ≤ t)
    (size : |γ| = Real.exp (-t)) :
    ∀ᵐ ω ∂law P, ∀ (o : ℤ) (L : ℕ),
      let bad := (regularSites L o (Real.exp (-t/20)) ω)ᶜ
      ∃ (W : unitaryGroup (Config L) ℂ)
          (F : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
        inEigenbasis W (boxHam γ ω o L) = bareDiagonal ω o L + (∑ j ∈ bad, flipTerm γ ω o j) + F.total ∧
        F.Intervals ∧ F.Bounded (t/40) (Real.exp (-(3*t/2))) ∧
        ∀ i ∈ bad, Disjoint (bad.erase i) (ball i 1) →
          ∃ (S : unitaryGroup (Config L) ℂ) (G : Interaction L (Finset (Fin L) ⊕ Finset (Fin L))),
            ControlledOn {i} (ball i 1) S.val ∧
            let D := inEigenbasis S (bareDiagonal ω o L + flipTerm γ ω o i + (interior i F).total)
            D.IsDiag ∧ inEigenbasis (S * W) (boxHam γ ω o L) =
              D + (∑ j ∈ bad.erase i, flipTerm γ ω o j) + G.total ∧
            (∀ x, G.term x = inEigenbasis S ((exterior i F).term x)) ∧
            G.Intervals ∧ G.Bounded (t/40) (Real.exp (-(7*t/5))) := by
  classical
  filter_upwards [first_step_ae P γ t ht size] with ω step
  intro o L bad
  obtain ⟨W, F, form, fi, fb⟩ := step o L
  refine ⟨W, F, form, fi, fb, ?_⟩
  intro i hi sep
  have split := Finset.add_sum_erase bad (flipTerm γ ω o) hi
  have repr : inEigenbasis W (boxHam γ ω o L) =
      bareDiagonal ω o L + flipTerm γ ω o i + (∑ j ∈ bad.erase i, flipTerm γ ω o j) + F.total := by
    rw [add_assoc (bareDiagonal ω o L) (flipTerm γ ω o i), split]
    exact form
  obtain ⟨S,G,ctrl,diag,eq,terms,gi,gb⟩ := repair_first_decomposition γ ω o i (bad.erase i) sep W F
    (show 0 ≤ t/40 by linarith) (Real.exp_pos _).le fi fb repr
  refine ⟨S, G, ctrl, diag, eq, terms, gi, fun j => (gb j).trans ?_⟩
  have four : 4 ≤ Real.exp (t/40) := by linarith [Real.add_one_le_exp (t/40)]
  calc
    _ ≤ Real.exp (t/40) * Real.exp (3 * (t/40)) * Real.exp (-(3*t/2)) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end ImbrieModel.FirstRepair
