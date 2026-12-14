import imbrie.FiniteOrderState

/-! # Installing the retained diagonal before the next field test -/

noncomputable section
open MBL MBL.Imbrie Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale.FiniteOrder
variable {γ t : ℝ} {o : ℤ} {ω : Disorder} {L n k w : ℕ} {marks : Region L}

/-- Move the diagonal of the retained bank into the reference in the same
physical frame. Both components retain their old supports. -/
def State.installDiagonal (x : State γ t o ω L n k w marks)
    (db : (x.D.append x.R.diagPart).Bounded 0 (reserve k t))
    (rb : x.R.offPart.Bounded 0 (mass k t)) : State γ t o ω L n k w marks where
  DI := x.DI ⊕ x.RI
  PI := x.PI
  RI := x.RI
  D := x.D.append x.R.diagPart
  P := x.P
  R := x.R.offPart
  U := x.U
  E := x.E
  form := by rw [x.form,Interaction.append_total,x.R.offPart_total,x.R.diagPart_total]; abel
  diag := by
    rintro (j|j)
    · exact x.diag j
    · exact x.R.diagPart_real j
  pHerm := x.pHerm
  rHerm := fun j => (x.rHerm j).sub (isHermitian_diagonal_of_self_adjoint _ (by funext s; simp))
  di := Interaction.intervals_append x.di (x.R.part_intervals x.ri).1
  pi := x.pi
  ri := (x.R.part_intervals x.ri).2
  dw := by
    rintro (j|j) nz
    · exact x.dw j nz
    · exact x.rwid j fun z => nz (by change realDiag (x.R.term j) = 0; simp [z,realDiag])
  pw := x.pw
  rwid := fun j nz => x.rwid j fun z => nz (by
    change x.R.term j - realDiag (x.R.term j) = 0
    simp [z,realDiag])
  marked := x.marked
  db := db
  pb := x.pb
  rb := rb
  error := x.error

theorem State.installDiagonal_energy (x : State γ t o ω L n k w marks) (db rb) (s : Config L) :
    (x.installDiagonal db rb).referenceEnergy s = x.referenceEnergy s + x.R.energy s := by
  have eq := (x.installDiagonal db rb).reference_eq
  change _ = bareDiagonal ω o L + (x.D.append x.R.diagPart).total at eq
  rw [Interaction.append_total,← add_assoc,← x.reference_eq,
    Interaction.RealDiagonal.total_eq x.R.diagPart_real] at eq
  have ent := congrArg (fun T : Op L => (T s s).re) eq
  simp only [diagonal_apply_eq,Matrix.add_apply,Complex.add_re,Complex.ofReal_re] at ent
  rw [ent]
  congr 1
  unfold Interaction.energy
  apply Finset.sum_congr rfl
  intro j _
  simp [Interaction.diagPart,realDiag]

/-- The interval-width invariant guarantees a local gap identity for the
entire accumulated reference, including the nearest-neighbor bare energy. -/
theorem State.reference_local (x : State γ t o ω L n k w marks) (S : Region L) :
    LocalEnergyDifferences x.referenceEnergy S (pad (max 2 w) S) := by
  let H := (QuadraticSettlement.bareBank ω o L).append x.D
  have ints := Interaction.intervals_append (QuadraticSettlement.bareBank_intervals ω o L) x.di
  have width (j) (nz : H.term j ≠ 0) : (H.region j).card ≤ max 2 w := by
    rcases j with j|j
    · exact (QuadraticSettlement.bareBank_short ω o L j).trans (le_max_left ..)
    · exact (x.dw j nz).trans (le_max_right ..)
  have hd : H.RealDiagonal := by
    rintro (j|j)
    · exact QuadraticSettlement.bareBank_real ω o L j
    · exact x.diag j
  have eq : x.referenceEnergy = H.energy := by
    have sum : H.total = bareDiagonal ω o L + x.D.total := (Interaction.append_total _ _).trans
      (congrArg (· + x.D.total) (QuadraticSettlement.bareBank_total ω o L))
    have mat := x.reference_eq.trans sum.symm
    rw [hd.total_eq] at mat
    funext s
    simpa only [diagonal_apply_eq,Complex.ofReal_re] using
      congrArg (fun T : Op L => (T s s).re) mat
  rw [eq]
  let region (j : (Fin L ⊕ Fin (L+1)) ⊕ x.DI) : Region L := if H.term j = 0 then ∅ else H.region j
  apply local_differences_of_sum _ (fun j s => (H.term j s s).re) region (fun _ => rfl)
  · intro j s u same
    by_cases z : H.term j = 0
    · simp [z]
    · exact H.diagonal_entry_congr j s u (by simpa only [region,ite_eq_right z] using same)
  · intro j meet
    by_cases z : H.term j = 0
    · simp [region,z]
    simp only [region,ite_eq_right z] at meet ⊢
    obtain ⟨i,hi,hs⟩ := Finset.not_disjoint_iff.mp meet
    intro a ha
    apply Finset.mem_biUnion.mpr
    refine ⟨i,hs,?_⟩
    have h₁ := Finset.card_le_card (ints j z i hi a ha)
    have h₂ := Finset.card_le_card (ints j z a ha i hi)
    change (Finset.Icc i a).card ≤ (H.region j).card at h₁
    change (Finset.Icc a i).card ≤ (H.region j).card at h₂
    have bound := width j z
    rw [Fin.card_Icc] at h₁ h₂
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and]
    omega

end ImbrieModel.Multiscale.FiniteOrder
