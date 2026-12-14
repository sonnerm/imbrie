import imbrie.QuadraticSettlement

/-! # Exact terminal settlement of a finite-range normal form -/

noncomputable section

open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.FiniteOrderSettlement

variable {L : ℕ}

/-- Pad the marks by the pending support radius and diagonal support bound,
then merge overlapping or adjacent windows inside the box. -/
def paid (r d : ℕ) (M : Region L) : Hulls L :=
  contiguousComponents (pad (r + max d 2) M)

/-- Only spins within the pending support radius of a mark are mobile. -/
def mobile (r : ℕ) (M I : Region L) : Region L := I ∩ pad r M

theorem paid_geometry (r d : ℕ) (M : Region L) : CoreGeometry (paid r d M) 1 :=
  contiguousComponents_geometry _

theorem paid_contains_marked_ball (r d : ℕ) (M : Region L) {i : Fin L} (hi : i ∈ M) :
    ∃ I ∈ paid r d M, ball i r ⊆ mobile r M I := by
  have sub : ball i r ⊆ pad (r + max d 2) M := by
    intro j hj
    refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  obtain ⟨I,hI,fit⟩ := collarInterval_contained
    ⟨⟨i, by simp [ball]⟩, sub, ball_interval i r⟩
  exact ⟨I,hI,fun j hj => Finset.mem_inter.mpr ⟨fit hj, Finset.mem_biUnion.mpr ⟨i,hi,hj⟩⟩⟩

theorem mobile_buffer (r d : ℕ) (M : Region L) {I : Region L} (hI : I ∈ paid r d M)
    {i : Fin L} (hi : i ∈ mobile r M I) : ball i (max d 2) ⊆ I := by
  obtain ⟨inI,inPad⟩ := Finset.mem_inter.mp hi
  obtain ⟨j,hj,ji⟩ := Finset.mem_biUnion.mp inPad
  have sub : ball i (max d 2) ⊆ pad (r + max d 2) M := by
    intro k hk
    refine Finset.mem_biUnion.mpr ⟨j,hj,?_⟩
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at ji hk ⊢
    omega
  obtain ⟨J,hJ,fit⟩ := collarInterval_contained
    ⟨⟨i, by simp [ball]⟩, sub, ball_interval i (max d 2)⟩
  by_cases equal : J = I
  · exact equal ▸ fit
  · exact (Finset.disjoint_left.mp ((paid_geometry r d M).disjoint J hJ I hI equal)
      (fit (by simp [ball])) inI).elim

/-- Assign every pending term and every diagonal term touching its mobile
spins to the padded component. The unaffected terms form the background. -/
theorem decomposition {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    (ω : Disorder) (o : ℤ) (M : Region L) (r d : ℕ) (D : Interaction L ι) (P : Interaction L κ)
    (diagonalD : D.RealDiagonal) (intervals : D.Intervals)
    (short : ∀ j, D.term j ≠ 0 → (D.region j).card ≤ d)
    (pending_herm : ∀ j, (P.term j).IsHermitian)
    (marks : ∀ j, P.term j ≠ 0 → ∃ i ∈ M, P.region j ⊆ ball i r) :
    Nonempty (TerminalDecomposition (paid r d M) (bareDiagonal ω o L + D.total + P.total)) := by
  let A := (QuadraticSettlement.bareBank ω o L).append D
  have total : A.total = bareDiagonal ω o L + D.total := by
    simp only [A, Interaction.append_total, QuadraticSettlement.bareBank_total]
  have realA : A.RealDiagonal := by
    rintro (j|j)
    · exact QuadraticSettlement.bareBank_real ω o L j
    · exact diagonalD j
  have intA : A.Intervals :=
    Interaction.intervals_append (QuadraticSettlement.bareBank_intervals ω o L) intervals
  have shortA : ∀ j, A.term j ≠ 0 → (A.region j).card < max d 2 + 2 := by
    rintro (j|j) h
    · exact (QuadraticSettlement.bareBank_short ω o L j).trans_lt
        ((le_max_right ..).trans_lt (Nat.lt_add_of_pos_right (by decide)))
    · exact (short j h).trans_lt ((le_max_left ..).trans_lt (Nat.lt_add_of_pos_right (by decide)))
  have inner (I : Region L) (_ : I ∈ paid r d M) : mobile r M I ⊆ I := Finset.inter_subset_left
  have owner (j : κ) (nz : P.term j ≠ 0) : ∃ I ∈ paid r d M, P.region j ⊆ mobile r M I := by
    obtain ⟨i,hi,sub⟩ := marks j nz
    obtain ⟨I,hI,fit⟩ := paid_contains_marked_ball r d M hi
    exact ⟨I,hI,sub.trans fit⟩
  obtain ⟨C,csum,control⟩ :=
    TerminalTruncation.group_pending P (paid r d M) (mobile r M) inner owner pending_herm
  obtain ⟨K,core,form⟩ := TerminalTruncation.normal_form A (paid r d M) (mobile r M) C 0
    (paid_geometry r d M) inner realA control
  have cut_zero := TerminalTruncation.cut_total_eq_zero_of_short A (paid r d M) (mobile r M)
    (max d 2) intA (fun I hI i hi => mobile_buffer r d M hI hi) shortA
  have eq : bareDiagonal ω o L + D.total + P.total = K := by
    simpa only [Complex.ofReal_zero, Matrix.diagonal_zero, zero_add, csum, total, cut_zero,
      add_zero] using form
  exact eq.symm ▸ core

/-- One terminal rotation yields a diagonal plus the unitarily rotated
remainder and fixes the Pauli-z spins outside the paid intervals. -/
theorem settle_with_exterior {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    (ω : Disorder) (o : ℤ) (M : Region L) (r d : ℕ) (D : Interaction L ι) (P : Interaction L κ)
    (U : Frame L) (H R : Op L) (diagonalD : D.RealDiagonal) (intervals : D.Intervals)
    (short : ∀ j, D.term j ≠ 0 → (D.region j).card ≤ d)
    (pending_herm : ∀ j, (P.term j).IsHermitian)
    (marks : ∀ j, P.term j ≠ 0 → ∃ i ∈ M, P.region j ⊆ ball i r)
    (form : inEigenbasis U H = bareDiagonal ω o L + D.total + P.total + R) :
    ∃ V : Frame L, RepairLocal (paid r d M) V ∧ RepairFixesExterior (paid r d M) V ∧
      ∃ E : Op L, E.IsDiag ∧
        inEigenbasis (V * U) H = E + inEigenbasis V R ∧
        ‖inEigenbasis (V * U) H - E‖ = ‖R‖ := by
  obtain ⟨normal⟩ := decomposition ω o M r d D P diagonalD intervals short pending_herm marks
  obtain ⟨_,V,localV,fixed,diag⟩ := normal.repair_with_exterior (paid_geometry r d M)
  have exact_form : inEigenbasis (V * U) H =
      inEigenbasis V (bareDiagonal ω o L + D.total + P.total) + inEigenbasis V R := by
    have comp : inEigenbasis (V * U) H = inEigenbasis V (inEigenbasis U H) := by
      simp [inEigenbasis, Matrix.mul_assoc]
    rw [comp,form]
    simp only [inEigenbasis, Matrix.mul_add, Matrix.add_mul]
  refine ⟨V,localV,fixed,_,diag,exact_form,?_⟩
  rw [exact_form, add_sub_cancel_left, norm_inEigenbasis]

/-- One terminal rotation yields a diagonal plus the unitarily rotated
remainder. Every dressed spin is local to its paid intervals. -/
theorem settle {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    (ω : Disorder) (o : ℤ) (M : Region L) (r d : ℕ) (D : Interaction L ι) (P : Interaction L κ)
    (U : Frame L) (H R : Op L) (diagonalD : D.RealDiagonal) (intervals : D.Intervals)
    (short : ∀ j, D.term j ≠ 0 → (D.region j).card ≤ d)
    (pending_herm : ∀ j, (P.term j).IsHermitian)
    (marks : ∀ j, P.term j ≠ 0 → ∃ i ∈ M, P.region j ⊆ ball i r)
    (form : inEigenbasis U H = bareDiagonal ω o L + D.total + P.total + R) :
    ∃ V : Frame L, RepairLocal (paid r d M) V ∧ ∃ E : Op L, E.IsDiag ∧
      inEigenbasis (V * U) H = E + inEigenbasis V R ∧
      ‖inEigenbasis (V * U) H - E‖ = ‖R‖ := by
  obtain ⟨V,loc,_,err⟩ :=
    settle_with_exterior ω o M r d D P U H R diagonalD intervals short pending_herm marks form
  exact ⟨V,loc,err⟩

end ImbrieModel.Multiscale.FiniteOrderSettlement
