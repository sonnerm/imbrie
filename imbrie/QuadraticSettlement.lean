import imbrie.TerminalTruncation

/-! # Exact terminal settlement of a short quadratic normal form -/

noncomputable section

open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.QuadraticSettlement

variable {L : ℕ}

private theorem diagonal_support (S : Region L) (e : Config L → ℝ)
    (depends : ∀ s t, (∀ i ∈ S, s i = t i) → e s = e t) :
    MFI.SupportedOn S (diagonal fun s => (e s : ℂ)) := by
  intro j out X
  show siteOp j X * diagonal _ = diagonal _ * siteOp j X
  ext s t
  rw [mul_diagonal, diagonal_mul]
  by_cases agree : ∀ i ≠ j, s i = t i
  · rw [depends s t (fun i hi => agree i (fun eq => out (eq ▸ hi))), mul_comm]
  · simp [siteOp, agree]

private def bondRegion (k : Fin (L+1)) : Region L :=
  Finset.univ.filter fun i => i.val+1 = k.val ∨ i.val = k.val

private theorem bondRegion_interval (k : Fin (L+1)) :
    ∀ x ∈ bondRegion k, ∀ y ∈ bondRegion k, Finset.Icc x y ⊆ bondRegion k := by
  intro x hx y hy z hz
  simp only [bondRegion, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hz
  change x.val ≤ z.val at lo
  change z.val ≤ y.val at hi
  omega

private theorem bondRegion_card (k : Fin (L+1)) : (bondRegion k).card ≤ 2 := by
  have inj : (bondRegion k).card ≤ ({k.val-1, k.val} : Finset ℕ).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro i hi
      change i ∈ bondRegion k at hi
      change i.val ∈ ({k.val-1, k.val} : Finset ℕ)
      simp only [bondRegion, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro i _ j _ eq
      exact Fin.ext eq
  exact inj.trans ((Finset.card_insert_le _ _).trans (by simp))

private theorem leftSpin_congr (k : Fin (L+1)) (s t : Config L)
    (agree : ∀ j ∈ bondRegion k, s j = t j) : leftSpin s k = leftSpin t k := by
  revert agree
  refine Fin.cases ?_ (fun i => ?_) k
  · intro _
    rfl
  · intro h
    have eq := h i (by simp [bondRegion])
    simp only [leftSpin, Fin.cases_succ, eq]

private theorem rightSpin_congr (k : Fin (L+1)) (s t : Config L)
    (agree : ∀ j ∈ bondRegion k, s j = t j) : rightSpin s k = rightSpin t k := by
  revert agree
  refine Fin.lastCases ?_ (fun i => ?_) k
  · intro _
    simp only [rightSpin, Fin.lastCases_last]
  · intro h
    have eq := h i (by simp [bondRegion])
    simp only [rightSpin, Fin.lastCases_castSucc, eq]

private def fields (ω : Disorder) (o : ℤ) (L : ℕ) : Interaction L (Fin L) where
  region i := ball i 0
  term i := diagonal fun s => ((field ω (o + (i.val : ℤ)) * spinSign (s i) : ℝ) : ℂ)
  supported i := diagonal_support _ _ (fun s t agree => by rw [agree i (by simp [ball])])

private def bonds (ω : Disorder) (o : ℤ) (L : ℕ) : Interaction L (Fin (L+1)) where
  region := bondRegion
  term k := diagonal fun s => ((bond ω (o+(k.val:ℤ)-1) * leftSpin s k * rightSpin s k : ℝ) : ℂ)
  supported k := diagonal_support _ _ (fun s t same => by
    rw [leftSpin_congr k s t same, rightSpin_congr k s t same])

/-- The physical bare diagonal is an interval bank of onsite fields and
bonds, with the frozen boundary signs included. -/
def bareBank (ω : Disorder) (o : ℤ) (L : ℕ) : Interaction L (Fin L ⊕ Fin (L+1)) :=
  (fields ω o L).append (bonds ω o L)

theorem bareBank_total (ω : Disorder) (o : ℤ) (L : ℕ) :
    (bareBank ω o L).total = bareDiagonal ω o L := by
  rw [bareBank, Interaction.append_total]
  ext s t
  by_cases eq : s = t
  · subst t
    simp only [Interaction.total, Matrix.add_apply, Matrix.sum_apply, fields, bonds, bareDiagonal,
      Matrix.diagonal_apply_eq, bareEnergy, Complex.ofReal_add, Complex.ofReal_sum]
  · simp only [Interaction.total, Matrix.add_apply, Matrix.sum_apply, fields, bonds, bareDiagonal,
      Matrix.diagonal_apply_ne _ eq, Finset.sum_const_zero, add_zero]

theorem bareBank_real (ω : Disorder) (o : ℤ) (L : ℕ) : (bareBank ω o L).RealDiagonal := by
  rintro (i|k) <;> simp [bareBank, Interaction.append, fields, bonds]

theorem bareBank_intervals (ω : Disorder) (o : ℤ) (L : ℕ) : (bareBank ω o L).Intervals :=
  Interaction.intervals_append (Interaction.intervals_of_balls id (fun _ => 0) (fun _ => rfl))
    (fun k _ => bondRegion_interval k)

theorem bareBank_short (ω : Disorder) (o : ℤ) (L : ℕ) (j : Fin L ⊕ Fin (L+1)) :
    ((bareBank ω o L).region j).card ≤ 2 := by
  cases j with
  | inl i => exact (MFI.card_ball_le i 0).trans (by decide)
  | inr k => exact bondRegion_card k

/-- The paid windows are the connected components of the radius-three
marks. The radius-one marks inside each window are its mobile spins. -/
def paid (M : Region L) : Hulls L := contiguousComponents (pad 3 M)

def mobile (M I : Region L) : Region L := I ∩ pad 1 M

theorem paid_geometry (M : Region L) : CoreGeometry (paid M) 1 :=
  contiguousComponents_geometry _

theorem paid_contains_marked_ball (M : Region L) {i : Fin L} (hi : i ∈ M) :
    ∃ I ∈ paid M, ball i 1 ⊆ mobile M I := by
  have sub : ball i 1 ⊆ pad 3 M := by
    intro j hj
    refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
    exact ball_subset_ball (by simp) hj
  obtain ⟨I, hI, fit⟩ := collarInterval_contained
    ⟨⟨i, by simp [ball]⟩, sub, ball_interval i 1⟩
  exact ⟨I,hI,fun j hj => Finset.mem_inter.mpr ⟨fit hj, Finset.mem_biUnion.mpr ⟨i, hi, hj⟩⟩⟩

theorem mobile_buffer (M : Region L) {I : Region L} (hI : I ∈ paid M)
    {i : Fin L} (hi : i ∈ mobile M I) : ball i 2 ⊆ I := by
  obtain ⟨inI, inPad⟩ := Finset.mem_inter.mp hi
  obtain ⟨j, hj, ji⟩ := Finset.mem_biUnion.mp inPad
  have sub : ball i 2 ⊆ pad 3 M := by
    intro k hk
    refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at ji hk ⊢
    omega
  obtain ⟨J, hJ, fit⟩ := collarInterval_contained
    ⟨⟨i, by simp [ball]⟩, sub, ball_interval i 2⟩
  by_cases equal : J = I
  · exact equal ▸ fit
  · exact (Finset.disjoint_left.mp ((paid_geometry M).disjoint J hJ I hI equal)
      (fit (by simp [ball])) inI).elim

private theorem cut_zero_of_short {ι : Type*} [Fintype ι] (D : Interaction L ι)
    (M : Region L) (interval : D.Intervals) (short : ∀ j, D.term j ≠ 0 → (D.region j).card ≤ 3) :
    (TerminalTruncation.cut D (paid M) (mobile M)).total = 0 := by
  rw [Interaction.total]
  apply Finset.sum_eq_zero
  intro j _
  let reads := Finset.univ.filter (fun k => ∃ I ∈ paid M, ¬ Disjoint (D.region k) (mobile M I))
  let owned (I : Region L) := Finset.univ.filter
    (fun k => ¬ Disjoint (D.region k) (mobile M I) ∧ D.region k ⊆ I)
  change (if j ∈ reads \ (paid M).biUnion owned then D.term j else 0) = 0
  split_ifs with h
  · by_contra nz
    obtain ⟨hit, outside⟩ := Finset.mem_sdiff.mp h
    obtain ⟨I, hI, overlap⟩ := (Finset.mem_filter.mp hit).2
    obtain ⟨i, hi, mobile⟩ := Finset.not_disjoint_iff.mp overlap
    have sub : D.region j ⊆ I := by
      intro k hk
      apply mobile_buffer M hI mobile
      have lr := Finset.card_le_card (interval j nz i hi k hk)
      have rl := Finset.card_le_card (interval j nz k hk i hi)
      rw [Fin.card_Icc] at lr rl
      have size := short j nz
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    exact outside (Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, overlap, sub⟩⟩)
  · rfl

/-- All short diagonal terms touching a mobile spin fit in its paid
component. The resulting terminal normal form retains them exactly. -/
theorem decomposition {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    (ω : Disorder) (o : ℤ) (M : Region L) (D : Interaction L ι) (P : Interaction L κ)
    (diagonalD : D.RealDiagonal) (intervals : D.Intervals)
    (short : ∀ j, D.term j ≠ 0 → (D.region j).card ≤ 3)
    (pending_herm : ∀ j, (P.term j).IsHermitian)
    (marks : ∀ j, P.term j ≠ 0 → ∃ i ∈ M, P.region j ⊆ ball i 1) :
    Nonempty (TerminalDecomposition (paid M) (bareDiagonal ω o L + D.total + P.total)) := by
  let A := (bareBank ω o L).append D
  have total : A.total = bareDiagonal ω o L + D.total := by
    simp only [A, Interaction.append_total, bareBank_total]
  have realA : A.RealDiagonal := by
    rintro (j|j)
    · exact bareBank_real ω o L j
    · exact diagonalD j
  have intA : A.Intervals := Interaction.intervals_append (bareBank_intervals ω o L) intervals
  have shortA : ∀ j, A.term j ≠ 0 → (A.region j).card ≤ 3 := by
    rintro (j|j) h
    · exact (bareBank_short ω o L j).trans (by decide)
    · exact short j h
  have inner (I : Region L) (_ : I ∈ paid M) : mobile M I ⊆ I := Finset.inter_subset_left
  have owner (j : κ) (nz : P.term j ≠ 0) : ∃ I ∈ paid M, P.region j ⊆ mobile M I := by
    obtain ⟨i, hi, sub⟩ := marks j nz
    obtain ⟨I, hI, fit⟩ := paid_contains_marked_ball M hi
    exact ⟨I, hI, sub.trans fit⟩
  obtain ⟨C, csum, control⟩ :=
    TerminalTruncation.group_pending P (paid M) (mobile M) inner owner pending_herm
  obtain ⟨K, core, form⟩ := TerminalTruncation.normal_form A (paid M) (mobile M) C 0
    (paid_geometry M) inner realA control
  have eq : bareDiagonal ω o L + D.total + P.total = K := by
    simpa only [Complex.ofReal_zero, Matrix.diagonal_zero, zero_add, csum, total,
      cut_zero_of_short A M intA shortA, add_zero] using form
  exact eq.symm ▸ core

/-- Settle all marked short quadratic cores in one terminal frame.
Only the supplied remainder contributes to the physical norm error. -/
theorem settle {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    (ω : Disorder) (o : ℤ) (M : Region L) (D : Interaction L ι) (P : Interaction L κ)
    (U : Frame L) (H R : Op L) (diagonalD : D.RealDiagonal) (intervals : D.Intervals)
    (short : ∀ j, D.term j ≠ 0 → (D.region j).card ≤ 3)
    (pending_herm : ∀ j, (P.term j).IsHermitian)
    (marks : ∀ j, P.term j ≠ 0 → ∃ i ∈ M, P.region j ⊆ ball i 1)
    (form : inEigenbasis U H = bareDiagonal ω o L + D.total + P.total + R) :
    ∃ V : Frame L, RepairLocal (paid M) V ∧ ∃ E : Op L, E.IsDiag ∧
      inEigenbasis (V * U) H = E + inEigenbasis V R ∧
      ‖inEigenbasis (V * U) H - E‖ = ‖R‖ := by
  obtain ⟨d⟩ := decomposition ω o M D P diagonalD intervals short pending_herm marks
  obtain ⟨g, support, commute, E, diag, eq⟩ := TerminalCoreRepair.settle d.cores d.nodup
    d.mobile d.window d.term (fun s => (d.background s : ℂ))
    d.controlled d.hermitian d.separate (fun i hi s t same =>
      congrArg Complex.ofReal (d.outside i hi s t same))
  let V := (d.cores.map g).prod
  have comp : inEigenbasis (V * U) H = inEigenbasis V (inEigenbasis U H) := by
    simp [inEigenbasis, Matrix.mul_assoc]
  rw [form, d.form] at comp
  have exact_form : inEigenbasis (V * U) H = E + inEigenbasis V R :=
    comp.trans (eq R).1
  refine ⟨V, TerminalCoreRepair.lbit_supported_paid d.cores d.mobile d.window g support commute
    (paid M) (paid_geometry M).intervals d.covered, E, diag, exact_form, ?_⟩
  rw [exact_form, add_sub_cancel_left, norm_inEigenbasis]

end ImbrieModel.Multiscale.QuadraticSettlement
