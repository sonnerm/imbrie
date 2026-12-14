import imbrie.FlipGap
import imbrie.ext.bounded_mbl.WindowBasis
import imbrie.ext.bounded_mbl.SpectatorShell

/-! # Exact conditional diagonalization of a one-site bare core

The gate reads the neighboring spins but acts on the core spin only.
-/

open MBL Matrix BoundedMBL MBL.Imbrie
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace ImbrieModel

variable {L : ℕ}

private theorem supported_diagonal_of_splice (W : Finset (Fin L)) (e : Config L → ℝ)
    (he : ∀ s w, e (splice W s w) = e s) :
    MFI.SupportedOn W (diagonal fun s => (e s : ℂ)) := by
  intro j hj P
  show siteOp j P * diagonal (fun s => (e s : ℂ)) =
    diagonal (fun s => (e s : ℂ)) * siteOp j P
  ext s t
  rw [mul_diagonal, diagonal_mul]
  by_cases same : ∀ k, k ≠ j → s k = t k
  · have splice_eq : splice W s t = t := by
      funext k
      by_cases hk : k ∈ W
      · have hkj : k ≠ j := by
          intro eq
          exact hj (eq ▸ hk)
        simp [splice, hk, same k hkj]
      · simp [splice, hk]
    have ee : e s = e t := (he s t).symm.trans (congrArg e splice_eq)
    rw [ee, mul_comm]
  · simp [siteOp, same]

theorem controlled_flipTerm (γ : ℝ) (ω : Disorder) (o : ℤ) (i : Fin L) :
    ControlledOn {i} {i} (flipTerm γ ω o i) := by
  constructor
  · rintro s t ⟨j, hj, hst⟩
    have hj' : j ≠ i := by simpa using hj
    have h : ¬ ∀ k, k ≠ i → s k = t k := fun all => hst (all j hj')
    simp [flipTerm, siteOp, h]
  · intro j hj P
    have hj' : j ≠ i := by simpa using hj
    exact (show Commute (siteOp j P) (siteOp i (pauli 0)) from
      Anderson.siteOp_commute hj' P (pauli 0)).smul_right _

/-- The physical transverse interaction of a core may be used directly as
the source of its exact diagonalization. -/
theorem controlled_core_transverse (γ : ℝ) (ω : Disorder) (o : ℤ)
    (F W : Finset (Fin L)) (inside : F ⊆ W) :
    ControlledOn F W (∑ i ∈ F, flipTerm γ ω o i) ∧
      (∑ i ∈ F, flipTerm γ ω o i).IsHermitian := by
  have term (i : Fin L) (hi : i ∈ F) : ControlledOn F W (flipTerm γ ω o i) :=
    (controlled_flipTerm γ ω o i).mono (by simpa using hi) (by simpa using inside hi)
  constructor
  · refine ⟨?_, fun j hj Q => Commute.sum_right _ _ _ fun i hi => (term i hi).support j hj Q⟩
    intro s t same
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i hi => (term i hi).flips s t same
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (flipTerm_isHermitian γ ω o i).eq

theorem fixed_diagonal_background {F W : Finset (Fin L)}
    (U : unitaryGroup (Config L) ℂ) (hU : ControlledOn F W (U : Op L))
    (background : Config L → ℂ)
    (constant : ∀ s t, (∀ j ∉ F, s j = t j) → background s = background t) :
    inEigenbasis U (diagonal background) = diagonal background := by
  have commutes : Commute (U : Op L) (diagonal background) := by
    show (U : Op L) * diagonal background = diagonal background * (U : Op L)
    ext s t
    rw [mul_diagonal, diagonal_mul]
    by_cases same : ∀ j ∉ F, s j = t j
    · rw [constant s t same, mul_comm]
    · push Not at same
      obtain ⟨j, outside, different⟩ := same
      rw [hU.flips s t ⟨j, outside, different⟩, zero_mul, mul_zero]
  have fixed : (U : Op L) * diagonal background * star (U : Op L) = diagonal background := by
    rw [commutes.eq, Matrix.mul_assoc,
      show (U : Op L) * star (U : Op L) = 1 from Unitary.coe_mul_star_self U, mul_one]
  exact fixed

/-- A controlled source can be diagonalized in the presence of a diagonal
background that is constant on each fiber of its allowed spin flips. -/
theorem exists_core_diagonalizer {F W : Finset (Fin L)} {A : Op L}
    (hA : ControlledOn F W A) (herm : A.IsHermitian) (background : Config L → ℂ)
    (constant : ∀ s t, (∀ j ∉ F, s j = t j) → background s = background t) :
    ∃ U : unitaryGroup (Config L) ℂ, ControlledOn F W (U : Op L) ∧
      ((U : Op L) * (A + diagonal background) * star (U : Op L)).IsDiag := by
  obtain ⟨U, hU, diag⟩ := exists_controlled_diagonalizer hA herm
  have fixed := fixed_diagonal_background U hU background constant
  unfold inEigenbasis at fixed
  refine ⟨U, hU, ?_⟩
  rw [Matrix.mul_add, Matrix.add_mul, fixed]
  intro s t hst
  rw [Matrix.add_apply, diag hst, diagonal_apply_ne _ hst, zero_add]

theorem eq_of_core_flip_invariant {e : Config L → ℝ} (F : Finset (Fin L))
    (invariant : ∀ i ∈ F, ∀ s, e (flip s i) = e s) (s t : Config L)
    (same : ∀ j ∉ F, s j = t j) : e s = e t := by
  classical
  induction F using Finset.induction_on generalizing s t with
  | empty =>
    have eq : s = t := funext fun j => same j (by simp)
    rw [eq]
  | insert i F outside ih =>
    have core (j : Fin L) (hj : j ∈ F) := invariant j (Finset.mem_insert_of_mem hj)
    by_cases at_i : s i = t i
    · apply ih core s t
      intro j hj
      by_cases ji : j = i
      · subst j
        exact at_i
      · exact same j (by simp [ji, hj])
    · rw [← invariant i (Finset.mem_insert_self i F) s]
      apply ih core (flip s i) t
      intro j hj
      by_cases ji : j = i
      · subst j
        rw [flip_same]
        revert at_i
        generalize s i = a
        generalize t i = b
        fin_cases a <;> fin_cases b <;> decide
      · exact (flip_other s ji).trans (same j (by simp [ji, hj]))

/-- Exact diagonalization of a bare core with any Hermitian correction that
acts only in the collar and flips only sites of the core. Every radius-one
ball about a core site is included in the collar. The update stays supported
in that collar, regardless of the volume outside it. -/
theorem exists_bare_core_diagonal_update (ω : Disorder) (o : ℤ)
    (F W : Finset (Fin L)) (collar : ∀ i ∈ F, ball i 1 ⊆ W)
    {V : Op L} (ctrl : ControlledOn F W V) (herm : V.IsHermitian) :
    ∃ U : unitaryGroup (Config L) ℂ, ControlledOn F W (U : Op L) ∧
      ∃ E : Op L, MFI.SupportedOn W E ∧ E.IsDiag ∧
        inEigenbasis U (bareDiagonal ω o L + V) = bareDiagonal ω o L + E := by
  let e := bareEnergy ω o (L := L)
  let a (s : Config L) := e (splice W s 0)
  let bg (s : Config L) := e s - a s
  let D : Op L := diagonal (fun s => (a s : ℂ))
  have localA (s w : Config L) : a (splice W s w) = a s := by
    apply congrArg e
    funext j
    by_cases hj : j ∈ W <;> simp [splice, hj]
  have diagHerm : D.IsHermitian := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext s
    simp [Pi.star_apply]
  have Dloc : ControlledOn F W D :=
    ⟨(flipsIn_diagonal ∅ _).mono (Finset.empty_subset _), supported_diagonal_of_splice W a localA⟩
  have source : ControlledOn F W (D + V) :=
    ⟨Dloc.flips.add ctrl.flips, fun j hj Q => (Dloc.support j hj Q).add_right (ctrl.support j hj Q)⟩
  have invariant : ∀ s t, (∀ j ∉ F, s j = t j) → (bg s : ℂ) = (bg t : ℂ) := by
    intro s t same
    apply congrArg Complex.ofReal
    apply eq_of_core_flip_invariant F _ s t same
    intro i hi s
    have contained := collar i hi
    have center : i ∈ W := contained (by simp [ball])
    have commute : splice W (flip s i) 0 = flip (splice W s 0) i := by
      ext j
      by_cases ji : j = i
      · subst j; simp [splice, center]
      · simp [splice, flip_other _ ji]
    have cover : splice (ball i 1) (splice W s 0) 0 = splice (ball i 1) s 0 := by
      ext j
      by_cases hj : j ∈ ball i 1
      · simp [splice, hj, contained hj]
      · simp [splice, hj]
    have gaps := (bareEnergy_flip_sub_splice ω o (splice W s 0) 0 i).symm
    rw [cover, bareEnergy_flip_sub_splice] at gaps
    change e (splice W s 0) - e (flip (splice W s 0) i) = e s - e (flip s i) at gaps
    dsimp [bg, a]
    rw [commute]
    linarith only [gaps]
  obtain ⟨U, support, diag⟩ := exists_controlled_diagonalizer source (diagHerm.add herm)
  have hd : D + diagonal (fun s => (bg s : ℂ)) = bareDiagonal ω o L := by
    ext s t
    by_cases eq : s = t
    · subst t
      simp only [D, Matrix.add_apply, diagonal_apply_eq, bareDiagonal]
      dsimp only [bg, e]
      push_cast
      ring
    · simp [D, bareDiagonal, Matrix.diagonal_apply_ne _ eq]
  let E := inEigenbasis U (D+V) - D
  have fixed := fixed_diagonal_background U support (fun s => (bg s : ℂ)) invariant
  have loc : MFI.SupportedOn W E :=
    (supported_conjugate support.support source.support (Or.inl (Finset.Subset.refl _))).sub Dloc.support
  have de : E.IsDiag := by
    intro s t h
    change (((U : Op L) * (D+V) * star (U : Op L)) - D) s t = 0
    rw [Matrix.sub_apply, diag h]
    simp [D, Matrix.diagonal_apply_ne _ h]
  refine ⟨U, support, E, loc, de, ?_⟩
  rw [← hd, show D + diagonal (fun s => (bg s : ℂ)) + V =
    (D+V) + diagonal (fun s => (bg s : ℂ)) by abel]
  change (U : Op L) * _ * star (U : Op L) = _
  rw [Matrix.mul_add, Matrix.add_mul]
  change inEigenbasis U (D+V) + inEigenbasis U (diagonal fun s => (bg s : ℂ)) = _
  rw [fixed]
  unfold E
  abel

/-- In a bare partial Hamiltonian with only the core spin's transverse
term, exact diagonalization changes the core spin and reads its two
neighbors. Boundary values are the frozen plus spins of the model. -/
theorem exists_bare_single_site_diagonal_update (γ : ℝ) (ω : Disorder) (o : ℤ)
    (i : Fin L) {I : Op L} (ctrl : ControlledOn {i} (ball i 1) I) (herm : I.IsHermitian) :
    ∃ U : unitaryGroup (Config L) ℂ, ControlledOn {i} (ball i 1) (U : Op L) ∧
      ∃ E : Op L, MFI.SupportedOn (ball i 1) E ∧ E.IsDiag ∧
        inEigenbasis U (bareDiagonal ω o L + (flipTerm γ ω o i + I)) =
          bareDiagonal ω o L + E := by
  have contained : ({i} : Finset (Fin L)) ⊆ ball i 1 := by simp [ball]
  have term := (controlled_flipTerm γ ω o i).mono (Finset.Subset.refl _) contained
  have source : ControlledOn {i} (ball i 1) (flipTerm γ ω o i + I) :=
    ⟨term.flips.add ctrl.flips, fun j hj Q => (term.support j hj Q).add_right (ctrl.support j hj Q)⟩
  refine exists_bare_core_diagonal_update ω o {i} (ball i 1) ?_ source
    ((flipTerm_isHermitian γ ω o i).add herm)
  intro j hj
  have eq : j = i := Finset.mem_singleton.mp hj
  subst j
  exact Finset.Subset.refl _

theorem exists_bare_single_site_diagonalizer_with (γ : ℝ) (ω : Disorder) (o : ℤ)
    (i : Fin L) {I : Op L} (ctrl : ControlledOn {i} (ball i 1) I) (herm : I.IsHermitian) :
    ∃ U : unitaryGroup (Config L) ℂ, ControlledOn {i} (ball i 1) (U : Op L) ∧
      ((U : Op L) * (bareDiagonal ω o L + flipTerm γ ω o i + I) * star (U : Op L)).IsDiag := by
  obtain ⟨U, hU, E, _, diag, form⟩ := exists_bare_single_site_diagonal_update γ ω o i ctrl herm
  refine ⟨U, hU, ?_⟩
  change (inEigenbasis U (bareDiagonal ω o L + flipTerm γ ω o i + I)).IsDiag
  rw [add_assoc, form]
  intro s t h
  rw [Matrix.add_apply, diag h, add_zero]
  exact Matrix.diagonal_apply_ne _ h

theorem exists_bare_single_site_diagonalizer (γ : ℝ) (ω : Disorder) (o : ℤ) (i : Fin L) :
    ∃ U : unitaryGroup (Config L) ℂ, ControlledOn {i} (ball i 1) (U : Op L) ∧
      ((U : Op L) * (bareDiagonal ω o L + flipTerm γ ω o i) * star (U : Op L)).IsDiag := by
  have ctrl : ControlledOn {i} (ball i 1) (0 : Op L) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => Commute.zero_right _⟩
  simpa only [add_zero] using
    exists_bare_single_site_diagonalizer_with γ ω o i ctrl Matrix.isHermitian_zero

/-- In the isolated case, transverse terms strictly outside the core's
radius-one neighborhood are fixed by the exact core rotation. -/
theorem exists_bare_isolated_single_site_rotation (γ : ℝ) (ω : Disorder) (o : ℤ)
    (i : Fin L) (T : Finset (Fin L)) (separate : Disjoint T (ball i 1)) :
    ∃ U : unitaryGroup (Config L) ℂ, ControlledOn {i} (ball i 1) (U : Op L) ∧
      ∃ D : Op L, D.IsDiag ∧
        (U : Op L) * (bareDiagonal ω o L + flipTerm γ ω o i + ∑ j ∈ T, flipTerm γ ω o j) *
          star (U : Op L) = D + ∑ j ∈ T, flipTerm γ ω o j := by
  obtain ⟨U, hU, hD⟩ := exists_bare_single_site_diagonalizer γ ω o i
  refine ⟨U, hU, _, hD, ?_⟩
  rw [Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have out : j ∉ ball i 1 := fun h => Finset.disjoint_left.mp separate hj h
  have ne : i ≠ j := by
    rintro rfl
    exact out (by simp [ball])
  exact conj_eq_of_disjoint_flips U hU (controlled_flipTerm γ ω o j)
    (by simpa using ne) (by simpa using out)

/-- Rotate a residual interaction through one supported block. Terms disjoint
from the block keep their support. Every other support grows by at most the
size of the block, and the corresponding term keeps its operator norm. -/
theorem conjugate_interaction_bound {ι : Type*} [Fintype ι] (A : Interaction L ι)
    (W : Finset (Fin L)) (U : unitaryGroup (Config L) ℂ) (support : MFI.SupportedOn W U.val)
    {μ a : ℝ} (hμ : 0 ≤ μ) (bound : A.Bounded μ a) :
    ∃ B : Interaction L ι,
      (∀ x, B.region x = if Disjoint W (A.region x) then A.region x else W ∪ A.region x) ∧
      (∀ x, B.term x = inEigenbasis U (A.term x)) ∧
      B.total = inEigenbasis U A.total ∧
      B.Bounded μ (Real.exp (μ * W.card) * (1 + W.card) * a) := by
  classical
  let B : Interaction L ι :=
    { region x := if Disjoint W (A.region x) then A.region x else W ∪ A.region x
      term x := inEigenbasis U (A.term x)
      supported x := by
        by_cases away : Disjoint W (A.region x)
        · simpa [away] using supported_conjugate support (A.supported x) (Or.inr away)
        · simpa [away] using supported_conjugate support
            ((A.supported x).mono (Finset.subset_union_right (s₁ := W)))
            (Or.inl Finset.subset_union_left) }
  refine ⟨B, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · simp [B, Interaction.total, inEigenbasis, Finset.mul_sum, Finset.sum_mul]
  have weight (x : ι) : B.weight μ x ≤ Real.exp (μ * W.card) * A.weight μ x := by
    have card : (B.region x).card ≤ W.card + (A.region x).card := by
      by_cases away : Disjoint W (A.region x)
      · simp [B, away]
      · simpa [B, away] using Finset.card_union_le W (A.region x)
    have exp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card : ((B.region x).card : ℝ) ≤ W.card + (A.region x).card) hμ)
    rw [mul_add, Real.exp_add] at exp_le
    calc
      _ = Real.exp (μ * (B.region x).card) * ‖A.term x‖ := by
        simp only [Interaction.weight, B]
        rw [inEigenbasis, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
          CStarRing.norm_coe_unitary_mul]
      _ ≤ (Real.exp (μ * W.card) * Real.exp (μ * (A.region x).card)) * ‖A.term x‖ :=
        mul_le_mul_of_nonneg_right exp_le (norm_nonneg _)
      _ = _ := by simp [Interaction.weight, mul_assoc]
  intro i
  calc
    _ ≤ ∑ x, Real.exp (μ * W.card) *
        ((if i ∈ A.region x then A.weight μ x else 0) +
          (if Disjoint W (A.region x) then 0 else A.weight μ x)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases away : Disjoint W (A.region x)
      · by_cases inside : i ∈ A.region x
        · simpa [B, away, inside] using weight x
        · simp [B, away, inside]
      · by_cases inside : i ∈ B.region x
        · rw [ite_eq_left inside, ite_eq_right away]
          exact (weight x).trans (mul_le_mul_of_nonneg_left
            (by simp only [le_add_iff_nonneg_left]; split_ifs <;> first | exact A.weight_nonneg μ x | rfl)
            (Real.exp_pos _).le)
        · rw [ite_eq_right inside, ite_eq_right away]
          exact mul_nonneg (Real.exp_pos _).le (add_nonneg
            (by split_ifs <;> first | exact A.weight_nonneg μ x | rfl) (A.weight_nonneg μ x))
    _ ≤ Real.exp (μ * W.card) * (a + W.card * a) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (bound i) (Interaction.touch_sum bound W))
        (Real.exp_pos _).le
    _ = _ := by ring

/-- Radius-one collars are intervals even at the chain endpoints. -/
theorem ball_interval (i : Fin L) (r : ℕ) :
    ∀ j ∈ ball i r, ∀ k ∈ ball i r, Finset.Icc j k ⊆ ball i r := by
  intro j hj k hk z hz
  obtain ⟨le, ge⟩ := Finset.mem_Icc.mp hz
  change j.val ≤ z.val at le
  change z.val ≤ k.val at ge
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk ⊢
  omega

/-- Conjugation through an interval preserves interval supports when the
enlarged support is assigned only to terms that meet the block. -/
theorem conjugate_interaction_intervals {ι : Type*} {A B : Interaction L ι}
    (W : Finset (Fin L)) (U : unitaryGroup (Config L) ℂ)
    (regions : ∀ x, B.region x = if Disjoint W (A.region x) then A.region x else W ∪ A.region x)
    (terms : ∀ x, B.term x = inEigenbasis U (A.term x))
    (intervals : A.Intervals)
    (block : ∀ j ∈ W, ∀ k ∈ W, Finset.Icc j k ⊆ W) :
    B.Intervals := by
  intro x nonzero
  have live : A.term x ≠ 0 := by
    intro eq
    exact nonzero (by simp [terms, eq, inEigenbasis])
  have source := intervals x live
  rw [regions]
  split_ifs with away
  · exact source
  obtain ⟨v, hvW, hvA⟩ := Finset.not_disjoint_iff.mp away
  intro j hj k hk z hz
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hz
  by_cases split : z ≤ v
  · rcases Finset.mem_union.mp hj with h | h
    · exact Finset.mem_union_left _ (block j h v hvW (Finset.mem_Icc.mpr ⟨lo, split⟩))
    · exact Finset.mem_union_right _ (source j h v hvA (Finset.mem_Icc.mpr ⟨lo, split⟩))
  · have bound := le_of_lt (lt_of_not_ge split)
    rcases Finset.mem_union.mp hk with h | h
    · exact Finset.mem_union_left _ (block v hvW k h (Finset.mem_Icc.mpr ⟨bound, hi⟩))
    · exact Finset.mem_union_right _ (source v hvA k h (Finset.mem_Icc.mpr ⟨bound, hi⟩))

end ImbrieModel
