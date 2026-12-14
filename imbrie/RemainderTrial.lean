import imbrie.ext.bounded_mbl.InteractionSeries
import imbrie.ext.bounded_mbl.SweptRepairPivotProjection
import imbrie.ext.bounded_mbl.OrbitalFlipTail
import imbrie.BufferedTrial

/-! # Complete pivot channels of the physical grouped remainder -/

noncomputable section
open MBL Matrix MeasureTheory BoundedMBL BoundedMBL.Multiscale
open BoundedMBL.SweptRepairPivotProjection BoundedMBL.SweptRepairFrozenRotation
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.RemainderTrial

variable {L : ℕ}

/-- Assign every off-diagonal transition to its least changed physical site. -/
def channel (S : Region L) (i : S) (H : Op L) : Op L :=
  single i.val (S.filter fun j => i.val ≤ j) H

theorem channel_apply (S : Region L) (i : S) (H : Op L) (s u : Config L) :
    channel S i H s u = if pivotPairs (S.filter fun j => i.val ≤ j) i.val s u then H s u else 0 :=
  mask_apply _ _ _ _

theorem channel_supported (S : Region L) (i : S) {W : Region L} {H : Op L}
    (support : MFI.SupportedOn W H) : MFI.SupportedOn W (channel S i H) :=
  single_supported _ _ support

theorem channel_hermitian (S : Region L) (i : S) {H : Op L} (hH : H.IsHermitian) :
    (channel S i H).IsHermitian := by
  ext s u
  rw [Matrix.conjTranspose_apply, channel_apply, channel_apply, pivotPairs_symm _ _ u s]
  split
  · exact hH.apply s u
  · exact star_zero _

theorem channel_norm_le (S : Region L) (i : S) (H : Op L) : ‖channel S i H‖ ≤ ‖H‖ := by
  let F := S.filter fun j => i.val ≤ j
  have eq : channel S i H = FreeRotation.flipPart i.val (dephase Fᶜ H) := by
    ext s u
    rw [channel_apply, FreeRotation.flipPart_apply]
    by_cases hit : s i.val = u i.val <;> simp [F,dephase,pivotPairs,hit]
  rw [eq]
  exact (FreeRotation.norm_flipPart _ _).trans (FreeRotation.dephase_norm _ _)

theorem channel_changes (S : Region L) (i : S) (H : Op L) (s u : Config L)
    (nonzero : channel S i H s u ≠ 0) : s i.val ≠ u i.val ∧ ∀ j ∉ S, s j = u j := by
  have hit : pivotPairs (S.filter fun j => i.val ≤ j) i.val s u := by
    by_contra no
    exact nonzero (by simp [channel_apply,no])
  exact ((least_pivot i.val S s u).mp hit).1

private theorem outside_eq {S : Region L} {H : Op L} (loc : MFI.SupportedOn S H)
    {s u : Config L} (nz : H s u ≠ 0) (j : Fin L) (hj : j ∉ S) : s j = u j := by
  by_contra ne
  exact nz (HeavyTail.apply_eq_zero_of_commute_z _ j (loc j hj (pauli 2)).symm s u ne)

theorem dephase_eq_diagonal {S : Region L} {H : Op L} (loc : MFI.SupportedOn S H) :
    dephase S H = diagonal H.diag := by
  ext s u
  by_cases eq : s = u
  · subst u
    simp [dephase]
  · rw [diagonal_apply_ne _ eq]
    by_cases same : ∀ j ∈ S, s j = u j
    · have zero : H s u = 0 := by
        by_contra nz
        apply eq
        funext j
        by_cases hj : j ∈ S
        · exact same j hj
        · exact outside_eq loc nz j hj
      simp [dephase,zero]
    · simp [dephase,same]

/-- The channels account for every off-diagonal entry, including all
multi-spin transitions. The complement is exactly the diagonal. -/
theorem sum_channels_add_diagonal (S : Region L) {H : Op L} (loc : MFI.SupportedOn S H) :
    (∑ i : S, channel S i H) + diagonal H.diag = H := by
  ext s u
  simp only [Matrix.add_apply, Matrix.sum_apply, channel_apply]
  by_cases eq : s = u
  · subst u
    simp [pivotPairs]
  rw [diagonal_apply_ne _ eq, add_zero]
  by_cases zero : H s u = 0
  · simp [zero]
  let moved := S.filter fun j => s j ≠ u j
  have diff : moved.Nonempty := by
    by_contra empty
    apply eq
    funext j
    by_cases hj : j ∈ S
    · by_contra ne
      exact empty ⟨j, Finset.mem_filter.mpr ⟨hj,ne⟩⟩
    · exact outside_eq loc zero j hj
  let j : S := ⟨moved.min' diff, (Finset.mem_filter.mp (Finset.min'_mem _ _)).1⟩
  have moved_j : j.val ∈ moved := Finset.min'_mem moved diff
  have early (i : Fin L) (hi : i < j.val) : s i = u i := by
    by_cases hit : i ∈ S
    · by_contra ne
      exact hi.not_ge (Finset.min'_le moved i (Finset.mem_filter.mpr ⟨hit,ne⟩))
    · exact outside_eq loc zero i hit
  have admissible : pivotPairs (S.filter fun i => j.val ≤ i) j.val s u :=
    (least_pivot j.val S s u).mpr ⟨⟨(Finset.mem_filter.mp moved_j).2, outside_eq loc zero⟩,early⟩
  rw [Finset.sum_eq_single j]
  · simp [admissible]
  · intro i _ ne
    have absent : ¬pivotPairs (S.filter fun h => i.val ≤ h) i.val s u := by
      intro h
      have lo : j.val ≤ i.val := Finset.min'_le moved i.val (Finset.mem_filter.mpr ⟨i.property,h.1⟩)
      have hi : j.val < i.val := lt_of_le_of_ne lo (fun e => ne (Subtype.ext e.symm))
      exact (Finset.mem_filter.mp moved_j).2 (((least_pivot i.val S s u).mp h).2 j.val hi)
    simp [absent]
  · simp

variable {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {k : ℕ}

/-- Each window is labeled once per possible least changed site in its
physical support. The spectator enlargement has no additional pivots. -/
abbrev Label (windows : Finset (Region L)) := Σ S : windows, S.val

/-- The number of pivot labels on a support is exactly its cardinality.
This is the multiplicity to charge when summing local window prices. -/
theorem sum_label_weights (windows : Finset (Region L)) (f : Region L → ℝ) :
    (∑ j : Label windows, f j.1.val) = ∑ S ∈ windows, (S.card : ℝ) * f S := by
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort windows (fun S => (S.card : ℝ) * f S)]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]


private def rest (x : ScaleClass P γ t p o L k) (eligible : Disorder → Region L → Prop)
    (ω : Disorder) : Interaction L x.RIndex where
  region := (x.remainder ω).region
  term j := if eligible ω ((x.remainder ω).region j) then
    dephase ((x.remainder ω).region j) ((x.remainder ω).term j) else (x.remainder ω).term j
  supported j := by split <;> first | exact FreeRotation.supported_dephase ((x.remainder ω).supported j) |
    exact (x.remainder ω).supported j

private theorem grouped_apply {ι : Type*} [Fintype ι] (R : Interaction L ι) (S : Region L)
    (s u : Config L) : R.bySupport.term S s u = ∑ j, if R.region j = S then R.term j s u else 0 := by
  simp only [Interaction.bySupport,Interaction.piece,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  split <;> rfl

private theorem rest_piece (x : ScaleClass P γ t p o L k) (eligible : Disorder → Region L → Prop)
    (ω : Disorder) (S : Region L) :
    ((rest x eligible ω).bySupport.term S) =
      if eligible ω S then diagonal ((x.remainder ω).bySupport.term S).diag
      else (x.remainder ω).bySupport.term S := by
  classical
  let R := x.remainder ω
  ext s u
  rw [grouped_apply]
  change (∑ j, if R.region j = S then (rest x eligible ω).term j s u else 0) =
    (if eligible ω S then diagonal (R.bySupport.term S).diag else R.bySupport.term S) s u
  by_cases h : eligible ω S
  · rw [ite_eq_left h]
    by_cases eq : s = u
    · subst u
      simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, grouped_apply]
      apply Finset.sum_congr rfl
      intro j _
      by_cases same : R.region j = S
      · simp [same,rest,R,h,dephase]
      · simp [same]
    · rw [diagonal_apply_ne _ eq]
      apply Finset.sum_eq_zero
      intro j _
      by_cases same : R.region j = S
      · have d := dephase_eq_diagonal (R.supported j)
        simp only [same,ite_true]
        change (if eligible ω (R.region j) then dephase (R.region j) (R.term j) else R.term j) s u = 0
        rw [ite_eq_left (same.symm ▸ h), d, diagonal_apply_ne _ eq]
      · simp [same]
  · rw [ite_eq_right h, grouped_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases same : R.region j = S
    · simp [same,rest,R,h]
    · simp [same]

/-- Build the buffered trial from the actual terms grouped by physical
support. The supplied locality concerns the installed gap on each complete
local transition and the budget is for the grouped operator itself. -/
def ofGrouped (x : ScaleClass P γ t p o L k) (a : ℝ)
    (W : Region L → Region L) (covers : ∀ S, S ⊆ W S)
    (windows : Finset (Region L)) (eligible : Disorder → Region L → Prop)
    (listed : ∀ ω S, eligible ω S → S ∈ windows)
    (clear : ∀ ω S, eligible ω S → ∀ I ∈ x.paid ω, Disjoint (W S) I)
    (meas : ∀ i, MeasurableSet {ω | Clear (x.paid ω) i})
    (herm : ∀ ω S, eligible ω S → ((x.remainder ω).bySupport.term S).IsHermitian)
    (localGap : ∀ ω S, eligible ω S → ∀ s u : Config L, (∀ j ∉ S, s j = u j) →
      x.energy ω s - x.energy ω u =
        x.energy ω (splice (W S) s 0) - x.energy ω (splice (W S) u 0))
    (amplitude : ∀ᵐ ω ∂law P, ∀ S, eligible ω S →
      ‖(x.remainder ω).bySupport.term S‖ ≤
        Real.exp (-p.gain*t*S.card)*BufferedTrial.floor a t S.card) :
    BufferedTrial.Family x (Label windows) a := by
  let H (ω : Disorder) (j : Label windows) :=
    if eligible ω j.1.val then channel j.1.val j.2 ((x.remainder ω).bySupport.term j.1.val) else 0
  have live (ω : Disorder) (j : Label windows) (h : H ω j ≠ 0) : eligible ω j.1.val := by
    by_contra no
    exact h (by simp [H,no])
  refine {
    W := fun j => W j.1.val
    degree := fun j => j.1.val.card
    positive := fun j => Finset.card_pos.mpr ⟨j.2.val,j.2.property⟩
    pivot := fun j => j.2.val
    inside := fun j => covers _ j.2.property
    H := H
    supported := ?_
    herm := ?_
    flip := ?_
    frozen := ?_
    clear := fun ω j h => clear ω j.1.val (live ω j h)
    measurable := fun j => meas j.2.val
    amplitude := ?_
    rest := rest x eligible
    split := ?_ }
  · intro ω j
    by_cases he : eligible ω j.1.val
    · simpa only [H,he,ite_true] using
        (channel_supported j.1.val j.2 ((x.remainder ω).bySupport.supported j.1.val)).mono (covers j.1.val)
    · simp only [H,he,ite_false]
      exact fun _ _ _ => Commute.zero_right _
  · intro ω j
    by_cases he : eligible ω j.1.val
    · simpa only [H,he,ite_true] using channel_hermitian j.1.val j.2 (herm ω j.1.val he)
    · simp [H,he]
  · intro ω j s u nz
    have he := live ω j (fun h => nz (by rw [h]; rfl))
    have raw : channel j.1.val j.2 ((x.remainder ω).bySupport.term j.1.val) s u ≠ 0 := by
      simpa only [H,he,ite_true] using nz
    exact (channel_changes _ _ _ _ _ raw).1
  · intro ω j s u nz
    have he := live ω j (fun h => nz (by rw [h]; rfl))
    have raw : channel j.1.val j.2 ((x.remainder ω).bySupport.term j.1.val) s u ≠ 0 := by
      simpa only [H,he,ite_true] using nz
    exact localGap ω j.1.val he s u (channel_changes _ _ _ _ _ raw).2
  · filter_upwards [amplitude] with ω bound j
    by_cases he : eligible ω j.1.val
    · simpa only [H,he,ite_true] using (channel_norm_le j.1.val j.2 _).trans (bound _ he)
    · simp only [H,he,ite_false,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (BufferedTrial.floor_pos ..).le
  · apply Filter.Eventually.of_forall
    intro ω
    let source (S : Region L) := if eligible ω S then
      ∑ i : S, channel S i ((x.remainder ω).bySupport.term S) else 0
    have grouped : (∑ j : Label windows, H ω j) = ∑ S, source S := by
      rw [Fintype.sum_sigma]
      calc
        _ = ∑ S : windows, source S.val := by
          apply Finset.sum_congr rfl
          intro S _
          by_cases he : eligible ω S.val <;> simp [H,source,he]
        _ = ∑ S ∈ windows, source S := Finset.sum_coe_sort windows source
        _ = _ := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro S _ miss
          have no : ¬ eligible ω S := fun h => miss (listed ω S h)
          simp [source,no]
    rw [grouped, ← (x.remainder ω).bySupport_total, ← (rest x eligible ω).bySupport_total]
    simp only [Interaction.total, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [rest_piece]
    by_cases he : eligible ω S
    · simp only [source,he,ite_true]
      exact (sum_channels_add_diagonal S ((x.remainder ω).bySupport.supported S)).symm
    · simp [source,he]

/-- Grouping terms with the same clear support spends only their existing
site budget. No factor for the number of terms on that support is needed. -/
theorem grouped_norm_le {ι : Type} [Fintype ι] (R : Interaction L ι) (B : Hulls L)
    (S : Region L) (occupied : S.Nonempty)
    (clear : ∀ I ∈ B, Disjoint S I) {μ b : ℝ} (bound : ContractedBound B R μ b) :
    ‖R.bySupport.term S‖ ≤ b * Real.exp (-μ*S.card) := by
  obtain ⟨i,hi⟩ := occupied
  have atom_eq (j : Fin L) (hj : j ∈ S) : atom B j = {j} := by
    have empty : B.filter (fun I => j ∈ I) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I h
      obtain ⟨old,hit⟩ := Finset.mem_filter.mp h
      exact Finset.disjoint_left.mp (clear I old) hj hit
    simp [atom,empty]
  have card : (contracted B S).card = S.card :=
    Finset.card_image_of_injOn fun i hi j hj eq => by
      rw [atom_eq i hi, atom_eq j hj] at eq
      simpa using eq
  have weight : Real.exp (μ*S.card) * ‖R.bySupport.term S‖ ≤ b := by
    calc
      _ ≤ Real.exp (μ*S.card) * ∑ j, ‖if R.region j = S then R.term j else 0‖ := by
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
      _ = ∑ j, Real.exp (μ*S.card) * ‖if R.region j = S then R.term j else 0‖ :=
        Finset.mul_sum ..
      _ ≤ ∑ j, if atom B i ∈ contracted B (R.region j) then
          Real.exp (μ * (contracted B (R.region j)).card) * ‖R.term j‖ else 0 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases eq : R.region j = S
        · have hit : atom B i ∈ contracted B S := Finset.mem_image_of_mem _ hi
          rw [ite_eq_left eq, eq, ite_eq_left hit, card]
        · simp only [eq,ite_false,norm_zero,mul_zero]
          split <;> positivity
      _ ≤ b := bound i
  apply le_of_mul_le_mul_left _ (Real.exp_pos (μ*S.card))
  rw [mul_left_comm (Real.exp _), ← Real.exp_add, show μ*S.card + -μ*S.card = 0 by ring,
    Real.exp_zero, mul_one]
  exact weight

/-- The complete finite menu of nonempty interval supports up to the cutoff.
Longer supports remain in the ordinary remainder at their original weight. -/
def shortSupports (L n : ℕ) : Finset (Region L) :=
  Finset.univ.filter fun S => S.Nonempty ∧ S.card ≤ n ∧
    ∀ i ∈ S, ∀ j ∈ S, Finset.Icc i j ⊆ S

/-- The eligible terms are the short interval supports whose test windows
avoid all paid regions. The actual grouped source may be zero. -/
def shortEligible (x : ScaleClass P γ t p o L k) (n : ℕ) (W : Region L → Region L)
    (ω : Disorder) (S : Region L) : Prop :=
  S ∈ shortSupports L n ∧ ∀ I ∈ x.paid ω, Disjoint (W S) I

/-- A buffered trial which includes every off-diagonal entry on every short
clear support. The rate margin and the original contracted budget supply
the numerator condition for the whole family. -/
def shortFamily (x : ScaleClass P γ t p o L k) (a : ℝ) (n : ℕ)
    (W : Region L → Region L) (covers : ∀ S, S ⊆ W S)
    (meas : ∀ i, MeasurableSet {ω | Clear (x.paid ω) i})
    (herm : ∀ ω S, shortEligible x n W ω S → ((x.remainder ω).bySupport.term S).IsHermitian)
    (localGap : ∀ ω S, shortEligible x n W ω S → ∀ s u : Config L, (∀ j ∉ S, s j = u j) →
      x.energy ω s - x.energy ω u =
        x.energy ω (splice (W S) s 0) - x.energy ω (splice (W S) u 0))
    (ht : 0 ≤ t) (strength : p.strength k ≤ 1/2) (rate : a+p.gain ≤ p.κ k) :
    BufferedTrial.Family x (Label (shortSupports L n)) a := by
  apply ofGrouped x a W covers (shortSupports L n) (shortEligible x n W)
    (fun _ _ h => h.1) (fun _ _ h => h.2) meas herm localGap
  filter_upwards [x.residual] with ω bank S h
  have positive := (Finset.mem_filter.mp h.1).2.1
  have clear (I : Region L) (hI : I ∈ x.paid ω) : Disjoint S I :=
    Disjoint.mono_left (covers S) (h.2 I hI)
  have expo : Real.exp (-(p.κ k*t)*S.card) ≤ Real.exp (-(a+p.gain)*t*S.card) := by
    apply Real.exp_le_exp.mpr
    have step := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right rate ht) (Nat.cast_nonneg S.card)
    linarith
  calc
    _ ≤ p.strength k * Real.exp (-(p.κ k*t)*S.card) :=
      grouped_norm_le (x.remainder ω) (x.paid ω) S positive clear bank.2
    _ ≤ (1/2)*Real.exp (-(a+p.gain)*t*S.card) :=
      mul_le_mul strength expo (Real.exp_pos _).le (by norm_num)
    _ = _ := by
      rw [BufferedTrial.floor, ← mul_div_assoc, ← Real.exp_add]
      have e : -(a+p.gain)*t*S.card = -p.gain*t*S.card + -a*t*S.card := by ring
      rw [e]
      ring

end ImbrieModel.Multiscale.RemainderTrial
