import imbrie.TerminalSettlement
import imbrie.InitialStepTests
import imbrie.ext.bounded_mbl.SweptRepairCanonicalDiagonal

/-! # Truncating the installed diagonal at terminal core windows -/

noncomputable section

open MBL MBL.Imbrie MBL.LightCone Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical ENNReal Matrix.Norms.L2Operator

namespace ImbrieModel.Multiscale.TerminalTruncation

variable {L : ℕ} {ι : Type*} [Fintype ι]

private def touches (D : Interaction L ι) (B : Hulls L) (F : Region L → Region L) : Finset ι :=
  Finset.univ.filter fun j => ∃ I ∈ B, ¬Disjoint (D.region j) (F I)

private def owned (D : Interaction L ι) (F : Region L → Region L) (I : Region L) : Finset ι :=
  Finset.univ.filter fun j => ¬Disjoint (D.region j) (F I) ∧ D.region j ⊆ I

/-- Cut a diagonal term only if it reads a mobile spin and cannot be
assigned to that spin's terminal window. -/
def cut (D : Interaction L ι) (B : Hulls L) (F : Region L → Region L) : Interaction L ι :=
  D.select fun j => j ∈ touches D B F \ B.biUnion (owned D F)

private theorem cut_long (D : Interaction L ι) (B : Hulls L) (F : Region L → Region L) (r : ℕ)
    (ints : D.Intervals) (buffer : ∀ I ∈ B, ∀ i ∈ F I, ball i r ⊆ I)
    (j : ι) (keep : j ∈ touches D B F \ B.biUnion (owned D F)) (nz : D.term j ≠ 0) :
    r + 2 ≤ (D.region j).card := by
  obtain ⟨reads, no_owner⟩ := Finset.mem_sdiff.mp keep
  obtain ⟨I, hI, hit⟩ := (Finset.mem_filter.mp reads).2
  have no_fit : ¬ D.region j ⊆ I := fun fit =>
    no_owner (Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit, fit⟩⟩)
  obtain ⟨i, hi, mobile⟩ := Finset.not_disjoint_iff.mp hit
  obtain ⟨k, hk, outside⟩ := Finset.not_subset.mp no_fit
  have far : k ∉ ball i r := fun h => outside (buffer I hI i mobile h)
  have right := Finset.card_le_card (ints j nz i hi k hk)
  have left := Finset.card_le_card (ints j nz k hk i hi)
  rw [Fin.card_Icc] at right left
  simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at far
  omega

/-- A bank whose terms all fit within the buffered radius has no
terminal diagonal terms to discard. -/
theorem cut_total_eq_zero_of_short (D : Interaction L ι) (B : Hulls L) (F : Region L → Region L)
    (r : ℕ) (ints : D.Intervals) (buffer : ∀ I ∈ B, ∀ i ∈ F I, ball i r ⊆ I)
    (short : ∀ j, D.term j ≠ 0 → (D.region j).card < r + 2) :
    (cut D B F).total = 0 := by
  rw [Interaction.total]
  apply Finset.sum_eq_zero
  intro j _
  change (if j ∈ touches D B F \ B.biUnion (owned D F) then D.term j else 0) = 0
  split_ifs with h
  · by_contra nz
    exact (short j nz).not_ge (cut_long D B F r ints buffer j h nz)
  · rfl

private theorem cut_bounded (D : Interaction L ι) (B : Hulls L) (F : Region L → Region L)
    (r : ℕ) {μ b : ℝ} (hμ : 0 ≤ μ) (bound : D.Bounded μ b) (ints : D.Intervals)
    (buffer : ∀ I ∈ B, ∀ i ∈ F I, ball i r ⊆ I) :
    (cut D B F).Bounded 0 (Real.exp (-μ * (r + 2)) * b) := by
  intro i
  have mass := Interaction.long_mass_le hμ bound i (r + 2)
  refine (Finset.sum_le_sum (g := fun j =>
    if i ∈ D.region j ∧ r + 2 ≤ (D.region j).card then D.weight 0 j else 0) ?_).trans ?_
  · intro j _
    by_cases h : j ∈ touches D B F \ B.biUnion (owned D F)
    · by_cases nz : D.term j = 0
      · simp [cut, Interaction.select, Interaction.weight, nz]
      · simp only [cut, Interaction.select, Interaction.weight, h, ite_true,
          cut_long D B F r ints buffer j h nz, and_true, le_rfl]
    · simp only [cut, Interaction.select, h, ite_false, Interaction.weight, norm_zero, mul_zero]
      split_ifs <;> positivity
  · simpa only [sub_zero, Nat.cast_add, Nat.cast_ofNat] using mass

private theorem select_mem_total (D : Interaction L ι) (S : Finset ι) :
    (D.select (· ∈ S)).total = ∑ j ∈ S, D.term j := by
  simp only [Interaction.total, Interaction.select, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem cut_norm (D : Interaction L ι) (B : Hulls L) (F : Region L → Region L)
    (r : ℕ) {μ b : ℝ} (hμ : 0 ≤ μ) (bound : D.Bounded μ b) (ints : D.Intervals)
    (buffer : ∀ I ∈ B, ∀ i ∈ F I, ball i r ⊆ I) :
    ‖(cut D B F).total‖ ≤ L * (Real.exp (-μ * (r + 2)) * b) := by
  have local_bound := Interaction.touching_norm le_rfl (cut_bounded D B F r hμ bound ints buffer)
    (Finset.univ : Finset (Fin L))
  let selected := touches D B F \ B.biUnion (owned D F)
  rw [show (cut D B F).total = ∑ j ∈ selected, D.term j from select_mem_total D selected]
  apply (norm_sum_le ..).trans
  apply le_trans _ (by simpa only [Finset.card_univ, Fintype.card_fin] using local_bound)
  have subset : selected ⊆ Finset.univ.filter
      (fun j => ¬Disjoint ((cut D B F).region j) (Finset.univ : Finset (Fin L))) := by
    intro j hj
    obtain ⟨I, _, hI⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
    obtain ⟨i, hi, _⟩ := Finset.not_disjoint_iff.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr
      ⟨i, hi, Finset.mem_univ _⟩⟩
  have eq : (∑ j ∈ selected, ‖D.term j‖) = ∑ j ∈ selected, ‖(cut D B F).term j‖ := by
    apply Finset.sum_congr rfl
    intro j hj
    change ‖D.term j‖ = ‖if j ∈ selected then D.term j else 0‖
    rw [ite_eq_left hj]
  rw [eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => norm_nonneg _)

private theorem constant_background (D : Interaction L ι) (B : Hulls L)
    (F : Region L → Region L) (I : Region L) (hI : I ∈ B)
    (s t : Config L) (same : ∀ j ∉ F I, s j = t j) :
    (D.select (· ∉ touches D B F)).energy s = (D.select (· ∉ touches D B F)).energy t := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ∈ touches D B F
  · simp [Interaction.select, h]
  · have dis : Disjoint (D.region j) (F I) := by
      by_contra hit
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hI, hit⟩)
    simp only [Interaction.select, h, not_false_eq_true, ite_true]
    exact D.diagonal_entry_congr j s t (fun k hk => same k (Finset.disjoint_left.mp dis hk))

/-- The short diagonal is grouped by the unique terminal window that can
read each of its mobile spins. Terms away from all mobile spins, including
the scalar offset, stay in the compatible diagonal background. -/
theorem normal_form (D : Interaction L ι) (B : Hulls L) (F : Region L → Region L)
    (C : Region L → Op L) (c : ℝ)
    (geom : CoreGeometry B 1) (inner : ∀ I ∈ B, F I ⊆ I)
    (realD : D.RealDiagonal)
    (pending : ∀ I ∈ B, ControlledOn (F I) I (C I) ∧ (C I).IsHermitian) :
    ∃ K : Op L, Nonempty (TerminalDecomposition B K) ∧
      diagonal (fun _ => (c : ℂ)) + D.total + (∑ I ∈ B, C I) = K + (cut D B F).total := by
  let A := D.select (· ∉ touches D B F)
  let addD (I : Region L) := ∑ j ∈ owned D F I, D.term j
  let terms (I : Region L) := C I + addD I
  let K := diagonal (fun s => ((c + A.energy s : ℝ) : ℂ)) + ∑ I ∈ B, terms I
  have dis (I J : Region L) (hi : I ∈ B) (hj : J ∈ B) (ne : I ≠ J) :
      Disjoint (owned D F I) (owned D F J) := by
    apply Finset.disjoint_left.mpr
    intro j hdi hdj
    obtain ⟨hit, inI⟩ := (Finset.mem_filter.mp hdi).2
    have inJ := (Finset.mem_filter.mp hdj).2.2
    obtain ⟨k, hk, _⟩ := Finset.not_disjoint_iff.mp hit
    exact Finset.disjoint_left.mp (geom.disjoint I hi J hj ne) (inI hk) (inJ hk)
  let ownedAll := B.biUnion (owned D F)
  have owned_subset : ownedAll ⊆ touches D B F := by
    intro j hj
    obtain ⟨I, hI, fit⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hI, (Finset.mem_filter.mp fit).2.1⟩
  have kept_sum : (∑ j ∈ ownedAll, D.term j) = ∑ I ∈ B, addD I :=
    Finset.sum_biUnion (fun I hI J hJ ne => dis I J hI hJ ne)
  have split : D.total = A.total + (∑ I ∈ B, addD I) + (cut D B F).total := by
    have h := Finset.sum_sdiff (Finset.subset_univ (touches D B F)) (f := D.term)
    have h' := Finset.sum_sdiff owned_subset (f := D.term)
    rw [kept_sum] at h'
    have ca : (∑ j ∈ Finset.univ \ touches D B F, D.term j) = A.total := by
      rw [← select_mem_total]
      congr 2
      funext j
      exact propext (by simp)
    have cc : (∑ j ∈ touches D B F \ ownedAll, D.term j) = (cut D B F).total :=
      (select_mem_total D _).symm
    rw [cc] at h'
    rw [ca, ← h', ← Interaction.total] at h
    rw [← h]
    abel
  have controlled (I : Region L) (hI : I ∈ B) : ControlledOn (F I) I (terms I) := by
    have ps := (pending I hI).1
    refine ⟨?_, ?_⟩
    · apply ps.flips.add
      intro s t nontrivial
      rw [show addD I = ∑ j ∈ owned D F I, D.term j from rfl, Matrix.sum_apply]
      exact Finset.sum_eq_zero fun j _ => by
        rw [realD j]
        exact flipsIn_diagonal (F I) _ s t nontrivial
    · intro k hk Q
      apply (ps.support k hk Q).add_right
      apply Commute.sum_right
      intro j hj
      exact (D.supported j).mono (Finset.mem_filter.mp hj).2.2 k hk Q
  have herm (I : Region L) (hI : I ∈ B) : (terms I).IsHermitian := by
    apply (pending I hI).2.add
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [realD j]
    exact (Matrix.isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)).eq
  have background : diagonal (fun s => ((c + A.energy s : ℝ) : ℂ)) =
      diagonal (fun _ => (c : ℂ)) + A.total := by
    rw [show A.total = diagonal (fun s => (A.energy s : ℂ)) from
      (realD.select (· ∉ touches D B F)).total_eq]
    simp only [Complex.ofReal_add, ← Matrix.diagonal_add]
  refine ⟨K, ⟨{
    Index := Region L
    cores := B.toList
    nodup := Finset.nodup_toList _
    mobile := F
    window := id
    term := terms
    background := fun s => c + A.energy s
    form := by simp only [K, Finset.sum_map_toList]
    controlled := fun I hI => controlled I (Finset.mem_toList.mp hI)
    hermitian := fun I hI => herm I (Finset.mem_toList.mp hI)
    separate := fun I hI J hJ ne =>
      (geom.disjoint I (Finset.mem_toList.mp hI) J (Finset.mem_toList.mp hJ) ne).mono_left
        (inner I (Finset.mem_toList.mp hI))
    outside := fun I hI s t same =>
      congrArg (c + ·) (constant_background D B F I (Finset.mem_toList.mp hI) s t same)
    covered := fun I hI => ⟨I, Finset.mem_toList.mp hI, le_rfl⟩ }⟩, ?_⟩
  rw [split]
  simp only [K, background, terms, Finset.sum_add_distrib]
  abel

open SweptRepairCanonicalDiagonal in
/-- Cut the canonical bank of the installed energy. Its constant offset
stays with the background and incurs no cutoff cost. -/
theorem canonical_form (e : Config L → ℝ) (B : Hulls L) (F : Region L → Region L)
    (C : Region L → Op L) (geom : CoreGeometry B 1) (inner : ∀ I ∈ B, F I ⊆ I)
    (pending : ∀ I ∈ B, ControlledOn (F I) I (C I) ∧ (C I).IsHermitian) :
    ∃ K : Op L, Nonempty (TerminalDecomposition B K) ∧
      diagonal (fun s => (e s : ℂ)) + (∑ I ∈ B, C I) = K + (cut (canonical e) B F).total := by
  have split : diagonal (fun s => (e s : ℂ)) =
      diagonal (fun _ => (e 0 : ℂ)) + (canonical e).total := by
    rw [canonical_total, Matrix.diagonal_add]
    congr 1
    funext s
    simp only [Complex.ofReal_sub]
    ring
  rw [split]
  exact normal_form (canonical e) B F C (e 0) geom inner (real_diagonal e) pending

open SweptRepairCanonicalDiagonal in
/-- Starting from the physical matrix in its incoming frame, settle the
short canonical diagonal and all the pending core operators in one layer.
The error adds the cutoff mass to the existing residual mass. -/
theorem canonical_approximation {κ : Type} [Fintype κ] (H : Op L) (U : Frame L)
    (e : Config L → ℝ) (B : Hulls L) (F : Region L → Region L) (C : Region L → Op L)
    (R : Interaction L κ) (r : ℕ) {μ b a : ℝ} (hμ : 0 ≤ μ)
    (geom : CoreGeometry B 1) (inner : ∀ I ∈ B, F I ⊆ I)
    (buffer : ∀ I ∈ B, ∀ i ∈ F I, ball i r ⊆ I)
    (pending : ∀ I ∈ B, ControlledOn (F I) I (C I) ∧ (C I).IsHermitian)
    (bank : (canonical e).Bounded μ b) (residual : R.Bounded 0 a)
    (hermitian : H.IsHermitian)
    (form : inEigenbasis U H = diagonal (fun s => (e s : ℂ)) + (∑ I ∈ B, C I) + R.total) :
    ∃ V : Frame L, RepairLocal B V ∧ ∃ D : Op L, D.IsDiag ∧
      ‖inEigenbasis (V * U) H - D‖ ≤ L * (a + Real.exp (-μ * (r + 2)) * b) := by
  obtain ⟨K, ⟨d⟩, kform⟩ := canonical_form e B F C geom inner pending
  obtain ⟨g, supp, comm, D, diag, settled⟩ := TerminalCoreRepair.settle d.cores d.nodup
    d.mobile d.window d.term (fun s => (d.background s : ℂ)) d.controlled d.hermitian d.separate
    (fun I hI s t same => congrArg Complex.ofReal (d.outside I hI s t same))
  let V := (d.cores.map g).prod
  let T := (cut (canonical e) B F).total
  have coreHerm : (∑ I ∈ B, C I).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun I hI => (pending I hI).2.eq
  have bareHerm : (diagonal (fun s => (e s : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)
  have resHerm : R.total.IsHermitian := by
    rw [show R.total = inEigenbasis U H -
      (diagonal (fun s => (e s : ℂ)) + ∑ I ∈ B, C I) from by rw [form]; abel]
    exact (isHermitian_inEigenbasis hermitian).sub (bareHerm.add coreHerm)
  obtain ⟨z, hz⟩ := BlockComparison.total_mod_scalar R resHerm le_rfl residual
  let Z := (z : ℂ) • (1 : Op L)
  have zdiag : Z.IsDiag := by
    intro s t ne
    simp [Z, Matrix.one_apply_ne ne]
  have fixed : inEigenbasis V Z = Z := by simp [inEigenbasis, Z]
  have physical : inEigenbasis (V * U) H = D + inEigenbasis V (T + R.total) := by
    rw [show inEigenbasis (V * U) H = inEigenbasis V (inEigenbasis U H) by
      simp [inEigenbasis, Matrix.mul_assoc], form, kform, add_assoc, d.form]
    exact (settled (T + R.total)).1
  refine ⟨V, TerminalCoreRepair.lbit_supported_paid d.cores d.mobile d.window g
    supp comm B geom.intervals d.covered, D + Z, diag.add zdiag, ?_⟩
  have error : D + inEigenbasis V (T + R.total) - (D + Z) =
      inEigenbasis V (T + (R.total - Z)) := by
    rw [show T + (R.total - Z) = (T + R.total) - Z by abel, inEigenbasis_sub, fixed]
    abel
  rw [physical, error, norm_inEigenbasis]
  have cutBound := cut_norm (canonical e) B F r hμ bank (intervals e) buffer
  exact (norm_add_le T (R.total - Z)).trans ((add_le_add cutBound hz).trans_eq (by ring))

/-- Every nonzero pending label is assigned once to a paid window whose
mobile set contains its support. The pending terms need no norm bound. -/
theorem group_pending {κ : Type} [Fintype κ] (P : Interaction L κ)
    (B : Hulls L) (F : Region L → Region L) (inner : ∀ I ∈ B, F I ⊆ I)
    (owned : ∀ j, P.term j ≠ 0 → ∃ I ∈ B, P.region j ⊆ F I)
    (herm : ∀ j, (P.term j).IsHermitian) :
    ∃ C : Region L → Op L, (∑ I ∈ B, C I) = P.total ∧
      ∀ I ∈ B, ControlledOn (F I) I (C I) ∧ (C I).IsHermitian := by
  let home (j : κ) : Option (Region L) :=
    if h : P.term j ≠ 0 then some (owned j h).choose else none
  let assigned (I : Region L) := Finset.univ.filter fun j => home j = some I
  let live := Finset.univ.filter fun j => P.term j ≠ 0
  let C (I : Region L) := ∑ j ∈ assigned I, P.term j
  have slot (I : Region L) (j : κ) (hj : j ∈ assigned I) : I ∈ B ∧ P.region j ⊆ F I ∧ P.term j ≠ 0 := by
    have eq := (Finset.mem_filter.mp hj).2
    by_cases h : P.term j ≠ 0
    · have named : (owned j h).choose = I := by simpa [home, h] using eq
      exact ⟨named ▸ (owned j h).choose_spec.1, named ▸ (owned j h).choose_spec.2, h⟩
    · simp [home, h] at eq
  have union : B.biUnion assigned = live := by
    ext j
    constructor
    · intro hj
      obtain ⟨I, _, hI⟩ := Finset.mem_biUnion.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (slot I j hI).2.2⟩
    · intro hj
      have nz := (Finset.mem_filter.mp hj).2
      exact Finset.mem_biUnion.mpr ⟨(owned j nz).choose, (owned j nz).choose_spec.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [home, nz]⟩⟩
  have apart (I : Region L) (_ : I ∈ B) (J : Region L) (_ : J ∈ B) (ne : I ≠ J) :
      Disjoint (assigned I) (assigned J) := by
    apply Finset.disjoint_left.mpr
    intro j hi hj
    exact ne (Option.some.inj ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))
  have total : (∑ I ∈ B, C I) = P.total := by
    rw [show (∑ I ∈ B, C I) = ∑ j ∈ B.biUnion assigned, P.term j from
      (Finset.sum_biUnion apart).symm, union, Interaction.total]
    apply Finset.sum_subset (Finset.subset_univ live)
    intro j _ absent
    by_contra nz
    exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, nz⟩)
  refine ⟨C, total, fun I hI => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro s t differ
    obtain ⟨k, hk, different⟩ := differ
    change (∑ j ∈ assigned I, P.term j) s t = 0
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have loc := WeakLink.localize_eq_of_commute (P.term j) (P.region j)
      (fun x hx Q => (P.supported j x hx Q).symm)
    have outside : k ∉ P.region j := fun in_region => hk ((slot I j hj).2.1 in_region)
    rw [← loc]
    simp [localize, show ¬∀ x ∉ P.region j, s x = t x from fun all => different (all k outside)]
  · intro k hk Q
    exact Commute.sum_right _ _ _ fun j hj =>
      (P.supported j).mono ((slot I j hj).2.1.trans (inner I hI)) k hk Q
  · unfold Matrix.IsHermitian
    change (∑ j ∈ assigned I, P.term j)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (herm j).eq

private def interior (r : ℕ) (I : Region L) : Region L :=
  I.filter fun i => ball i r ⊆ I

open SweptRepairCanonicalDiagonal MeasureTheory in
/-- Apply the terminal cutoff to an attained physical scale. The active
cores must have radius-`r` room within their paid collars. The canonical
installed diagonal must satisfy its own weighted site-strength bound. -/
theorem scale_approximation_of_enlargement {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {k : ℕ}
    (x : ScaleClass P γ t p o L k) (H : Disorder → Hulls L) (r : ℕ) {μ b : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (geometry : ∀ᵐ ω ∂law P, CoreGeometry (H ω) 1)
    (room : ∀ᵐ ω ∂law P, ∀ I ∈ x.active ω, ∃ J ∈ H ω, pad r I ⊆ J)
    (bank : ∀ᵐ ω ∂law P, (canonical (x.energy ω)).Bounded μ b) :
    ∀ᵐ ω ∂law P, ∃ V : Frame L, RepairLocal (H ω) V ∧ ∃ D : Op L, D.IsDiag ∧
      ‖inEigenbasis (V * x.U ω) (boxHam γ ω o L) - D‖ ≤
        L * (p.strength k + Real.exp (-μ * (r + 2)) * b) := by
  filter_upwards [x.form, x.reserved, x.residual, geometry, room, bank]
    with ω form reserve residual geom collar strength
  let pending := (x.pending ω).hermitianPart
  let rest := (x.remainder ω).hermitianPart
  have hermH := boxHam_isHermitian γ ω o L
  have projection : inEigenbasis (x.U ω) (boxHam γ ω o L) =
      diagonal (fun s => ((x.energy ω s : ℝ) : ℂ)) + pending.total + rest.total := by
    have hH : IsSelfAdjoint (inEigenbasis (x.U ω) (boxHam γ ω o L)) :=
      (isHermitian_inEigenbasis hermH).star_eq
    have hD : IsSelfAdjoint (diagonal (fun s => (x.energy ω s : ℂ))) :=
      (Matrix.isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)).star_eq
    have eq := congrArg (fun T : Op L => (selfAdjointPart ℝ T : Op L)) form
    simp only [map_add, AddSubgroup.coe_add, hH.coe_selfAdjointPart_apply ℝ,
      hD.coe_selfAdjointPart_apply ℝ] at eq
    simpa only [pending, rest, Interaction.hermitianPart_total] using eq
  have embedded (j) (nz : pending.term j ≠ 0) :
      ∃ I ∈ H ω, pending.region j ⊆ interior r I := by
    obtain ⟨I, hI, sub⟩ := reserve j (fun zero =>
      nz (by simp [pending, Interaction.hermitianPart, zero]))
    obtain ⟨J, hJ, wide⟩ := collar I hI
    refine ⟨J, hJ, fun i hi => Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact wide (Finset.mem_biUnion.mpr ⟨i, sub hi, by simp [ball]⟩)
    · exact fun u hu => wide (Finset.mem_biUnion.mpr ⟨i, sub hi, hu⟩)
  have inner (I) (_ : I ∈ H ω) : interior r I ⊆ I := Finset.filter_subset _ _
  have buffer (I) (_ : I ∈ H ω) (i) (hi : i ∈ interior r I) : ball i r ⊆ I :=
    (Finset.mem_filter.mp hi).2
  obtain ⟨C, total, certified⟩ := group_pending pending (H ω) (interior r) inner embedded
    ((x.pending ω).hermitianPart_term)
  have incoming := residual.2.unweighted
    (mul_nonneg (p.floor_pos.le.trans (p.floor_le k)) ht)
  exact canonical_approximation _ _ _ _ _ C rest r hμ
    geom inner buffer certified strength incoming.hermitianPart hermH (by rw [total]; exact projection)

open SweptRepairCanonicalDiagonal MeasureTheory in
/-- Use the incoming paid collection when it already has a terminal buffer. -/
theorem scale_approximation {P : DisorderLaw} {γ t : ℝ} {p : Prices t} {o : ℤ} {k : ℕ}
    (x : ScaleClass P γ t p o L k) (r : ℕ) {μ b : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (room : ∀ᵐ ω ∂law P, ∀ I ∈ x.active ω, ∃ J ∈ x.paid ω, pad r I ⊆ J)
    (bank : ∀ᵐ ω ∂law P, (canonical (x.energy ω)).Bounded μ b) :
    ∀ᵐ ω ∂law P, ∃ V : Frame L, RepairLocal (x.paid ω) V ∧ ∃ D : Op L, D.IsDiag ∧
      ‖inEigenbasis (V * x.U ω) (boxHam γ ω o L) - D‖ ≤
        L * (p.strength k + Real.exp (-μ * (r + 2)) * b) :=
  scale_approximation_of_enlargement x x.paid r hμ ht (.of_forall x.geometry) room bank

/-- Pad each incoming paid hull within the box, then take the maximal
contiguous components of their union. -/
def enlargedPaid (r : ℕ) (B : Hulls L) : Hulls L :=
  contiguousComponents (B.biUnion (pad r))

theorem enlargedPaid_geometry (r : ℕ) (B : Hulls L) : CoreGeometry (enlargedPaid r B) 1 :=
  contiguousComponents_geometry _

theorem enlargedPaid_contains_pad (r : ℕ) {B : Hulls L} (geom : CoreGeometry B 1)
    {I : Region L} (hI : I ∈ B) :
    ∃ J ∈ enlargedPaid r B, pad r I ⊆ J := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (geom.large I hI)
  apply collarInterval_contained
  refine ⟨⟨j, Finset.mem_biUnion.mpr ⟨j, hj, by simp [ball]⟩⟩, ?_, pad_interval (geom.intervals I hI) r⟩
  exact fun k hk => Finset.mem_biUnion.mpr ⟨I, hI, hk⟩

/-- If paid hulls are represented by a rejection mask, terminal
enlargement is the component family of the padded mask itself. -/
theorem enlargedPaid_of_mask (r : ℕ) (M : Region L) :
    enlargedPaid r (contiguousComponents M) = contiguousComponents (pad r M) := by
  unfold enlargedPaid
  congr 1
  ext j
  constructor
  · intro hj
    obtain ⟨I, hI, hjI⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨i, hi, near⟩ := Finset.mem_biUnion.mp hjI
    exact Finset.mem_biUnion.mpr ⟨i, (mem_contiguousComponents.mp hI).1.2.1 hi, near⟩
  · intro hj
    obtain ⟨i, hi, near⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨I, hI, hiI⟩ := contiguousComponents_cover hi
    exact Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_biUnion.mpr ⟨i, hiI, near⟩⟩

private theorem subset_pad (r : ℕ) (I : Region L) : I ⊆ pad r I := by
  intro i hi
  exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [ball]⟩

open SweptRepairCanonicalDiagonal MeasureTheory in
/-- Select a terminal repair after padding and merging the incoming paid
hulls. The repair and its error bound hold for the same frame. -/
theorem repair_at_enlarged_cutoff {P : DisorderLaw} {γ t : ℝ} {p : Prices t}
    {o : ℤ} {k : ℕ} (scale : ScaleClass P γ t p o L k) (r : ℕ) {μ b ε : ℝ}
    (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (bank : ∀ᵐ ω ∂law P, (canonical (scale.energy ω)).Bounded μ b)
    (budget : p.strength k + Real.exp (-μ * (r + 2)) * b ≤ ε) :
    ∃ V : Disorder → Frame L,
      (∀ ω I, I ∈ scale.paid ω → ∃ J ∈ enlargedPaid r (scale.paid ω), I ⊆ J) ∧
      (∀ᵐ ω ∂law P, RepairLocal (enlargedPaid r (scale.paid ω)) (V ω)) ∧
      ∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
        ‖inEigenbasis (V ω * scale.U ω) (boxHam γ ω o L) - D‖ ≤ L * ε := by
  let H (ω : Disorder) := enlargedPaid r (scale.paid ω)
  have covers (ω : Disorder) (I) (hI : I ∈ scale.paid ω) :
      ∃ J ∈ H ω, pad r I ⊆ J := enlargedPaid_contains_pad r (scale.geometry ω) hI
  have room (ω : Disorder) (I) (hI : I ∈ scale.active ω) :
      ∃ J ∈ H ω, pad r I ⊆ J := by
    obtain ⟨Q, hQ, sub⟩ := scale.covered ω I hI
    obtain ⟨J, hJ, bJ⟩ := covers ω Q hQ
    refine ⟨J, hJ, fun j hj => bJ ?_⟩
    obtain ⟨i, hi, near⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_biUnion.mpr ⟨i, sub hi, near⟩
  let good (ω : Disorder) (V : Frame L) := RepairLocal (H ω) V ∧
    ∃ D : Op L, D.IsDiag ∧ ‖inEigenbasis (V * scale.U ω) (boxHam γ ω o L) - D‖ ≤
      L * (p.strength k + Real.exp (-μ * (r + 2)) * b)
  have exists_good : ∀ᵐ ω ∂law P, ∃ V, good ω V :=
    scale_approximation_of_enlargement scale H r hμ ht
      (.of_forall fun ω => enlargedPaid_geometry r (scale.paid ω))
      (.of_forall room) bank
  let V (ω : Disorder) : Frame L := if h : ∃ V, good ω V then h.choose else 1
  have selected : ∀ᵐ ω ∂law P, good ω (V ω) := by
    filter_upwards [exists_good] with ω h
    simpa only [V, dite_eq_left h] using h.choose_spec
  refine ⟨V, ?_, selected.mono (fun _ h => h.1), ?_⟩
  · intro ω I hI
    obtain ⟨J, hJ, sub⟩ := covers ω I hI
    exact ⟨J, hJ, (subset_pad r I).trans sub⟩
  · filter_upwards [selected] with ω h
    obtain ⟨D, diag, bound⟩ := h.2
    exact ⟨D, diag, bound.trans (mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg _))⟩

open SweptRepairCanonicalDiagonal MeasureTheory in
/-- An attained finite scale gives one physical frame per box, with a
common quasi-tail law and an error bound at the requested rate.

The enlarged hull law and the canonical diagonal strength are inputs
uniform over the boxes. Padding and merging supply the terminal room,
even when the incoming active cores already fill their paid hulls. -/
theorem finite_approximation_of_reached_scales {P : DisorderLaw} {γ t : ℝ} (p : Prices t)
    (ht : 0 < t) (k r : ℕ) {μ b A C ε : ℝ} (hμ : 0 ≤ μ) (hA : 0 < A)
    (x : ∀ o L, ScaleClass P γ t p o L k)
    (bank : ∀ o L, ∀ᵐ ω ∂law P, (canonical ((x o L).energy ω)).Bounded μ b)
    (hull : ∀ (o : ℤ) (L : ℕ) (j : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ enlargedPaid r ((x o L).paid ω), NearHull j I ∧ m ≤ I.card} ≤
        ENNReal.ofReal (C * Real.exp (-A * (1 + Real.log (1 + (m : ℝ))^2))))
    (budget : p.strength k + Real.exp (-μ * (r + 2)) * b ≤ ε) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 < K ∧ ∀ (o : ℤ) (L : ℕ),
      ∃ U : Disorder → Frame L,
        (∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
          ‖inEigenbasis (U ω) (boxHam γ ω o L) - D‖ ≤ L * ε) ∧
        ∀ (i : Fin L) (M : ℝ), 0 < M →
          law P {ω | ∃ a n, M < quasiWeight κ n * tail (U ω) i a n} ≤
            ENNReal.ofReal (K * M^(-(1:ℝ))) := by
  obtain ⟨κ, K, hκ, hK, tails⟩ := terminal_repair_frame_law_of_enlargement p ht A C hA
  refine ⟨κ, K, hκ, hK, ?_⟩
  intro o L
  let scale := x o L
  obtain ⟨V, covers, localV, approx⟩ :=
    repair_at_enlarged_cutoff scale r hμ ht.le (bank o L) budget
  exact ⟨fun ω => V ω * scale.U ω, approx,
    tails scale _ V (.of_forall covers) (hull o L) localV⟩

open SweptRepairCanonicalDiagonal MeasureTheory in
/-- The reached physical scales supply Fable's finite-order statement
once their residual strength and the terminal cutoff fit its error budget. -/
theorem nonuniform_of_reached_scales {P : DisorderLaw} {γ t c : ℝ} (p : Prices t)
    (ht : 0 < t) (k r : ℕ) {μ b A C : ℝ} (hμ : 0 ≤ μ) (hA : 0 < A)
    (x : ∀ o L, ScaleClass P γ t p o L k)
    (bank : ∀ o L, ∀ᵐ ω ∂law P, (canonical ((x o L).energy ω)).Bounded μ b)
    (hull : ∀ (o : ℤ) (L : ℕ) (j : Fin L) (m : ℕ),
      law P {ω | ∃ I ∈ enlargedPaid r ((x o L).paid ω), NearHull j I ∧ m ≤ I.card} ≤
        ENNReal.ofReal (C * Real.exp (-A * (1 + Real.log (1 + (m : ℝ))^2))))
    (budget : p.strength k + Real.exp (-μ * (r + 2)) * b ≤ Real.exp (-c*t*k)) :
    NonuniformScaleApproximation P γ t c k := by
  simpa only [NonuniformScaleApproximation, ScaleApproximation, MFI.opNorm_eq] using
    finite_approximation_of_reached_scales p ht k r hμ hA x bank hull budget

end ImbrieModel.Multiscale.TerminalTruncation
